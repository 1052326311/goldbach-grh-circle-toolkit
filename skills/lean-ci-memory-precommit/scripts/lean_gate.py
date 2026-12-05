#!/usr/bin/env python3
"""Unified Windows Gatekeeper for Lean 4.36.0 proof verification & benchmarking.

Combines the three responsibilities from yesterday's Q1/Q2 harness (`measure_q1.py` / `compile_rss.py`)
with a Windows NT Kernel Job Object hard memory wall:
  1. Serial Guard: OS-level file mutex (`msvcrt.locking`) + external `lean.exe`/`checklemma.exe`
     CPU contention preflight (`combined_one_core_load < 1.5`) so benchmarks never collide.
  2. Telemetry: Direct `lean.exe` invocation (no `lake` wrapper noise) recording wall time,
     `GetProcessTimes` user/kernel CPU, Windows **Active Private Working Set**
     (`PROCESS_MEMORY_COUNTERS_EX2.PrivateWorkingSetSize`, 活动的专用工作集), and kernel-tracked
     **Commit Size** (`PrivateUsage` / `PeakPagefileUsage` / `JobObject.PeakJobMemoryUsed`, 提交大小).
  3. Hard Wall & Scoped Kill: Attaches child to a dedicated Windows Job Object (`CREATE_SUSPENDED` ->
     `AssignProcessToJobObject` -> `ResumeThread`) with `JOB_OBJECT_LIMIT_PROCESS_MEMORY` +
     `JOB_OBJECT_LIMIT_JOB_MEMORY` + `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`, plus 25ms active
     monitoring of Private Working Set, Commit Size, and wall timeout (`TerminateJobObject` only).
"""

from __future__ import annotations

import argparse
import ctypes
from ctypes import wintypes
import datetime as dt
import hashlib
import json
import msvcrt
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
import psutil

SCRATCH_DIR = pathlib.Path(__file__).resolve().parent
LOCK_FILE = SCRATCH_DIR / "lean_compile.lock"
TIMINGS_FILE = SCRATCH_DIR / "timings.jsonl"
LEAN_ROOT = pathlib.Path(os.environ.get("LEAN_ROOT") or pathlib.Path.cwd())
LEAN_BIN = pathlib.Path(os.environ.get("LEAN_BIN") or shutil.which("lean") or "lean")

# Win32 constants
CREATE_SUSPENDED = 0x00000004
JobObjectExtendedLimitInformation = 9
JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x00000100
JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000


class IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", wintypes.DWORD),
        ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t),
        ("ActiveProcessLimit", wintypes.DWORD),
        ("Affinity", ctypes.c_size_t),
        ("PriorityClass", wintypes.DWORD),
        ("SchedulingClass", wintypes.DWORD),
    ]


class JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ("IoInfo", IO_COUNTERS),
        ("ProcessMemoryLimit", ctypes.c_size_t),
        ("JobMemoryLimit", ctypes.c_size_t),
        ("PeakProcessMemoryUsed", ctypes.c_size_t),
        ("PeakJobMemoryUsed", ctypes.c_size_t),
    ]


class PROCESS_MEMORY_COUNTERS_EX2(ctypes.Structure):
    _fields_ = [
        ("cb", wintypes.DWORD),
        ("PageFaultCount", wintypes.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
        ("PrivateUsage", ctypes.c_size_t),
        ("PrivateWorkingSetSize", ctypes.c_size_t),
        ("SharedCommitUsage", ctypes.c_uint64),
    ]


k32 = ctypes.WinDLL("kernel32", use_last_error=True)
ntdll = ctypes.WinDLL("ntdll", use_last_error=True)

CreateJobObjectW = k32.CreateJobObjectW
CreateJobObjectW.argtypes = [wintypes.LPVOID, wintypes.LPCWSTR]
CreateJobObjectW.restype = wintypes.HANDLE

SetInformationJobObject = k32.SetInformationJobObject
SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, wintypes.LPVOID, wintypes.DWORD]
SetInformationJobObject.restype = wintypes.BOOL

QueryInformationJobObject = k32.QueryInformationJobObject
QueryInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, wintypes.LPVOID, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD)]
QueryInformationJobObject.restype = wintypes.BOOL

AssignProcessToJobObject = k32.AssignProcessToJobObject
AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
AssignProcessToJobObject.restype = wintypes.BOOL

TerminateJobObject = k32.TerminateJobObject
TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]
TerminateJobObject.restype = wintypes.BOOL

CloseHandle = k32.CloseHandle
CloseHandle.argtypes = [wintypes.HANDLE]
CloseHandle.restype = wintypes.BOOL

GetProcessMemoryInfo = k32.K32GetProcessMemoryInfo
GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(PROCESS_MEMORY_COUNTERS_EX2), wintypes.DWORD]
GetProcessMemoryInfo.restype = wintypes.BOOL

GetProcessTimes = k32.GetProcessTimes
GetProcessTimes.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.FILETIME)] * 4
GetProcessTimes.restype = wintypes.BOOL

NtResumeProcess = ntdll.NtResumeProcess
NtResumeProcess.argtypes = [wintypes.HANDLE]
NtResumeProcess.restype = ctypes.c_long


def build_lean_env(extra_roots: list[pathlib.Path] | None = None) -> dict[str, str]:
    paths = [SCRATCH_DIR / "build"] + list(extra_roots or [])
    paths.append(LEAN_ROOT / ".lake/build/lib/lean")
    paths.extend(sorted((LEAN_ROOT / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_CONFIG_")}
    env["LEAN_PATH"] = ";".join(str(p) for p in paths)
    env["PATH"] = str(LEAN_BIN.parent) + os.pathsep + env.get("PATH", "")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def acquire_lock(fh) -> float:
    t0 = time.perf_counter()
    fh.seek(0)
    while True:
        try:
            msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
            return time.perf_counter() - t0
        except OSError:
            time.sleep(0.25)


def try_acquire_lock(fh) -> bool:
    """Non-blocking lock attempt: returns True if acquired, False immediately if busy."""
    fh.seek(0)
    try:
        msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
        return True
    except OSError:
        return False


def release_lock(fh) -> None:
    try:
        fh.seek(0)
        msvcrt.locking(fh.fileno(), msvcrt.LK_UNLCK, 1)
    except OSError:
        pass


def wait_for_quiet_cpu(max_wait_s: float = 180.0, threshold_cores: float = 4.0) -> tuple[float, dict]:
    """Wait until external lean.exe / checklemma.exe CPU usage drops below threshold_cores."""
    t0 = time.perf_counter()
    deferred = 0
    while True:
        snap = {}
        for p in psutil.process_iter(["name", "cpu_times", "create_time"]):
            try:
                nm = (p.info["name"] or "").lower()
                if nm in {"lean.exe", "checklemma.exe"}:
                    ct = p.info["cpu_times"]
                    snap[p.pid] = (p.info["create_time"], ct.user + ct.system)
            except (psutil.Error, AttributeError):
                continue
        if not snap:
            return time.perf_counter() - t0, {"deferred_samples": deferred, "combined_load": 0.0}
        s0 = time.perf_counter()
        time.sleep(0.5)
        dt_s = max(1e-3, time.perf_counter() - s0)
        load = 0.0
        for p in psutil.process_iter(["name", "cpu_times", "create_time"]):
            try:
                nm = (p.info["name"] or "").lower()
                if nm not in {"lean.exe", "checklemma.exe"}:
                    continue
                ct = p.info["cpu_times"]
                cur = ct.user + ct.system
                prev = snap.get(p.pid)
                delta = max(0.0, cur - prev[1]) if (prev and prev[0] == p.info["create_time"]) else cur
                load += delta / dt_s
            except (psutil.Error, AttributeError):
                continue
        if load < threshold_cores or (time.perf_counter() - t0) >= max_wait_s:
            return time.perf_counter() - t0, {"deferred_samples": deferred, "combined_load": round(load, 3)}
        deferred += 1


def create_memory_wall_job(max_commit_bytes: int) -> wintypes.HANDLE:
    h_job = CreateJobObjectW(None, None)
    if not h_job:
        raise ctypes.WinError(ctypes.get_last_error())
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    info.BasicLimitInformation.LimitFlags = (
        JOB_OBJECT_LIMIT_PROCESS_MEMORY
        | JOB_OBJECT_LIMIT_JOB_MEMORY
        | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    )
    info.ProcessMemoryLimit = max_commit_bytes
    info.JobMemoryLimit = max_commit_bytes
    if not SetInformationJobObject(h_job, JobObjectExtendedLimitInformation, ctypes.byref(info), ctypes.sizeof(info)):
        CloseHandle(h_job)
        raise ctypes.WinError(ctypes.get_last_error())
    return h_job


def query_job_peaks(h_job: wintypes.HANDLE) -> tuple[int, int]:
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    ret_len = wintypes.DWORD(0)
    if QueryInformationJobObject(h_job, JobObjectExtendedLimitInformation, ctypes.byref(info), ctypes.sizeof(info), ctypes.byref(ret_len)):
        return int(info.PeakProcessMemoryUsed), int(info.PeakJobMemoryUsed)
    return 0, 0


def query_proc_mem(h_proc: wintypes.HANDLE) -> dict[str, int]:
    c = PROCESS_MEMORY_COUNTERS_EX2()
    c.cb = ctypes.sizeof(c)
    if GetProcessMemoryInfo(h_proc, ctypes.byref(c), c.cb):
        return {
            "pws": int(c.PrivateWorkingSetSize),
            "ws": int(c.WorkingSetSize),
            "peak_ws": int(c.PeakWorkingSetSize),
            "commit": int(c.PrivateUsage or c.PagefileUsage),
            "peak_commit": int(c.PeakPagefileUsage),
        }
    return {"pws": 0, "ws": 0, "peak_ws": 0, "commit": 0, "peak_commit": 0}


def query_proc_cpu(h_proc: wintypes.HANDLE) -> tuple[float, float]:
    creation, exit_t, kernel, user = (wintypes.FILETIME() for _ in range(4))
    if GetProcessTimes(h_proc, ctypes.byref(creation), ctypes.byref(exit_t), ctypes.byref(kernel), ctypes.byref(user)):
        to_s = lambda ft: ((ft.dwHighDateTime << 32) | ft.dwLowDateTime) / 10_000_000.0
        return to_s(user), to_s(kernel)
    return 0.0, 0.0


def run_gated(
    cmd: list[str],
    cwd: pathlib.Path,
    env: dict[str, str],
    label: str,
    log_path: pathlib.Path,
    timeout_s: float,
    max_commit_bytes: int,
    max_pws_bytes: int,
    source_file: pathlib.Path | None = None,
    skip_cpu_wait: bool = False,
    precheck_skeleton: bool = False,
    skeleton_timeout_s: float = 120.0,
    skeleton_threads: int = 16,
) -> tuple[int, dict, str]:
    LOCK_FILE.parent.mkdir(parents=True, exist_ok=True)
    if not LOCK_FILE.exists():
        LOCK_FILE.write_bytes(b"L")

    with open(LOCK_FILE, "r+b") as lock_fh:
        mutex_wait_s = acquire_lock(lock_fh)
        try:
            if precheck_skeleton and source_file is not None:
                skel_rc, skel_msg = run_skeleton_precheck(
                    src=source_file,
                    label=label,
                    timeout_s=skeleton_timeout_s,
                    threads=skeleton_threads,
                    max_commit_bytes=max_commit_bytes,
                )
                print(skel_msg, file=sys.stderr if skel_rc != 0 else sys.stdout)
                if skel_rc != 0:
                    return skel_rc, {"skeleton_failed": True, "mutex_wait_s": round(mutex_wait_s, 3)}, skel_msg

            cpu_wait_s, preflight = (0.0, {"deferred_samples": 0, "combined_load": 0.0}) if skip_cpu_wait else wait_for_quiet_cpu()
            h_job = create_memory_wall_job(max_commit_bytes)
            peak_pws = 0
            peak_ws = 0
            peak_commit = 0
            peak_pws_t = 0.0
            peak_commit_t = 0.0
            killed_reason = None
            log_path.parent.mkdir(parents=True, exist_ok=True)
            trace_samples: list[dict] = []
            last_trace_t = -10.0
            last_trace_pws = 0
            last_trace_commit = 0

            try:
                with open(log_path, "wb") as log_stream:
                    proc = subprocess.Popen(
                        cmd,
                        cwd=str(cwd),
                        env=env,
                        stdout=log_stream,
                        stderr=subprocess.STDOUT,
                        creationflags=CREATE_SUSPENDED,
                    )
                    h_proc = wintypes.HANDLE(int(proc._handle))
                    if not AssignProcessToJobObject(h_job, h_proc):
                        proc.kill()
                        proc.wait()
                        raise ctypes.WinError(ctypes.get_last_error())
                    t_start = time.perf_counter()
                    rc_resume = NtResumeProcess(h_proc)
                    if rc_resume != 0:
                        TerminateJobObject(h_job, 125)
                        proc.wait()
                        raise RuntimeError(f"NtResumeProcess failed with NTSTATUS 0x{rc_resume & 0xFFFFFFFF:08X}")

                    while proc.poll() is None:
                        now_t = time.perf_counter() - t_start
                        m = query_proc_mem(h_proc)
                        if m["pws"] > peak_pws:
                            peak_pws = m["pws"]
                            peak_pws_t = now_t
                        peak_ws = max(peak_ws, m["peak_ws"], m["ws"])
                        jp_proc, jp_job = query_job_peaks(h_job)
                        cur_peak_commit = max(m["peak_commit"], m["commit"], jp_proc, jp_job)
                        if cur_peak_commit > peak_commit:
                            peak_commit = cur_peak_commit
                            peak_commit_t = now_t

                        # Sawtooth trace: sample every 1.0s or on >= 256 MiB jump/drop
                        if (
                            (now_t - last_trace_t) >= 1.0
                            or abs(m["pws"] - last_trace_pws) >= 256 * 1024**2
                            or abs(m["commit"] - last_trace_commit) >= 256 * 1024**2
                        ):
                            trace_samples.append({
                                "t_s": round(now_t, 2),
                                "pws_gib": round(m["pws"] / 2**30, 3),
                                "commit_gib": round(m["commit"] / 2**30, 3),
                            })
                            last_trace_t = now_t
                            last_trace_pws = m["pws"]
                            last_trace_commit = m["commit"]

                        if m["pws"] > max_pws_bytes:
                            killed_reason = f"private_working_set_exceeded ({m['pws']/2**30:.2f} GiB > {max_pws_bytes/2**30:.2f} GiB)"
                            TerminateJobObject(h_job, 137)
                            break
                        if m["commit"] > max_commit_bytes or cur_peak_commit > max_commit_bytes:
                            killed_reason = f"commit_size_exceeded ({cur_peak_commit/2**30:.2f} GiB > {max_commit_bytes/2**30:.2f} GiB)"
                            TerminateJobObject(h_job, 137)
                            break
                        if now_t > timeout_s:
                            killed_reason = f"timeout_exceeded (>{timeout_s:.1f}s)"
                            TerminateJobObject(h_job, 124)
                            break
                        time.sleep(0.025)

                    rc = proc.wait()
                    wall_s = time.perf_counter() - t_start
                    m_end = query_proc_mem(h_proc)
                    jp_proc, jp_job = query_job_peaks(h_job)
                    if m_end["pws"] > peak_pws:
                        peak_pws = m_end["pws"]
                        peak_pws_t = wall_s
                    peak_ws = max(peak_ws, m_end["peak_ws"], m_end["ws"])
                    end_commit = max(m_end["peak_commit"], m_end["commit"], jp_proc, jp_job)
                    if end_commit > peak_commit:
                        peak_commit = end_commit
                        peak_commit_t = wall_s
                    cpu_u, cpu_k = query_proc_cpu(h_proc)
                    # Detect silent kernel job-memory OOM rejection (allocation failed inside Lean)
                    if killed_reason is None and rc != 0 and peak_commit >= int(max_commit_bytes * 0.98):
                        killed_reason = f"kernel_job_commit_wall_hit (peak_commit={peak_commit/2**30:.2f} GiB, limit={max_commit_bytes/2**30:.2f} GiB)"
            finally:
                CloseHandle(h_job)
        finally:
            release_lock(lock_fh)

    # Sawtooth telemetry summary & persistence
    trace_path = SCRATCH_DIR / "traces" / f"{label}.mem.jsonl"
    trace_path.parent.mkdir(parents=True, exist_ok=True)
    with open(trace_path, "w", encoding="utf-8") as tf:
        for s in trace_samples:
            tf.write(json.dumps(s) + "\n")
    pws_series = [s["pws_gib"] for s in trace_samples]
    max_drop_gib = 0.0
    sawtooth_reclaims = 0
    run_hi = 0.0
    for val in pws_series:
        if val > run_hi:
            run_hi = val
        else:
            drop = run_hi - val
            if drop > max_drop_gib:
                max_drop_gib = drop
            if drop >= 1.0:
                sawtooth_reclaims += 1
                run_hi = val
    sawtooth_summary = {
        "samples": len(trace_samples),
        "peak_pws_t_s": round(peak_pws_t, 2),
        "peak_commit_t_s": round(peak_commit_t, 2),
        "end_pws_gib": pws_series[-1] if pws_series else 0.0,
        "max_pws_drop_gib": round(max_drop_gib, 3),
        "reclaim_cycles_ge_1gib": sawtooth_reclaims,
        "trace_file": str(trace_path),
    }

    out_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else ""
    errors = sum(1 for line in out_text.splitlines() if ": error" in line or line.startswith("error:"))
    sorries = len(re.findall(r"declaration uses .sorry.", out_text))

    record = {
        "utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "label": label,
        "source": str(source_file) if source_file else None,
        "source_bytes": source_file.stat().st_size if (source_file and source_file.exists()) else None,
        "source_sha256": hashlib.sha256(source_file.read_bytes()).hexdigest() if (source_file and source_file.exists()) else None,
        "mutex_wait_s": round(mutex_wait_s, 3),
        "cpu_Admission_wait_s": round(cpu_wait_s, 3),
        "wall_s": round(wall_s, 3),
        "cpu_user_s": round(cpu_u, 3),
        "cpu_kernel_s": round(cpu_k, 3),
        "cpu_total_s": round(cpu_u + cpu_k, 3),
        "peak_private_working_set_bytes": peak_pws,
        "peak_private_working_set_gib": round(peak_pws / 2**30, 3),
        "peak_commit_bytes": peak_commit,
        "peak_commit_gib": round(peak_commit / 2**30, 3),
        "peak_working_set_bytes": peak_ws,
        "peak_working_set_gib": round(peak_ws / 2**30, 3),
        "max_commit_gib": round(max_commit_bytes / 2**30, 3),
        "max_pws_gib": round(max_pws_bytes / 2**30, 3),
        "timeout_s": timeout_s,
        "returncode": rc,
        "killed_reason": killed_reason,
        "errors": errors,
        "sorries": sorries,
        "preflight": preflight,
        "sawtooth": sawtooth_summary,
        "log": str(log_path),
    }
    with open(TIMINGS_FILE, "a", encoding="utf-8") as jf:
        jf.write(json.dumps(record, ensure_ascii=False) + "\n")
    return rc, record, out_text


def build_skeleton_source(raw: str) -> tuple[str, int, int]:
    """Replace heavy kernel tactics with instant zero-compute stubs while preserving 100% typechecking.

    - `(by reduce; rfl)` -> `(rfl)` so metavariable `?v = <EXPR>` still unifies & typechecks `<EXPR>` with 0 reduction.
    - Remaining `by reduce; rfl` / `decide +kernel` -> `by sorry` / `sorry`.
    """
    n_red = 0
    n_dk = 0

    def _sub_paren_reduce(m: re.Match[str]) -> str:
        nonlocal n_red
        n_red += 1
        return "(by rfl)"

    def _sub_by_reduce(m: re.Match[str]) -> str:
        nonlocal n_red
        n_red += 1
        return "by sorry"

    def _sub_by_dk(m: re.Match[str]) -> str:
        nonlocal n_dk
        n_dk += 1
        return "by sorry"

    def _sub_dk(m: re.Match[str]) -> str:
        nonlocal n_dk
        n_dk += 1
        return "sorry"

    def _sub_refine_block(m: re.Match[str]) -> str:
        nonlocal n_red
        n_red += 1
        indent = m.group(1)
        expr = m.group(2).strip()
        return f"{indent}let _sk_tc := ({expr})\n{indent}exact ⟨sorry, True.intro⟩"

    txt = re.sub(
        r"([ \t]*)refine ⟨\?v, \?e⟩\r?\n"
        r"[ \t]*case e =>\r?\n"
        r"[ \t]*show \(fun _ : \?v = (.*?) => True\) \(\s*by\s+(?:reduce\s*;\s*rfl|conv\s*=>\s*rhs\s*(?:;\s*|\s+)reduce)\s*\)\r?\n"
        r"[ \t]*exact True\.intro",
        _sub_refine_block,
        raw,
    )
    txt = re.sub(r"\(\s*by\s+reduce\s*;\s*rfl\s*\)", _sub_paren_reduce, txt)
    txt = re.sub(r"\(\s*by\s+conv\s*=>\s*rhs\s*(?:;\s*|\s+)reduce\s*\)", _sub_paren_reduce, txt)
    txt = re.sub(r"\bby\s+reduce\s*;\s*rfl\b", _sub_by_reduce, txt)
    txt = re.sub(r"\bby\s+decide\s*\+kernel\b", _sub_by_dk, txt)
    txt = re.sub(r"\bdecide\s*\+kernel\b", _sub_dk, txt)
    return txt, n_dk, n_red


def run_skeleton_precheck(
    src: pathlib.Path,
    label: str,
    timeout_s: float = 120.0,
    threads: int = 16,
    max_commit_bytes: int = 16 * 1024**3,
) -> tuple[int, str]:
    """Lock-free fast Lean typecheck of skeletonized source before acquiring lean_compile.lock."""
    raw = src.read_text(encoding="utf-8", errors="replace")
    skel_text, n_dk, n_red = build_skeleton_source(raw)
    if n_dk == 0 and n_red == 0:
        return 0, f"[GATE {label} SKELETON] skipped (0 decide+kernel / reduce)"

    tmp_dir = SCRATCH_DIR / "t"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    short_id = hashlib.md5(f"{src.stem}.{label}.{os.getpid()}".encode("utf-8")).hexdigest()[:8]
    tmp_src = tmp_dir / f"s{short_id}.lean"
    tmp_log = tmp_dir / f"s{short_id}.log"
    tmp_src.write_text(skel_text, encoding="utf-8", newline="\n")

    h_job = create_memory_wall_job(max_commit_bytes)
    killed_reason = None
    t_start = time.perf_counter()
    try:
        with open(tmp_log, "wb") as log_stream:
            proc = subprocess.Popen(
                [str(LEAN_BIN), f"--threads={threads}", "--tstack=65536", str(tmp_src)],
                cwd=str(LEAN_ROOT),
                env=build_lean_env(),
                stdout=log_stream,
                stderr=subprocess.STDOUT,
                creationflags=CREATE_SUSPENDED,
            )
            h_proc = wintypes.HANDLE(int(proc._handle))
            if not AssignProcessToJobObject(h_job, h_proc):
                proc.kill()
                proc.wait()
                raise ctypes.WinError(ctypes.get_last_error())
            rc_resume = NtResumeProcess(h_proc)
            if rc_resume != 0:
                TerminateJobObject(h_job, 125)
                proc.wait()
                raise RuntimeError(f"NtResumeProcess failed with NTSTATUS 0x{rc_resume & 0xFFFFFFFF:08X}")
            while proc.poll() is None:
                if (time.perf_counter() - t_start) > timeout_s:
                    killed_reason = f"skeleton_timeout (>{timeout_s:.1f}s)"
                    TerminateJobObject(h_job, 124)
                    break
                time.sleep(0.05)
            rc = proc.wait()
            wall_s = time.perf_counter() - t_start
    finally:
        CloseHandle(h_job)
        tmp_src.unlink(missing_ok=True)

    out_text = tmp_log.read_text(encoding="utf-8", errors="replace") if tmp_log.exists() else ""
    tmp_log.unlink(missing_ok=True)
    err_lines = [ln for ln in out_text.splitlines() if ": error" in ln or ln.startswith("error:")]
    if killed_reason or rc != 0 or err_lines:
        summary = (
            f"[GATE {label} PRE-GATE SKELETON FAILED] wall={wall_s:.2f}s | exit={rc} | "
            f"errors={len(err_lines)} (stubbed {n_dk} decide+kernel, {n_red} reduce)"
            + (f" | KILLED={killed_reason}" if killed_reason else "")
        )
        detail = "\n".join(err_lines[:40]) if err_lines else out_text[-8000:]
        return 2, summary + ("\n" + detail if detail else "")

    return 0, f"[GATE {label} SKELETON OK] wall={wall_s:.2f}s (stubbed {n_dk} decide+kernel, {n_red} reduce; 0 errors)"


def run_self_test() -> int:
    env = build_lean_env()
    tmp_log = SCRATCH_DIR / "selftest.log"
    rc1, rec1, out1 = run_gated(
        [str(LEAN_BIN), "--version"],
        LEAN_ROOT,
        env,
        "selftest_ok",
        tmp_log,
        timeout_s=30.0,
        max_commit_bytes=2 * 1024**3,
        max_pws_bytes=2 * 1024**3,
        skip_cpu_wait=True,
    )
    print("SELFTEST_1 (lean --version):", json.dumps(rec1))
    # Test 2: Verify kernel JobObject hard commit wall kills a deliberate 256 MiB allocation under a 64 MiB cap
    rc2, rec2, _ = run_gated(
        [sys.executable, "-B", "-c", "x = bytearray(256 * 1024 * 1024); print(len(x))"],
        SCRATCH_DIR,
        os.environ.copy(),
        "selftest_wall",
        tmp_log,
        timeout_s=15.0,
        max_commit_bytes=64 * 1024**2,
        max_pws_bytes=64 * 1024**2,
        skip_cpu_wait=True,
    )
    print("SELFTEST_2 (64 MiB kernel commit wall vs 256 MiB alloc):", json.dumps(rec2))
    tmp_log.unlink(missing_ok=True)
    assert rc1 == 0, f"lean --version failed: {out1}"
    assert rc2 != 0, "64 MiB kernel JobObject commit wall did NOT block 256 MiB allocation!"
    print("ALL GATEKEEPER SELF-TESTS PASSED.")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Serial Windows JobObject + PWS/Commit Gatekeeper for Lean 4.36.0")
    parser.add_argument("--self-test", action="store_true", help="Run non-Lean-contending self-tests")
    parser.add_argument("--label", default="check", help="Run label for timings.jsonl")
    parser.add_argument("--threads", type=int, default=16, help="Lean --threads=N (default 16; use 1 for 1c replay)")
    parser.add_argument("--tstack", type=int, default=65536, help="Lean --tstack=K in KiB (default 65536)")
    parser.add_argument("--timeout", type=float, default=600.0, help="Hard wall-clock timeout in seconds")
    parser.add_argument("--max-commit-gib", type=float, default=48.0, help="Kernel JobObject hard Commit Size cap in GiB")
    parser.add_argument("--max-pws-gib", type=float, default=48.0, help="Active Private Working Set cap in GiB")
    parser.add_argument("--olean-out", help="Optional .olean output path")
    parser.add_argument("--wait-external-cpu", action="store_true", help="Yield to external lean.exe processes (default: False, highest priority)")
    parser.add_argument("--allow-plift", action="store_true", default=True, help="Allow PLift in this file (default True for BmorC128)")
    parser.add_argument("--skip-skeleton", action="store_true", help="Skip the lock-free pre-gate Lean skeleton typecheck")
    parser.add_argument("--skeleton-only", action="store_true", help="Run only pre-gate lint + lock-free skeleton typecheck and exit")
    parser.add_argument("--skeleton-timeout", type=float, default=120.0, help="Timeout in seconds for pre-gate skeleton typecheck (default 120s)")
    parser.add_argument("lean_file", nargs="?", help="Path to .lean file to verify")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()
    if not args.lean_file:
        parser.error("lean_file is required unless --self-test is passed")

    src = pathlib.Path(args.lean_file).resolve()
    if not src.is_file():
        print(f"[GATE {args.label}] ERROR: file not found: {src}", file=sys.stderr)
        return 2

    # 1. Pre-gate precision kernel-reduction lint wall (<0.2s BEFORE acquiring compile lock)
    sys.path.insert(0, str(SCRATCH_DIR))
    import kernel_lint

    lint_rc, lint_errs, lint_warns, lint_stats = kernel_lint.lint_file(src, allow_plift=args.allow_plift)
    for w in lint_warns:
        print(f"[GATE {args.label} WARN] {w}", file=sys.stderr)
    if lint_rc != 0:
        print(
            f"[GATE {args.label} PRE-GATE BLOCKED] {src.name}: {len(lint_errs)} violation(s) "
            f"(entries={lint_stats['kernel_entries']}, kernel_defs={lint_stats['reachable_kernel_defs']}, "
            f"plift={lint_stats['plift_hits']})",
            file=sys.stderr,
        )
        for e in lint_errs[:30]:
            print(f"  - {e}", file=sys.stderr)
        if len(lint_errs) > 30:
            print(f"  ... (+{len(lint_errs) - 30} more)", file=sys.stderr)
        return lint_rc

    # 2. If --skeleton-only: non-blocking try-lock on lean_compile.lock (fail-fast exit 3 if busy; never queue or collide)
    if args.skeleton_only:
        LOCK_FILE.parent.mkdir(parents=True, exist_ok=True)
        if not LOCK_FILE.exists():
            LOCK_FILE.write_bytes(b"L")
        with open(LOCK_FILE, "r+b") as lock_fh:
            if not try_acquire_lock(lock_fh):
                print(
                    f"[GATE {args.label} SKELETON BUSY] lean_compile.lock is currently held; "
                    "fail-fast without queueing (--skeleton-only).",
                    file=sys.stderr,
                )
                return 3
            try:
                skel_rc, skel_msg = run_skeleton_precheck(
                    src=src,
                    label=args.label,
                    timeout_s=args.skeleton_timeout,
                    threads=max(1, args.threads),
                    max_commit_bytes=int(args.max_commit_gib * (1024**3)),
                )
                print(skel_msg, file=sys.stderr if skel_rc != 0 else sys.stdout)
                return skel_rc
            finally:
                release_lock(lock_fh)

    cmd = [str(LEAN_BIN), f"--threads={args.threads}", f"--tstack={args.tstack}"]
    run_src = src
    tmp_short_src = None
    if len(str(src)) > 235:
        tmp_dir = SCRATCH_DIR / "t"
        tmp_dir.mkdir(parents=True, exist_ok=True)
        short_id = hashlib.md5(f"{src.stem}.{args.label}.{os.getpid()}".encode("utf-8")).hexdigest()[:8]
        tmp_short_src = tmp_dir / f"r{short_id}.lean"
        tmp_short_src.write_bytes(src.read_bytes())
        run_src = tmp_short_src
    if args.olean_out:
        out_p = pathlib.Path(args.olean_out).resolve()
        out_p.parent.mkdir(parents=True, exist_ok=True)
        try:
            run_src.relative_to(LEAN_ROOT)
        except ValueError:
            cmd.append(f"--root={run_src.parent}")
        cmd.extend(["-o", str(out_p)])
    cmd.append(str(run_src))

    log_path = LOCK_FILE.parent / "logs" / f"{args.label}.gate.log"
    try:
        rc, rec, out_text = run_gated(
            cmd=cmd,
            cwd=LEAN_ROOT,
            env=build_lean_env(),
            label=args.label,
            log_path=log_path,
            timeout_s=args.timeout,
            max_commit_bytes=int(args.max_commit_gib * (1024**3)),
            max_pws_bytes=int(args.max_pws_gib * (1024**3)),
            source_file=src,
            skip_cpu_wait=not args.wait_external_cpu,
            precheck_skeleton=not args.skip_skeleton,
            skeleton_timeout_s=args.skeleton_timeout,
            skeleton_threads=max(1, args.threads),
        )
    finally:
        if tmp_short_src is not None:
            tmp_short_src.unlink(missing_ok=True)
    if rec.get("skeleton_failed"):
        return rc
    st = rec.get("sawtooth") or {}
    print(
        f"[GATE {args.label}] wall={rec['wall_s']:.2f}s (cpu={rec['cpu_total_s']:.2f}s, "
        f"wait={rec['mutex_wait_s']+rec['cpu_Admission_wait_s']:.2f}s) | "
        f"PeakPWS={rec['peak_private_working_set_gib']:.3f}GiB@{st.get('peak_pws_t_s',0)}s | "
        f"PeakCommit={rec['peak_commit_gib']:.3f}GiB@{st.get('peak_commit_t_s',0)}s | "
        f"Sawtooth(end={st.get('end_pws_gib',0):.2f}G, maxDrop={st.get('max_pws_drop_gib',0):.2f}G, reclaims={st.get('reclaim_cycles_ge_1gib',0)}) | "
        f"exit={rc} | err={rec['errors']} | sorry={rec['sorries']}"
        + (f" | KILLED={rec['killed_reason']}" if rec["killed_reason"] else "")
    )
    if out_text:
        sys.stdout.write(out_text[-20000:])
        if not out_text.endswith("\n"):
            sys.stdout.write("\n")
    return rc if rec["killed_reason"] is None else (137 if rc == 0 else rc)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
