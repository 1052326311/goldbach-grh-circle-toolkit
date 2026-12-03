#!/usr/bin/env python3
"""Automated Secondary Knowledge Distillation, L0-L3 Taxonomy & Upstream Lemma Miner.

Implements three deterministic, zero-LLM capabilities for `goldbach-proofs-resources`:

1. **Hierarchical L0-L3 × 6-Domain Toolkit Taxonomy & Value Router (`distill`)**:
   Classifies every verified Lean module (`lean/GoldbachCircleToolkit/*.lean` and
   `lean/TwistedPrimeSumGRH/*.lean`) into:
     - `L0_HYGIENE_GUARD`: Soundness, junk-value & formal guard primitives
     - `L1_GENERAL_MATHLIB`: 100% Goldbach-agnostic general Lean 4 mathematics
       (reusable across arbitrary Lean 4 spectral, optimization, combinatorics,
       and real-analysis repositories)
     - `L2_NUMBER_THEORY_CIRCLE_SIEVE`: Multiplicative number theory, Farey/circle
       method, sieve weights, Buchstab & parity barriers
     - `L3_CONDITIONAL_GRH_FRONTIER`: Conditional GRH explicit bounds & major-arc bridges
   Computes a composite `0-100` Value Score combining upstream verified reuse,
   internal DAG centrality, unbounded generality ratio, and statement hygiene,
   paired with actionable selection guidance (`when_to_use`, `canonical_theorems`,
   `minimal_import`).

2. **Secondary Distillation & Low-Signal Elimination on Research Attempts (`distill`)**:
   Audits `docs/attempts/*.md` and `research_handoff/reports/*.md` alongside their
   companion `.lean` / `.py` artifacts, scoring each record (`0-100`) by:
     - Verified `sorry`-free Lean reductions / equivalences / counterexamples (`0-35`)
     - Quantitative mathematical barrier / constant-deficit precision (`0-30`)
     - Actionable stop-rule & toolkit routing clarity (`0-20`)
     - Signal-to-noise hygiene (`0-15`, penalizing unverified narrative diaries or
       `sorry`-only scratchpads -> flagged `ELIMINATE_LOW_SIGNAL`)
   Produces compact, structured Barrier & Guidance Cards so agents never waste
   context reading low-signal trial logs or repeating refuted cut routes.

3. **Offline Upstream Re-Proved Pure-Mathlib Lemma Miner (`mine-upstream`)**:
   Scans an upstream `goldbach-proofs` checkout (`Conjectures/**/*.lean`), clusters
   all self-contained, unbounded, non-vacuous, pure-Mathlib helper lemmas by
   alpha-canonicalized AST type signature (`ci_pr_gate.alpha_canonical_type`),
   excludes lemmas already covered by `GoldbachCircleToolkit`, and ranks the most
   frequently re-proved community lemmas ready to be extracted into `L1`/`L2` kits.

Independently authored for `goldbach-proofs-resources/goldbach-grh-circle-toolkit` (Apache-2.0).
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
for _p in (str(REPO_ROOT), str(SCRIPT_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import audit_statements as A  # noqa: E402
import ci_pr_gate as G  # noqa: E402
import lemma_index as L  # noqa: E402
import snapshot_rankings as SR  # noqa: E402

# ---------------------------------------------------------------------------
# 1. L0-L3 Layer & 6-Domain Deterministic Taxonomy Rules
# ---------------------------------------------------------------------------

LAYER_L0 = "L0_HYGIENE_GUARD"
LAYER_L1 = "L1_GENERAL_MATHLIB"
LAYER_L2 = "L2_NUMBER_THEORY_CIRCLE_SIEVE"
LAYER_L3 = "L3_CONDITIONAL_GRH_FRONTIER"

LAYER_LABELS_ZH = {
    LAYER_L0: "L0 · 形式化卫生与退化值守卫层",
    LAYER_L1: "L1 · 全 Lean 社区通用纯 Mathlib 数学层（零哥猜耦合）",
    LAYER_L2: "L2 · 解析数论、圆法与筛法核心工具层",
    LAYER_L3: "L3 · GRH 条件显式界与前沿规约层",
}

DOMAINS_ZH = {
    "spectral_convex_combinatorics": "算子谱论、凸对偶与极值组合",
    "real_harmonic_summation": "实分析、分部求和与振荡积分",
    "fourier_circle_farey": "傅里叶采样、Farey 剖分与圆法",
    "sieve_buchstab_parity": "筛法二次型、Buchstab 与奇偶障碍",
    "exponential_sums_dispersion": "指数和、散度方法与同余方差",
    "primes_dirichlet_grh": "素数分布、Dirichlet 特征矩与 GRH",
    "hygiene_certificates_infra": "退化值防御与形式化算术证书",
}

# Explicit deterministic curations for well-known modules, with automatic content-based
# fallback so newly added drop-in shards are also classified automatically without edits.
EXPLICIT_TAXONOMY: dict[str, tuple[str, str, str]] = {
    # L0: Hygiene & Certificates
    "JunkValueKit": (
        LAYER_L0,
        "hygiene_certificates_infra",
        "需要防御非可积积分=0、发散级数=0、自然数截断减法等 Mathlib 退化值陷阱时优先参考",
    ),
    "FiniteBlockAnchorKit": (
        LAYER_L2,
        "hygiene_certificates_infra",
        "需要对有限区间大素数锚点构造确定性 Lucas 原根素性证书时调用",
    ),
    # L1: General Lean 4 Pure-Mathlib (0 Goldbach coupling — reusable across all Lean 4 repos!)
    "PositiveSpectralExcessKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "自伴算子摄动、Rayleigh 商下界与正谱余量估计的通用内积空间引理",
    ),
    "WeightedCovarianceKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "未知平移下加权协方差二阶能量下界与对偶极值不等式（通用内积空间）",
    ),
    "LinearProgramPackingDualityKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "有限维线性规划弱对偶、严格分离无环流判据、单位方体投影宽度与最大流最小割",
    ),
    "IncidenceCollinearityKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "无三点共线点集界、Kővári–Sós–Turán 二部图极值界与 Sidon 集加性能量界",
    ),
    "FiniteCoverageKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "利用一阶矩与二阶矩（Paley–Zygmund / Cauchy–Schwarz）控制有限集覆盖基数下界",
    ),
    "GreedyHittingSet": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "有限超图贪心命中集（Hitting Set）对数近似上界与迭代消去引理",
    ),
    "CenteredBilinearReflectionKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "中心化双线性型反射对称分解与正交消去恒等式",
    ),
    "FiniteCosetSpectralKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "有限阿贝尔群陪集投影、卷积范数与有限傅里叶谱分解不等式",
    ),
    "PolynomialEnergyKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "多项式值集加性能量、碰撞计数与高阶矩 Cauchy–Schwarz 归约",
    ),
    "MixedRadixRepresentationKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "混合基数（Mixed-Radix）双射编码、数位分解与有限积空间枚举恒等式",
    ),
    "PartialSummationKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "离散窗口 Abel 分部求和恒等式与单调权函数差商控制（通用实/复序列）",
    ),
    "AnalyticTricksKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "常用解析放缩技巧：对数/幂次凹凸界、指示函数平滑主控与二进拆分不等式",
    ),
    "OscillatoryIntegralSmoothingKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "光滑截断窗函数下振荡积分的分布积分降阶与边界项消去",
    ),
    "WindowCorrectionKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "有限求和滑动窗口边界修正项与加权均值稳定性估计",
    ),
    "FejerSamplingKit": (
        LAYER_L1,
        "fourier_circle_farey",
        "Fejér 核非负性、三角多项式等距采样恒等式与带限信号 L¹/L² 控制",
    ),
}

NUMBER_THEORY_TOKENS = {
    "Nat.Prime", "vonMangoldt", "moebius", "liouville", "totient",
    "DirichletCharacter", "ZMod", "farey", "LFunction", "riemannZeta",
}


def classify_lean_module(mod_id: str, rel_path: str, raw_src: str, catalog_summary: str) -> dict[str, Any]:
    """Deterministically assign `(layer, domain, general_lean_reusable, guidance)`."""
    if rel_path.startswith("lean/TwistedPrimeSumGRH/"):
        return {
            "layer": LAYER_L3,
            "domain": "primes_dirichlet_grh",
            "general_lean_reusable": False,
            "guidance": catalog_summary or "依赖上游 GRH 显式零点假设的扭曲素数和与主弧积分规约模块",
        }

    if mod_id in EXPLICIT_TAXONOMY:
        layer, domain, guidance = EXPLICIT_TAXONOMY[mod_id]
        return {
            "layer": layer,
            "domain": domain,
            "general_lean_reusable": (layer == LAYER_L1),
            "guidance": guidance,
        }

    clean = A.strip_comments(raw_src)
    has_nt = any(tok in clean for tok in NUMBER_THEORY_TOKENS)
    lower_id = mod_id.lower()

    if any(k in lower_id for k in ("sieve", "buchstab", "parity", "ramare", "trim", "depth")):
        domain = "sieve_buchstab_parity"
    elif any(k in lower_id for k in ("farey", "circle", "fejer", "plancherel", "mellin")):
        domain = "fourier_circle_farey"
    elif any(k in lower_id for k in ("kloosterman", "weil", "weyl", "gauss", "quadratic", "variance", "residue", "moment", "vinogradov", "padic", "packet")):
        domain = "exponential_sums_dispersion"
    elif any(k in lower_id for k in ("chebyshev", "mertens", "linnik", "dirichlet", "divisor", "prime", "rankin")):
        domain = "primes_dirichlet_grh"
    elif any(k in lower_id for k in ("spectral", "covar", "packing", "incidence", "hitting", "coverage")):
        domain = "spectral_convex_combinatorics"
    else:
        domain = "real_harmonic_summation"

    layer = LAYER_L2 if has_nt else LAYER_L1
    guidance = catalog_summary or (
        "通用纯 Mathlib 形式化引理模块（可直接跨项目导入）"
        if layer == LAYER_L1
        else "解析数论 / 圆法 / 筛法可复用纯 Mathlib 组件"
    )
    return {
        "layer": layer,
        "domain": domain,
        "general_lean_reusable": (layer == LAYER_L1),
        "guidance": guidance,
    }


# ---------------------------------------------------------------------------
# 2. Secondary Distillation of `docs/attempts/` & `research_handoff/reports/`
# ---------------------------------------------------------------------------

TASK_ID_RE = re.compile(r"\bL-goldbach-[a-z0-9-]+\b")
CUT_HEX_RE = re.compile(r"\b(?:Cut|Task|Refute)[0-9a-f]{8,24}\b")
QUANT_DEFICIT_RE = re.compile(
    r"(?:赤字|余量|缺口|倒挂|壁垒|下界|上界|deficit|margin|barrier|threshold)"
    r"[^\n]{0,80}?[-+−]?\d+\.\d+"
    r"|\b\d+\s*/\s*\d+\b[^\n]{0,40}?(?:<|>|≤|≥|≈|≠)",
    re.I,
)
KIT_REF_RE = re.compile(r"\b[A-Z][A-Za-z0-9]+Kit\b|\bGreedyHittingSet\b|\bTwistedPrimeSumGRH\b")


def distill_attempt_document(md_path: Path, root: Path) -> dict[str, Any]:
    """Score & distill a research attempt / handoff Markdown file into a structured Barrier Card."""
    rel = md_path.relative_to(root).as_posix()
    text = md_path.read_text(encoding="utf-8", errors="replace")
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    title = next((ln.lstrip("# ").strip() for ln in lines if ln.startswith("#")), md_path.stem)

    task_ids = sorted(set(TASK_ID_RE.findall(text)))
    cut_refs = sorted(set(CUT_HEX_RE.findall(text)))
    kit_refs = sorted(set(KIT_REF_RE.findall(text)))
    quant_matches = QUANT_DEFICIT_RE.findall(text)

    # Check companion directory (e.g. `docs/attempts/2026-12-01-cut-4d63a197/`) for verified `.lean` / `.py`
    companion_dir = md_path.with_suffix("")
    verified_lean_files: list[str] = []
    sorry_lean_files: list[str] = []
    verified_theorems = 0
    companion_scripts: list[str] = []

    if companion_dir.is_dir():
        for lf in sorted(companion_dir.rglob("*.lean")):
            l_rel = lf.relative_to(root).as_posix()
            l_raw = lf.read_text(encoding="utf-8", errors="replace")
            l_clean = A.strip_comments(l_raw)
            has_sorry = bool(re.search(r"\b(?:sorry|admit|sorryAx)\b", l_clean))
            decls, _ = L.scan_module(lf.stem, l_raw)
            if has_sorry:
                sorry_lean_files.append(l_rel)
            else:
                verified_lean_files.append(l_rel)
                verified_theorems += len(decls)
        for pf in sorted(companion_dir.rglob("*.py")):
            companion_scripts.append(pf.relative_to(root).as_posix())

    # Classify barrier / outcome archetype
    if any(w in text for w in ("坏切题", "常数倒挂", "statement_seems_false", "假命题")):
        outcome = "REFUTED_CONSTANT_DEFICIT"
        action_guide = "禁止继续正面强攻：题面常数超过主弧渐近真值（坏切题），应直接参考数值证据避开或按规则释放"
    elif any(w in text for w in ("等价完整父题", "超 RH", "真但不可证", "missing_lemma")):
        outcome = "HARD_EQUIVALENCE_BARRIER"
        action_guide = "禁止低估难度：子题在代数上等价于完整父题/深层奇偶障碍，仅在具备全新解析输入时介入"
    elif verified_theorems > 0:
        outcome = "VERIFIED_PARTIAL_REDUCTION"
        action_guide = f"可直接复用配套无 sorry 归约源码（共 {verified_theorems} 条已验证声明），从剩余精确缺口续接"
    elif quant_matches:
        outcome = "QUANTITATIVE_BARRIER_NOTE"
        action_guide = "提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数"
    else:
        outcome = "UNVERIFIED_NARRATIVE_LOG"
        action_guide = "缺乏无 sorry 形式化产物与精确常数障碍，已标记为低信噪比归档候选，Agent 默认跳过"

    # Extract top concise takeaway bullet (first numbered/bulleted line under Conclusion / 核心结论 / 结论)
    takeaway = ""
    in_concl = False
    for ln in lines:
        if re.match(r"^#{1,3}\s*(?:0\.?\s*)?(?:核心结论|结论|Summary|Conclusion|Key Findings)", ln, re.I):
            in_concl = True
            continue
        if in_concl and ln.startswith("#"):
            break
        if in_concl and re.match(r"^(?:\d+\.|[-*])\s+", ln):
            cleaned_b = re.sub(r"^(?:\d+\.|[-*])\s+", "", ln).replace("**", "").strip()
            if len(cleaned_b) >= 15:
                takeaway = cleaned_b[:180]
                break
    if not takeaway:
        for ln in lines[1:12]:
            if not ln.startswith((">", "#", "|", "```")) and len(ln) >= 15:
                takeaway = ln.replace("**", "")[:180]
                break

    # Deterministic 0-100 Knowledge Value Score
    # 1) Formal / empirical verification evidence (0-35)
    if verified_theorems >= 3:
        ev_score = 35
    elif verified_theorems >= 1:
        ev_score = 28
    elif len(companion_scripts) >= 2:
        ev_score = 24
    elif len(companion_scripts) == 1:
        ev_score = 16
    elif sorry_lean_files:
        ev_score = 6
    else:
        ev_score = 0

    # 2) Quantitative barrier precision (0-30)
    q_score = min(30, len(quant_matches) * 8 + (10 if outcome in ("REFUTED_CONSTANT_DEFICIT", "HARD_EQUIVALENCE_BARRIER") else 0))

    # 3) Reusability & linkage to toolkit / task IDs (0-20)
    r_score = (8 if task_ids or cut_refs else 0) + min(12, len(kit_refs) * 6 + (6 if verified_lean_files else 0))

    # 4) Signal-to-noise compactness (0-15)
    has_structured_concl = bool(takeaway)
    sorry_penalty = 8 if (sorry_lean_files and not verified_lean_files) else 0
    s_score = max(0, (15 if has_structured_concl else 5) - sorry_penalty)

    total_score = min(100, ev_score + q_score + r_score + s_score)
    if total_score >= 80:
        grade = "GOLD"
    elif total_score >= 60:
        grade = "SILVER"
    elif total_score >= 40:
        grade = "BRONZE"
    else:
        grade = "ELIMINATE_LOW_SIGNAL"

    return {
        "path": rel,
        "title": title,
        "task_ids": task_ids,
        "cut_refs": cut_refs,
        "outcome": outcome,
        "value_score": total_score,
        "grade": grade,
        "retain": grade != "ELIMINATE_LOW_SIGNAL",
        "verified_lean_files": verified_lean_files,
        "sorry_lean_files": sorry_lean_files,
        "verified_theorems": verified_theorems,
        "companion_scripts_count": len(companion_scripts),
        "referenced_kits": kit_refs,
        "takeaway": takeaway,
        "action_guidance": action_guide,
    }


def build_distillation_index(
    root: Path,
    upstream_root: Path | None = None,
) -> dict[str, Any]:
    root = root.resolve()
    snap = SR.compute_snapshot(root, upstream_root=upstream_root)
    catalog_entries = SR._load_catalog_entries(root)
    cat_by_path = {str(e.get("path", "")).replace("\\", "/"): e for e in catalog_entries}

    enriched_modules: list[dict[str, Any]] = []
    layer_counts: Counter[str] = Counter()
    domain_counts: Counter[str] = Counter()

    for m in snap["rankings"]:  # type: ignore[index]
        rel = str(m["path"])
        mod_id = str(m["id"])
        mod_import = ".".join(Path(rel).relative_to("lean").with_suffix("").parts)
        raw_src = (root / rel).read_text(encoding="utf-8", errors="replace")
        cat_entry = cat_by_path.get(rel, {})
        summary = str(cat_entry.get("summary") or "")
        tax = classify_lean_module(mod_id, rel, raw_src, summary)

        decls, _ = L.scan_module(mod_import, raw_src)
        pub_names = [d["name"] for d in decls if not d["private"]]
        headline = list(cat_entry.get("theorems") or pub_names[:3])[:3]

        pub_cnt = max(int(m["public_theorem_count"]), 1)
        unb_cnt = int(m["distinct_unbounded_theorems"])
        generality_ratio = round(min(1.0, unb_cnt / pub_cnt), 2)

        # Combine snapshot ranking score with generality & standalone purity for a 0-100 guidance value score
        base_score = float(m["total_score"])
        l1_bonus = 8.0 if tax["general_lean_reusable"] else 0.0
        hygiene_ok = (int(m["audit_high"]) == 0)
        value_score = round(min(100.0, base_score + l1_bonus + (10.0 * generality_ratio) + (4.0 if hygiene_ok else -15.0)), 1)

        layer_counts[tax["layer"]] += 1
        domain_counts[tax["domain"]] += 1

        enriched_modules.append(
            {
                "id": mod_id,
                "import": mod_import,
                "path": rel,
                "layer": tax["layer"],
                "domain": tax["domain"],
                "general_lean_reusable": tax["general_lean_reusable"],
                "ranking_tier": m["tier"],
                "ranking_score": base_score,
                "value_score": value_score,
                "generality_ratio": generality_ratio,
                "public_theorems": m["public_theorem_count"],
                "distinct_unbounded_theorems": unb_cnt,
                "verified_upstream_total": m["upstream_total_files"],
                "internal_dependents": m["internal_dependents"],
                "canonical_theorems": headline,
                "when_to_use": tax["guidance"],
            }
        )

    enriched_modules.sort(key=lambda x: (-float(x["value_score"]), x["layer"], x["id"]))

    # Distill attempts & research reports
    attempt_cards: list[dict[str, Any]] = []
    attempts_dir = root / "docs" / "attempts"
    if attempts_dir.is_dir():
        for md in sorted(attempts_dir.glob("*.md")):
            if md.name.upper() == "README.MD":
                continue
            attempt_cards.append(distill_attempt_document(md, root))
    reports_dir = root / "research_handoff" / "reports"
    if reports_dir.is_dir():
        for md in sorted(reports_dir.glob("*.md")):
            if md.name.upper() == "README.MD":
                continue
            attempt_cards.append(distill_attempt_document(md, root))

    attempt_cards.sort(key=lambda c: (-int(c["value_score"]), c["path"]))
    grade_counts = Counter(c["grade"] for c in attempt_cards)

    return {
        "schema": "goldbach_knowledge_distillation.v1",
        "repo_commit": snap.get("repo_commit"),
        "upstream_commit": snap.get("upstream_commit"),
        "summary": {
            "total_lean_modules": len(enriched_modules),
            "general_lean_l1_modules": sum(1 for x in enriched_modules if x["general_lean_reusable"]),
            "layers": dict(sorted(layer_counts.items())),
            "domains": dict(sorted(domain_counts.items())),
            "attempt_records_scanned": len(attempt_cards),
            "attempt_grades": dict(sorted(grade_counts.items())),
            "eliminated_low_signal_count": grade_counts.get("ELIMINATE_LOW_SIGNAL", 0),
        },
        "organization_repo_taxonomy": [
            {
                "repo": "goldbach-proofs-resources/goldbach-grh-circle-toolkit",
                "role": "核心形式化数学库（L0-L3）+ 零推理确定性验证门禁 + 障碍蒸馏卡片库",
                "audience": "全 Lean 4 社区研究者 & 哥猜证明 Agent",
            },
            {
                "repo": "goldbach-proofs-resources/goldbach-desk-index",
                "role": "上游研究台离线快照、陈述哈希对齐、题库状态差分与白名单索引仓",
                "audience": "选题调度器 & 批量扫库流水线",
            },
        ],
        "modules": enriched_modules,
        "distilled_barrier_cards": attempt_cards,
    }


def render_distillation_markdown(data: dict[str, Any]) -> str:
    s = data["summary"]
    lines = [
        "# 工具总库四层分类导航与内部知识二次蒸馏总览",
        "",
        "> 本文件由 `python scripts/distill_knowledge.py distill` 基于纯确定性规则自动生成（零大模型推理），用于：",
        "> 1. **层级与工具仓分类导航**：区分「全 Lean 社区可直接复用的 `L1` 通用数学模块」与「数论/圆法/筛法专用 `L2/L3` 模块」；",
        "> 2. **二次知识蒸馏与去水打分**：将冗长的内部尝试记录压缩为高信噪比「避坑与续接引导卡」，自动标记并淘汰无验证支撑的低信噪比记录。",
        "",
        "## 一、组织级仓库定位与模块层级统计",
        "",
        "| 组织仓库 | 职责边界 | 目标受众 |",
        "| :--- | :--- | :--- |",
    ]
    for r in data["organization_repo_taxonomy"]:
        lines.append(f"| `{r['repo']}` | {r['role']} | {r['audience']} |")

    lines += [
        "",
        f"- **已收录形式化模块总数**：`{s['total_lean_modules']}`（其中 **`{s['general_lean_l1_modules']}` 个为 `L1` 全 Lean 通用纯 Mathlib 模块**，零哥猜耦合）",
        f"- **内部探索/交接记录蒸馏**：共扫描 `{s['attempt_records_scanned']}` 份，分级统计 `{s['attempt_grades']}`（自动识别低信噪比淘汰项 `{s['eliminated_low_signal_count']}` 份）",
        "",
        "---",
        "",
        "## 二、`L0–L3` 四层形式化模块选型引导表（按价值分降序）",
        "",
    ]

    for layer_key in (LAYER_L1, LAYER_L2, LAYER_L0, LAYER_L3):
        mods = [m for m in data["modules"] if m["layer"] == layer_key]
        if not mods:
            continue
        lines += [
            f"### {LAYER_LABELS_ZH[layer_key]}（共 `{len(mods)}` 个模块）",
            "",
            "| 模块 (`import`) | 领域 | 价值分 | 档位 | 无界定理/总数 | 上游复用 | 选型引导（何时调用） |",
            "| :--- | :--- | ---: | :---: | :---: | ---: | :--- |",
        ]
        for m in mods:
            dom_zh = DOMAINS_ZH.get(m["domain"], m["domain"])
            guide = str(m["when_to_use"]).replace("|", "\\|")
            lines.append(
                f"| [`{m['id']}`](../{m['path']}) | {dom_zh} | **{m['value_score']:.1f}** | `{m['ranking_tier']}` | "
                f"`{m['distinct_unbounded_theorems']}/{m['public_theorems']}` | `{m['verified_upstream_total']}` | {guide} |"
            )
        lines.append("")

    lines += [
        "---",
        "",
        "## 三、内部探索与障碍记录二次蒸馏卡（淘汰低信噪比流水账）",
        "",
        "| 蒸馏等级 | 价值分 | 记录文件 | 关联任务 / 切题 | 障碍类型 | 无 sorry 定理数 | 一句话结论与行动引导 |",
        "| :---: | ---: | :--- | :--- | :--- | ---: | :--- |",
    ]
    for c in data["distilled_barrier_cards"]:
        t_str = ", ".join(c["task_ids"][:2] or c["cut_refs"][:2]) or "通用专题"
        summary_line = (f"{c['takeaway']} → **{c['action_guidance']}**" if c["takeaway"] else c["action_guidance"]).replace("|", "\\|")
        lines.append(
            f"| **`{c['grade']}`** | `{c['value_score']}` | [`{Path(c['path']).name}`](../{c['path']}) | "
            f"`{t_str}` | `{c['outcome']}` | `{c['verified_theorems']}` | {summary_line} |"
        )

    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 3. Offline Upstream Re-Proved Pure-Mathlib Lemma Miner (`mine-upstream`)
# ---------------------------------------------------------------------------

UPSTREAM_FORBIDDEN_DEPS = (
    "RiemannHypothesis",
    "DirichletL",
    "GeneralizedRiemannHypothesis",
    "Conjectures.",
    "ResearchSupport",
    "Main.",
    "New.",
)


def mine_upstream_reproved_lemmas(
    toolkit_root: Path,
    upstream_root: Path,
    *,
    min_files: int = 4,
    top_k: int = 25,
) -> dict[str, Any]:
    """Scan upstream `Conjectures/**/*.lean` to discover pure-Mathlib helper lemmas
    independently re-proved across `>= min_files` distinct community modules and not
    yet present in `GoldbachCircleToolkit`.
    """
    toolkit_root = toolkit_root.resolve()
    upstream_root = upstream_root.resolve()
    conj_dir = upstream_root / "lean" / "Conjectures"
    lean_base = upstream_root / "lean"
    if not conj_dir.is_dir():
        conj_dir = upstream_root / "Conjectures"
        lean_base = upstream_root
    if not conj_dir.is_dir():
        raise FileNotFoundError(f"Conjectures directory not found under {upstream_root}")

    # 1. Index existing toolkit canonical signatures so already-extracted lemmas are skipped
    existing_toolkit_canons: set[str] = set()
    for sub in ("lean/GoldbachCircleToolkit", "lean/TwistedPrimeSumGRH"):
        d = toolkit_root / sub
        if not d.is_dir():
            continue
        for lf in sorted(d.glob("*.lean")):
            mod_name = ".".join(lf.relative_to(toolkit_root / "lean").with_suffix("").parts)
            decls, _ = L.scan_module(mod_name, lf.read_text(encoding="utf-8", errors="replace"))
            for decl in decls:
                if not decl["private"]:
                    existing_toolkit_canons.add(G.alpha_canonical_type(decl["statement"], L))

    # 2. Scan all upstream `Conjectures/**/*.lean` files
    t0 = time.perf_counter()
    clusters: dict[str, dict[str, Any]] = {}
    lean_files = sorted(p for p in conj_dir.rglob("*.lean") if p.is_file())

    for lf in lean_files:
        rel = lf.relative_to(lean_base).as_posix()
        stem = lf.stem
        u_mod = ".".join(lf.relative_to(lean_base).with_suffix("").parts)
        try:
            raw = lf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue

        decls, local_defs = L.scan_module(u_mod, raw)
        for decl in decls:
            short_name = decl["name"].split(".")[-1]
            # Skip frozen target statements (`Cut...`, `Task...`, `Refute...`)
            if short_name == stem or short_name.startswith(("Cut", "Task", "Refute", "cut_", "frozen_")):
                continue
            stmt = decl["statement"]
            if len(stmt) < 25 or len(stmt) > 650:
                continue
            if any(tok in stmt for tok in UPSTREAM_FORBIDDEN_DEPS):
                continue

            # Must not reference file-local definitions (otherwise not standalone pure-Mathlib!)
            used_ids = set(L.used_names(stmt))
            if used_ids & local_defs:
                continue

            # Must be unbounded (not a constant-range numeric check) and non-vacuous
            if L.bounded_ranges(stmt):
                continue
            if G.detect_structural_tautology(stmt, A, L) is not None:
                continue
            findings = A.scan_statement(stmt)
            if any(f["rule"] in ("V1", "V2", "J13") or f["severity"] == A.HIGH for f in findings):
                continue

            canon = G.alpha_canonical_type(stmt, L)
            if len(canon) < 18 or canon in existing_toolkit_canons:
                continue
            # Require at least one substantive Mathlib / arithmetic operator or identifier
            math_tokens = [t for t in canon.split() if not t.startswith("_v") and t not in ("->", ":", "=", "≤", "≥", "<", ">", "+", "-", "*", "/")]
            if len(math_tokens) < 2:
                continue

            bucket = clusters.get(canon)
            if bucket is None:
                clusters[canon] = {
                    "canonical_signature": canon,
                    "representative_name": short_name,
                    "representative_statement": stmt,
                    "representative_file": rel,
                    "representative_line": decl["line"],
                    "files": {rel},
                    "names": Counter({short_name: 1}),
                }
            else:
                bucket["files"].add(rel)
                bucket["names"][short_name] += 1
                # Prefer cleaner/shorter representative statement with non-generic name
                if len(stmt) < len(bucket["representative_statement"]) and not short_name.startswith("h_"):
                    bucket["representative_statement"] = stmt
                    bucket["representative_name"] = short_name
                    bucket["representative_file"] = rel
                    bucket["representative_line"] = decl["line"]

    ranked: list[dict[str, Any]] = []
    for canon, b in clusters.items():
        file_cnt = len(b["files"])
        if file_cnt < min_files:
            continue
        # Score combines distinct upstream file reuse and mathematical operator richness
        richness = min(2.0, max(0.6, len(set(canon.split())) / 12.0))
        priority_score = round(file_cnt * richness, 2)
        common_names = [f"{n} ({c})" for n, c in b["names"].most_common(4)]
        ranked.append(
            {
                "reproved_in_files": file_cnt,
                "priority_score": priority_score,
                "representative_name": b["representative_name"],
                "common_names": common_names,
                "representative_statement": b["representative_statement"],
                "representative_location": f"{b['representative_file']}:{b['representative_line']}",
                "sample_files": sorted(b["files"])[:8],
                "canonical_signature": canon,
            }
        )

    ranked.sort(key=lambda x: (-float(x["priority_score"]), -int(x["reproved_in_files"]), x["representative_name"]))
    elapsed_s = round(time.perf_counter() - t0, 2)
    return {
        "schema": "goldbach_upstream_reproved_lemmas.v1",
        "scanned_files": len(lean_files),
        "elapsed_seconds": elapsed_s,
        "min_files_threshold": min_files,
        "total_clusters_above_threshold": len(ranked),
        "top_candidates": ranked[:top_k],
    }


def render_mined_markdown(report: dict[str, Any]) -> str:
    lines = [
        "# 上游 `goldbach-proofs` 高频重复手证纯 Mathlib 引理挖掘榜",
        "",
        f"- **扫描范围**：`{report['scanned_files']}` 个上游 `Conjectures/**/*.lean` 文件（耗时 `{report['elapsed_seconds']}s`，零大模型调用）",
        f"- **筛选标准**：纯依赖 Mathlib（无局部 `def` 耦合、无 GRH 假设）、无界全称量化、通过反空洞/反重言式检查、尚未收入 `GoldbachCircleToolkit`、在不同文件中被重复独立证明 `>= {report['min_files_threshold']}` 次",
        f"- **命中高频可沉淀簇总数**：`{report['total_clusters_above_threshold']}`（以下展示 Top `{len(report['top_candidates'])}`）",
        "",
        "| 排名 | 重复文件数 | 优先级分 | 代表引理名 | 常见命名分布 | 代表位置 | 代表 Lean 签名 |",
        "| :---: | ---: | ---: | :--- | :--- | :--- | :--- |",
    ]
    for idx, c in enumerate(report["top_candidates"], 1):
        stmt_short = c["representative_statement"].replace("|", "\\|")
        if len(stmt_short) > 140:
            stmt_short = stmt_short[:137] + "..."
        names_str = ", ".join(c["common_names"]).replace("|", "\\|")
        lines.append(
            f"| `{idx}` | **`{c['reproved_in_files']}`** | `{c['priority_score']}` | `{c['representative_name']}` | "
            f"{names_str} | `{c['representative_location']}` | `{stmt_short}` |"
        )
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Deterministic Secondary Knowledge Distillation, L0-L3 Taxonomy & Upstream Lemma Miner"
    )
    sub = ap.add_subparsers(dest="command", required=True)

    p_dist = sub.add_parser("distill", help="Build L0-L3 toolkit taxonomy, value scores, and distilled barrier cards")
    p_dist.add_argument("--root", type=Path, default=REPO_ROOT, help="Toolkit repository root")
    p_dist.add_argument("--upstream", type=Path, default=None, help="Optional upstream goldbach-proofs checkout for live reuse counts")
    p_dist.add_argument("--json-out", type=Path, default=None, help="Output JSON path")
    p_dist.add_argument("--md-out", type=Path, default=None, help="Output Markdown guide path")

    p_mine = sub.add_parser("mine-upstream", help="Mine frequently re-proved pure-Mathlib lemmas across upstream Conjectures/")
    p_mine.add_argument("--root", type=Path, default=REPO_ROOT, help="Toolkit repository root")
    p_mine.add_argument("--upstream", type=Path, required=True, help="Upstream goldbach-proofs checkout")
    p_mine.add_argument("--min-files", type=int, default=4, help="Minimum distinct upstream files (default: 4)")
    p_mine.add_argument("--top", type=int, default=25, help="Number of top clusters to emit (default: 25)")
    p_mine.add_argument("--json-out", type=Path, default=None, help="Output JSON path")
    p_mine.add_argument("--md-out", type=Path, default=None, help="Output Markdown path")

    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.command == "distill":
        data = build_distillation_index(args.root, upstream_root=args.upstream)
        md = render_distillation_markdown(data)
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        if args.md_out:
            args.md_out.parent.mkdir(parents=True, exist_ok=True)
            args.md_out.write_text(md, encoding="utf-8", newline="\n")
        s = data["summary"]
        print(
            f"Distilled {s['total_lean_modules']} Lean modules "
            f"(L1 general={s['general_lean_l1_modules']}) and "
            f"{s['attempt_records_scanned']} attempt records "
            f"(grades={s['attempt_grades']})."
        )
        return 0

    if args.command == "mine-upstream":
        rep = mine_upstream_reproved_lemmas(
            args.root,
            args.upstream,
            min_files=args.min_files,
            top_k=args.top,
        )
        md = render_mined_markdown(rep)
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        if args.md_out:
            args.md_out.parent.mkdir(parents=True, exist_ok=True)
            args.md_out.write_text(md, encoding="utf-8", newline="\n")
        print(
            f"Scanned {rep['scanned_files']} upstream files in {rep['elapsed_seconds']}s: "
            f"found {rep['total_clusters_above_threshold']} pure-Mathlib lemma clusters (min_files={rep['min_files_threshold']})."
        )
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
