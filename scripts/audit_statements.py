#!/usr/bin/env python3
"""Junk-value audit for Lean statements and proofs (Python standard library only).

Lean and Mathlib give total functions a value where the mathematics leaves them
undefined: a divergent `∑'` is 0, a non-multipliable `∏'` is 1, the integral of a
non-integrable function is 0, `deriv` of a non-differentiable function is 0,
`x / 0 = 0`, `Real.log 0 = 0`, `Real.sqrt (-1) = 0`, `(3 - 5 : ℕ) = 0`, the
`sSup` of an unbounded set of reals is 0, `(⊤ : ℝ≥0∞).toReal = 0`, and
`riemannZeta 1` is a finite constant. A frozen statement that leans on one of
these can be proved or refuted for reasons unrelated to the mathematics it was
meant to encode.

Example: the accepted refutation `Conjectures.Cuts.Refute3b538edaab3251e40f95b467`
of `L-goldbach-li-liu-spectral-norm-region` uses a divergent `∑'` (value 0) and an
L² bound over all `g` with no square-integrability hypothesis (`∫ ‖g‖² = 0` for
g(t) = t^(-1/2) on (0, δ), at every scale).

Usage:
  audit_statements.py text 'STATEMENT'          scan one statement
  audit_statements.py file PATH.lean [...]      scan theorem statements in files
  audit_statements.py proofs PATH.lean [...]    find junk-value lemmas in proofs
  audit_statements.py repo ROOT [--tasks T.json] [--catalogue C.json] [--json OUT] [--md OUT]
      audit research/gaps.json and every Cut/Task/Refute file of a goldbach-proofs checkout

Exit status: 0, or 1 when `--fail-on high` is given and a HIGH finding exists.
The rules are heuristics: a finding means "check this by hand", not "this is wrong".
"""

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

HIGH, MEDIUM, LOW = "HIGH", "MEDIUM", "LOW"
SEVERITY_RANK = {HIGH: 0, MEDIUM: 1, LOW: 2}

RULES = {
    "J1": "Unguarded `∑'` (tsum): a divergent series has value 0.",
    "J1D": "`∑'` of a Dirichlet-type series in a free exponent: value 0 wherever it diverges.",
    "J2": "Unguarded `∏'` (tprod): a non-multipliable product has value 1.",
    "J2D": "`∏'` of an Euler-type product in a free complex exponent: value 1 wherever it fails to converge.",
    "J3": "Integral norm hypothesis on a quantified function with no integrability guard: "
          "for a non-integrable g the integral is 0, so the hypothesis holds at every scale.",
    "J3B": "Integral of a quantified function with no integrability guard: value 0 if not integrable.",
    "J4": "`deriv`/`fderiv`/`iteratedDeriv`: value 0 where the function is not differentiable.",
    "J4L": "`logDeriv` = f'/f: value 0 at zeros of f and where f is not differentiable.",
    "J5": "Value at a pole: `riemannZeta 1`, `LFunction` at s = 1 and `Gamma` at 0, -1, -2, ... are finite junk constants.",
    "J6": "Cast of a natural-number subtraction: `↑(a - b) = 0` when b > a.",
    "J7": "Cast of a natural-number division: `↑(a / b)` rounds down, and `a / 0 = 0`.",
    "J8": "Division or inverse by a term that can vanish (`x / 0 = 0`, `0⁻¹ = 0`).",
    "J9": "`Real.log`/`Real.sqrt`/real power of an argument that may be nonpositive "
          "(`log 0 = 0`, `log (-x) = log x`, `sqrt (-1) = 0`, negative bases use a cosine factor).",
    "J10": "`sSup`/`sInf`/`⨆`/`⨅`: value 0 on unbounded or empty sets of reals.",
    "J11": "`limUnder`/`lim`/`limsup`/`liminf`: junk value when the limit does not exist.",
    "J12": "`toReal`/`toNNReal`/`toNat`: `(⊤ : ℝ≥0∞).toReal = 0`, `(-3 : ℤ).toNat = 0`.",
    "J13": "`Classical.choose`/`Classical.epsilon` in a statement: the chosen value is unspecified.",
    "P1": "A proof closes its statement by refuting one of the statement's own premises "
          "(vacuous closure): check whether the contradiction is mathematical or a junk value.",
}

PROOF_LEMMAS = {
    "tsum_eq_zero_of_not_summable": "J1", "tprod_eq_one_of_not_multipliable": "J2",
    "integral_undef": "J3", "intervalIntegral.integral_undef": "J3",
    "integral_non_aestronglyMeasurable": "J3", "setIntegral_undef": "J3",
    "deriv_zero_of_not_differentiableAt": "J4", "fderiv_zero_of_not_differentiableAt": "J4",
    "Real.sSup_of_not_bddAbove": "J10", "Real.iSup_of_not_bddAbove": "J10",
    "Real.sInf_of_not_bddBelow": "J10", "csSup_of_not_bddAbove": "J10",
    "Real.sSup_empty": "J10", "ENNReal.toReal_top": "J12", "riemannZeta_one": "J5",
    "Complex.Gamma_neg_nat_eq_zero": "J5", "Complex.Gamma_zero": "J5",
}

GUARD_WORDS = ("Continuous", "Integrable", "IntegrableOn", "MemLp", "Memℒp",
               "IntervalIntegrable", "ContinuousOn", "Differentiable", "ContDiff",
               "ContDiffOn", "HasCompactSupport", "LocallyIntegrable")


def strip_comments(src):
    """Remove `--` line comments and nested `/- -/` block comments."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def balanced_from(text, start, open_ch="(", close_ch=")"):
    depth = 0
    for j in range(start, len(text)):
        c = text[j]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return j
    return len(text) - 1


FUNC_BINDER = re.compile(
    r"(?:∀|(?<!fun )(?<!fun)\()\s*\(?\s*((?:[A-Za-z_][\w'₀-₉]*\s+)*[A-Za-z_][\w'₀-₉]*)\s*:\s*([^,()]*?→\s*[ℂℝ])\s*\)?")


def _in_fun_binders(text, i):
    """True if the binder group starting at `i` belongs to a `fun`/`λ` binder list."""
    k = i - 1
    while k >= 0:
        while k >= 0 and text[k] == " ":
            k -= 1
        if k >= 0 and text[k] == ")":
            depth = 0
            while k >= 0:
                if text[k] == ")":
                    depth += 1
                elif text[k] == "(":
                    depth -= 1
                    if depth == 0:
                        break
                k -= 1
            k -= 1
            continue
        return text[max(0, k - 2):k + 1] in ("fun",) or (k >= 0 and text[k] == "λ")
    return False


def function_variables(stmt):
    """Names bound by `∀` or by theorem binders to a type ending in `→ ℂ` or `→ ℝ`
    (binders of `fun` are local definitions and are skipped)."""
    names = set()
    for m in FUNC_BINDER.finditer(stmt):
        if stmt[m.start()] == "(" and _in_fun_binders(stmt, m.start()):
            continue
        if m.group(1).split()[0] in ("have", "let", "show", "fun"):
            continue
        for name in m.group(1).split():
            names.add(name)
    return names


def guarded(stmt, name):
    pat = re.compile(r"\b(?:%s)\b[^,→]{0,40}\b%s\b" % ("|".join(GUARD_WORDS), re.escape(name)))
    return bool(pat.search(stmt))


def integral_spans(stmt):
    """(start, end, body) for each `∫ ...` up to the closing bracket of its group."""
    spans = []
    for m in re.finditer(r"∫", stmt):
        depth, j = 0, m.start()
        while j < len(stmt):
            c = stmt[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and c in "≤<=→∧∨" and j > m.start() + 2:
                break
            j += 1
        spans.append((m.start(), j, stmt[m.start():j]))
    return spans


def in_hypothesis(stmt, start, end):
    """Heuristic: the comparison containing this integral is followed by `→`."""
    tail = stmt[end:end + 120]
    m = re.match(r"\s*\)*\s*(≤|<|=)\s*", tail)
    if m:
        k = end + m.end()
        depth = 0
        while k < len(stmt):
            c = stmt[k]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and c in "→,":
                return c == "→"
            k += 1
        return False
    m2 = re.match(r"\s*\)*\s*→", tail)
    return bool(m2)


def scan_statement(stmt):
    """Return a list of findings (rule, severity, excerpt) for one statement."""
    s = strip_comments(stmt)
    flat = " ".join(s.split())
    findings = []

    def add(rule, sev, pos, width=90):
        a = max(0, pos - 20)
        findings.append({"rule": rule, "severity": sev, "excerpt": flat[a:a + width]})

    has_summable = "Summable" in flat or "HasSum" in flat
    for m in re.finditer(r"∑'|\btsum\b", flat):
        window = flat[m.start():m.start() + 160]
        dirichlet = re.search(r"\(\s*[\w↑]+\s*:\s*ℂ\s*\)\s*\^\s*\(?\s*[A-Za-z_]", window) or \
            re.search(r"\^\s*\(?-?\s*\(?[A-Za-z_][\w']*\s*[+\-]?", window) and "ℂ" in window
        if dirichlet and not has_summable:
            add("J1D", HIGH, m.start())
        else:
            add("J1", LOW if has_summable else MEDIUM, m.start())
    has_mult = "Multipliable" in flat or "HasProd" in flat
    for m in re.finditer(r"∏'|\btprod\b", flat):
        window = flat[m.start():m.start() + 200]
        euler = "ℂ" in window and re.search(r"\^\s*\(?\s*-?\s*\(?[A-Za-z_][\w']*", window)
        if euler and not has_mult:
            add("J2D", HIGH, m.start())
        else:
            add("J2", LOW if has_mult else MEDIUM, m.start())

    fvars = function_variables(flat)
    unguarded = {v for v in fvars if not guarded(flat, v)}
    for start, end, body in integral_spans(flat):
        used = {v for v in unguarded if re.search(r"(?<![\w'])%s(?![\w'])" % re.escape(v), body)}
        if not used:
            continue
        normish = "‖" in body or "^ 2" in body or "^ (2" in body or "abs" in body
        if normish and in_hypothesis(flat, start, end):
            add("J3", HIGH, start, 120)
        else:
            add("J3B", MEDIUM, start, 120)

    for m in re.finditer(r"\b(?:deriv|fderiv|iteratedDeriv|derivWithin)\b", flat):
        add("J4", MEDIUM, m.start())
    for m in re.finditer(r"\blogDeriv\b", flat):
        add("J4L", MEDIUM, m.start())
    guard_one = "≠ 1" in flat
    for m in re.finditer(r"\b(riemannZeta|LFunction|Gamma)\b\s*", flat):
        k = m.end()
        if m.group(1) == "LFunction":
            add("J5", LOW, m.start())
            continue
        if k < len(flat) and flat[k] == "(":
            arg = flat[k + 1:balanced_from(flat, k)]
        else:
            arg = re.match(r"[^\s()]*", flat[k:]).group(0)
        if re.fullmatch(r"[0-9./\s:ℂℝ()]*", arg) and arg.strip("() ") not in ("1", "0", "1 : ℂ"):
            continue
        variable = re.search(r"[A-Za-z_]", re.sub(r"Complex\.I|Real\.pi|ℂ|ℝ", "", arg))
        sev = MEDIUM if (m.group(1) == "riemannZeta" and variable and "+" in arg and not guard_one) else LOW
        add("J5", sev, m.start())

    for m in re.finditer(r"↑\s*\(", flat):
        j = balanced_from(flat, m.end() - 1)
        inner = flat[m.end():j]
        depth, top = 0, []
        for k, c in enumerate(inner):
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0:
                top.append((k, c))
        ops = "".join(c for _, c in top)
        if re.search(r"\s-\s", "".join(c if d == 0 else " " for d, c in _depth_map(inner))):
            add("J6", MEDIUM, m.start())
        elif re.search(r"\s/\s", "".join(c if d == 0 else " " for d, c in _depth_map(inner))):
            add("J7", LOW, m.start())
    for m in re.finditer(r"\(\s*\(?\s*[^():]*\s-\s[^():]*\)?\s*:\s*ℕ\s*\)\s*:\s*[ℝℂℤ]", flat):
        add("J6", MEDIUM, m.start())

    for m in re.finditer(r"(?:/|⁻¹)", flat):
        if m.group(0) == "/":
            after = flat[m.end():m.end() + 60]
            if re.match(r"\s*\(?\s*(?:Real\.log|\(?[\w↑.]+\s*-\s)", after) or \
                    re.match(r"\s*\(?\s*(?:DirichletCharacter\.)?LFunction", after) or \
                    re.match(r"\s*\(?\s*riemannZeta", after):
                add("J8", LOW, m.start())

    for m in re.finditer(r"\b(?:Real\.log|Real\.sqrt|Real\.logb)\s*\(", flat):
        j = balanced_from(flat, m.end() - 1)
        inner = flat[m.end():j]
        top = "".join(c if d == 0 else " " for d, c in _depth_map(inner))
        if re.search(r"\s-\s", top):
            add("J9", LOW, m.start())
    for m in re.finditer(r"\b(?:sSup|sInf|iSup|iInf)\b|⨆|⨅", flat):
        add("J10", MEDIUM, m.start())
    for m in re.finditer(r"\b(?:limUnder|Filter\.limsup|Filter\.liminf|limsup|liminf)\b|\blim\b", flat):
        add("J11", MEDIUM, m.start())
    for m in re.finditer(r"\.(?:toReal|toNNReal|toNat)\b|\b(?:ENNReal\.toReal|Int\.toNat)\b", flat):
        add("J12", LOW, m.start())
    for m in re.finditer(r"\bClassical\.(?:choose|epsilon)\b", flat):
        add("J13", LOW, m.start())
    return findings


def _depth_map(text):
    depth = 0
    for c in text:
        if c in ")]}":
            depth -= 1
        yield depth, c
        if c in "([{":
            depth += 1


THEOREM_RE = re.compile(r"(?m)^(?:private\s+)?(?:theorem|lemma)\s+([^\s:(]+)")


def statements_in_file(src):
    """(name, statement text) for each theorem/lemma (text up to `:=`)."""
    s = strip_comments(src)
    out = []
    for m in THEOREM_RE.finditer(s):
        j = statement_end(s, m.end())
        if j < 0:
            continue
        out.append((m.group(1), s[m.end():j]))
    return out


def statement_end(s, start):
    """Index of the `:=` that ends a declaration header: the first one at bracket
    depth 0 that is followed by `by` or a line break (a `let ... :=` inside the
    statement is skipped); falls back to the first depth-0 `:=`."""
    depth, first = 0, -1
    k = start
    while k < len(s) - 1:
        c = s[k]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and s.startswith(":=", k):
            rest = s[k + 2:k + 40].lstrip(" \t")
            if rest.startswith("by") or rest.startswith("\n") or rest == "":
                return k
            if first < 0:
                first = k
        k += 1
    return first


def cut_children(src):
    """For a Cut file: [(k, english plain statement or None, binder statement)]."""
    plain = {}
    for m in re.finditer(r"(?m)^--\s*child\s+(\d+)\s+en:\s*(.*)$", src):
        plain[int(m.group(1))] = m.group(2).strip()
    s = strip_comments(src)
    t = s.find("theorem Conjectures.Cuts.")
    if t < 0:
        return []
    out = []
    for m in re.finditer(r"\(h([₀-₉]+)\s*:", s[t:]):
        k = int(m.group(1).translate(str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")))
        a = t + m.start()
        b = balanced_from(s, a)
        out.append((k, plain.get(k), s[a + len(m.group(0)):b].strip()))
    return out


VACUOUS_NAME = re.compile(r"(premise|frozen|hypothes|assumption)\w*_(false|absurd|contra)|"
                          r"not_?(frozen|premise)|(premise|frozen)\w*_inconsistent", re.I)


def scan_proof(src, refutation=False):
    """Junk-value lemmas used in proofs, with a benign/review classification, plus
    lemmas that close a statement by refuting one of its own premises."""
    lines = strip_comments(src).split("\n")
    hits = []
    if not refutation:
        for i, line in enumerate(lines):
            m = re.match(r"\s*(?:private\s+)?(?:theorem|lemma)\s+([^\s:(]+)", line)
            if m and VACUOUS_NAME.search(m.group(1).split(".")[-1]):
                hits.append({"rule": "P1", "lemma": m.group(1), "line": i + 1, "kind": "review",
                             "excerpt": " ".join(line.split())[:140]})
    for i, line in enumerate(lines):
        for lemma, rule in PROOF_LEMMAS.items():
            if re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(lemma), line):
                if lemma == "integral_undef" and "intervalIntegral.integral_undef" in line:
                    continue
                ctx = "\n".join(lines[max(0, i - 4):i + 1])
                benign = bool(re.search(r"\bby_contra\b|\bby_cases\b|absurd|\.ne'|ne_of_gt|≠ 0", ctx))
                kind = "review" if refutation or not benign else "benign"
                hits.append({"rule": rule, "lemma": lemma, "line": i + 1, "kind": kind,
                             "excerpt": " ".join(line.split())[:140]})
    return hits


def summarize(findings):
    c = Counter((f["rule"], f["severity"]) for f in findings)
    return {f"{r}/{s}": n for (r, s), n in sorted(c.items())}


def worst(findings):
    if not findings:
        return None
    return min(findings, key=lambda f: SEVERITY_RANK[f["severity"]])["severity"]


def cmd_text(args):
    stmt = args.statement if args.statement != "-" else sys.stdin.read()
    fs = scan_statement(stmt)
    for f in fs:
        print(f"[{f['severity']}] {f['rule']}: {RULES[f['rule']]}\n    … {f['excerpt']}")
    return fs


def cmd_file(args):
    allf = []
    for p in args.paths:
        src = Path(p).read_text(encoding="utf-8", errors="replace")
        for name, stmt in statements_in_file(src):
            fs = scan_statement(stmt)
            for f in fs:
                print(f"{p}:{name}: [{f['severity']}] {f['rule']} … {f['excerpt']}")
            allf += fs
    return allf


def cmd_proofs(args):
    allh = []
    for p in args.paths:
        src = Path(p).read_text(encoding="utf-8", errors="replace")
        for h in scan_proof(src, refutation="Refute" in Path(p).name):
            print(f"{p}:{h['line']}: [{h['kind']}] {h['lemma']} ({h['rule']}) … {h['excerpt']}")
            allh.append(h)
    return allh


def cmd_repo(args):
    root = Path(args.root)
    open_ids, plain_to_id = None, {}
    if args.tasks:
        data = json.loads(Path(args.tasks).read_text(encoding="utf-8"))
        tasks = data.get("tasks", data)
        open_ids = {t["id"] for t in tasks}
        for t in tasks:
            en = (t.get("plain_statement") or {}).get("en")
            if en:
                plain_to_id[" ".join(en.split())] = t["id"]
    proved = {}
    if args.catalogue:
        cat = json.loads(Path(args.catalogue).read_text(encoding="utf-8"))
        proved = {g["id"]: g.get("proved") for g in cat.get("gaps", [])}

    records = []
    gaps_path = root / "research" / "gaps.json"
    if gaps_path.is_file():
        for g in json.loads(gaps_path.read_text(encoding="utf-8")).get("gaps", []):
            fs = scan_statement(g.get("statement", ""))
            records.append({"kind": "named", "id": g["id"], "source": "research/gaps.json",
                            "open": (g["id"] in open_ids) if open_ids is not None else None,
                            "proved": proved.get(g["id"]), "findings": fs})
    cuts_dir = root / "lean" / "Conjectures" / "Cuts"
    proof_hits = []
    for p in sorted(cuts_dir.glob("*.lean")):
        src = p.read_text(encoding="utf-8", errors="replace")
        rel = str(p.relative_to(root))
        if p.name.startswith("Cut"):
            for k, plain, stmt in cut_children(src):
                tid = plain_to_id.get(" ".join(plain.split())) if plain else None
                fs = scan_statement(stmt)
                records.append({"kind": "child", "id": tid, "source": f"{rel}#h{k}",
                                "plain": plain, "open": (tid is not None) if open_ids is not None else None,
                                "proved": proved.get(tid) if tid else None, "findings": fs})
        elif p.name.startswith(("Task", "Refute")):
            for name, stmt in statements_in_file(src):
                if name.startswith("Conjectures.Cuts."):
                    records.append({"kind": "refute" if p.name.startswith("Refute") else "task",
                                    "id": name, "source": rel, "open": False,
                                    "proved": True, "findings": scan_statement(stmt)})
            for h in scan_proof(src, refutation=p.name.startswith("Refute")):
                h["source"] = rel
                proof_hits.append(h)
    for p in sorted((root / "lean" / "Conjectures").rglob("*.lean")):
        if p.parent == cuts_dir:
            continue
        src = p.read_text(encoding="utf-8", errors="replace")
        for h in scan_proof(src, refutation="Refute" in p.name):
            h["source"] = str(p.relative_to(root))
            proof_hits.append(h)
    report = build_report(records, proof_hits)
    if args.json:
        Path(args.json).write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding="utf-8")
    if args.md:
        Path(args.md).write_text(render_md(report), encoding="utf-8")
    print(render_md(report)[:4000])
    return [f for r in records for f in r["findings"]]


def build_report(records, proof_hits):
    by_rule = Counter()
    statements_with = Counter()
    for r in records:
        for f in r["findings"]:
            by_rule[(f["rule"], f["severity"])] += 1
        for rule in {f["rule"] for f in r["findings"]}:
            statements_with[rule] += 1
    flagged_open = [r for r in records if r.get("open") and r["findings"]
                    and worst(r["findings"]) in (HIGH, MEDIUM)]
    high = [r for r in records if worst(r["findings"]) == HIGH]
    review = [h for h in proof_hits if h["kind"] == "review"]
    return {
        "statements_scanned": len(records),
        "statements_by_kind": dict(Counter(r["kind"] for r in records)),
        "findings_by_rule": {f"{a}/{b}": n for (a, b), n in sorted(by_rule.items())},
        "statements_with_rule": dict(statements_with),
        "high": high,
        "open_flagged": flagged_open,
        "proof_hits": proof_hits,
        "proof_review": review,
        "rules": RULES,
    }


def render_md(rep):
    L = ["# Junk-value audit", "",
         f"Statements scanned: {rep['statements_scanned']} ({rep['statements_by_kind']}).", "",
         "| Rule | Meaning | Statements |", "|---|---|---|"]
    for rule, text in RULES.items():
        L.append(f"| {rule} | {text} | {rep['statements_with_rule'].get(rule, 0)} |")
    L += ["", f"## HIGH findings ({len(rep['high'])})", ""]
    for r in rep["high"]:
        hs = [f for f in r["findings"] if f["severity"] == HIGH]
        L.append(f"- `{r['id'] or r['source']}` ({r['kind']}, open={r.get('open')}, "
                 f"proved={r.get('proved')}): " + "; ".join(f"{f['rule']} … `{f['excerpt']}`" for f in hs))
    L += ["", f"## Open tasks with MEDIUM or HIGH findings ({len(rep['open_flagged'])})", ""]
    for r in rep["open_flagged"][:200]:
        rules = sorted({f["rule"] for f in r["findings"] if f["severity"] in (HIGH, MEDIUM)})
        L.append(f"- `{r['id']}` — {', '.join(rules)} — {(r.get('plain') or '')[:100]}")
    L += ["", f"## Proofs using junk-value lemmas ({len(rep['proof_hits'])}; "
          f"{len(rep['proof_review'])} need review)", ""]
    for h in rep["proof_review"]:
        L.append(f"- `{h['source']}:{h['line']}` {h['lemma']} ({h['rule']}) … `{h['excerpt']}`")
    return "\n".join(L) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--fail-on", choices=["high", "medium"], default=None)
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("text"); t.add_argument("statement")
    f = sub.add_parser("file"); f.add_argument("paths", nargs="+")
    p = sub.add_parser("proofs"); p.add_argument("paths", nargs="+")
    r = sub.add_parser("repo"); r.add_argument("root")
    r.add_argument("--tasks"); r.add_argument("--catalogue"); r.add_argument("--json"); r.add_argument("--md")
    args = ap.parse_args(argv)
    res = {"text": cmd_text, "file": cmd_file, "proofs": cmd_proofs, "repo": cmd_repo}[args.cmd](args)
    if args.fail_on and args.cmd != "proofs":
        bad = {HIGH} if args.fail_on == "high" else {HIGH, MEDIUM}
        if any(x.get("severity") in bad for x in res):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
