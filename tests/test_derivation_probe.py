"""Tests for derivation_probe.py (standard library only; no Lean is run)."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import derivation_probe as D  # noqa: E402

MAIN_KIT = """import Mathlib

namespace GoldbachCircleToolkit.Variance

/-- Weighted completing-the-square identity around the mean. -/
theorem centering_identity (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ x ∈ s, (f x - c) ^ 2 = ∑ x ∈ s, (f x - c) ^ 2 := by
  rfl

/-- Pairwise form of the variance. -/
theorem pairwise_identity (s : Finset ℕ) (f : ℕ → ℝ) : ∑ x ∈ s, f x = ∑ x ∈ s, f x := rfl

end GoldbachCircleToolkit.Variance
"""

OTHER_KIT = """import Mathlib

namespace GoldbachCircleToolkit.Other

/-- Prime counting is monotone. -/
theorem primes_mono (a b : ℕ) (h : a ≤ b) : a ≤ b := h

end GoldbachCircleToolkit.Other
"""

NEW_KIT = """import Mathlib

namespace GoldbachCircleToolkit.NewKit

noncomputable def var (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := ∑ x ∈ s, f x

@[simp] theorem var_def (s : Finset ℕ) (f : ℕ → ℝ) : var s f = ∑ x ∈ s, f x := rfl

/-- Variance is at most the mean squared deviation from any constant (completing the square). -/
theorem var_le_sq_dev (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    var s f ≤ var s f + ∑ x ∈ s, (f x - c) ^ 2 := by
  have h : 0 ≤ ∑ x ∈ s, (f x - c) ^ 2 := by
    positivity
  rw [var_def]  -- sorry, a comment
  linarith [h]

theorem var_le_quarter (s : Finset ℕ) (f : ℕ → ℝ) :
    var s f ≤ var s f + ∑ x ∈ s, (f x - 1) ^ 2 := by
  have h := var_le_sq_dev s f 1
  simp only [var_def] at h
  simp only [var_def]
  exact h

end GoldbachCircleToolkit.NewKit
"""


def write_tree(root, files):
    for rel, text in files.items():
        p = Path(root) / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")


class SourceTests(unittest.TestCase):
    def test_spans_carry_namespaces(self):
        spans, _ = D.theorem_spans(NEW_KIT)
        self.assertEqual([n for n, _ in spans], ["GoldbachCircleToolkit.NewKit.var_def",
                                                 "GoldbachCircleToolkit.NewKit.var_le_sq_dev",
                                                 "GoldbachCircleToolkit.NewKit.var_le_quarter"])

    def test_strip_replaces_only_forbidden_proofs(self):
        keep = {"GoldbachCircleToolkit.NewKit.var_le_sq_dev"}
        text, stripped, failed = D.strip_proofs(NEW_KIT, keep)
        self.assertEqual(stripped, ["GoldbachCircleToolkit.NewKit.var_def",
                                    "GoldbachCircleToolkit.NewKit.var_le_quarter"])
        self.assertEqual(failed, [])
        self.assertIn("var s f = ∑ x ∈ s, f x := sorry", text)
        self.assertIn("linarith [h]", text)  # an allowed proof stays
        self.assertNotIn("exact h", text)  # a forbidden one goes
        self.assertIn("noncomputable def var (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := ∑ x ∈ s, f x", text)
        self.assertIn("end GoldbachCircleToolkit.NewKit", text)
        self.assertEqual(text.count("\n"), NEW_KIT.count("\n"))  # line numbers survive

    def test_equation_compiler_proofs_are_replaced_too(self):
        src = "theorem eqn : ∀ n : ℕ, n + 0 = n\n  | 0 => rfl\n  | n + 1 => rfl\n\ntheorem odd : True\n"
        text, stripped, failed = D.strip_proofs(src, set())
        self.assertEqual((stripped, failed), (["eqn"], ["odd"]))
        self.assertTrue(text.startswith("theorem eqn : ∀ n : ℕ, n + 0 = n := sorry\n"), text)
        self.assertNotIn("=> rfl", text)

    def test_indented_declarations_end_at_their_own_level(self):
        src = ("section\n  theorem a : True := by\n    trivial\n  theorem b : True := by\n    trivial\nend\n")
        text, stripped, _ = D.strip_proofs(src, {"b"})
        self.assertEqual(stripped, ["a"])
        self.assertIn("theorem a : True := sorry", text)
        self.assertIn("theorem b : True := by\n    trivial", text)

    def test_proof_lines_and_direct_dependencies(self):
        names = [n for n, _ in D.theorem_spans(NEW_KIT)[0]]
        self.assertEqual(D.proof_lines(NEW_KIT, names[1]), 5)
        self.assertEqual(D.proof_lines(NEW_KIT, names[0]), 1)
        self.assertEqual(D.direct_deps(NEW_KIT, names[2], names), [names[0], names[1]])
        self.assertEqual(D.direct_deps(NEW_KIT, names[1], names), [names[0]])

    def test_allowed_set_is_closed_under_the_pull_requests_own_dependencies(self):
        # c's proof names only b, but b's proof needs a: with a stripped, using b would bring
        # in sorryAx, so c's task must keep a as well
        src = ("namespace N\n\ntheorem a : True := by\n  trivial\n\ntheorem b : True := by\n  exact a\n\n"
               "theorem c : True := by\n  exact b\n\nend N\n")
        other = "namespace M\n\ntheorem d : True := by\n  exact N.c\n\nend M\n"
        proofs = dict(D.proof_texts(src), **D.proof_texts(other))
        self.assertEqual(D.direct_deps(src, "N.c", list(proofs)), ["N.b"])
        self.assertEqual(D.deps_closure("N.c", proofs), ["N.a", "N.b"])
        self.assertEqual(D.deps_closure("M.d", proofs), ["N.a", "N.b", "N.c"])  # across files
        self.assertEqual(D.deps_closure("N.a", proofs), [])
        # the walk goes through theorems the pull request does not change (b, on main), but only
        # changed ones are listed: with b kept anyway, c still needs a if a is the pull request's
        self.assertEqual(D.deps_closure("N.c", proofs, keep={"N.a", "N.c"}), ["N.a"])

    def test_dot_notation_and_projections_name_theorems(self):
        self.assertEqual(D.name_candidates("P.t7.mp"), {"P", "t7", "mp", "P.t7", "t7.mp", "P.t7.mp"})
        self.assertEqual(D.name_candidates("Units.ext"), {"Units", "Units.ext"})  # a namespace, not dot notation
        self.assertEqual(D.name_candidates("foo_iff.mp"), {"foo_iff", "foo_iff.mp", "mp"})
        src = ("namespace N\n\ntheorem t7 (P : Nat) : True := by\n  trivial\n\ntheorem t6 : True ↔ True := by\n"
               "  exact Iff.rfl\n\ntheorem t8 (P : Nat) : True := by\n  have := P.t7\n  exact t6.mp trivial\n\n"
               "theorem t9 : True := by\n  exact Nat.t7_unrelated\n\nend N\n")
        names = [n for n, _ in D.theorem_spans(src)[0]]
        self.assertEqual(D.direct_deps(src, "N.t8", names), ["N.t6", "N.t7"])  # #381 T8 called T7 as `P.t7`
        self.assertEqual(D.direct_deps(src, "N.t9", names), [])
        by = D.by_short_name(["K.A.gcd_cusp_moduli", "K.A.cuspGcd_coprime_w", "K.B.succ_le"])
        text = "exact (P.cuspGcd_coprime_w.coprime_dvd_right h).trans (P.gcd_cusp_moduli)"
        self.assertEqual(D.names_in(text, by), {"K.A.gcd_cusp_moduli", "K.A.cuspGcd_coprime_w"})
        self.assertEqual(D.names_in("Nat.succ_le", by), set())  # Mathlib's own, under a namespace
        self.assertEqual(D.names_in("hab.succ_le", by), {"K.B.succ_le"})  # over-inclusive: verify asks Lean
        by = D.by_short_name(["K.S.ext", "K.S.mono"])
        self.assertEqual(D.names_in("  ext x\n  exact h.mono", by), {"K.S.mono"})  # the `ext` tactic is no name

    def test_scopes_agree_with_lemma_index(self):
        src = ("namespace GoldbachCircleToolkit.K\nnoncomputable section\nnamespace Inner\n"
               "theorem a : True := trivial\nend Inner\nend\nmutual\ntheorem m1 : True := trivial\nend\n"
               "theorem b : True := trivial\nend GoldbachCircleToolkit.K\n")
        ours = [n for n, _ in D.theorem_spans(src)[0]]
        theirs = [d["name"] for d in D.L.scan_module("GoldbachCircleToolkit.K", src)[0]]
        self.assertEqual(ours, ["GoldbachCircleToolkit.K.Inner.a", "GoldbachCircleToolkit.K.m1",
                                "GoldbachCircleToolkit.K.b"])
        self.assertEqual(sorted(ours), sorted(theirs))

    def test_rewrite_strips_forbidden_and_publishes_allowed_private_lemmas(self):
        src = ("namespace N\n\nprivate theorem p : True := by\n  trivial\n\nprivate theorem q : True := by\n"
               "  trivial\n\ntheorem main_old : True := by\n  trivial\n\ntheorem t : True := by\n  exact p\n\nend N\n")
        text, stripped, failed = D.rewrite_module(src, {"N.q", "N.t"}, publish={"N.p"})
        self.assertEqual((stripped, failed), (["N.q", "N.t"], []))
        self.assertIn("\ntheorem p : True := by\n  trivial", text)  # published, proof kept
        self.assertIn("private theorem q : True := sorry", text)  # still private, stripped
        self.assertIn("theorem main_old : True := by\n  trivial", text)  # not forbidden: main's, kept
        self.assertEqual(text.count("\n"), src.count("\n"))

    def test_attempt_size_counts_helpers(self):
        text = ("import Mathlib\nopen Nat\n\ntheorem helper : True := by\n  trivial\n\n"
                "theorem probe_T1 : True := by\n  exact helper\n")
        self.assertEqual(D.proof_lines(text, "probe_T1"), 2)  # `by` and one tactic line
        self.assertEqual(D.helper_lines(text, "probe_T1"), 2)


class CheckTests(unittest.TestCase):
    def test_static_problems(self):
        ok = "import Mathlib\nimport GoldbachCircleToolkit.NewKit\n-- no sorry here\ntheorem probe_T1 : True := trivial\n"
        self.assertEqual(D.static_problems(ok), [])
        bad = ("import Foo.Bar\nset_option debug.skipKernelTC true\n#exit\n"
               "theorem probe_T1 : True := by sorry\naxiom x : False\nelab \"t\" : tactic => pure ()\n")
        probs = " | ".join(D.static_problems(bad))
        for needle in ("`sorry`", "`axiom`", "#exit", "debug.", "metaprogramming", "`Foo.Bar`"):
            self.assertIn(needle, probs)

    def test_axiom_parsing_and_classification(self):
        out = ("'probe_T1' depends on axioms: [propext, sorryAx, Classical.choice]\n"
               "'probe_T2' depends on axioms: [propext, Quot.sound]\n'probe_T3' does not depend on any axioms\n")
        ax = D.parse_axioms(out)
        self.assertEqual(ax["probe_T1"], ["propext", "sorryAx", "Classical.choice"])
        self.assertEqual(ax["probe_T3"], [])
        mk = lambda a, errors=(), rc=0: {"rc": rc, "errors": list(errors), "axioms": a}  # noqa: E731
        self.assertEqual(D.classify_run(mk(ax["probe_T2"]), True), "ok")
        self.assertIn("sorryAx", D.classify_run(mk(ax["probe_T1"]), True))
        self.assertIn("Lean.ofReduceBool", D.classify_run(mk(["Lean.ofReduceBool"]), True))
        self.assertEqual(D.classify_run(mk(None), True), "probe theorem not found")
        self.assertEqual(D.classify_run(mk(None, ["f.lean:3:2: error: x"], 1), True), "does not compile")
        self.assertEqual(D.classify_run(mk(None, rc="timeout"), True), "timeout")
        self.assertEqual(D.classify_run(mk(None), False), "compiles")
        self.assertEqual(D.lean_errors("a.lean:1:2: error: bad\na.lean:2:1: warning: w\n"), ["a.lean:1:2: error: bad"])

    def test_lean_lists_need_the_nonce(self):
        tail = D.used_tail("probe_T1", "N.target", "ab12")
        self.assertIn("DPUSED-ab12 probe_T1", tail)
        self.assertIn("env.find? `N.target", tail)
        self.assertNotIn("DPTYPE", D.used_tail("probe_T1", None, "ab12"))
        out = ("DPUSED probe_T1: K.fake\n"  # an attempt can print this with #print "..."
               "DPUSED-ab12 probe_T1: K.A.thm_a K.Def.d\nDPTYPE-ab12 probe_T1: K.Def.d\n")
        self.assertEqual(D.parse_used(out, "probe_T1", "ab12"), (["K.A.thm_a", "K.Def.d"], ["K.Def.d"]))
        self.assertEqual(D.parse_used("", "probe_T1", "ab12"), (None, None))

    def test_a_target_name_that_is_not_plain_is_not_put_into_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "a.lean"
            f.write_text("theorem probe_T1 : True := trivial\n", encoding="utf-8")
            man = {"tasks": [{"id": "T1", "target": "N.x)\n#eval", "build": tmp}]}
            res = D.run_attempt(tmp, "T1", f, man=man, check=True)
        self.assertIn("not a plain Lean name", res["status"])

    def test_main_theorems_used_come_from_lean_and_are_marked(self):
        G = "GoldbachCircleToolkit"
        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            for root, mod, src in ((base, "A", "import Mathlib\n"), (base, "C", "import Mathlib\n"),
                                   (base, "D", "import Mathlib\n"), (base, "Ext", "import Mathlib\n"),
                                   (head, "Ext", "import Mathlib\n"),
                                   (head, "New", f"import Mathlib\nimport {G}.C\n")):
                f = root / "lean" / G / f"{mod}.lean"
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(src, encoding="utf-8")
            task = {"shortlist": [{"name": "K.A.thm_a", "module": f"{G}.A", "concept": [3, 0.4]}],
                    "pr_uses_main": ["K.A.thm_a"]}
            mt = {"K.A.thm_a": f"{G}.A", "K.A.thm_b": f"{G}.A", "K.C.thm_c": f"{G}.C", "K.D.thm_d": f"{G}.D",
                  "K.Ext.old": f"{G}.Ext", "K.Ext.changed": f"{G}.Ext", "K.A.simp_lemma": f"{G}.A",
                  "K.A.in_statement": f"{G}.A"}
            man = {"pr_theorems": {"N.mine": f"{G}.New", "K.Ext.changed": f"{G}.Ext"},
                   "pr_modules": [f"{G}.Ext", f"{G}.New"], "new_modules": [f"{G}.New"],
                   "base": str(base), "head": str(head), "main_theorems": mt}
            text = (f"import {G}.New\nimport {G}.A\nimport {G}.Ext\n\ntheorem probe_T1 : True := by\n"
                    "  have := P.thm_a\n  have := K.A.thm_b\n  have := thm_d\n  have := Ext.old.mp\n"
                    "  exact thm_c mine -- thm_x\n")
            used = ["K.A.thm_a", "K.A.thm_b", "K.C.thm_c", "K.Ext.old", "K.A.simp_lemma", "K.A.in_statement",
                    "K.Ext.changed"]
            uses, unused = D.main_uses(text, task, man, used, ["K.A.in_statement"])
            by = {u["name"]: u for u in uses}
            # the extended module's unchanged theorem counts as main; its changed one does not
            self.assertEqual(sorted(by), ["K.A.simp_lemma", "K.A.thm_a", "K.A.thm_b", "K.C.thm_c", "K.Ext.old"])
            self.assertEqual(by["K.A.thm_a"], {"name": "K.A.thm_a", "where": "shortlist: concept 3",
                                               "named": True, "in_pr_proof": True})  # dot notation
            self.assertEqual(by["K.A.thm_b"]["where"], "same kit as a shortlisted theorem")
            self.assertEqual(by["K.C.thm_c"]["where"], "elsewhere on main")  # visible through the new kit
            self.assertFalse(by["K.A.simp_lemma"]["named"])  # a tactic brought it in
            self.assertEqual(unused, [])  # thm_d's module D is not imported, so the word does not count
            uses, unused = D.main_uses(text + '#print "K.A.thm_b in a string"\n', task, man, ["K.A.thm_b"], [])
            self.assertTrue(uses[0]["named"])  # still named in the code itself
            uses, unused = D.main_uses(f'import {G}.A\n#print "thm_b"\n', task, man, ["K.A.thm_b"], [])
            self.assertFalse(uses[0]["named"])  # only inside a string
            # without Lean's list, names alone count, still limited to imported modules
            uses, _ = D.main_uses(text, task, man)
            self.assertEqual(sorted(u["name"] for u in uses), ["K.A.thm_a", "K.A.thm_b", "K.C.thm_c", "K.Ext.old"])

    def test_verify_marks_reuse_and_tactic_only_uses(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "proofs").mkdir()
            G = "GoldbachCircleToolkit"
            for i, body in enumerate(("exact K.A.thm_a", "exact K.A.thm_b", "simp"), 1):
                (out / "proofs" / f"T{i}.lean").write_text(
                    f"import {G}.A\n\ntheorem probe_T{i} : True := by\n  {body}\n", encoding="utf-8")
            (out / "lean" / G).mkdir(parents=True)
            (out / "lean" / G / "A.lean").write_text("import Mathlib\n", encoding="utf-8")
            task = lambda i: {"id": f"T{i}", "target": f"N.t{i}", "pr_proof_lines": 9, "build": tmp,  # noqa: E731
                              "shortlist": [], "pr_uses_main": ["K.A.thm_a"]}
            man = {"tasks": [task(1), task(2), task(3)], "pr_theorems": {}, "pr_modules": [], "new_modules": [],
                   "base": tmp, "head": tmp, "lean": {}, "main_theorems": {"K.A.thm_a": f"{G}.A",
                                                                           "K.A.thm_b": f"{G}.A"}}
            lean_used = {"T1": ["K.A.thm_a"], "T2": ["K.A.thm_b"], "T3": ["K.A.thm_b"]}
            (out / "proofs" / "T2.txt").write_text("Main's thm_b follows from it:\n it generalises main.\n",
                                                   encoding="utf-8")
            real = D.run_attempt
            D.run_attempt = lambda out_, tid, f, **kw: {"status": "ok", "used": lean_used[tid], "type_consts": []}
            try:
                rep = D.verify(out, man=man)
            finally:
                D.run_attempt = real
        res = {r["task"]: r["result"] for r in rep["rows"]}
        self.assertEqual(rep["rows"][1]["agent_note"], "Main's thm_b follows from it: it generalises main.")
        self.assertEqual(res["T1"], "derived, through only main theorems the pull request's own proof uses")
        self.assertEqual(res["T2"], "derived")
        self.assertIn("only through a tactic: thm_b", res["T3"])
        md = D.render_markdown(rep)
        self.assertIn("`K.A.thm_a` (elsewhere on main; in the PR's own proof)", md)
        self.assertIn("| 2 (9) |", md)
        self.assertIn("- T2 `t2`: Main's thm_b follows from it: it generalises main.", md)

    def test_flagged_main_theorems_ask_for_the_direction(self):
        task = {"id": "T1", "target": "N.new", "module": "K.New", "path": "lean/K/New.lean", "pr_proof_lines": 9,
                "statement": ": True", "allowed": [],
                "shortlist": [{"name": "K.A.close", "module": "K.A", "statement": ": True", "concept": [1, 0.72]},
                              {"name": "K.A.far", "module": "K.A", "statement": ": True", "concept": [2, 0.2]},
                              {"name": "K.A.doc", "module": "K.A", "statement": ": True", "doc": [1, 3.0]}]}
        md = D.task_markdown(task, {"head": "/h", "base": "/b"}, Path("/o"))
        self.assertIn("flags these main theorems as close to this one: `K.A.close` (0.72).", md)
        self.assertNotIn("`K.A.far` (0.2)", md)
        task["shortlist"] = task["shortlist"][1:]
        self.assertNotIn("flags these main theorems", D.task_markdown(task, {"head": "/h", "base": "/b"}, Path("/o")))


class PrepareTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        t = Path(cls.tmp.name)
        cls.base, cls.head, cls.out = t / "base", t / "head", t / "probe"
        files = {"lean/GoldbachCircleToolkit/VarianceKit.lean": MAIN_KIT,
                 "lean/GoldbachCircleToolkit/OtherKit.lean": OTHER_KIT}
        write_tree(cls.base, files)
        write_tree(cls.head, dict(files, **{"lean/GoldbachCircleToolkit/NewKit.lean": NEW_KIT}))
        cls.man = D.prepare(cls.base, cls.head, out=cls.out)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_tasks_skip_short_proofs_and_allow_the_proofs_own_lemmas(self):
        tasks = {D.short(t["target"]): t for t in self.man["tasks"]}
        self.assertEqual(list(tasks), ["var_le_sq_dev", "var_le_quarter"])
        self.assertEqual(self.man["short_proofs"], ["GoldbachCircleToolkit.NewKit.var_def"])
        self.assertEqual(tasks["var_le_quarter"]["allowed"], ["GoldbachCircleToolkit.NewKit.var_def",
                                                              "GoldbachCircleToolkit.NewKit.var_le_sq_dev"])
        self.assertEqual(tasks["var_le_sq_dev"]["pr_proof_lines"], 5)
        self.assertEqual(self.man["pr_modules"], ["GoldbachCircleToolkit.NewKit"])
        self.assertEqual(self.man["new_modules"], ["GoldbachCircleToolkit.NewKit"])
        self.assertIsNone(self.man["merge_base"])  # no git here: the two trees are compared
        self.assertEqual(self.man["main_theorems"]["GoldbachCircleToolkit.Variance.centering_identity"],
                         "GoldbachCircleToolkit.VarianceKit")
        self.assertFalse(tasks["var_le_sq_dev"]["extends_main"])

    def test_targets_and_flagged_only_choose_the_tasks(self):
        out = Path(self.tmp.name) / "sel"
        man = D.prepare(self.base, self.head, out=out, targets=["var_def"])
        self.assertEqual([D.short(t["target"]) for t in man["tasks"]], ["var_def"])  # named: probed though short
        self.assertEqual(len(man["not_selected"]), 2)
        with self.assertRaises(SystemExit):
            D.prepare(self.base, self.head, out=out, targets=["no_such_theorem"])
        man = D.prepare(self.base, self.head, out=out, flagged_only=True)
        flagged = [r for r in self.man["tasks"] if r["flagged"]]
        self.assertEqual(len(man["tasks"]), len(flagged))

    def test_shortlist_merges_the_concept_and_docstring_rankings(self):
        t = self.man["tasks"][0]
        by_name = {c["name"]: c for c in t["shortlist"]}
        cent = by_name["GoldbachCircleToolkit.Variance.centering_identity"]
        self.assertEqual(cent["doc"][0], 1)
        self.assertIn("concept", cent)
        self.assertEqual(cent["module"], "GoldbachCircleToolkit.VarianceKit")
        self.assertNotIn("GoldbachCircleToolkit.NewKit.var_def", by_name)  # never the pull request's own

    def test_files_for_the_agent(self):
        brief = (self.out / "BRIEF.md").read_text(encoding="utf-8")
        self.assertIn("untrusted data", brief)
        self.assertIn(f"run {self.out.resolve()} <ID>", brief)
        self.assertIn("import GoldbachCircleToolkit.NewKit", brief)
        self.assertIn("a generalisation of it (main's\n   follows from it", brief)
        task = (self.out / "tasks" / "T1.md").read_text(encoding="utf-8")
        self.assertIn("theorem var_le_sq_dev (s : Finset ℕ)", task)
        self.assertIn("`GoldbachCircleToolkit.Variance.centering_identity`", task)
        self.assertEqual(json.loads((self.out / "manifest.json").read_text(encoding="utf-8"))["version"], 1)

    def test_verify_before_build_reports_what_it_has(self):
        (self.out / "proofs" / "T1.txt").write_text("no main theorem helps\n", encoding="utf-8")
        (self.out / "proofs" / "T2.lean").write_text("theorem probe_T2 : True := trivial\n", encoding="utf-8")
        rep = D.verify(self.out)
        rows = {r["task"]: r for r in rep["rows"]}
        self.assertEqual((rows["T1"]["result"], rows["T1"]["note"]), ("no proof", "no main theorem helps"))
        self.assertTrue(rows["T2"]["result"].startswith("not checked"))
        md = D.render_markdown(rep)
        self.assertIn("| T1 | `var_le_sq_dev` | no proof: no main theorem helps |", md)
        self.assertIn("`var_def`", md)  # listed as not probed

    def test_refuses_to_run_code_from_the_pull_request(self):
        # the tool and the Lake project run outside the sandbox, so they must come from main
        with self.assertRaises(SystemExit):
            D.prepare(self.base, D.REPO_ROOT, out=Path(self.tmp.name) / "x")
        with self.assertRaises(SystemExit) as cm:
            D.build(self.out, self.head / ".github" / "ci-lean-env")
        self.assertIn("the Lake project", str(cm.exception))


class FakeSandbox:
    def __init__(self, fail=(), fail_if=None):
        self.fail, self.fail_if, self.calls = set(fail), fail_if, []

    def run(self, cmd, cwd, extra_env=None, timeout=0):
        src = Path(cmd[-1]).stem
        self.calls.append(src)
        out = Path(cmd[cmd.index("-o") + 1])
        if src in self.fail or (self.fail_if and self.fail_if(Path(cmd[-1]).read_text(encoding="utf-8"))):
            return subprocess.CompletedProcess(cmd, 1, "x.lean:1:1: error: boom\n", "")
        out.write_bytes(b"olean")
        return subprocess.CompletedProcess(cmd, 0, "", "")


class CompileTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "src"
        write_tree(self.root, {f"lean/K/{m}.lean": "" for m in ("A", "B", "C", "Bad", "AfterBad")})
        self.env = SimpleNamespace(cfg={"lean": "lean", "lean_project": self.tmp.name})
        self.deps = {"K.A": [], "K.B": ["K.A", "Mathlib.Foo"], "K.C": ["K.B"], "K.Bad": [], "K.AfterBad": ["K.Bad"]}

    def tearDown(self):
        self.tmp.cleanup()

    def test_order_failures_and_cache(self):
        out = Path(self.tmp.name) / "out"
        mods = D.topo_order(self.deps)
        self.assertLess(mods.index("K.A"), mods.index("K.B"))
        self.assertLess(mods.index("K.B"), mods.index("K.C"))
        sb = FakeSandbox(fail={"Bad"})
        keys = {m: "k-" + m for m in mods}
        store = Path(self.tmp.name) / "store"
        res = D.compile_modules(self.env, sb, self.root, mods, self.deps, out, "", 2, keys=keys, store=store,
                                log=lambda s: None)
        self.assertIsNone(res["K.C"])
        self.assertIn("boom", res["K.Bad"])
        self.assertEqual(res["K.AfterBad"], "an import failed to compile")
        self.assertNotIn("AfterBad", sb.calls)
        self.assertEqual(sorted(p.name for p in store.iterdir()), ["k-K.A.olean", "k-K.B.olean", "k-K.C.olean"])
        # a second probe (another directory, another base where C differs) shares the store
        out2 = Path(self.tmp.name) / "out2"
        sb2 = FakeSandbox()
        keys["K.C"] = "changed"
        D.compile_modules(self.env, sb2, self.root, mods, self.deps, out2, "", 2, keys=keys, store=store,
                          log=lambda s: None)
        self.assertEqual(sorted(sb2.calls), ["AfterBad", "Bad", "C"])  # A and B come from the store
        self.assertTrue((out2 / "K" / "A.olean").is_file())
        self.assertTrue((store / "k-K.C.olean").is_file())  # the first probe's C is untouched
        self.assertTrue((store / "changed.olean").is_file())
        # a variant tree gets main's kits placed next to its own modules
        vdir = Path(self.tmp.name) / "v1"
        D._place_tree(out2, vdir)
        self.assertEqual(sorted(p.relative_to(vdir).as_posix() for p in vdir.rglob("*.olean")),
                         ["K/A.olean", "K/AfterBad.olean", "K/B.olean", "K/Bad.olean", "K/C.olean"])
        D._place_tree(out2, vdir)  # placing again over the same links leaves no temporary files
        self.assertEqual([p for p in vdir.rglob("*") if ".tmp" in p.name], [])

    def test_modules_that_need_code_from_outside_the_toolkit_are_blocked(self):
        G = "GoldbachCircleToolkit"
        write_tree(self.root, {f"lean/{G}/Twisted.lean": "import Mathlib\nimport Conjectures.Goldbach.X\n",
                               f"lean/{G}/UsesTwisted.lean": f"import {G}.Twisted\n",
                               f"lean/{G}/Plain.lean": "import Mathlib\n",
                               f"lean/{G}/UsesNew.lean": f"import {G}.Changed\n",
                               f"lean/{G}/Changed.lean": "import Mathlib\n"})
        deps, missing, blocked, per_variant = D.main_plan(
            self.root, [f"{G}.UsesTwisted", f"{G}.Plain", f"{G}.UsesNew"], pr_modules=[f"{G}.Changed"])
        self.assertEqual(missing, ["Conjectures.Goldbach.X"])
        self.assertEqual(blocked, {f"{G}.Twisted", f"{G}.UsesTwisted"})
        self.assertEqual(per_variant, {f"{G}.UsesNew"})
        self.assertNotIn(f"{G}.Changed", deps)

    def test_jobs_follow_free_memory(self):
        real = D.available_memory
        try:
            for avail, want in ((None, min(D.os.cpu_count() or 1, 4)), (3 * 2 ** 30, 1), (10.5 * 2 ** 30, 2)):
                D.available_memory = lambda a=avail: a
                self.assertEqual(D.default_jobs(), min(want, D.os.cpu_count() or 1))
        finally:
            D.available_memory = real


EXT_V1 = """import Mathlib

namespace GoldbachCircleToolkit.Ext

theorem a_base (n : ℕ) : n ≤ n + 1 := by
  omega

theorem b_step (n : ℕ) : n ≤ n + 2 := by
  omega

end GoldbachCircleToolkit.Ext
"""

EXT_PR = """import Mathlib

namespace GoldbachCircleToolkit.Ext

theorem a_base (n : ℕ) : n ≤ n + 1 := by
  omega

theorem b_step (n : ℕ) : n ≤ n + 3 := by
  omega

private theorem helper_p (n : ℕ) : n ≤ n + 4 := by
  omega

/-- A new bound in an existing main module. -/
theorem c_new (n : ℕ) : n ≤ n + 5 := by
  have h := a_base n
  have h2 := (b_step n).trans (by omega : n + 3 ≤ n + 3)
  have h3 := helper_p n
  omega

end GoldbachCircleToolkit.Ext
"""

USES_EXT = "import GoldbachCircleToolkit.ExtKit\n\nnamespace GoldbachCircleToolkit.UsesExt\n\ntheorem u : True := trivial\n\nend GoldbachCircleToolkit.UsesExt\n"


def git(cwd, *args):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false",
                    *args], cwd=cwd, check=True, capture_output=True, text=True, encoding="utf-8", errors="replace")


@unittest.skipUnless(shutil.which("git"), "needs git")
class BehindMainTests(unittest.TestCase):
    """A pull request branch that main has moved past, which also extends a main module."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        t = Path(cls.tmp.name)
        cls.base, cls.head, cls.out = t / "main", t / "pr", t / "probe"
        K = "lean/GoldbachCircleToolkit/"
        cls.base.mkdir()
        git(cls.base, "init", "-q", "-b", "main")
        write_tree(cls.base, {K + "VarianceKit.lean": MAIN_KIT, K + "OtherKit.lean": OTHER_KIT,
                              K + "ExtKit.lean": EXT_V1, K + "UsesExtKit.lean": USES_EXT})
        git(cls.base, "add", "-A")
        git(cls.base, "commit", "-q", "-m", "v1")
        cls.v1 = subprocess.run(["git", "rev-parse", "HEAD"], cwd=cls.base, capture_output=True, text=True,
                                encoding="utf-8", errors="replace").stdout.strip()
        git(cls.base, "worktree", "add", "-q", "-b", "pr", str(cls.head))
        write_tree(cls.head, {K + "ExtKit.lean": EXT_PR,
                              K + "NewKit.lean": NEW_KIT.replace("import Mathlib\n", "import Mathlib\n"
                                                                 "import GoldbachCircleToolkit.UsesExtKit\n", 1)})
        git(cls.head, "add", "-A")
        git(cls.head, "commit", "-q", "-m", "pr")
        # main moves on after the branch: a newer OtherKit that the pull request does not have
        write_tree(cls.base, {K + "OtherKit.lean": OTHER_KIT.replace("end GoldbachCircleToolkit.Other",
                                                                     "theorem later : True := trivial\n\n"
                                                                     "end GoldbachCircleToolkit.Other")})
        git(cls.base, "commit", "-q", "-am", "v2")
        cls.man = D.prepare(cls.base, cls.head, out=cls.out)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_git_output_is_read_as_utf8_whatever_the_locale(self):
        # a child Python with a non-UTF-8 locale (ASCII here; Windows' code page, such as cp1252
        # or cp936, by default): `git show` of a Lean source must still come back intact
        code = ("import sys; sys.path.insert(0, sys.argv[1]); from scripts import derivation_probe as D; "
                "out = D._git(sys.argv[2], 'show', 'HEAD:lean/GoldbachCircleToolkit/ExtKit.lean'); "
                "sys.stdout.buffer.write((out if out is not None else 'NONE').encode('utf-8'))")
        env = dict(os.environ, PYTHONUTF8="0", PYTHONCOERCECLOCALE="0", LC_ALL="C", PYTHONDONTWRITEBYTECODE="1")
        r = subprocess.run([sys.executable, "-c", code, str(ROOT), str(self.head)], env=env,
                           capture_output=True, timeout=120)
        self.assertEqual(r.returncode, 0, r.stderr.decode("utf-8", "replace"))
        self.assertEqual(r.stdout.decode("utf-8"), EXT_PR)

    def test_changes_are_measured_from_the_merge_base(self):
        self.assertEqual(self.man["merge_base"], self.v1)
        self.assertEqual(sorted(self.man["paths"]), ["lean/GoldbachCircleToolkit/ExtKit.lean",
                                                     "lean/GoldbachCircleToolkit/NewKit.lean"])  # not OtherKit
        self.assertEqual(sorted(D.L.changed_toolkit_files(self.base, self.head)),  # the old two-tree diff
                         ["lean/GoldbachCircleToolkit/ExtKit.lean", "lean/GoldbachCircleToolkit/NewKit.lean",
                          "lean/GoldbachCircleToolkit/OtherKit.lean"])

    def test_only_added_or_changed_theorems_belong_to_the_pull_request(self):
        E = "GoldbachCircleToolkit.Ext."
        ext = sorted(n for n, m in self.man["pr_theorems"].items() if m == "GoldbachCircleToolkit.ExtKit")
        self.assertEqual(ext, [E + "b_step", E + "c_new", E + "helper_p"])  # a_base stays main's
        self.assertEqual(self.man["new_modules"], ["GoldbachCircleToolkit.NewKit"])
        t1 = self.man["tasks"][0]
        self.assertEqual(t1["target"], E + "c_new")
        self.assertTrue(t1["extends_main"])
        self.assertEqual(t1["allowed"], [E + "b_step", E + "helper_p"])  # found through `(b_step n).trans`
        self.assertEqual(t1["allowed_private"], [E + "helper_p"])
        self.assertEqual(t1["pr_uses_main"], [E + "a_base"])
        # the extended module's own unchanged theorems can be shortlisted; its changed ones cannot
        shortlisted = {c["name"] for c in t1["shortlist"]}
        self.assertNotIn(E + "b_step", shortlisted)
        self.assertTrue(all(c["module"] != "GoldbachCircleToolkit.ExtKit" or c["name"] == E + "a_base"
                            for c in t1["shortlist"]))
        task = (self.out / "tasks" / "T1.md").read_text(encoding="utf-8")
        self.assertIn("private in the pull request, public in this task's build", task)
        self.assertIn("keep their proofs and count as main theorems", task)
        self.assertIn("already uses these main theorems: `GoldbachCircleToolkit.Ext.a_base`", task)

    def _build(self, out, sb, **kw):
        lake = Path(self.tmp.name) / "lake"
        lake.mkdir(exist_ok=True)
        cfg = {"lean": "lean", "prefix": str(lake), "lean_project": str(lake), "mathlib_path": "", "sandbox": "x"}
        real = D.LeanEnv.configure, D.LeanEnv.sandbox
        D.LeanEnv.configure = classmethod(lambda cls, *a, **k: dict(cfg))
        D.LeanEnv.sandbox = lambda self, work, extra_reads=(): sb
        try:
            return D.build(out, lake, log=lambda s: None, jobs=2, **kw)
        finally:
            D.LeanEnv.configure, D.LeanEnv.sandbox = real

    def test_build_only_the_named_tasks_and_compile_importers_per_task(self):
        out = Path(self.tmp.name) / "probe-b"
        shutil.copytree(self.out, out)
        man = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
        man["tasks"] = [t for t in man["tasks"]]
        sb = FakeSandbox()
        man = self._build(out, sb, tasks=["T1"])
        self.assertEqual(list(man["variants"]), ["GoldbachCircleToolkit.Ext.b_step,GoldbachCircleToolkit.Ext.helper_p"])
        self.assertNotIn("build", man["tasks"][1])
        self.assertEqual(man["per_variant"], ["GoldbachCircleToolkit.UsesExtKit"])
        v = Path(man["tasks"][0]["build"])
        ext = (v / "src" / "lean" / "GoldbachCircleToolkit" / "ExtKit.lean").read_text(encoding="utf-8")
        self.assertIn("theorem a_base (n : ℕ) : n ≤ n + 1 := by\n  omega", ext)  # main's theorem keeps its proof
        self.assertIn("\ntheorem helper_p", ext)  # published for the agent
        self.assertIn("theorem c_new (n : ℕ) : n ≤ n + 5 := sorry", ext)
        self.assertTrue((v / "src" / "lean" / "GoldbachCircleToolkit" / "UsesExtKit.lean").is_file())
        self.assertIn("UsesExtKit", sb.calls)
        self.assertFalse((out / "build" / "main" / "GoldbachCircleToolkit" / "UsesExtKit.olean").exists())
        # a later build of another task keeps the first one
        man = self._build(out, FakeSandbox(), tasks=["T2"])
        self.assertEqual(man["tasks"][0]["build"], str(v))
        self.assertIn("build", man["tasks"][1])
        with self.assertRaises(SystemExit):
            self._build(out, FakeSandbox(), tasks=["T9"])

    def test_private_lemmas_stay_private_if_publishing_breaks_the_build(self):
        out = Path(self.tmp.name) / "probe-p"
        shutil.copytree(self.out, out)
        sb = FakeSandbox(fail_if=lambda src: "\ntheorem helper_p" in src)
        man = self._build(out, sb, tasks=["T1"])
        (key, v), = man["variants"].items()
        self.assertEqual(v["errors"], {})
        self.assertEqual(v["notes"], ["kept GoldbachCircleToolkit.Ext.helper_p private: the build failed with them public"])

    def test_warm_fills_the_store_that_build_reads(self):
        store = Path(self.tmp.name) / "store"
        lake = Path(self.tmp.name) / "lake"
        lake.mkdir(exist_ok=True)
        cfg = {"lean": "lean", "prefix": str(lake), "lean_project": str(lake), "mathlib_path": "", "sandbox": "x"}
        real = D.LeanEnv.configure, D.LeanEnv.sandbox
        sb = FakeSandbox()
        D.LeanEnv.configure = classmethod(lambda cls, *a, **k: dict(cfg))
        D.LeanEnv.sandbox = lambda self, work, extra_reads=(): sb
        try:
            rep = D.warm(self.base, lake, store, jobs=2, log=lambda s: None)
            again = D.warm(self.base, lake, store, jobs=2, log=lambda s: None)
        finally:
            D.LeanEnv.configure, D.LeanEnv.sandbox = real
        self.assertEqual((rep["modules"], rep["cached"], rep["failed"]), (4, 0, []))
        self.assertEqual(again["cached"], 4)
        self.assertEqual(len(list(store.glob("*.olean"))), 4)
        out = Path(self.tmp.name) / "probe-w"
        shutil.copytree(self.out, out)
        sb2 = FakeSandbox()
        self._build(out, sb2, cache=store, tasks=["T2"])
        main_mods = {"VarianceKit", "OtherKit"}
        self.assertEqual(main_mods & set(sb2.calls), set())  # main's kits came from the store


ENERGY_KIT = """import Mathlib

namespace GoldbachCircleToolkit.Energy

/-- A sum of squares is nonnegative. -/
theorem sum_sq_nonneg (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ ∑ x ∈ s, f x ^ 2 := by
  apply Finset.sum_nonneg
  intro x _
  positivity

theorem other_fact (n : ℕ) : n ≤ n + 1 := by
  omega

end GoldbachCircleToolkit.Energy
"""

USES_ENERGY = """import GoldbachCircleToolkit.EnergyKit

namespace GoldbachCircleToolkit.UsesEnergy

theorem via (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ ∑ x ∈ s, f x ^ 2 := Energy.sum_sq_nonneg s f

end GoldbachCircleToolkit.UsesEnergy
"""

WEIGHTED_KIT = """import Mathlib
import GoldbachCircleToolkit.UsesEnergyKit

namespace GoldbachCircleToolkit.Weighted

/-- A weighted sum of squares with nonnegative weights is nonnegative. -/
theorem weighted_sum_sq_nonneg (s : Finset ℕ) (w f : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ ∑ x ∈ s, w x * f x ^ 2 := by
  apply Finset.sum_nonneg
  intro x _
  have := hw x
  positivity

end GoldbachCircleToolkit.Weighted
"""


class ReverseTests(unittest.TestCase):
    """A pull request whose new theorem generalises a main theorem: does main's follow from it?"""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        t = Path(cls.tmp.name)
        cls.base, cls.head, cls.out = t / "base", t / "head", t / "probe"
        K = "lean/GoldbachCircleToolkit/"
        files = {K + "EnergyKit.lean": ENERGY_KIT, K + "UsesEnergyKit.lean": USES_ENERGY}
        write_tree(cls.base, files)
        write_tree(cls.head, dict(files, **{K + "WeightedKit.lean": WEIGHTED_KIT}))
        cls.man = D.prepare(cls.base, cls.head, out=cls.out, reverse=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_flagged_pairs_get_reverse_tasks(self):
        W, E = "GoldbachCircleToolkit.Weighted.", "GoldbachCircleToolkit.Energy."
        self.assertEqual([t["id"] for t in self.man["tasks"]], ["T1", "R1", "R2"])
        r1, r2 = self.man["tasks"][1:]
        self.assertEqual((r1["kind"], r1["target"], r1["uses"], r1["strip_main"]),
                         ("reverse", E + "sum_sq_nonneg", W + "weighted_sum_sq_nonneg", E + "sum_sq_nonneg"))
        self.assertEqual(r1["module"], "GoldbachCircleToolkit.EnergyKit")
        self.assertEqual(r1["allowed"], [W + "weighted_sum_sq_nonneg"])
        self.assertEqual(r1["main_proof_lines"], 4)
        self.assertGreaterEqual(r1["score"], D.L.DUP_FLAG)
        # the second flagged pair: main's importer restates the theorem
        self.assertEqual((r2["target"], r2["module"]), ("GoldbachCircleToolkit.UsesEnergy.via",
                                                        "GoldbachCircleToolkit.UsesEnergyKit"))
        self.assertLessEqual(r2["score"], r1["score"])
        task = (self.out / "tasks" / "R1.md").read_text(encoding="utf-8")
        self.assertIn("The proof must use `" + W + "weighted_sum_sq_nonneg`", task)
        self.assertIn("main's own proof of the theorem is replaced by `sorry`", task)
        self.assertIn("Write `probe_R1` with main's statement", task)
        brief = (self.out / "BRIEF.md").read_text(encoding="utf-8")
        self.assertIn("For each task (T1) try", brief)
        self.assertIn("Reverse tasks (R1, R2) ask the other way round", brief)
        self.assertIn("the reverse task is that try", brief)
        plain = D.prepare(self.base, self.head, out=Path(self.tmp.name) / "plain")
        self.assertEqual([t["id"] for t in plain["tasks"]], ["T1"])
        plain_brief = (Path(self.tmp.name) / "plain" / "BRIEF.md").read_text(encoding="utf-8")
        self.assertNotIn("Reverse tasks", plain_brief)
        self.assertNotIn("the reverse task is that try", plain_brief)

    def test_no_reverse_task_when_the_pull_requests_proof_cites_mains_theorem(self):
        K = "lean/GoldbachCircleToolkit/"
        double = ("import GoldbachCircleToolkit.EnergyKit\n\nnamespace GoldbachCircleToolkit.Double\n\n"
                  "/-- Twice a sum of squares is nonnegative. -/\n"
                  "theorem two_sum_sq_nonneg (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ 2 * ∑ x ∈ s, f x ^ 2 := by\n"
                  "  have := Energy.sum_sq_nonneg s f\n  positivity\n\nend GoldbachCircleToolkit.Double\n")
        head = Path(self.tmp.name) / "head-c"
        shutil.copytree(self.head, head)
        write_tree(head, {K + "DoubleKit.lean": double})
        out = Path(self.tmp.name) / "probe-c"
        man = D.prepare(self.base, head, [K + "DoubleKit.lean"], out=out, reverse=True)
        pairs = [(t["target"], t["uses"]) for t in man["tasks"] if t.get("kind") == "reverse"]
        self.assertNotIn(("GoldbachCircleToolkit.Energy.sum_sq_nonneg", "GoldbachCircleToolkit.Double.two_sum_sq_nonneg"),
                         pairs)
        self.assertEqual(man["reverse_circular"], [["GoldbachCircleToolkit.Energy.sum_sq_nonneg",
                                                    "GoldbachCircleToolkit.Double.two_sum_sq_nonneg"]])
        md = D.render_markdown({"rows": [], "reverse_circular": man["reverse_circular"]})
        self.assertIn("so deriving it would be circular): `sum_sq_nonneg` from `two_sum_sq_nonneg`.", md)

    def _build(self, out, sb, **kw):
        lake = Path(self.tmp.name) / "lake"
        lake.mkdir(exist_ok=True)
        cfg = {"lean": "lean", "prefix": str(lake), "lean_project": str(lake), "mathlib_path": "", "sandbox": "x"}
        real = D.LeanEnv.configure, D.LeanEnv.sandbox
        D.LeanEnv.configure = classmethod(lambda cls, *a, **k: dict(cfg))
        D.LeanEnv.sandbox = lambda self, work, extra_reads=(): sb
        try:
            return D.build(out, lake, log=lambda s: None, jobs=2, **kw)
        finally:
            D.LeanEnv.configure, D.LeanEnv.sandbox = real

    def test_the_build_strips_mains_theorem_only(self):
        out = Path(self.tmp.name) / "probe-b"
        shutil.copytree(self.out, out)
        sb = FakeSandbox()
        man = self._build(out, sb, tasks=["R1"])
        r1 = man["tasks"][1]
        self.assertEqual(r1["variant"], "GoldbachCircleToolkit.Weighted.weighted_sum_sq_nonneg"
                                        " -GoldbachCircleToolkit.Energy.sum_sq_nonneg")
        v = Path(r1["build"])
        src = v / "src" / "lean" / "GoldbachCircleToolkit"
        energy = (src / "EnergyKit.lean").read_text(encoding="utf-8")
        self.assertIn("0 ≤ ∑ x ∈ s, f x ^ 2 := sorry", energy)
        self.assertIn("theorem other_fact (n : ℕ) : n ≤ n + 1 := by\n  omega", energy)
        self.assertIn("apply Finset.sum_nonneg", (src / "WeightedKit.lean").read_text(encoding="utf-8"))
        # main's importer is compiled again, from main's source: Lean records a theorem's axioms
        # when its module is compiled, so a copy compiled against main's proof would hide the sorry
        self.assertEqual((src / "UsesEnergyKit.lean").read_text(encoding="utf-8"), USES_ENERGY)
        calls = sb.calls[sb.calls.index("UsesEnergyKit") + 1:]  # after main's own kits
        self.assertEqual(calls, ["EnergyKit", "UsesEnergyKit", "WeightedKit"])
        for m in ("EnergyKit", "UsesEnergyKit"):
            main_olean = out / "build" / "main" / "GoldbachCircleToolkit" / f"{m}.olean"
            self.assertTrue(main_olean.is_file())  # main's own copies are untouched
            self.assertFalse(os.path.samefile(main_olean, v / "GoldbachCircleToolkit" / f"{m}.olean"))
        # R2's theorem sits in the importer, which nothing on main imports: only it is compiled again
        sb2 = FakeSandbox()
        man = self._build(out, sb2, tasks=["R2"])
        self.assertEqual(sb2.calls, ["UsesEnergyKit", "WeightedKit"])  # main's kits came from this probe's store
        v2 = Path(man["tasks"][2]["build"])
        self.assertNotEqual(v2, v)
        uses = (v2 / "src" / "lean" / "GoldbachCircleToolkit" / "UsesEnergyKit.lean").read_text(encoding="utf-8")
        self.assertIn("f x ^ 2 := sorry", uses)
        self.assertEqual(man["tasks"][1]["build"], str(v))  # R1's build is kept

    def test_kits_from_an_earlier_build_that_import_the_stripped_module_are_compiled_again(self):
        # the pull request's kit imports only Mathlib, so R1 alone never needs `UsesEnergyKit`;
        # but T1 (built first) shortlists `via`, which leaves main's `UsesEnergyKit` in
        # build/main, compiled against main's real proof, and every variant links build/main
        K = "lean/GoldbachCircleToolkit/"
        head = Path(self.tmp.name) / "head-s"
        shutil.copytree(self.head, head)
        write_tree(head, {K + "WeightedKit.lean": WEIGHTED_KIT.replace("import GoldbachCircleToolkit.UsesEnergyKit\n", "")})
        out = Path(self.tmp.name) / "probe-s"
        man = D.prepare(self.base, head, out=out, reverse=True)
        r1 = next(t for t in man["tasks"] if t["id"] == "R1")
        self.assertEqual(r1["target"], "GoldbachCircleToolkit.Energy.sum_sq_nonneg")
        self.assertIn("GoldbachCircleToolkit.UsesEnergyKit", {c["module"] for c in man["tasks"][0]["shortlist"]})
        self._build(out, FakeSandbox(), tasks=["T1"])
        main_dir = out / "build" / "main" / "GoldbachCircleToolkit"
        self.assertTrue((main_dir / "UsesEnergyKit.olean").is_file())
        sb = FakeSandbox()
        man = self._build(out, sb, tasks=["R1"])
        self.assertEqual(sorted(sb.calls), ["EnergyKit", "UsesEnergyKit", "WeightedKit"])
        self.assertLess(sb.calls.index("EnergyKit"), sb.calls.index("UsesEnergyKit"))
        v = Path(next(t for t in man["tasks"] if t["id"] == "R1")["build"])
        self.assertFalse(os.path.samefile(main_dir / "UsesEnergyKit.olean", v / "GoldbachCircleToolkit" / "UsesEnergyKit.olean"))

    def test_a_theorem_that_cannot_be_stripped_is_not_checked(self):
        out = Path(self.tmp.name) / "probe-x"
        shutil.copytree(self.out, out)
        man = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
        man["tasks"][1]["strip_main"] = "GoldbachCircleToolkit.Energy.gone"
        (out / "manifest.json").write_text(json.dumps(man), encoding="utf-8")
        sb = FakeSandbox()
        man = self._build(out, sb, tasks=["R1"])
        (key, v), = man["variants"].items()
        self.assertIn("could not replace main's proof of GoldbachCircleToolkit.Energy.gone", v["errors"]["GoldbachCircleToolkit.EnergyKit"])
        self.assertNotIn("WeightedKit", sb.calls)
        f = out / "work" / "R1.lean"
        f.write_text("theorem probe_R1 : True := trivial\n", encoding="utf-8")
        res = D.run_attempt(out, "R1", f, man=man)
        self.assertTrue(res["status"].startswith("not checked: main's `GoldbachCircleToolkit.EnergyKit` did not build"))

    def test_verify_requires_the_pull_requests_theorem(self):
        W = "GoldbachCircleToolkit.Weighted.weighted_sum_sq_nonneg"
        out = Path(self.tmp.name) / "probe-v"
        shutil.copytree(self.out, out)
        man = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
        man["lean"] = {}
        rows = {}
        for case, used, status in (("uses", [W, "GoldbachCircleToolkit.Energy.other_fact"], "ok"),
                                   ("ignores", ["GoldbachCircleToolkit.Energy.other_fact"], "ok"),
                                   ("cheats", None, "uses main's own theorem, or a pull request theorem the task "
                                                    "forbids (sorryAx)")):
            man["tasks"][1]["build"] = str(out)
            (out / "proofs" / "R1.lean").write_text(
                "import GoldbachCircleToolkit.WeightedKit\n\ntheorem probe_R1 : True := by\n  trivial\n", encoding="utf-8")
            real = D.run_attempt
            D.run_attempt = lambda *a, **k: {"status": status, "used": used, "type_consts": [],
                                             "errors": [], "static": []}
            try:
                rep = D.verify(out, man=man)
            finally:
                D.run_attempt = real
            rows[case] = next(r for r in rep["rows"] if r["task"] == "R1")
        self.assertEqual(rows["uses"]["result"], "follows from the pull request's theorem")
        self.assertEqual(rows["ignores"]["result"], "rejected: the proof does not use the pull request's theorem")
        self.assertTrue(rows["cheats"]["result"].startswith("rejected: uses main's own theorem"))
        md = D.render_markdown({**rep, "rows": [rows["uses"], rows["ignores"]]})
        self.assertNotIn("| task | theorem |", md)  # no forward rows: no forward table
        self.assertIn("Reverse tasks: does main's flagged theorem follow from the pull request's?", md)
        self.assertIn("| R1 | `sum_sq_nonneg` | `weighted_sum_sq_nonneg` |", md)
        self.assertIn("| 2 (4) |", md)
        self.assertIn("<details><summary>R1 `sum_sq_nonneg`: proof</summary>", md)
        self.assertEqual(D.classify_run({"errors": [], "rc": 0, "axioms": ["sorryAx"]}, True, reverse=True),
                         "uses main's own theorem, or a pull request theorem the task forbids (sorryAx)")


if __name__ == "__main__":
    unittest.main()
