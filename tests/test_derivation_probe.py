"""Tests for derivation_probe.py (standard library only; no Lean is run)."""
import json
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
        src_of = {"N.a": src, "N.b": src, "N.c": src, "M.d": other}
        self.assertEqual(D.direct_deps(src, "N.c", list(src_of)), ["N.b"])
        self.assertEqual(D.deps_closure("N.c", src_of), ["N.a", "N.b"])
        self.assertEqual(D.deps_closure("M.d", src_of), ["N.a", "N.b", "N.c"])  # across files
        self.assertEqual(D.deps_closure("N.a", src_of), [])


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

    def test_main_theorems_are_classified_by_origin(self):
        G = "GoldbachCircleToolkit"
        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            for root, mod, src in ((base, "A", "import Mathlib\n"), (base, "C", "import Mathlib\n"),
                                   (base, "D", "import Mathlib\n"),
                                   (head, "New", f"import Mathlib\nimport {G}.C\n")):
                f = root / "lean" / G / f"{mod}.lean"
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(src, encoding="utf-8")
            task = {"shortlist": [{"name": "K.A.thm_a", "module": f"{G}.A", "concept": [3, 0.4]}]}
            man = {"pr_theorems": {"N.mine": f"{G}.New"}, "pr_modules": [f"{G}.New"],
                   "base": str(base), "head": str(head)}
            names = {"thm_a": [("K.A.thm_a", f"{G}.A")], "thm_b": [("K.A.thm_b", f"{G}.A")],
                     "thm_c": [("K.C.thm_c", f"{G}.C")], "thm_d": [("K.D.thm_d", f"{G}.D")],
                     "mine": [("N.mine", f"{G}.New")]}
            text = (f"import {G}.New\nimport {G}.A\n\ntheorem probe_T1 : True := by\n  have := A.thm_a\n"
                    "  have := K.A.thm_b\n  have := thm_d\n  exact thm_c mine -- thm_x\n")
            # thm_c is visible through the pull request's module; D is not imported at all
            self.assertEqual(D.visible_main_modules(text, man), {f"{G}.A", f"{G}.C"})
            got = dict(D.main_theorems_used(text, task, man, names))
        self.assertEqual(got, {"K.A.thm_a": "shortlist: concept 3", "K.A.thm_b": "same kit as a shortlisted theorem",
                               "K.C.thm_c": "elsewhere on main"})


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
    def __init__(self, fail=()):
        self.fail, self.calls = set(fail), []

    def run(self, cmd, cwd, extra_env=None, timeout=0):
        src = Path(cmd[-1]).stem
        self.calls.append(src)
        out = Path(cmd[cmd.index("-o") + 1])
        if src in self.fail:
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


if __name__ == "__main__":
    unittest.main()
