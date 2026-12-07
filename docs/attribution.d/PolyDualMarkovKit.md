# PolyDualMarkovKit

- Author and copyright holder: tsui (@runfengtsui).
- License: Apache-2.0; see [LICENSE](../../LICENSE).
- Source: independent Lean formalization, extracted and generalized from a verified task solution on the
  `goldbach-proofs` research desk (the underlying statement is already ruled `ACCEPTED` by the
  authoritative Lean pipeline; only the reusable, task-independent lemmas are reproduced here).
- Background references: N. Bourbaki, *Algebra II*, Ch. 4-7 (Lagrange interpolation and its duality);
  J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC (2003), Ch. 2 (the
  extremal property `|P'(0)| ≤ K^2 sup |P|` for `P` vanishing at `0`). The Lean development is
  independently derived; these references are classical mathematical background.
- Key results: 节点对偶性 `P'(0) = ∑ c_j P(x_j)`（`K+1` 个互异实节点，`deg P ≤ K`），以及 Chebyshev
  极值多项式的精确常数可达性：`∃ Q, deg Q ≤ K ∧ Q(0) = 0 ∧ |Q| ≤ E on [0,1] ∧ |Q'(0)| = K^2 E`.
- Module: [PolyDualMarkovKit.lean](../../lean/GoldbachCircleToolkit/PolyDualMarkovKit.lean).
- Example: [PolyDualMarkovKitDemo.lean](../../lean/Examples/PolyDualMarkovKitDemo.lean).
- Upstream reuse: the module imports `GoldbachCircleToolkit.ChebyshevOperatorKit` for the sup-norm
  bound `abs_chebyshevT_eval_le_one`, written by Flatseafly (@Flatseafly) and LiLiuSpectralResearch.

## Model and tooling provenance

生成模型: DeepSeek-V4.1-Flash（原始形式化、模块化与文档）
Harness: WorkBuddy (codebuddy harness; 网页端未公开具体客户端构建版本号)
Validation toolchain: Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Review scope:
1. The two theorems were originally proved as part of a task solution accepted by the authoritative
   Lean pipeline of `goldbach-proofs` (submission `4f8704d6`), then rewritten here into a
   task-independent module with a sibling-kit import replacing the local Chebyshev bound.
2. Local checks performed in this pass: `lake env lean -j 1` on the module, the demo, and the imported
   `ChebyshevOperatorKit`, all with zero errors and zero `sorry`; declarations audited for the standard
   three axioms only.
3. Independent human line-by-line proof review has not yet been performed (AI/automated audits are not
   claimed as human mathematical proof review).
