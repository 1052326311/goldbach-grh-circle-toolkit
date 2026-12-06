# Class-mass-preserving perturbations

Prepared by ZanyDReam with OpenAI Codex (GPT-6 family). Apache-2.0. The Lean module uses Mathlib. Class averaging and two-point exchanges are elementary. The accompanying research note combines random Fourier peaks, clipping, class projection and a sampling bound on the same centers. No literature priority is claimed.

- Model: OpenAI GPT-6.2-sol
- Harness: OpenAI Codex
- Review scope: machine compilation, axiom auditing, and Lean kernel replay cover the finite Lean code. The arithmetic certificate checks the binary gate calculation. An independent human line-by-line review has not been recorded.

For a finite set with nonnegative weights, use `sum_centeredClip_eq_zero` and `abs_centeredClip_le` to clip a relative perturbation and remove its weighted mean on each class. The corrected relative coefficients have zero class mass and absolute value at most twice the clipping radius. The input for a single class is a positive total weight.

`exists_centeredClip_weights` assembles the correction across all classes. With positive base weights and a clipping radius below one half, the new weights stay positive, preserve every class sum, and obey the stated pointwise perturbation bound.

Use `exists_exchange` when two distinct points in one class have positive weights. Moving a small amount from one to the other keeps the weights positive and preserves every class total. The theorem gives the change against every complex-valued response, simultaneously, in terms of the difference between the two responses. Interchanging the points gives the opposite change. The [Lean example](../../lean/Examples/ClassMassPerturbationsDemo.lean) exhibits a nonzero quarter-turn Fourier response from two initially cancelling prime frequencies. See the [implementation](../../lean/GoldbachCircleToolkit/ClassMassPerturbations.lean).

The [research note](../attempts/2026-12-05-class-mass-perturbations.md) gives the asymptotic obstruction with general frequency support and gate, and a binary digit example on the prime support. Its research verifier checks the end-to-end theorems separately from the core toolkit.

The matrix Chernoff result is due to Joel A. Tropp. The Lean proof used here is the existing real-matrix theorem `Matrix.matrix_chernoff_lambdaMax_ge` from Google DeepMind's PaperLib. PaperLib is copyright 2026 Google LLC and licensed under Apache-2.0. The research build uses the pinned upstream source and its TauCeti dependency. The contribution in this submission is the class-mass obstruction and its formalization, including the realification, scalar specialization of the tail, and their integration into the probability budget. [Tropp, Corollary 5.2](https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf) · [PaperLib theorem](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/Concentration/MatrixChernoff.lean) · [PaperLib license](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/LICENSE) · [TauCeti dependency](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
