# A Fourier large-value obstruction with prescribed class totals

The construction applies to positive weights on an arbitrary support of integer frequencies, with an arbitrary partition of bounded size. It produces one vector of positive, boundedly perturbed weights, with all class totals preserved exactly, that gives many large values on a prescribed frequency gate. The [core Lean module](../../lean/GoldbachCircleToolkit/ClassMassPerturbations.lean) verifies the simultaneous class correction and an exact class-preserving exchange for complex tests.

The [end-to-end Lean theorems](class-mass-perturbations/ClassMassUnconditional.lean) use the proved matrix tail. The general result holds for all sufficiently large \(n\), with one perturbation bound for every eligible partition. The prime half-layer result constructs the binary gate and uses the logarithmically weighted prime support and the exact half-layer threshold. It allows any measurable exclusion family of total measure \(o(n^{-1/6})\).

## Theorem

On the circle with normalized measure \(\mu\), write \(e(t)=\exp(2\pi i t)\). Take \(H=1+\log n\), a support \(P_n\subset\{1,\ldots,n\}\), and base weights \(0<\ell_p\le H\) with total \(W\asymp n\). Fix \(0\le\alpha<1\) and \(1+\alpha<\tau<2\), and let \(T^2\asymp n^\tau H^4\). Let \(G\) be a frequency gate of measure \(g\gg n^{-\alpha}\) and suppose its normalized measure changes by \(o(1)\) in total variation under translations of size at most \(10^{-3}/n\), uniformly in the translation. An additional measurable excluded set \(E\) may have \(\mu(E\cap G)=o(g)\).

Fix \(K>0\) and \(0<\epsilon<1-\alpha\). For each sufficiently large \(n\), take any partition of the support into \(d\le n^{1-\alpha-\epsilon}\) nonempty classes, specified before choosing the new weights. There are positive weights \(w_p\) with \(\lvert w_p-\ell_p\rvert\le C\) that preserve every class total exactly and satisfy

\[
 \mu\left\{t\in G\setminus E:
  1.1T<\left|\sum_{p\in P_n}w_p e(pt)\right|<1.3T\right\}
 > K\frac{n}{T^2H^2}.
\]

The constant \(C\) may depend on \(K\), the fixed exponents and the comparison constants in the hypotheses. The same weights are used at all frequencies. The result concerns estimates uniform over allowed perturbations of the base coefficients.

## Proof

**Create peaks.** Set \(S(t)=\sum_p\ell_p e(pt)\), \(\delta=10^{-3}\), \(c=2(K+1)/\delta\), \(M=\lceil c n^2/(T^2H^2)\rceil\) and \(a=1.2T/W\). Take independent centers \(t_i\) uniform on \(G\) and independent random signs \(\sigma_i\). Let

\[
 \xi_p=2a\sum_{i=1}^M\sigma_i\cos(2\pi p t_i),\qquad
 S_{\rm raw}(t)=\sum_p\ell_p(1+\xi_p)e(pt).
\]

At \(t_i+u\), for \(|u|\le\delta/n\), the specified term in this expansion is \(a\sigma_iS(u)\), whose modulus differs from \(1.2T\) by at most \(1.2(2\pi\delta)T<.008T\). Denote the remaining terms by \(N_i(u)\). Write \(\langle f\rangle\) for the average over \(i\) and uniform \(u\) in this interval. Parseval gives \(\int|S|^2\le HW\). For fixed \(y\) and any nonzero integer \(b\), the expectation of \(|S(bt+y)|^2\) for uniform \(t\) on \(G\) is at most \(HW/g\), by bounding the restricted integral by the full-circle integral. Expand the cosines. For the two terms from each other center, bound the squared modulus of the sum by twice the sum of squares. Independent signs cancel terms across centers and against the base polynomial. Taking the expectation over the remaining centers gives

\[
 \mathbb E\langle |N_i(u)|^2/T^2\rangle
 \ll \frac{HW}{gT^2}+\frac{MH}{gW}=o(1).
\]

For an individual center, the probability of being within \(2\delta/n\) of another center is \(O(M/(ng))=o(1)\). The expected proportion of offsets that fail \(t_i+u\in G\setminus E\) is also \(o(1)\), by translation stability and the hypothesis on \(E\).

**Bound the sampling operator before choosing the correction.** Use the squared norm \(\|z\|_\ell^2=\sum_p\ell_p|z_p|^2\). For \(v(t)=(\sqrt{\ell_p}e(-pt))_p\), set \(X_i=v(t_i)v(t_i)^*/W\). These independent matrices satisfy \(0\preceq X_i\preceq I\), and Parseval gives \(\|\sum_i\mathbb E X_i\|\le\mu_*:=MH/(gW)\le n^{-(\tau-1-\alpha)+o(1)}\). Fix \(A>2/(\tau-1-\alpha)\). The upper matrix Chernoff bound gives \(\Pr(\|\sum X_i\|\ge A)\le n(e\mu_*/A)^A=o(1)\). On the complementary event \(F\), simultaneously for every coefficient vector \(z\) and common offset \(u\),

\[
 \sum_i\left|\sum_p\ell_p z_p e(p(t_i+u))\right|^2
 \le AW\|z\|_\ell^2.
\]

Multiplying the coordinates by \(e(pu)\) is unitary. The bound therefore holds even when the correction vector depends on the sampled centers and signs. [Tropp, Matrix Chernoff, Corollary 5.2](https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf)

**Clip and restore class totals.** Clip \(\xi\) coordinatewise to \([-B/H,B/H]\), obtaining \(\xi^c\). Given the centers, the independent signs have subgaussian proxy at most \(4a^2M\ll_K H^{-2}\) at each coordinate. Integrating the resulting tail yields

\[
 \mathbb E\|\xi^c-\xi\|_\ell^2
 \ll_K WH^{-2}\exp(-c_K B^2).
\]

Let \(\Pi\) be weighted class averaging, the orthogonal projection to the class-constant vectors in the \(\ell\)-norm. Parseval bounds the expectation of the squared inner product of any \(\ell\)-unit vector with \((\cos(2\pi pt))_p\) by \(H/g\). This follows by writing cosine as the average of the two exponentials and applying the bound to each full-circle integral. Sum over an orthonormal basis of the range of \(\Pi\) and average over the independent signs. Then

\[
 \mathbb E\|\Pi\xi\|_\ell^2\le4a^2M Hd/g=o(WH^{-2}).
\]

Indeed, \(Hd/(gW)\ll Hn^{-\epsilon}\). Set \(\eta=(I-\Pi)\xi^c\) and \(w_p=\ell_p(1+\eta_p)\). The weighted class adjustments sum exactly to zero. Also \(|\eta_p|\le2B/H\), so the new weights are positive for large \(n\) and differ by at most \(2B\). Orthogonality gives

\[
 \|\eta-\xi\|_\ell^2
 =\|(I-\Pi)(\xi^c-\xi)\|_\ell^2+\|\Pi\xi\|_\ell^2.
\]

Apply the same sampling operator on \(F\) to this correction and divide by \(MT^2\). Since \(W^2/(MT^2)\asymp_K H^2\), the expected normalized sampled squared correction, multiplied by \(\mathbf1_F\), is \(O_K(\exp(-c_KB^2))+o(1)\).

**Select once.** Choose \(B\) so the last expectation is smaller than \(10^{-7}\) for large \(n\). With probability at least \(0.99-o(1)\), \(F\) holds, the normalized mean square of the correction is at most \(10^{-5}\), that of the raw noise is at most \(10^{-5}\), and the fractions of intersecting-center or excluded offsets are each at most \(1/16\). Here the intersecting-center condition removes the entire intervals of all centers within \(2\delta/n\) of another center. This is a union bound with Markov's inequality. In this realization, remove points where either error exceeds \(.03T\); each removal loses at most \(10^{-5}/.03^2\) of the offsets. More than half the offsets survive, with the desired amplitude. Their disjoint intervals give total measure at least \(\delta M/n>K n/(T^2H^2)\).

## Binary digit gate on a prime support

For primes \(p\le n\) with \(p^3>n\), take \(\ell_p=\log p\). The prime number theorem gives \(W\sim n\). Set \(L=\lfloor\tfrac12\log_2 n\rfloor\), \(T^2=2^{\lfloor L/2\rfloor}nH^4\), \(\tau=5/4\) and \(\alpha=1/6\). A gate with the required measure and translation stability can be chosen inside

\[
 \left\{t:\tfrac12 L<\sum_{r=1}^L\cos(2\pi 2^rt)<.51L\right\}.
\]

Use a fair first bit followed by independent switches of probability \(3/16\). The entropy per switch exceeds \(11/16\) bits. The twelve-bit dyadic midpoint cosine has mean strictly between \(.501\) and \(.509\). Complementing all twelve bits preserves that cosine, so each midpoint cosine depends only on the eleven switches in its window. Windows at least eleven positions apart use disjoint switches. Since every cosine lies in \([-1,1]\), the sum of the midpoint cosines has variance at most \(21b\) in a block of length \(b\). The total number of switches has variance at most \(b/4\).

By Chebyshev, for sufficiently large fixed \(b\), at least half the probability is on words with midpoint average within \(10^{-4}\) of its mean and switch ratio within \(1/1024\) of \(3/16\). For any such word the base-two negative logarithm of its probability exceeds \(1+(b-1)(11/16-3/1024)>1+(b-1)87/128\), since \(\log_2(13/3)<3\). This gives at least \(2^{(b-1)87/128}\ge 2^{2b/3}\) words when \(b\ge 53\). Replacing each complete midpoint by the actual cosine costs at most \(1/1250\) per position uniformly over the continuation. Unfinished windows at the end of the block change the normalized average by at most \(22/b\). Thus the block average lies in a fixed interior subinterval of \((.5,.51)\). Concatenate admissible blocks up to the next block boundary past digit \(L+1\), and leave the tail free. The endpoint positions lost from complete blocks cost \(O(b)\) in the cosine sum.

The resulting gate is a union of equal dyadic intervals of length \(\asymp 2^{-L}\). Its measure is \(\gg 2^{-L/3}\gg n^{-1/6}\), and translating it by \(u\) changes the normalized measure in total variation by \(O(2^L|u|)\). Two arc exclusions of total length \(o(n^{-1/6})\), for example ones with polylogarithmically many arcs of length \(n^{-1}H^{O(1)}\), fit the hypothesis on \(E\). The conclusion puts the new weighted prime sum strictly inside the amplitude range \((T,\sqrt2 T)\). The theorem uses the prescribed partition one at a time, including a specified residue-class partition of allowed size.

## Rechecking the result

The research Lean files check the following parts of the construction.

| Lean source | Checked input or step |
| :--- | :--- |
| [Fourier planting](class-mass-perturbations/ClassMassFourierPlanting.lean) | Exact signed cosine modulation, decomposition at a planted center, stability near zero and common-offset sampling. |
| [Sampling operators](class-mass-perturbations/ClassMassSampling.lean) | The normalized rank-one operator lies between zero and the identity. Continuous Parseval bounds the norm of the sum of its expectations for centers uniform on a measurable gate. |
| [Random signs](class-mass-perturbations/ClassMassRandomSigns.lean) | Independent signs give the second-moment identity and a weighted exponential estimate for the clipping error. |
| [Peak assembly](class-mass-perturbations/ClassMassPeakAssembly.lean) | Classwise Pythagoras, the integrated common-offset bound, selection by a union bound, the main peak near its center and the lower bound on window measure given the stated loss and error budgets. |
| [Scalar asymptotics](class-mass-perturbations/ClassMassAsymptotics.lean) | The scalar power envelope tends to zero when the threshold times the polynomial decay exponent exceeds one. |
| [Binary gate](class-mass-perturbations/ClassMassBinaryGate.lean) | The finite prefix weights, entropy inequality, cosine expectation and uniform control within each dyadic cell. |
| [Joint experiment](class-mass-perturbations/ClassMassExperiment.lean) and [correction budget](class-mass-perturbations/ClassMassProjectionBudget.lean) | Independent center and sign laws, shifted Parseval, integrated raw noise and the full class projection and clipping error. |
| [Geometry](class-mass-perturbations/ClassMassGateGeometry.lean) and [sampling bridge](class-mass-perturbations/ClassMassSamplingBridge.lean) | Collision and gate loss probabilities, disjoint retained arcs, and uniform sampling for the repaired coefficients. |
| [Long good blocks](class-mass-perturbations/ClassMassGoodBlocks.lean) and [gate packing](class-mass-perturbations/ClassMassGatePacking.lean) | Chebyshev and entropy extraction, concatenation, measure and uniform translation stability. |
| [Uniform budgets](class-mass-perturbations/ClassMassBudgetScales.lean) and [prime scales](class-mass-perturbations/ClassMassPrimeScales.lean) | Uniform choices of the planting and clipping parameters, exact half-layer scale and the prime mass asymptotic. |
| [Realification](class-mass-perturbations/ClassMassRealification.lean) and [matrix tail](class-mass-perturbations/ClassMassChernoffTransport.lean) | Transfer the proved real matrix Chernoff bound to the complex sampling operators. The real dimension is twice the complex dimension. This factor of two fits the same asymptotic probability budget. |

Run the following from the toolkit checkout, with the pinned Lean 4.36.0 project and its Mathlib cache available.

```text
python docs/attempts/class-mass-perturbations/check_binary_gate.py
python docs/attempts/class-mass-perturbations/build_paperlib_chernoff.py --project PATH_TO_GOLDBACH_PROOFS_LEAN --output PATH_TO_PAPERLIB_BUILD
python docs/attempts/class-mass-perturbations/verify_lean.py --project PATH_TO_GOLDBACH_PROOFS_LEAN --paperlib-build PATH_TO_PAPERLIB_BUILD
```

The build helper retrieves the pinned upstream source closure and compiles it against the same Mathlib revision. The research verifier checks the upstream tail and both end-to-end theorems against the standard axiom allowlist. To build the Mathlib-only conditional components, pass `--conditional-only` to the research verifier in place of `--paperlib-build`. The ordinary toolkit verifier covers the core module and its example. [Source and attribution](../attribution.d/ClassMassPerturbations.md)
