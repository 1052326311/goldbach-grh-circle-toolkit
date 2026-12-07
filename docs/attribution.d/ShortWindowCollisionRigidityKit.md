# Short-window collision rigidity for cubic and quartic polynomials

Two purely numerical rigidity phenomena on a short interval `[N, N + L]`.

## Cubic windows: a large linear defect cannot survive

Let `P = a X^3 + b X^2 + c X + d` with `a != 0`, let `N >= 1` and `0 <= L <= N` with
`2 |b| + |c| <= N`.  If `x, y : Fin 3 -> Z` both take values in `[N, N + L]` and
`sum i, P.eval (x i) = sum i, P.eval (y i)`, then

```
|sum i, x i - sum i, y i| <= 8 L^2 / N,
```

equivalently `|N * (sum i, x i - sum i, y i)| <= 8 L^2`.  The statement is written in the
multiplication shape because integer division is truncated and unsuitable for linear
arithmetic.  Substituting `u = x - N`, `v = y - N` and expanding gives

```
P(N + u) = P(N) + D u + E u^2 + a u^3,   D = 3 a N^2 + 2 b N + c,  E = 3 a N + b,
```

so with `h_j = sum u^j - sum v^j` the collision is `D h_1 + E h_2 + a h_3 = 0`.  The size
condition gives `|D| >= 2 |a| N^2` and `|E| <= 4 |a| N`, while `|h_j| <= 3 L^j`, hence
`|h_1| <= 15 L^2 / (2 N)`.  The proof actually yields the constant `15 / 2`; the recorded
bound `8` is the round version stated in the header.

## Quartic windows: the first two power sums are rigid

With `N >= 1`, `0 <= L` and `100 L^3 <= N`, a collision `sum i, (x i)^4 = sum i, (y i)^4`
inside `[N, N + L]` forces

```
sum i, x i = sum i, y i    and    sum i, (x i)^2 = sum i, (y i)^2.
```

Expanding the fourth powers gives `4 N^3 h_1 + 6 N^2 h_2 + 4 N h_3 + h_4 = 0`.  The
window condition bounds `|h_1| < 1` and then `|h_2| < 1`; since both are integers the
rigidity steps `h_1 = 0` and `h_2 = 0` are exact rather than approximate.  This is the
source of the module's stiffness.

## What is deliberately not formalised

The fully rigid conclusion — that the two triples are a permutation of one another — is
**not** proved here.  Reaching it needs the Newton identities to convert `h_1 = h_2 = 0`
into `e_3 (u) = e_3 (v)`, then a root-matching argument for `T^3 - e_1 T^2 + e_2 T - e_3`.
The module stops honestly at the two power sums.

## Why it is reusable

Both statements are about integer polynomials and short windows only; they never mention
Goldbach, the circle method or any task-specific object.  They give the structural input
used when a support set is confined to a short interval high up in `[1, M]`, a case that
appears whenever a large-defect count is split by window.

The mathematical statements were derived in the joint DeepSeek research session working
the `goldbach.tech` desk together with the external advisor used there, and formalised
here from scratch with `linear_combination` for the polynomial expansion and
`Int.abs_lt_one_iff` for the two integer rigidity steps.  Apache-2.0.
Prepared using DeepSeek.