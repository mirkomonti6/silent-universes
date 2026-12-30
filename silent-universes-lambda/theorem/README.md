# The theorem in Lean 4

Lean 4.37.1 with Mathlib. The statements to read are in `Mm/Smooth.lean` (definitions and the main theorem) and `Mm/Zero.lean` (one zero eigenvalue, vacuum, Λ ≤ 0). No `sorry`, no `native_decide`, no axioms beyond the three standard ones.

## What is proved

`SilentDust A U μ Λ` says: `A 0, A 1, A 2` are smooth and positive on the open set `U ⊂ ℝ⁴`, and the metric `-dt² + Σ A_a² dx_a²` satisfies `R_0bab = 0` (`a ≠ b`), `R_00 = μ/2 - Λ`, `R_aa = μ/2 + Λ`. The density `μ` is any function, zero included. `TypeI A p`: the three numbers `A_a''/A_a` are distinct at `p`. `NoGradient A p`: at `p` the expansion rates and the tides have no spatial gradient, and `∂_a A_b = 0` for `a ≠ b`.

| Theorem | Content (any Λ, any density, at a point of type I) |
|---|---|
| `SilentDust.no_gradient` | three non-zero expansion rates: no gradient |
| `SilentDust.zero_case` | one rate vanishes on an open set: Λ = w², `A_b'' = -w A_b'`, `A_c'' = w A_c'` |
| `SilentDust.zero_pos`, `vacuum_zero` | in that case Λ > 0, and `μ` is not identically zero |
| `SilentDust.alternative` | either no gradient, or arbitrarily near one rate vanishes on an open set |
| `SilentDust.nonpositive` | Λ ≤ 0: no gradient (for Λ = 0, the conjecture of 1997) |
| `SilentDust.vacuum` | μ = 0, any Λ: no gradient |

## What is not proved here

1. That a silent universe of type I has coordinates in which the metric is diagonal (by hand in the paper, Step 1).
2. That the expressions called `R_0bab`, `R_00`, `R_aa` in `Smooth.lean` are the curvature of the metric. They are definitions; `check_curvature.py` (sympy) compares them with the curvature computed from the metric. The same program checks that the two inhomogeneous metrics satisfy the hypotheses.
3. The passage from `NoGradient` on an open set to the Bianchi I form, and from `zero_case` to the explicit metrics (elementary, by hand). That the explicit metrics solve the field equations is in `../lean/`.

## Files

| Files in `Mm/` | Content |
|---|---|
| `Kron`, `Hom`, `Jet` | verified test for large polynomial identities: evaluation at one large integer point |
| `F`, `Chain*`, `Rows*`, `Tower`, `Setup` | the polynomials `F0..F4` and why they vanish when there is a gradient |
| `Alg`, `Curve*` | everything depends on one parameter: no gradient |
| `ZeroL*` | the same when Λ = 0: the state moves by flow and scaling; the identity of `../../silent-universes/check/certB.pkl`, its analogue in vacuum, and Kasner states |
| `ConstG` | `G` constant |
| `Slices`, `Cert*`, `Loc*`, `Glob`, `Place`, `GenG` | `G` transcendental: limit points modulo 32003 and their neighbourhoods |
| `Main`, `Fun`, `Smooth`, `Zero` | from fields to rings without nilpotents, to smooth functions, to the metric |
| `Axioms` | prints the axioms used |

The files with large certificates (`F`, `Curve*`, `Cert*`, `Loc*`, `ZeroLCert` and others) were written by programs. Those programs are not included, because they do not run outside the machine where they were written. They need not be trusted: Lean checks the result.

## Build

```bash
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

The second command takes about 10 minutes on 4 cores and up to about 3 GB of memory per file. The axioms are printed when `Mm.Axioms` is compiled.
