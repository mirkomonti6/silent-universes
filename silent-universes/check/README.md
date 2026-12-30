# Programs for the first proof (Λ = 0)

They need Python with `python-flint` and `sympy`, and Singular. `./run_all.sh` runs everything except `affQ.sing`; `./run_all.sh --full` includes it. Results go to `output/`, which contains those of the last run.

| File | What it does |
|---|---|
| `verifica.py` | evolution equations, tower and determinants, with FLINT (the other programs load it) |
| `sil.py` | the same equations and tower, written independently with sympy |
| `n9.py`, `n10.py`, `esJ.py` | coordinates B, G; the 12 generators, stored in `JA_new.txt` |
| `check_inputs.py` | the two towers are equal up to n = 6; `JA_new.txt` and `f21_aff.txt` are what the programs compute |
| `fix.py` | fixed points of the flow up to scale (Step 5) |
| `check_certificate.py` | **the identity of Step 5**: rebuilds the minors from the equations and multiplies out the certificate `certB.pkl` |
| `hB.py`, `esattoB.py` | how the generators `GB.pkl` were written and the certificate found |
| `taglio2.py`, `puntoQ2.py` | the 18 cases of the table in Step 6, written to `charts/` for Singular; the point b = q = c = 0 |
| `affQ.sing` | length 25 of the generic chart, directly over ℚ (input `f21_aff.txt`) |
| `eSmat.py`, `eSgrid.py` | rank of the 120 × 46 matrix on the 165 × 159 grid |

The paper mentions a second way to obtain the length 25, by reconstruction from 500 primes. Its programs and data (over 100 MB) are not included, and it was not repeated for this release.

The `.pkl` files are Python pickles. Loading a pickle can run code, so load them only if you trust this copy. `certB.pkl` maps the number of a generator to {exponents of (H, b, q, c, v, m): (numerator, denominator)}.

`../lean/` has two Lean files: with the formulas of the paper for B′ and G′, the evolution of c and v is the right one.
