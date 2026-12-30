# Silent universes of Petrov type I: uniqueness proofs

**Read the papers (PDF):**

- [Silent universes with Λ = 0: they are spatially homogeneous](silent-universes-lambda-zero.pdf)
- [Silent universes with Λ ≠ 0: the Van den Bergh–Wylleman solutions are the only inhomogeneous ones](silent-universes-lambda-nonzero.pdf)

A *silent universe* is a space-time filled with irrotational dust whose magnetic Weyl tensor vanishes, so no signal passes from one dust particle to the next. In 1997 van Elst, Uggla, Lesame, Ellis and Maartens, and independently Sopuerta, conjectured that with Λ = 0 and three distinct tidal eigenvalues (Petrov type I) the only silent universes are those of Bianchi type I. In 2004 Van den Bergh and Wylleman found inhomogeneous ones with Λ > 0, and asked whether there are others.

| Paper | Result |
|---|---|
| [Λ = 0](silent-universes-lambda-zero.pdf) | With non-zero density, a silent universe of type I is locally of Bianchi type I: the conjecture of 1997. (The vacuum case is a theorem of Mars, 1999.) |
| [Λ ≠ 0](silent-universes-lambda-nonzero.pdf) | The only inhomogeneous ones are the two families of Van den Bergh and Wylleman. With Λ < 0, or in vacuum, there are none. |

**Status.** The proofs, the programs and the text were made with Claude, an AI model by Anthropic. **No human expert has reviewed them yet.** We found no earlier published proof of the two results, but the search was not exhaustive and we claim no priority. Corrections are welcome: please open an issue.

## What is proved, and how

| Part of the argument | How it is established |
|---|---|
| A silent universe of type I has coordinates in which the metric is diagonal | **By hand** ([Λ = 0 paper](silent-universes-lambda-zero.pdf), Step 1) |
| A smooth diagonal metric that solves the equations has no spatial gradient at a point of type I, for any density, if Λ ≤ 0 or in vacuum. For any Λ this holds where the three expansion rates are non-zero | **Lean 4** ([`theorem/`](silent-universes-lambda/theorem/README.md)) |
| If one expansion rate vanishes on an open set of type I, then Λ > 0 and the time dependence is that of the known families | **Lean 4** (same project) |
| The formulas called curvature in the Lean files are the curvature of the metric | **Exact computation** (`check_curvature.py`) |
| No gradient implies Bianchi I; integration to the two explicit families | **By hand**, elementary |
| The two families solve the field equations | **Lean 4** (`silent-universes-lambda/lean/metric_*.lean`) |
| The two families are silent | **Exact computation** |

So neither theorem, as a whole, is a Lean theorem: Lean starts from the diagonal metric.

For Λ = 0 there is also a **first, independent proof** of the algebraic part. It uses exact computer algebra (Singular and FLINT) and a multiplicity argument by hand. It is not in Lean; only its certificate for small sets of states is.

**Where to look first.** The steps by hand, and the definition `SilentDust` in [`Smooth.lean`](silent-universes-lambda/theorem/Mm/Smooth.lean), which says what Lean takes as hypotheses.

## How to repeat the checks

Tested on Linux with Python 3.13, `python-flint` 0.9.0, `sympy` 1.14.0, Singular 4.3.2 and Lean 4.37.1. Times are for 4 cores.

```bash
sudo apt-get install singular          # Debian or Ubuntu
python3 -m venv venv && . venv/bin/activate
pip install -r requirements.txt
```

| Check | Command | Time |
|---|---|---|
| Curvature formulas, and the hypotheses are not empty | `python3 silent-universes-lambda/theorem/check_curvature.py` | seconds |
| Programs for Λ = 0 | `silent-universes/check/run_all.sh` | 3 minutes |
| Same, with the Gröbner basis over ℚ | `silent-universes/check/run_all.sh --full` | 30 minutes more |
| Programs for Λ ≠ 0 (older proof, independent confirmation) | `silent-universes-lambda/check/run_all.sh` | 2 minutes |
| Seven Lean files without libraries | `lean FILE.lean`, for the files in the two `lean/` folders | 30 seconds in all |
| **The theorem in Lean** | `lake exe cache get && LEAN_NUM_THREADS=2 lake build`, in `silent-universes-lambda/theorem` | 9 minutes, after Mathlib |

Lean is installed with [elan](https://github.com/leanprover/elan); the project fixes the version. `lake exe cache get` downloads the compiled Mathlib (several GB).

## What was run for this release

On 30 December 2026, from a clean copy of this folder:

- `check_curvature.py`: 12 checks passed.
- `silent-universes/check/run_all.sh --full` and `silent-universes-lambda/check/run_all.sh`: all checks passed. The recorded results are in the two `output/` folders.
- `second_reader/`: all three programs, with the recorded results reproduced.
- The seven Lean files without libraries: accepted, with Lean's three standard axioms.
- The Lean project: 87 modules out of 87 built from scratch, no errors, no `sorry`. The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Not repeated, or done differently:**

- Mathlib was compiled from source (v4.37.1, only the modules needed), because the machine could not reach the cache server. So `lake exe cache get` itself was not tested.
- The second way to the length 25 in the Λ = 0 paper (reconstruction from 500 primes) was not repeated, and its programs are not included.
- The steps by hand were reread by AI only.

## Licence and citation

Papers: CC BY 4.0. Code: Apache 2.0. See [LICENSE.md](LICENSE.md). To cite, use [CITATION.cff](CITATION.cff).
