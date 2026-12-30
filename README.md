# Silent universes of Petrov type I: uniqueness proofs

## The papers (PDF)

| Λ = 0 | Λ ≠ 0 |
|:---:|:---:|
| [<img src="images/lambda-zero.png" width="360" alt="First page of the paper on the case Λ = 0">](silent-universes-lambda-zero.pdf) | [<img src="images/lambda-nonzero.png" width="360" alt="First page of the paper on the case Λ ≠ 0">](silent-universes-lambda-nonzero.pdf) |
| **[Silent universes with Λ = 0 are spatially homogeneous](silent-universes-lambda-zero.pdf)**, 13 pages | **[With Λ ≠ 0, the Van den Bergh–Wylleman solutions are the only inhomogeneous ones](silent-universes-lambda-nonzero.pdf)**, 13 pages |

## The question and the results

A *silent universe* is a space-time filled with irrotational dust whose magnetic Weyl tensor vanishes, so no signal passes from one dust particle to the next. In 1997 van Elst, Uggla, Lesame, Ellis and Maartens, and independently Sopuerta, conjectured that with Λ = 0 and three distinct tidal eigenvalues (Petrov type I) the only silent universes are those of Bianchi type I. In 2004 Van den Bergh and Wylleman found inhomogeneous ones with Λ > 0, and asked whether there are others. Wylleman (2006, 2008) conjectured that there are not.

| Paper | Result |
|---|---|
| [Λ = 0](silent-universes-lambda-zero.pdf) | With non-zero density, a silent universe of type I is locally of Bianchi type I: the conjecture of 1997. (The vacuum case is a theorem of Mars, 1999.) |
| [Λ ≠ 0](silent-universes-lambda-nonzero.pdf) | The only inhomogeneous ones are the two families of Van den Bergh and Wylleman. With Λ < 0, or in vacuum, there are none. |

**Status.** The proofs, the programs and the text were made with Claude, an AI model by Anthropic. **No human expert has reviewed them yet.** Corrections are welcome: please open an issue.

**Earlier work.** The two statements are not new: they are the conjectures above. Apostolopoulos and Carot published [a proof](https://arxiv.org/abs/gr-qc/0605130) of the case Λ = 0 in 2007, and say that it extends to Λ ≠ 0 outside degenerate cases. In 2008 [Wylleman](https://arxiv.org/abs/0804.3222) (note 41) wrote that this attempt "contains conceptual mistakes, as will be commented on elsewhere"; we did not find the comment, nor a reply. We read the proof too, and were not able to complete the step that compares type I with a limit of type D. The proofs here are independent of it. We found no other proof, but the search was not exhaustive and we claim no priority.

## Implications

All of these concern exact solutions with irrotational dust and three distinct tidal eigenvalues, and hold if the proofs are correct.

- **Silence is very restrictive.** If no signal passes between dust particles and the tides have three different strengths, the universe is locally the same everywhere, or it belongs to one of two rigid families that need Λ > 0.
- **Silent models of this type cannot describe the formation of structures exactly.** The hope of the 1990s was to choose the initial data freely at each point and let each point evolve alone. As an exact statement it fails for three distinct tides. It survives for two equal tides, as in the solutions of Szekeres.
- **An inhomogeneous model that sets the magnetic Weyl tensor to zero is at best an approximation**, apart from the two families. It can still be a good one: the theorems do not say how good.
- **The two exceptions leave little freedom.** One direction does not expand at all, and the time dependence of the other two is fixed by Λ alone. The free functions depend on one coordinate each. The density is positive at most in part of the domain.
- **The exceptions do not approach de Sitter space.** Where the inhomogeneous terms are not zero, at late times the density tends to zero and the tides tend to those of the Nariai space-time.

**What they do not say.** How far from homogeneous a universe can be when the magnetic Weyl tensor is small but not zero is an open question of stability. The papers do not treat it, and they do not concern dust with vorticity or matter with pressure.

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
| Programs for Λ ≠ 0 (formulas printed in the paper; older proof as an independent confirmation) | `silent-universes-lambda/check/run_all.sh` | 2 minutes |
| Seven Lean files without libraries | `lean FILE.lean`, from the main folder, for the files in the two `lean/` folders | 30 seconds in all |
| **The theorem in Lean** | `lake exe cache get && LEAN_NUM_THREADS=2 lake build`, in `silent-universes-lambda/theorem` | about 10 minutes, after the download |

[Lean](https://lean-lang.org) is a proof assistant: a program that checks every step of a proof written in its language, and refuses it if a step is missing. It is installed with [elan](https://github.com/leanprover/elan), which then downloads the version written in the `lean-toolchain` files (4.37.1):

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh     # then open a new terminal
```

A Lean file without errors is accepted: there may be nothing to read except the list of the axioms. `lake exe cache get` downloads the compiled Mathlib; the project folder then takes about 8 GB.

## What was run for this release

On 30 December 2026, from a clean copy of this folder:

- `check_curvature.py`: 12 checks passed.
- `silent-universes/check/run_all.sh --full` and `silent-universes-lambda/check/run_all.sh`: all checks passed. The recorded results are in the two `output/` folders.
- `second_reader/`: all three programs, with the recorded results reproduced.
- The seven Lean files without libraries: accepted, with Lean's three standard axioms.
- The Lean project: 87 modules out of 87 built from scratch, no errors, no `sorry`. The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Not repeated, or done differently:**

- The Lean project was built twice: with Mathlib (v4.37.1) compiled from source, only the modules needed, and with the compiled Mathlib of `lake exe cache get`. The results are the same.
- elan was installed with the command above, but its automatic download of Lean 4.37.1 was not tested: the same version was taken from GitHub.
- The second way to the length 25 in the Λ = 0 paper (reconstruction from 500 primes) was not repeated, and its programs are not included.
- The steps by hand were reread by AI only.

## Licence and citation

Papers: CC BY 4.0. Code: Apache 2.0. See [LICENSE.md](LICENSE.md). To cite, use [CITATION.cff](CITATION.cff).
