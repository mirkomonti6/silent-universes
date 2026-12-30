# Programs for Λ ≠ 0

The paper relies on the Lean project in `../theorem/`. `c6_formulas.py` follows the paper as it is now: it checks, without Lean, the formulas printed in Steps 1, 4, 5 and 6. The other programs belong to an earlier version of the argument, with longer Steps 4 to 6, and remain as an independent confirmation; for them, step numbers and "the proof" below refer to that version. `c3_curve.py` still matches Step 4.

They need Python with `python-flint` and `sympy`, and Singular. `./run_all.sh` runs the programs of the table and writes `output/`, which contains the results of the last run.

| File | What it checks | Arithmetic |
|---|---|---|
| `base.py` | ring, flow, linear tower, the 21 generators | exact |
| `c1_setup.py` | coordinates, evolution with Λ, the linear system for V and its single constraint | exact over ℚ |
| `c2_constG.py` | G constant, or H = 0: the states form at most a curve | exact over ℚ |
| `c3_curve.py` | no curve of states | exact over ℚ |
| `c4_fibre.py exact` | orders of vanishing, the known families, double vanishing on family 1 | exact over ℚ |
| `c4_fibre.py const` | all ratios constant: empty | exact over ℚ(G) |
| `c4_fibre.py S1..S4 p G0 c` | points of the fibre at the prime p on four slices, multiplicities, leading forms | modulo p, as the proof requires |
| `c5_zero.py` | one zero expansion eigenvalue gives the known family | exact over ℚ |
| `c6_formulas.py` | every formula printed in Steps 4, 5 and 6, the determinant of Step 1 with Λ, the residue points and the leading forms of Step 6 | exact over ℚ; Step 6 modulo 32003, as the proof requires |

The runs modulo 32003 are part of that proof; those modulo 1000003, with other values of G and of the slice, repeat it independently.

`second_reader/` is a recomputation written without looking at `base.py`, by a second AI reader. Run these inside that folder:

```bash
python3 own.py                            # evolution, constraint and determinants
for s in S1 S2 S3 S4; do python3 ownslice.py $s 65521 13 8; done    # one slice each, modulo 65521
python3 metrics.py                        # field equations and R_0abc = 0 for the two metrics
```

`../lean/` has five Lean files that need no library: the field equations of the two metrics, and three elementary steps. They were written by a program that is not included; Lean checks them on its own.
