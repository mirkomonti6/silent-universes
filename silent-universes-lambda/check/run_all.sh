#!/bin/bash
# about two minutes on 4 cores; needs python-flint, sympy and Singular. Results in output/
cd "$(dirname "$0")"; rc=0
for x in c1_setup c2_constG c3_curve c5_zero c6_formulas "c4_fibre exact" "c4_fibre const"; do set -- $x; python3 $1.py $2 > "output/$1${2:+_$2}.txt" 2>&1 & done; wait
for a in "32003 7 5" "1000003 11 3"; do
  for s in S1 S2 S3 S4; do set -- $a; python3 c4_fibre.py $s $a > output/c4_fibre_${s}_$1.txt 2>&1 & done; wait
done
for f in output/*.txt; do if grep -q "Traceback\|FAILED" $f || ! grep -q "^ok" $f; then echo "FAILED $f"; rc=1; else echo "$(grep -c '^ok' $f) checks passed  $f"; fi; done
exit $rc
