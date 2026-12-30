#!/bin/bash
# Programs of the first proof (Lambda = 0). Needs python-flint, sympy and Singular. Results in output/.
#   ./run_all.sh          a few minutes: everything except the direct Groebner basis over Q
#   ./run_all.sh --full   also affQ.sing (about half an hour)
cd "$(dirname "$0")"; mkdir -p output; rc=0; PY=${PYTHON:-python3}
run(){ local n=$1; shift; "$@" > "output/$n.txt" 2>&1 </dev/null || { echo "FAILED $n (see output/$n.txt)"; rc=1; }; }
expect(){ if grep -qF -- "$2" "output/$1.txt"; then echo "ok     $3"; else echo "FAILED $3 (see output/$1.txt)"; rc=1; fi; }
run verifica $PY verifica.py; run n9 $PY n9.py; run n10 $PY n10.py; run esJ $PY esJ.py; run hB $PY hB.py
run sil $PY sil.py & run fix $PY fix.py & run eSmat $PY eSmat.py & run puntoQ2 $PY puntoQ2.py & run esattoB $PY esattoB.py & wait
run check_inputs $PY check_inputs.py; run check_certificate $PY check_certificate.py
expect verifica "2. determinants: 12" "tower and determinants"
[ "$(grep -c '^ok' output/check_inputs.txt)" = 9 ] && ! grep -q FAILED output/check_inputs.txt && echo "ok     two independent towers agree; stored inputs are the recomputed ones" || { echo "FAILED check_inputs"; rc=1; }
[ "$(grep -c '^ok' output/check_certificate.txt)" = 4 ] && ! grep -q FAILED output/check_certificate.txt && echo "ok     certificate of the case dim Z <= 1" || { echo "FAILED check_certificate"; rc=1; }
expect esattoB "EXACT IDENTITY OVER Q: True" "the same certificate found again from scratch"
expect fix "k1 + k2 + k3 - 1" "fixed points of the flow up to scale"
expect puntoQ2 "D3f0 59136" "the point b = q = c = 0"
rm -rf charts; run taglio2 $PY taglio2.py 0
for f in charts/*.sing; do Singular -q "$f" </dev/null; done > output/charts.txt 2>&1
[ "$(grep -c ': dim -1 ' output/charts.txt)" = 17 ] && grep -q 'radical contains y\*(y^2-9): 1' output/charts.txt && echo "ok     the 18 charts of the table" || { echo "FAILED charts"; rc=1; }
run eSgrid $PY eSgrid.py; expect eSgrid "DONE: grid 165 x 159 largest rank 31" "rank <= 31 on the whole 165 x 159 grid"
if [ "$1" = --full ]; then
  run affQ Singular -q affQ.sing; expect affQ "dim 0 length 25" "length 25 of the generic chart, over Q"
  expect affQ "for k = 6" "B^6, G^6, m^6 in the ideal"
else echo "--     not run: length 25 of the generic chart (use --full, about half an hour)"; fi
exit $rc
