import Mm.CurveDef
set_option maxRecDepth 1000000
namespace Silent.Curve
open Silent.E
theorem cQ0 : chkH 19 [1, 9, 9, 10, 10] [1, 1, 1, 1, 1] 0 (add (add (mul (lie fl cNL 3) cDet) (mul (c (-1)) (mul cNL (lie fl cDet 3)))) (mul (c (-4)) (mul (pow cDet 1) (mul cS23 (mul (add cP cQ) gQ))))) = true := by decide +kernel
theorem cdR1 : chkH 16 [1, 7, 7, 7, 7] [1, 1, 1, 1, 1] 0 (add (lie fl gQ 3) (mul (c (-2)) gR1)) = true := by decide +kernel
theorem cdW1 : chkH 17 [1, 8, 8, 7, 7] [1, 1, 1, 1, 1] 0 (add (lie fl gQt 3) (mul (c (-2)) gW1)) = true := by decide +kernel
theorem cdW2 : chkH 29 [1, 7, 8, 8, 8] [1, 1, 1, 1, 1] 0 (add (lie fl gT2 3) (mul (c (-2)) gW2)) = true := by decide +kernel
theorem cdW3 : chkH 21 [1, 7, 8, 7, 7] [1, 1, 1, 1, 1] 0 (add (lie fl gT3 3) (mul (c (-2)) gW3)) = true := by decide +kernel
theorem cdDq : chkH 23 [1, 6, 6, 6, 6] [1, 1, 1, 1, 1] 0 (add (lie fl gq0 3) (mul (c (-2)) gDq)) = true := by decide +kernel
end Silent.Curve
