import Mm.ZeroLDef
set_option maxRecDepth 1000000
namespace Silent.ZeroL
open Silent.E
theorem d0 : chkH 17 [1, 6, 6, 5, 5, 4] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g0 6) (mul (c (-6)) g1)) = true := by decide +kernel
theorem d1 : chkH 20 [1, 7, 7, 5, 5, 4] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g1 6) (mul (c (-3)) g2)) = true := by decide +kernel
theorem d2 : chkH 25 [1, 8, 8, 6, 5, 5] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g2 6) (mul (c (-3)) g3)) = true := by decide +kernel
theorem d3 : chkH 29 [1, 9, 9, 6, 6, 5] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g3 6) (mul (c (-3)) g4)) = true := by decide +kernel
theorem d5 : chkH 20 [1, 6, 6, 6, 5, 4] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g5 6) (mul (c (-3)) g6)) = true := by decide +kernel
theorem d6 : chkH 24 [1, 7, 7, 6, 6, 5] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g6 6) (mul (c (-3)) g7)) = true := by decide +kernel
theorem d7 : chkH 29 [1, 8, 8, 7, 7, 6] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g7 6) (mul (c (-3)) g8)) = true := by decide +kernel
theorem d8 : chkH 34 [1, 9, 9, 7, 7, 6] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g8 6) (mul (c (-6)) g9)) = true := by decide +kernel
theorem d10 : chkH 19 [1, 6, 6, 5, 6, 4] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g10 6) (mul (c (-3)) g11)) = true := by decide +kernel
theorem d11 : chkH 24 [1, 7, 7, 6, 6, 5] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g11 6) (mul (c (-3)) g12)) = true := by decide +kernel
theorem d12 : chkH 29 [1, 8, 8, 6, 7, 5] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g12 6) (mul (c (-3)) g13)) = true := by decide +kernel
theorem d13 : chkH 34 [1, 9, 9, 7, 8, 6] [1, 1, 1, 2, 2, 2] 0 (add (lie fl g13 6) (mul (c (-6)) g14)) = true := by decide +kernel
end Silent.ZeroL
