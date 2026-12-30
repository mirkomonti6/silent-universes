import Mm.LocC1def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1z1 : chk 23 [4, 8, 1, 1, 9, 1, 2] (J0 C1s0 F1) = true := by decide +kernel
theorem C1y1 : chk 26 [4, 8, 2, 2, 9, 2, 2] (J1 C1s0 C1s1 F1) = true := by decide +kernel
theorem C1x1 : chk 43 [1, 8, 3, 3, 1, 3, 2] (add (sub C1r (J2 C1s0 C1s1 C1s2 F1)) (mul (c (-1)) C1q1)) = true := by decide +kernel
end Silent.Loc
