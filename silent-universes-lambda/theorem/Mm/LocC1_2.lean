import Mm.LocC1def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1z2 : chk 28 [5, 9, 1, 1, 10, 1, 3] (J0 C1s0 F2) = true := by decide +kernel
theorem C1y2 : chk 30 [5, 9, 2, 2, 10, 2, 3] (J1 C1s0 C1s1 F2) = true := by decide +kernel
theorem C1x2 : chk 50 [1, 9, 3, 3, 1, 3, 3] (add (sub C1r (J2 C1s0 C1s1 C1s2 F2)) (mul (c (-1)) C1q2)) = true := by decide +kernel
end Silent.Loc
