import Mm.LocC2def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2z2 : chk 35 [5, 9, 1, 1, 10, 1, 3] (J0 C2s0 F2) = true := by decide +kernel
theorem C2y2 : chk 37 [5, 9, 1, 2, 10, 2, 3] (J1 C2s0 C2s1 F2) = true := by decide +kernel
theorem C2x2 : chk 55 [1, 9, 2, 3, 1, 3, 3] (add (sub C2r (J2 C2s0 C2s1 C2s2 F2)) (mul (c (-1)) C2q2)) = true := by decide +kernel
end Silent.Loc
