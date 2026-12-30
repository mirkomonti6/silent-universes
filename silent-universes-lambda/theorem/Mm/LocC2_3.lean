import Mm.LocC2def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2z3 : chk 41 [6, 10, 1, 1, 11, 1, 3] (J0 C2s0 F3) = true := by decide +kernel
theorem C2y3 : chk 43 [6, 10, 1, 2, 11, 2, 3] (J1 C2s0 C2s1 F3) = true := by decide +kernel
theorem C2x3 : chk 63 [1, 10, 2, 3, 1, 3, 3] (add (sub C2r (J2 C2s0 C2s1 C2s2 F3)) (mul (c (-1)) C2q3)) = true := by decide +kernel
end Silent.Loc
