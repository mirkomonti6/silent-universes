import Mm.LocC1def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1z3 : chk 32 [6, 10, 1, 1, 11, 1, 3] (J0 C1s0 F3) = true := by decide +kernel
theorem C1y3 : chk 35 [6, 10, 2, 2, 11, 2, 3] (J1 C1s0 C1s1 F3) = true := by decide +kernel
theorem C1x3 : chk 56 [1, 10, 3, 3, 1, 3, 3] (add (sub C1r (J2 C1s0 C1s1 C1s2 F3)) (mul (c (-1)) C1q3)) = true := by decide +kernel
end Silent.Loc
