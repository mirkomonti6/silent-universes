import Mm.LocC1def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1z0 : chk 20 [3, 7, 1, 1, 8, 1, 2] (J0 C1s0 F0) = true := by decide +kernel
theorem C1y0 : chk 22 [3, 7, 2, 2, 8, 2, 2] (J1 C1s0 C1s1 F0) = true := by decide +kernel
theorem C1x0 : chk 37 [1, 7, 3, 3, 1, 3, 2] (add (sub C1r (J2 C1s0 C1s1 C1s2 F0)) (mul (c (-1)) C1q0)) = true := by decide +kernel
end Silent.Loc
