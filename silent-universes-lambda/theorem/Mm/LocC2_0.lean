import Mm.LocC2def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2z0 : chk 26 [3, 7, 1, 1, 8, 1, 2] (J0 C2s0 F0) = true := by decide +kernel
theorem C2y0 : chk 27 [3, 7, 1, 2, 8, 2, 2] (J1 C2s0 C2s1 F0) = true := by decide +kernel
theorem C2x0 : chk 40 [1, 7, 2, 3, 1, 3, 2] (add (sub C2r (J2 C2s0 C2s1 C2s2 F0)) (mul (c (-1)) C2q0)) = true := by decide +kernel
end Silent.Loc
