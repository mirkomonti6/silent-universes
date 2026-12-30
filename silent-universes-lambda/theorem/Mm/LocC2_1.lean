import Mm.LocC2def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2z1 : chk 30 [4, 8, 1, 1, 9, 1, 2] (J0 C2s0 F1) = true := by decide +kernel
theorem C2y1 : chk 32 [4, 8, 1, 2, 9, 2, 2] (J1 C2s0 C2s1 F1) = true := by decide +kernel
theorem C2x1 : chk 47 [1, 8, 2, 3, 1, 3, 2] (add (sub C2r (J2 C2s0 C2s1 C2s2 F1)) (mul (c (-1)) C2q1)) = true := by decide +kernel
end Silent.Loc
