import Mm.LocC2idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2iz2 : chk 35 [5, 9, 1, 1, 10, 1, 3] (J0 C2s0 R2) = true := by decide +kernel
theorem C2iy2 : chk 37 [5, 9, 1, 2, 10, 2, 3] (J1 C2s0 C2s1 R2) = true := by decide +kernel
theorem C2ix2 : chk 26 [1, 9, 2, 3, 1, 3, 1] (add (sub C2ir (J2 C2s0 C2s1 C2s2 R2)) (mul (c (-1)) C2iq2)) = true := by decide +kernel
end Silent.Loc
