import Mm.LocC2idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2iz0 : chk 26 [3, 7, 1, 1, 8, 1, 2] (J0 C2s0 R0) = true := by decide +kernel
theorem C2iy0 : chk 27 [3, 7, 1, 2, 8, 2, 2] (J1 C2s0 C2s1 R0) = true := by decide +kernel
theorem C2ix0 : chk 26 [1, 7, 2, 3, 1, 3, 1] (add (sub C2ir (J2 C2s0 C2s1 C2s2 R0)) (mul (c (-1)) C2iq0)) = true := by decide +kernel
end Silent.Loc
