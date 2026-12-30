import Mm.LocC2idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2iz1 : chk 30 [4, 8, 1, 1, 9, 1, 2] (J0 C2s0 R1) = true := by decide +kernel
theorem C2iy1 : chk 32 [4, 8, 1, 2, 9, 2, 2] (J1 C2s0 C2s1 R1) = true := by decide +kernel
theorem C2ix1 : chk 33 [1, 8, 2, 3, 1, 3, 1] (add (sub C2ir (J2 C2s0 C2s1 C2s2 R1)) (mul (c (-1)) C2iq1)) = true := by decide +kernel
end Silent.Loc
