import Mm.LocC2idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C2iz3 : chk 41 [6, 10, 1, 1, 11, 1, 3] (J0 C2s0 R3) = true := by decide +kernel
theorem C2iy3 : chk 43 [6, 10, 1, 2, 11, 2, 3] (J1 C2s0 C2s1 R3) = true := by decide +kernel
theorem C2ix3 : chk 36 [1, 10, 2, 3, 1, 3, 1] (add (sub C2ir (J2 C2s0 C2s1 C2s2 R3)) (mul (c (-1)) C2iq3)) = true := by decide +kernel
end Silent.Loc
