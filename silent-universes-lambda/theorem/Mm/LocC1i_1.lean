import Mm.LocC1idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1iz1 : chk 23 [4, 8, 1, 1, 9, 1, 2] (J0 C1s0 R1) = true := by decide +kernel
theorem C1iy1 : chk 26 [4, 8, 2, 2, 9, 2, 2] (J1 C1s0 C1s1 R1) = true := by decide +kernel
theorem C1ix1 : chk 30 [1, 8, 3, 3, 1, 3, 1] (add (sub C1ir (J2 C1s0 C1s1 C1s2 R1)) (mul (c (-1)) C1iq1)) = true := by decide +kernel
end Silent.Loc
