import Mm.LocC1idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1iz0 : chk 20 [3, 7, 1, 1, 8, 1, 2] (J0 C1s0 R0) = true := by decide +kernel
theorem C1iy0 : chk 22 [3, 7, 2, 2, 8, 2, 2] (J1 C1s0 C1s1 R0) = true := by decide +kernel
theorem C1ix0 : chk 24 [1, 7, 3, 3, 1, 3, 1] (add (sub C1ir (J2 C1s0 C1s1 C1s2 R0)) (mul (c (-1)) C1iq0)) = true := by decide +kernel
end Silent.Loc
