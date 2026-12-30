import Mm.LocC1idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1iz2 : chk 28 [5, 9, 1, 1, 10, 1, 3] (J0 C1s0 R2) = true := by decide +kernel
theorem C1iy2 : chk 30 [5, 9, 2, 2, 10, 2, 3] (J1 C1s0 C1s1 R2) = true := by decide +kernel
theorem C1ix2 : chk 24 [1, 9, 3, 3, 1, 3, 1] (add (sub C1ir (J2 C1s0 C1s1 C1s2 R2)) (mul (c (-1)) C1iq2)) = true := by decide +kernel
end Silent.Loc
