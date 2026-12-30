import Mm.LocC1idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
theorem C1iz3 : chk 32 [6, 10, 1, 1, 11, 1, 3] (J0 C1s0 R3) = true := by decide +kernel
theorem C1iy3 : chk 35 [6, 10, 2, 2, 11, 2, 3] (J1 C1s0 C1s1 R3) = true := by decide +kernel
theorem C1ix3 : chk 33 [1, 10, 3, 3, 1, 3, 1] (add (sub C1ir (J2 C1s0 C1s1 C1s2 R3)) (mul (c (-1)) C1iq3)) = true := by decide +kernel
end Silent.Loc
