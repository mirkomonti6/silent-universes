import Mm.Rows
set_option maxRecDepth 100000
namespace Silent
open E
theorem row1a : chkH 8 [3, 1, 2, 4, 4, 2, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (neg C1a) (add (DVa (neg gb)) (add (mul (c 3) (v 5)) (neg (mul (mul (c 2) (add kk1 kk)) gb))))) = true := by decide +kernel
theorem row1c : chkH 9 [3, 1, 2, 3, 3, 2, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (neg C1c) (add (DVc (c 0) (neg psi)) (mul (c 2) psi))) = true := by decide +kernel
theorem row1e : chkH 12 [3, 1, 3, 4, 4, 2, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (neg C1e) (add (DVe (neg gb) (c 0) (neg psi)) (neg (mul (mul (c 2) (add kk1 kk)) psi)))) = true := by decide +kernel
theorem row2a : chkH 12 [3, 1, 3, 5, 5, 3, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (DVa C1a) (neg C2a)) = true := by decide +kernel
theorem row2c : chkH 14 [3, 1, 3, 4, 4, 2, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (DVc C1c C1e) (neg C2c)) = true := by decide +kernel
theorem row2e : chkH 16 [3, 1, 4, 5, 5, 3, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (DVe C1a C1c C1e) (neg C2e)) = true := by decide +kernel
theorem row3a : chkH 17 [4, 1, 3, 6, 6, 3, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (DVa C2a) (neg C3a)) = true := by decide +kernel
theorem row3c : chkH 18 [4, 1, 4, 5, 5, 3, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (DVc C2c C2e) (neg C3c)) = true := by decide +kernel
theorem row3e : chkH 20 [4, 1, 4, 6, 6, 3, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (DVe C2a C2c C2e) (neg C3e)) = true := by decide +kernel
theorem rowdet : chkH 40 [4, 1, 7, 9, 9, 5, 2] [1, 1, 2, 1, 0, 2, 2] 1 (add (mul (c 3) (det3 C1a C1c C1e C2a C2c C2e C3a C3c C3e)) (mul (c (-4)) (mul (pow PP 3) F0))) = true := by decide +kernel
end Silent
