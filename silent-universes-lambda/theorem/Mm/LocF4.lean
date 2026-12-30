import Mm.Slices
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def F4s0 : ℕ → E
  | 0 => (sh (c (-2)) 1 1)
  | 1 => (v 1)
  | 2 => (sh (c 3) 1 2)
  | 3 => (add (sh (sh (c 2) 1 1) 4 1) (sh (c 3) 6 1))
  | 4 => (v 4)
  | 5 => (sh (add (sh (c (-6)) 1 1) (sh (c 3) 6 1)) 6 1)
  | 6 => (sh (c 3) 6 2)
  | _ => c 0
def F4s1 : ℕ → E
  | 0 => (v 3)
  | 1 => (c 0)
  | 2 => (v 2)
  | 3 => (c 0)
  | 4 => (c 0)
  | 5 => (v 0)
  | 6 => (v 5)
  | _ => c 0
def F4s2 : ℕ → E
  | 0 => (c 0)
  | 1 => (c 0)
  | 2 => (c 0)
  | 3 => (c 0)
  | 4 => (c 0)
  | 5 => (c 0)
  | 6 => (c 0)
  | _ => c 0
def F4r : ℕ → E
  | 0 => v 0
  | 1 => c 0
  | 2 => v 2
  | 3 => v 3
  | 4 => c 7
  | 5 => v 5
  | 6 => v 6
  | _ => c 0
def F4q0 : E := (sh (add (add (add (sh (c 1173690) 0 1) (sh (c 15760980) 2 1)) (sh (c (-517590)) 5 1)) (sh (sh (c (-4789530)) 3 1) 6 1)) 6 4)
def F4q1 : E := (sh (add (add (add (sh (c 21192030) 0 1) (sh (c 305873820) 2 1)) (sh (c (-13974930)) 5 1)) (sh (sh (c (-89951310)) 3 1) 6 1)) 6 5)
def F4q2 : E := (sh (add (add (add (sh (c 430467210) 0 1) (sh (c 5847031980) 2 1)) (sh (c (-337957110)) 5 1)) (sh (sh (c (-1727970570)) 3 1) 6 1)) 6 6)
def F4q3 : E := (sh (add (add (add (sh (c 9048078270) 0 1) (sh (c 112971365820) 2 1)) (sh (c (-7754905170)) 5 1)) (sh (sh (c (-33947860590)) 3 1) 6 1)) 6 7)
theorem F4z0 : chk 30 [1, 7, 1, 1, 8, 1, 7] (J0 F4s0 F0) = true := by decide +kernel
theorem F4x0 : chk 28 [2, 1, 2, 2, 1, 2, 7] (add (sub F4r (J1 F4s0 F4s1 F0)) (mul (c (-1)) F4q0)) = true := by decide +kernel
theorem F4z1 : chk 36 [1, 8, 1, 1, 9, 1, 8] (J0 F4s0 F1) = true := by decide +kernel
theorem F4x1 : chk 33 [2, 1, 2, 2, 1, 2, 8] (add (sub F4r (J1 F4s0 F4s1 F1)) (mul (c (-1)) F4q1)) = true := by decide +kernel
theorem F4z2 : chk 42 [1, 9, 1, 1, 10, 1, 9] (J0 F4s0 F2) = true := by decide +kernel
theorem F4x2 : chk 38 [2, 1, 2, 2, 1, 2, 9] (add (sub F4r (J1 F4s0 F4s1 F2)) (mul (c (-1)) F4q2)) = true := by decide +kernel
theorem F4z3 : chk 48 [1, 10, 1, 1, 11, 1, 10] (J0 F4s0 F3) = true := by decide +kernel
theorem F4x3 : chk 43 [2, 1, 2, 2, 1, 2, 10] (add (sub F4r (J1 F4s0 F4s1 F3)) (mul (c (-1)) F4q3)) = true := by decide +kernel
end Silent.Loc
