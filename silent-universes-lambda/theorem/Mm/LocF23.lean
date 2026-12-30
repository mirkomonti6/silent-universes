import Mm.Slices
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def F23s0 : ℕ → E
  | 0 => (add (sh (c 4) 1 1) (sh (c (-6)) 6 1))
  | 1 => (v 1)
  | 2 => (add (sh (c 3) 1 2) (sh (add (sh (c (-12)) 1 1) (sh (c 12) 6 1)) 6 1))
  | 3 => (add (sh (sh (c 2) 1 1) 4 1) (sh (sh (c (-3)) 4 1) 6 1))
  | 4 => (v 4)
  | 5 => (sh (sh (add (c 6) (sh (c 3) 4 1)) 4 1) 6 2)
  | 6 => (sh (sh (c 3) 4 2) 6 2)
  | _ => c 0
def F23s1 : ℕ → E
  | 0 => (c 0)
  | 1 => (c 0)
  | 2 => (v 2)
  | 3 => (v 3)
  | 4 => (c 0)
  | 5 => (v 0)
  | 6 => (v 5)
  | _ => c 0
def F23s2 : ℕ → E
  | 0 => (c 0)
  | 1 => (c 0)
  | 2 => (c 0)
  | 3 => (c 0)
  | 4 => (c 0)
  | 5 => (c 0)
  | 6 => (c 0)
  | _ => c 0
def F23r : ℕ → E
  | 0 => v 0
  | 1 => sh (c 3) 1 1
  | 2 => v 2
  | 3 => v 3
  | 4 => c 7
  | 5 => v 5
  | 6 => sh (c 2) 1 1
  | _ => c 0
def F23q0 : E := (add (add (add (sh (sh (c 2389782528) 0 1) 1 4) (sh (sh (c (-8364238848)) 1 4) 2 1)) (sh (sh (c 70013160000) 1 5) 3 1)) (sh (sh (c (-457419312)) 1 4) 5 1))
def F23q1 : E := (add (add (add (sh (sh (c (-438898497408)) 0 1) 1 5) (sh (sh (c 1042131883968) 1 5) 2 1)) (sh (sh (c (-14075669728512)) 1 6) 3 1)) (sh (sh (c 16467095232) 1 5) 5 1))
def F23q2 : E := (add (add (add (sh (sh (c 77279069734272) 0 1) 1 6) (sh (sh (c (-123606721695744)) 1 6) 2 1)) (sh (sh (c 2538895398617088) 1 7) 3 1)) (sh (sh (c (-362276095104)) 1 6) 5 1))
def F23q3 : E := (add (add (add (sh (sh (c (-11764764960076800)) 0 1) 1 7) (sh (sh (c 21351743805321216) 1 7) 2 1)) (sh (sh (c (-376710685672946688)) 1 8) 3 1)) (sh (sh (c 550923138081792) 1 7) 5 1))
theorem F23z0 : chk 34 [1, 7, 1, 1, 9, 1, 7] (J0 F23s0 F0) = true := by decide +kernel
theorem F23x0 : chk 52 [2, 7, 2, 2, 1, 2, 1] (add (sub F23r (J1 F23s0 F23s1 F0)) (mul (c (-1)) F23q0)) = true := by decide +kernel
theorem F23z1 : chk 41 [1, 8, 1, 1, 10, 1, 8] (J0 F23s0 F1) = true := by decide +kernel
theorem F23x1 : chk 62 [2, 8, 2, 2, 1, 2, 1] (add (sub F23r (J1 F23s0 F23s1 F1)) (mul (c (-1)) F23q1)) = true := by decide +kernel
theorem F23z2 : chk 48 [1, 9, 1, 1, 11, 1, 9] (J0 F23s0 F2) = true := by decide +kernel
theorem F23x2 : chk 72 [2, 9, 2, 2, 1, 2, 1] (add (sub F23r (J1 F23s0 F23s1 F2)) (mul (c (-1)) F23q2)) = true := by decide +kernel
theorem F23z3 : chk 55 [1, 10, 1, 1, 12, 1, 10] (J0 F23s0 F3) = true := by decide +kernel
theorem F23x3 : chk 82 [2, 10, 2, 2, 1, 2, 1] (add (sub F23r (J1 F23s0 F23s1 F3)) (mul (c (-1)) F23q3)) = true := by decide +kernel
end Silent.Loc
