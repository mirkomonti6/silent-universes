import Mm.Slices
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def F1s0 : ℕ → E
  | 0 => (sh (c (-2)) 1 1)
  | 1 => (v 1)
  | 2 => (v 6)
  | 3 => (sh (sh (c (-1)) 1 1) 4 1)
  | 4 => (v 4)
  | 5 => (sh (sh (add (c 2) (sh (c 1) 4 1)) 4 1) 6 1)
  | 6 => (sh (pow (v 4) 2) 6 1)
  | _ => c 0
def F1s1 : ℕ → E
  | 0 => (v 2)
  | 1 => (c 0)
  | 2 => (c 0)
  | 3 => (v 3)
  | 4 => (c 0)
  | 5 => (add (v 0) (sh (c 1) 5 1))
  | 6 => (v 5)
  | _ => c 0
def F1s2 : ℕ → E
  | 0 => (c 0)
  | 1 => (c 0)
  | 2 => (c 0)
  | 3 => (c 0)
  | 4 => (c 0)
  | 5 => (c 0)
  | 6 => (c 0)
  | _ => c 0
def F1r : ℕ → E
  | 0 => v 0
  | 1 => c 0
  | 2 => v 2
  | 3 => v 3
  | 4 => c 7
  | 5 => v 5
  | 6 => v 6
  | _ => c 0
def F1q0 : E := (sh (add (add (sh (c 4226796) 0 2) (sh (add (sh (c 7823844) 0 1) (sh (c 3597048) 5 1)) 5 1)) (sh (add (sh (c (-38572065)) 2 2) (sh (add (sh (c (-306983628)) 2 1) (sh (c (-291462948)) 3 1)) 3 1)) 6 1)) 6 1)
def F1q1 : E := (sh (add (add (sh (sh (c 972016038) 0 1) 2 1) (sh (sh (c (-240473772)) 0 1) 3 1)) (sh (add (sh (c 925729560) 2 1) (sh (c (-291483360)) 3 1)) 5 1)) 6 2)
def F1q2 : E := (sh (add (add (sh (c (-2203750962)) 0 2) (sh (add (sh (c (-2818758852)) 0 1) (sh (c (-661294368)) 5 1)) 5 1)) (sh (add (sh (c (-59015259450)) 2 2) (sh (add (sh (c (-286463622816)) 2 1) (sh (c 218305972584) 3 1)) 3 1)) 6 1)) 6 2)
def F1q3 : E := (sh (add (add (sh (sh (c 1182726088488) 0 1) 2 1) (sh (sh (c 172186491960) 0 1) 3 1)) (sh (add (sh (c 961852460940) 2 1) (sh (c (-760436363736)) 3 1)) 5 1)) 6 3)
theorem F1z0 : chk 24 [1, 7, 1, 1, 9, 1, 4] (J0 F1s0 F0) = true := by decide +kernel
theorem F1y0 : chk 25 [2, 7, 2, 2, 9, 2, 4] (J1 F1s0 F1s1 F0) = true := by decide +kernel
theorem F1x0 : chk 31 [3, 1, 3, 3, 1, 3, 4] (add (sub F1r (J2 F1s0 F1s1 F1s2 F0)) (mul (c (-1)) F1q0)) = true := by decide +kernel
theorem F1z1 : chk 29 [1, 8, 1, 1, 10, 1, 4] (J0 F1s0 F1) = true := by decide +kernel
theorem F1y1 : chk 30 [2, 8, 2, 2, 10, 2, 4] (J1 F1s0 F1s1 F1) = true := by decide +kernel
theorem F1x1 : chk 37 [3, 1, 3, 3, 1, 3, 4] (add (sub F1r (J2 F1s0 F1s1 F1s2 F1)) (mul (c (-1)) F1q1)) = true := by decide +kernel
theorem F1z2 : chk 34 [1, 9, 1, 1, 11, 1, 5] (J0 F1s0 F2) = true := by decide +kernel
theorem F1y2 : chk 35 [2, 9, 2, 2, 11, 2, 5] (J1 F1s0 F1s1 F2) = true := by decide +kernel
theorem F1x2 : chk 45 [3, 1, 3, 3, 1, 3, 5] (add (sub F1r (J2 F1s0 F1s1 F1s2 F2)) (mul (c (-1)) F1q2)) = true := by decide +kernel
theorem F1z3 : chk 39 [1, 10, 1, 1, 12, 1, 5] (J0 F1s0 F3) = true := by decide +kernel
theorem F1y3 : chk 40 [2, 10, 2, 2, 12, 2, 5] (J1 F1s0 F1s1 F3) = true := by decide +kernel
theorem F1x3 : chk 50 [3, 1, 3, 3, 1, 3, 5] (add (sub F1r (J2 F1s0 F1s1 F1s2 F3)) (mul (c (-1)) F1q3)) = true := by decide +kernel
end Silent.Loc
