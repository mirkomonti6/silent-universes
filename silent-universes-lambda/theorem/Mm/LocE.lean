import Mm.Slices
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def Es0 : ℕ → E
  | 0 => (v 0)
  | 1 => (c 0)
  | 2 => (sh (c 2) 1 1)
  | 3 => (c 0)
  | 4 => (v 4)
  | 5 => (sh (v 1) 4 1)
  | 6 => (c 0)
  | _ => c 0
def Es1 : ℕ → E
  | 0 => (c 0)
  | 1 => (v 2)
  | 2 => (c 0)
  | 3 => (v 3)
  | 4 => (c 0)
  | 5 => (v 5)
  | 6 => (v 6)
  | _ => c 0
def Es2 : ℕ → E
  | 0 => (c 0)
  | 1 => (c 0)
  | 2 => (c 0)
  | 3 => (c 0)
  | 4 => (c 0)
  | 5 => (c 0)
  | 6 => (c 0)
  | _ => c 0
def Er : ℕ → E
  | 0 => c 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => c 7
  | 5 => v 5
  | 6 => v 6
  | _ => c 0
def Eq0 : E := (add (sh (sh (c 1259496) 1 1) 5 1) (sh (sh (c (-224820036)) 1 3) 6 1))
def Eq1 : E := (add (sh (sh (c (-634785984)) 1 2) 2 1) (sh (sh (c 45341856) 1 2) 3 1))
def Eq2 : E := (add (sh (sh (c (-1555848)) 1 1) 5 1) (sh (sh (c 2975559300) 1 3) 6 1))
def Eq3 : E := (add (sh (sh (c 7202020392) 1 2) 2 1) (sh (sh (c (-528432660)) 1 2) 3 1))
theorem Ez0 : chk 12 [3, 4, 1, 1, 8, 1, 1] (J0 Es0 R0) = true := by decide +kernel
theorem Ex0 : chk 34 [1, 4, 2, 2, 1, 2, 2] (add (sub Er (J1 Es0 Es1 R0)) (mul (c (-1)) Eq0)) = true := by decide +kernel
theorem Ez1 : chk 11 [4, 4, 1, 1, 8, 1, 1] (J0 Es0 R1) = true := by decide +kernel
theorem Ex1 : chk 31 [1, 4, 2, 2, 1, 2, 2] (add (sub Er (J1 Es0 Es1 R1)) (mul (c (-1)) Eq1)) = true := by decide +kernel
theorem Ez2 : chk 11 [5, 5, 1, 1, 10, 1, 1] (J0 Es0 R2) = true := by decide +kernel
theorem Ex2 : chk 37 [1, 5, 2, 2, 1, 2, 2] (add (sub Er (J1 Es0 Es1 R2)) (mul (c (-1)) Eq2)) = true := by decide +kernel
theorem Ez3 : chk 18 [6, 5, 1, 1, 11, 1, 1] (J0 Es0 R3) = true := by decide +kernel
theorem Ex3 : chk 35 [1, 5, 2, 2, 1, 2, 2] (add (sub Er (J1 Es0 Es1 R3)) (mul (c (-1)) Eq3)) = true := by decide +kernel
end Silent.Loc
