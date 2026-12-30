import Mm.Slices
import Mm.LocC1def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def C1ir : ℕ → E
  | 0 => c 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => c 7
  | 5 => v 5
  | 6 => c 0
  | _ => c 0
def C1iq0 : E := (add (add (sh (c (-2333772)) 2 2) (sh (add (sh (sh (c (-1074276)) 1 1) 2 1) (sh (sh (c (-656208)) 1 2) 3 1)) 3 1)) (sh (add (add (sh (c 703836) 2 1) (sh (sh (c 182574) 1 1) 3 1)) (sh (c (-10584)) 5 1)) 5 1))
def C1iq1 : E := (add (add (sh (sh (c (-68068350)) 1 1) 2 2) (sh (add (sh (sh (c (-69679764)) 1 2) 2 1) (sh (sh (c 46707192) 1 3) 3 1)) 3 1)) (sh (add (add (sh (sh (c (-51398550)) 1 1) 2 1) (sh (sh (c (-10057446)) 1 2) 3 1)) (sh (sh (c 809676) 1 1) 5 1)) 5 1))
def C1iq2 : E := (add (add (sh (c 2722734) 2 2) (sh (add (sh (sh (c 2333772) 1 1) 2 1) (sh (sh (c 1111320) 1 2) 3 1)) 3 1)) (sh (add (sh (c (-777924)) 2 1) (sh (sh (c (-277830)) 1 1) 3 1)) 5 1))
def C1iq3 : E := (add (add (sh (sh (c 38507238) 1 1) 2 2) (sh (add (sh (sh (c (-888166944)) 1 2) 2 1) (sh (sh (c (-360639216)) 1 3) 3 1)) 3 1)) (sh (add (add (sh (sh (c 808763130) 1 1) 2 1) (sh (sh (c 83999916) 1 2) 3 1)) (sh (sh (c (-11748240)) 1 1) 5 1)) 5 1))
end Silent.Loc
