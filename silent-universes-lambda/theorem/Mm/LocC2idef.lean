import Mm.Slices
import Mm.LocC2def
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def C2ir : ℕ → E
  | 0 => c 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => c 7
  | 5 => v 5
  | 6 => c 0
  | _ => c 0
def C2iq0 : E := (add (sh (sh (c (-1333584)) 1 2) 2 1) (sh (add (sh (sh (c (-388962)) 1 1) 3 1) (sh (sh (c (-333396)) 1 2) 5 1)) 5 1))
def C2iq1 : E := (add (sh (sh (c (-216040608)) 1 3) 2 1) (sh (add (sh (sh (c (-58344300)) 1 2) 3 1) (sh (sh (c (-58010904)) 1 3) 5 1)) 5 1))
def C2iq2 : E := (sh (add (sh (sh (c (-1166886)) 1 1) 3 1) (sh (sh (c 1000188) 1 2) 5 1)) 5 1)
def C2iq3 : E := (add (add (sh (sh (c 600112800) 1 3) 2 1) (sh (sh (c (-196036848)) 1 1) 3 2)) (sh (add (sh (sh (c (-149361408)) 1 2) 3 1) (sh (sh (c 644121072) 1 3) 5 1)) 5 1))
end Silent.Loc
