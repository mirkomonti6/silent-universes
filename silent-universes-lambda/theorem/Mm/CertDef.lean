import Mm.Slices
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
/-- the prime -/
def cp : E := c 32003
def eb : E := (v 1)
def eR : E := (v 2)
def eB : E := (v 3)
def em : E := (v 5)
def eL : E := (v 6)
def eRB : E := (sh (v 2) 3 1)
def eBm : E := (sh (v 3) 5 1)
def emL : E := (add (v 5) (sh (c (-1)) 6 1))
def eBL : E := (add (pow (v 3) 2) (sh (c (-3)) 6 1))
def emR : E := (add (sh (c (-63)) 2 1) (sh (c 1) 5 1))
def eLR : E := (add (sh (c (-49)) 2 1) (sh (c 1) 6 1))
def eRb : E := (add (sh (c (-1)) 1 2) (sh (c 3) 2 1))
def eLb : E := (add (sh (c (-784)) 1 2) (sh (c 12) 6 1))
def emb : E := (add (add (sh (c (-112)) 1 2) (sh (c 6) 5 1)) (sh (c (-6)) 6 1))
def eQ : E := (add (sh (c (-98)) 1 2) (sh (add (sh (c (-7)) 1 1) (sh (c 1) 3 1)) 3 1))
def eR3 : E := (add (sh (c (-3)) 1 2) (sh (c 1) 2 1))
def eEE : E := (add (sh (c 7) 2 1) (sh (c (-2)) 5 1))
def eB1 : E := (add (sh (c 7) 1 1) (sh (c 1) 3 1))
def eB2 : E := (add (sh (c (-14)) 1 1) (sh (c 1) 3 1))
end Silent.Loc
