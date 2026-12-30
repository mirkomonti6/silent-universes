import Mm.CertDef
import Mm.LocE
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def kEu_0 : E := (c 13822)
def kEu_1 : E := (c 8475)
def kEu_2 : E := (add (sh (sh (c (-1633069117)) 1 2) 2 1) (sh (sh (c 120355956) 1 2) 3 1))
def kEv_0 : E := (c 7205)
def kEv_1 : E := (c (-9362))
def kEv_2 : E := (add (sh (sh (c 2249756208) 1 2) 2 1) (sh (sh (c (-164793133)) 1 2) 3 1))
def kEw_0 : E := (c (-4632))
def kEw_1 : E := (c (-14858))
def kEw_2 : E := (add (sh (sh (c (-540037)) 1 1) 5 1) (sh (sh (c 1348920216) 1 3) 6 1))
def kEl_0 : E := (c (-11398))
def kEl_1 : E := (c (-7703))
def kEl_2 : E := (add (sh (sh (c 74088) 1 1) 5 1) (sh (sh (c 636135191) 1 3) 6 1))
theorem cert_Eu : chk 47 [1, 3, 2, 2, 1, 1, 1] (cert 1 [(v 1), (v 1)] (v 2) [(kEu_0, Eq1), (kEu_1, Eq3), (kEu_2, cp)]) = true := by decide +kernel
theorem cert_Ev : chk 48 [1, 3, 2, 2, 1, 1, 1] (cert 1 [(v 1), (v 1)] (v 3) [(kEv_0, Eq1), (kEv_1, Eq3), (kEv_2, cp)]) = true := by decide +kernel
theorem cert_Ew : chk 47 [1, 4, 1, 1, 1, 2, 2] (cert 1 [(v 1)] (v 5) [(kEw_0, Eq0), (kEw_1, Eq2), (kEw_2, cp)]) = true := by decide +kernel
theorem cert_El : chk 46 [1, 4, 1, 1, 1, 2, 2] (cert 1 [(v 1), (v 1), (v 1)] (v 6) [(kEl_0, Eq0), (kEl_1, Eq2), (kEl_2, cp)]) = true := by decide +kernel
end Silent.Loc
