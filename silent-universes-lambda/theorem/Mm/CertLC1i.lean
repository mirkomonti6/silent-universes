import Mm.CertDef
import Mm.LocC1idef
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def kC1iu_0 : E := (add (add (sh (sh (c (-15835)) 1 1) 2 1) (sh (sh (c (-351)) 1 2) 3 1)) (sh (sh (c 13618) 1 1) 5 1))
def kC1iu_1 : E := (add (add (sh (c (-9884)) 2 1) (sh (sh (c 8796) 1 1) 3 1)) (sh (c (-7622)) 5 1))
def kC1iu_2 : E := (sh (sh (c (-15365)) 1 1) 5 1)
def kC1iu_3 : E := (add (add (sh (c (-13734)) 2 1) (sh (sh (c 210) 1 1) 3 1)) (sh (c (-6967)) 5 1))
def kC1iu_4 : E := (add (add (sh (sh (c (-5652109)) 1 1) 2 3) (sh (add (sh (sh (c (-384776028)) 1 2) 2 2) (sh (add (sh (sh (c (-115698996)) 1 3) 2 1) (sh (sh (c (-10478160)) 1 4) 3 1)) 3 1)) 3 1)) (sh (add (add (sh (sh (c 326024244) 1 1) 2 2) (sh (add (sh (sh (c (-166510134)) 1 2) 2 1) (sh (sh (c (-64358658)) 1 3) 3 1)) 3 1)) (sh (add (add (sh (sh (c 158355162) 1 1) 2 1) (sh (sh (c 15534666) 1 2) 3 1)) (sh (sh (c (-2360232)) 1 1) 5 1)) 5 1)) 5 1))
def kC1iv_0 : E := (add (add (sh (sh (c (-3350)) 1 1) 2 1) (sh (sh (c (-7483)) 1 2) 3 1)) (sh (sh (c 7494) 1 1) 5 1))
def kC1iv_1 : E := (add (add (sh (c (-15582)) 2 1) (sh (sh (c 4754) 1 1) 3 1)) (sh (c (-8721)) 5 1))
def kC1iv_2 : E := (sh (sh (c 2218) 1 1) 5 1)
def kC1iv_3 : E := (add (add (sh (c (-9321)) 2 1) (sh (sh (c 13877) 1 1) 3 1)) (sh (c 6701) 5 1))
def kC1iv_4 : E := (add (add (sh (sh (c (-22170834)) 1 1) 2 3) (sh (add (sh (sh (c (-299852658)) 1 2) 2 2) (sh (add (sh (sh (c 312857748) 1 3) 2 1) (sh (sh (c 149287067) 1 4) 3 1)) 3 1)) 3 1)) (sh (add (add (sh (sh (c 184349466) 1 1) 2 2) (sh (add (sh (sh (c (-156233070)) 1 2) 2 1) (sh (sh (c 53430678) 1 3) 3 1)) 3 1)) (sh (add (add (sh (sh (c (-186490080)) 1 1) 2 1) (sh (sh (c (-15381198)) 1 2) 3 1)) (sh (sh (c 2683044) 1 1) 5 1)) 5 1)) 5 1))
def kC1iw_0 : E := (add (add (sh (sh (c (-10545)) 1 1) 2 1) (sh (sh (c (-7654)) 1 2) 3 1)) (sh (sh (c (-11284)) 1 1) 5 1))
def kC1iw_1 : E := (add (add (sh (c (-12308)) 2 1) (sh (sh (c 7457) 1 1) 3 1)) (sh (c 6329) 5 1))
def kC1iw_2 : E := (sh (sh (c (-15085)) 1 1) 5 1)
def kC1iw_3 : E := (add (add (sh (c (-5586)) 2 1) (sh (sh (c (-2780)) 1 1) 3 1)) (sh (c 4410) 5 1))
def kC1iw_4 : E := (add (add (sh (sh (c (-20226024)) 1 1) 2 3) (sh (add (sh (sh (c (-163530738)) 1 2) 2 2) (sh (add (sh (sh (c (-106374492)) 1 3) 2 1) (sh (sh (c (-42367752)) 1 4) 3 1)) 3 1)) 3 1)) (sh (add (add (sh (sh (c 130246704) 1 1) 2 2) (sh (add (sh (sh (c 230143788) 1 2) 2 1) (sh (sh (c 50435406) 1 3) 3 1)) 3 1)) (sh (add (add (sh (sh (c (-103143726)) 1 1) 2 1) (sh (sh (c (-10864476)) 1 2) 3 1)) (sh (sh (c 1455047) 1 1) 5 1)) 5 1)) 5 1))
theorem cert_C1iu : chk 47 [1, 5, 4, 4, 1, 4, 1] (cert 1 [(v 1)] (pow (v 2) 3) [(kC1iu_0, C1iq0), (kC1iu_1, C1iq1), (kC1iu_2, C1iq2), (kC1iu_3, C1iq3), (kC1iu_4, cp)]) = true := by decide +kernel
theorem cert_C1iv : chk 47 [1, 5, 4, 4, 1, 4, 1] (cert 1 [(v 1), (v 1), (v 1), (v 1)] (pow (v 3) 3) [(kC1iv_0, C1iq0), (kC1iv_1, C1iq1), (kC1iv_2, C1iq2), (kC1iv_3, C1iq3), (kC1iv_4, cp)]) = true := by decide +kernel
theorem cert_C1iw : chk 46 [1, 5, 4, 4, 1, 4, 1] (cert 1 [(v 1)] (pow (v 5) 3) [(kC1iw_0, C1iq0), (kC1iw_1, C1iq1), (kC1iw_2, C1iq2), (kC1iw_3, C1iq3), (kC1iw_4, cp)]) = true := by decide +kernel
end Silent.Loc
