import Mm.CertDef
import Mm.LocF4
set_option maxRecDepth 1000000
namespace Silent.Loc
open Silent.E
def kF4u_0 : E := (sh (c 8827) 6 3)
def kF4u_1 : E := (sh (c 5848) 6 2)
def kF4u_2 : E := (sh (c 12001) 6 1)
def kF4u_3 : E := (c 4219)
def kF4u_4 : E := (sh (add (add (add (sh (c (-1358440470)) 0 1) (sh (c (-17146026793)) 2 1)) (sh (c 1151768970) 5 1)) (sh (sh (c 5141133990) 3 1) 6 1)) 6 7)
def kF4v_0 : E := (sh (c 13485) 6 3)
def kF4v_1 : E := (sh (c (-2769)) 6 2)
def kF4v_2 : E := (sh (c (-8526)) 6 1)
def kF4v_3 : E := (c 12163)
def kF4v_4 : E := (sh (add (add (add (sh (c (-3322774710)) 0 1) (sh (c (-41358138300)) 2 1)) (sh (c 2856287610) 5 1)) (sh (sh (c 12436042337) 3 1) 6 1)) 6 7)
def kF4w_0 : E := (sh (c 9521) 6 3)
def kF4w_1 : E := (sh (c (-7788)) 6 2)
def kF4w_2 : E := (sh (c 7194) 6 1)
def kF4w_3 : E := (c 8685)
def kF4w_4 : E := (sh (add (add (add (sh (c (-2547432180)) 0 1) (sh (c (-31902877080)) 2 1)) (sh (c 2177255447) 5 1)) (sh (sh (c 9580765860) 3 1) 6 1)) 6 7)
def kF4H_0 : E := (sh (c (-15635)) 6 3)
def kF4H_1 : E := (sh (c 3341) 6 2)
def kF4H_2 : E := (sh (c 832) 6 1)
def kF4H_3 : E := (c 11916)
def kF4H_4 : E := (sh (add (add (add (sh (c (-3381792373)) 0 1) (sh (c (-42240009600)) 2 1)) (sh (c 2897454240) 5 1)) (sh (sh (c 12692123280) 3 1) 6 1)) 6 7)
theorem cert_F4u : chk 51 [2, 1, 2, 2, 1, 2, 9] (cert 1 [(v 6), (v 6), (v 6), (v 6), (v 6), (v 6), (v 6)] (v 2) [(kF4u_0, F4q0), (kF4u_1, F4q1), (kF4u_2, F4q2), (kF4u_3, F4q3), (kF4u_4, cp)]) = true := by decide +kernel
theorem cert_F4v : chk 52 [2, 1, 2, 2, 1, 2, 9] (cert 1 [(v 6), (v 6), (v 6), (v 6), (v 6), (v 6), (v 6), (v 6)] (v 3) [(kF4v_0, F4q0), (kF4v_1, F4q1), (kF4v_2, F4q2), (kF4v_3, F4q3), (kF4v_4, cp)]) = true := by decide +kernel
theorem cert_F4w : chk 52 [2, 1, 2, 2, 1, 2, 9] (cert 1 [(v 6), (v 6), (v 6), (v 6), (v 6), (v 6), (v 6)] (v 5) [(kF4w_0, F4q0), (kF4w_1, F4q1), (kF4w_2, F4q2), (kF4w_3, F4q3), (kF4w_4, cp)]) = true := by decide +kernel
theorem cert_F4H : chk 52 [2, 1, 2, 2, 1, 2, 9] (cert 1 [(v 6), (v 6), (v 6), (v 6), (v 6), (v 6), (v 6)] (v 0) [(kF4H_0, F4q0), (kF4H_1, F4q1), (kF4H_2, F4q2), (kF4H_3, F4q3), (kF4H_4, cp)]) = true := by decide +kernel
end Silent.Loc
