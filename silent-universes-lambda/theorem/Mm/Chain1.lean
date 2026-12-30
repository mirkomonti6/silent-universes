import Mm.F
import Mm.Hom
set_option maxRecDepth 100000
namespace Silent
open E
theorem chain1 : chkH 34 [6, 1, 5, 10, 10, 5, 3] [1, 1, 2, 1, 0, 2, 2] 1 (add (lie flow F1 6) (mul (c (-1)) F2)) = true := by decide +kernel
end Silent
