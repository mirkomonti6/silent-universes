import Mm.F
import Mm.Hom
set_option maxRecDepth 100000
namespace Silent
open E
theorem chain0 : chkH 29 [5, 1, 5, 9, 10, 5, 3] [1, 1, 2, 1, 0, 2, 2] 1 (add (lie flow F0 6) (mul (c (-1)) F1)) = true := by decide +kernel
end Silent
