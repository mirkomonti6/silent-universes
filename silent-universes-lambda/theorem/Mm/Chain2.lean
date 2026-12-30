import Mm.F
import Mm.Hom
set_option maxRecDepth 100000
namespace Silent
open E
theorem chain2 : chkH 38 [7, 1, 6, 11, 12, 6, 4] [1, 1, 2, 1, 0, 2, 2] 1 (add (lie flow F2 6) (mul (c (-1)) F3)) = true := by decide +kernel
end Silent
