import Mm.F
import Mm.Hom
set_option maxRecDepth 100000
namespace Silent
open E
theorem chain3 : chkH 44 [8, 1, 6, 12, 13, 6, 4] [1, 1, 2, 1, 0, 2, 2] 1 (add (lie flow F3 6) (mul (c (-1)) F4)) = true := by decide +kernel
end Silent
