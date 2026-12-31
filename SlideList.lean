import Slide00
import Slide01
import Slide02
import Slide03
import Slide04
import Slide05
import Slide06
import Slide07
import Slide08
import Slide09
import Slide10
import Slide11
import Slide12
import Slide13
import Slide14
namespace Seven.Scale
def proposals := sample00 ++ sample01 ++ sample02 ++ sample03 ++ sample04 ++ sample05 ++ sample06 ++ sample07 ++ sample08 ++ sample09 ++ sample10 ++ sample11 ++ sample12 ++ sample13 ++ sample14
theorem checks : proposals.all trial = true := by
  simp only [proposals,List.all_append,Bool.true_and,covered00,
    covered01,
    covered02,
    covered03,
    covered04,
    covered05,
    covered06,
    covered07,
    covered08,
    covered09,
    covered10,
    covered11,
    covered12,
    covered13,
    covered14]
end Seven.Scale
