import SevenPlus.Sections
import SevenPlus.TableW
import SevenPlus.PaidW00
import SevenPlus.PaidW01
import SevenPlus.PaidW02
import SevenPlus.PaidW03
import SevenPlus.PaidW04
import SevenPlus.PaidW05
import SevenPlus.PaidW06
import SevenPlus.PaidW07
import SevenPlus.PaidW08

namespace Seven.Tables
open WholeGate

set_option maxRecDepth 8192 in
theorem paidW : tableW.all whole = true :=
  allBoth whole _ _ paidW00
    (allBoth whole _ _ paidW01
    (allBoth whole _ _ paidW02
    (allBoth whole _ _ paidW03
    (allBoth whole _ _ paidW04
    (allBoth whole _ _ paidW05
    (allBoth whole _ _ paidW06
    (allBoth whole _ _ paidW07 paidW08)))))))

end Seven.Tables
