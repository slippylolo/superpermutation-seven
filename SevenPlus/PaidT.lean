import SevenPlus.Sections
import SevenPlus.TableT
import PagesPaidT00





namespace Seven.Tables
open WholeGate

set_option maxRecDepth 8192 in
theorem paidT : tableT.all economic = true :=
  allBoth economic _ _ paidT00
    (allBoth economic _ _ paidT01
    (allBoth economic _ _ paidT02
    (allBoth economic _ _ paidT03 paidT04)))

end Seven.Tables
