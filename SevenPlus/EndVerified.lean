import SevenPlus.EndLiftProof
import SevenPlus.EndLabels
import PagesFixedEnd00



import PagesFixedEnd01



import PagesFixedEnd02



import PagesFixedEnd03




namespace Seven.EndNames

set_option maxRecDepth 8192 in
theorem paidAll : allEnds.all FlyEnd.priced = true :=
  FlyEnd.combine _ _ paid00
    (FlyEnd.combine _ _ paid01
    (FlyEnd.combine _ _ paid02
    (FlyEnd.combine _ _ paid03
    (FlyEnd.combine _ _ paid04
    (FlyEnd.combine _ _ paid05
    (FlyEnd.combine _ _ paid06
    (FlyEnd.combine _ _ paid07
    (FlyEnd.combine _ _ paid08
    (FlyEnd.combine _ _ paid09
    (FlyEnd.combine _ _ paid10
    (FlyEnd.combine _ _ paid11
    (FlyEnd.combine _ _ paid12
    (FlyEnd.combine _ _ paid13
    (FlyEnd.combine _ _ paid14 paid15))))))))))))))

theorem excluded : Reflection.ShortPrices :=
  FlyEnd.allShort allEnds labelsCovered paidAll

end Seven.EndNames
