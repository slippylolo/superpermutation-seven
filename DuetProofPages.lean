import SevenPlus.ParallelLists
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
namespace Seven.PositiveBridge.Second

def routeJob (p : Page) := 
  Seven.Tables.parallelLists (read x.groups decoder p.start p.count p.src) PairPay.check

theorem routedPage (p : Page) (h : routeJob p=true) :
    tests PairPay.check x.groups decoder p = true := by
  unfold tests
  exact Seven.Tables.checkedLists _ _ h

end Seven.PositiveBridge.Second
