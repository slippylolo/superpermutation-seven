import BoundScan
import SevenPlus.PathKeys
namespace Seven.Except.Low
def profile : Bounds := ⟨1,29,35,39,123,0,34⟩
def test (c : WholeGate.Code) (r : Lead.Record) := LongScan.boundValid c r profile
def screen := Tables.whichPath test
end Seven.Except.Low
