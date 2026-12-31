import SevenPlus.LeadSearch
import SevenPlus.LeadData
namespace Seven.Lead
def records (_load : Unit := ()) := decode source

theorem ok : records.size = 16642 ∧ checked records = true := by native_decide
end Seven.Lead
