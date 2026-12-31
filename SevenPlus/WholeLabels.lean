import SevenPlus.Coordinates
import SevenPlus.AlignData

namespace Seven.Tables

def letters (_load : Unit := ()) := makeMap coordinates
def pick (i : Nat) : WholeGate.Witness := letters.getD i default

end Seven.Tables
