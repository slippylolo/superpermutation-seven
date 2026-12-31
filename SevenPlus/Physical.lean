import SevenPlus.Book
import SevenPlus.Decode
import SevenPlus.Bitmap

namespace Beginnings.Scopes

def pages (_load : Unit := ()) : Array (Array String) := encoded.map fun text => (text.splitOn ".").toArray

def textFor (i : Nat) :=
  ((((pages[i/256]?).getD #[])[i%256]?).getD "-")

def job : Program := fun i last => interpret (textFor i) last

end Beginnings.Scopes
