import LowTest
import Guide
namespace Seven.PositiveBridge.High

def stretch (num den depth : Nat) (cs : List WholeGate.Code) :=
  walk (Sole.stored plain) num den (fun p=> !possible p || book cs p)
    depth 0 true 0 0 0 [] && cs.all direct

def narrowTest (cs : List WholeGate.Code) := stretch 163 31 31 cs

end Seven.PositiveBridge.High
