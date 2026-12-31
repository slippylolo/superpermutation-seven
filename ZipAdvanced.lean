import ZipRoot
import ZipReady
namespace Seven.PositiveBridge.High.Zip

def wideCover (s : Flux.IndexSet) := splitTry true (Flux.listed s) 223 42 69 69
theorem fromCover (ok : wideCover s=true) : Flux.covered s=true := complete (splitOK ok)

def wideLong (num den depth : Nat) (cs : List WholeGate.Code) :=
  splitTry false (fun p=> !possible p || book cs p) num den depth 0 &&
    Tables.parallelLists cs direct
theorem fromLong (ok : wideLong num den depth cs=true) : stretch num den depth cs=true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact long_ok (Bool.and_eq_true_iff.mpr ⟨splitOK a,b⟩)

end Seven.PositiveBridge.High.Zip
