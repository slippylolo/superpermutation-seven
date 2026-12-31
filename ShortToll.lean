import TallToll
namespace Seven.SoloTall
open SoloPeak (Card)
def shortAll (n : Nat) (f : Lead.Path → Card) :=
  (SoloPeak.patterns n).all (fun a => decide ((f a).code.mask = (Lead.mark a).mask ∧ (a.headD (0,0)).1=0)
    && test n (Lead.height a - 29) (f a))
end Seven.SoloTall
