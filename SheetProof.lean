import Sheet
import FareProof
import SpecialProof
namespace Seven.Forest.Fare

theorem blank (yes : sheet [] lo hi a b=true) : Primary.Residue lo hi :=
  complete Page.vacuous yes

theorem marked (yes : sheet Page.special lo hi a b=true) : Primary.Residue lo hi :=
  complete Page.smallBatch yes

end Seven.Forest.Fare
