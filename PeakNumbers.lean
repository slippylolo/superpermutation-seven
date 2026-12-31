import SevenPlus.Sprint
import SevenPlus.PriceText
import SoloPeaks
import SevenPlus.PairWords
namespace Seven.SoloPeak
open ShortHoles

def seed := ("01234566 12340566 23401566 34012564 53402166 34025166 40253166 02534164 10254366 02541366 25410366 54102363 23540163".splitOn " ").map SoloLoss.tok

def placedIDs (i : Nat) (b : Bool) :=
  let rows := seed.map (Pairs.mapping (labels (Index.word i)))
  let paths := if b then Pairs.mirror rows else rows
  (Pairs.hits paths).map Pairs.cid

def placements := (List.range 5040).flatMap fun i => [placedIDs i false, placedIDs i true]

structure Card where
  code : WholeGate.Code
  reserve : Nat

def good (c : Card) (xs : List Nat) :=
  decide (1 < (xs.filter (fun i => c.code.mask.testBit i)).length ∨
    (xs.map c.code.p).sum ≤ c.reserve)

def checkCard (c : Card) :=
  decide (100*c.code.unit+c.code.cap+c.reserve < c.code.total) &&
    Sprint.payable c.code && placements.all (good c)

def card (rs : Lead.Path) (m eps r : Nat) (values : String) : Card :=
  ⟨⟨0,0,0,(Lead.mark rs).mask,false,false,100000,m,eps,WholeGate.unpack values⟩,r⟩
end Seven.SoloPeak
