import SevenPlus.ZeroMemo
import SevenPlus.IndexRules
import SevenPlus.Small
import SevenPlus.LossData
namespace Seven.ZeroLoss
structure Card where
  rows : List Fast.Row
  maximum : Nat
  prices : Array Nat

def Card.p (c : Card) (i : Nat) := c.prices[i]?.getD 0

def toID (t : Micro.Token) : Fast.Row := (Index.rank t.1,t.2)
def card (data : Array (Nat × Array Nat)) (p : List Micro.Token) : Card :=
  let values := data[SmallLoss.zeroPatterns.idxOf p]?.getD (0,#[])
  ⟨p.map toID,values.1,values.2⟩
def valid (c : Card) : Bool :=
  let a := Prices135.Cert.seedMask c.rows
  let t := stored (Fast.table 100000 c.maximum Index.cls c.p)
  decide (c.maximum ≤ 100000) &&
  decide (13700000 + c.maximum < ((List.range 720).map c.p).sum + 100000*(c.rows.length+1)) &&
  (List.range 720).all (fun i => (c.p i == 0) == a.testBit i) &&
  (List.range 840).all (fun i => !(t.get (6*i) 6).distinct ||
    (List.range 6).all fun j => decide ((t.get (6*i) 6).pay ≤ 100000 + c.p (Index.cls (6*i+j)))) &&
  (List.range 5040).all (fun i => Fast.scan t 0 720 i 0 0 0)
end Seven.ZeroLoss
