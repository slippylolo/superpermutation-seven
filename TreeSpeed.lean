import TreeStart
import TreeBill
import Stock
import ALane
import Recoil
import SponsorMarch
import Ripple
namespace Seven.Forest.Speed
open EndNames
def chart (d : Code) := Stock.direct d (TreeStart.fast d)
def narrower (d : Code) (q : Turbo.Book) (u : Turbo.Board) :=
  decide (d.c.cap ≤ d.c.unit ∧ d.c.unit ≤ 100000) &&
    !(ALane.scan q (ALane.walk q 137) 0 .usual u Turbo.lead)[1024]
def unrestricted (d : Code) (q : Turbo.Book) (u : Turbo.Board) :=
  decide (d.c.cap ≤ d.c.unit ∧ d.c.unit ≤ 100000) &&
    !(Turbo.scan q (Turbo.walk q 137) 0 u Turbo.lead)[1024]
def generic (d : Code) (q : Turbo.Book) (u : Turbo.Board) :=
  narrower d q u || unrestricted d q u
def forward (d : Code) (q : Turbo.Book) (u : Turbo.Board) :=
  !(SponsorMarch.run d ⟨q,d.c.unit,d.c.cap⟩ (Front.finalNode d.label) u 0
    (d.ceiling+d.offset) d.cost (EndCost.count d.label))[1024]
def backward (d : Code) (q : Turbo.Book) (u : Turbo.Board) :=
  Ripple.testBack d u ⟨q,d.c.unit,d.c.cap⟩ ||
    DDelta.testBack d (Tight.dues d) (DTable.simple d d.c.score)

def eligible (s : RapidCycles.Slice) (d : Code) (q : Turbo.Book) :=
  let u := TreeStart.fast d
  decide (d.label ≠ []) && Primary.cash d && RapidCycles.cached s d.c &&
    generic d q u && backward d q u
def donate (d : Code) (q : Turbo.Book) (rs : Pattern) :=
  SponsorMarch.test d q rs (TreeStart.fast {d with label:=rs})
def quickCard (s : RapidCycles.Slice) (d : Code) :=
  let flags := RapidCycles.flags d.c.mask
  let u := TreeStart.fast d
  let q := Stock.direct d u
  decide (d.label ≠ []) && Bill.payFlags d flags && RapidCycles.cachedFlags s d.c flags &&
    generic d q u && forward d q u && backward d q u
end Seven.Forest.Speed
