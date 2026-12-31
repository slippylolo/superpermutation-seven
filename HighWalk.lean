import SevenPlus.WholeGate
import SevenPlus.LeadSearch

namespace Seven.PositiveBridge.High
open Fast

abbrev Path := List Row
abbrev Search := Nat → Bool → Nat → Nat → Nat → Path → Bool
abbrev Offer := Path → Bool

def plain := Fast.table 0 0 Index.cls (fun _=>1)
def latch (v j : Nat) := Index.packed v / 8 % 8 == Index.packed (Index.next v j) / 4096 % 8
def lock := Sole.read (Sole.grid 5 latch) latch
def reserved (t : Table) (v k : Nat) := (t.get v (if k=5 then 6 else k)).mask

def process (t : Table) (num den : Nat) (more : Search)
    (v : Nat) (allow : Bool) (used len mass : Nat) (pre : Path) (k : Nat) :=
  if (k=6 ∧ !allow) ∨ num*(len+1)>den*(mass+k) then true else
  let mask := reserved t v k
  if used &&& mask != 0 then true else
  let w := (t.get v k).last
  all5 fun j =>
    let ready := lock w j
    if k=6 ∧ !ready then true else
    more (t.next w j) ready (used ||| mask) (len+1) (mass+k) ((v,k)::pre)

def stop (offer : Offer) (v : Nat) (allow : Bool) (len mass : Nat) (pre : Path) :=
  if v=0 ∧ allow ∧ 21 ≤ len ∧ 5*len+7 ≤ mass then offer pre.reverse else true

def walk (t : Table) (num den : Nat) (offer : Offer) : Nat → Search
  | 0,v,b,_,n,m,pre => stop offer v b n m pre
  | d+1,v,b,s,n,m,pre =>
    stop offer v b n m pre &&
    (List.range 6).all fun i => process t num den (walk t num den offer d) v b s n m pre (i+1)

def covered (num den : Nat) (offer : Offer) :=
  walk (Sole.stored plain) num den offer 135 0 true 0 0 0 []

def book (cs : List WholeGate.Code) (pre : Path) : Bool :=
  let mask := (Lead.mark pre).mask
  cs.any fun c => c.rows == pre.length && c.mask == mask

def good (c : WholeGate.Code) : Bool :=
  c.payable && c.excess == 0 &&
  decide ((137:Int)*c.unit + c.cap < (c.unit:Int)*(c.rows+1) + c.total)

end Seven.PositiveBridge.High
