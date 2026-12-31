import ExceptRestore
import SevenPlus.PriceText
import SevenPlus.LeadChecked
namespace Seven.Except

structure Revision where
  cap : Nat
  best : Nat
  nums : Array Nat

def revised (r : Lead.Record) (a : Revision) : WholeGate.Code :=
  ⟨0,r.size,0,r.mask,false,false,100000,a.cap,0,a.nums⟩

def parseRev (body : String) :=
  (body.splitOn "\n").map fun row =>
    match row.splitOn " " with
    | [c,b,p] => Revision.mk (WholeGate.decimal c) (WholeGate.decimal b) (WholeGate.unpack p)
    | _ => Revision.mk 0 0 #[]

def okTicket (x : Ticket) (a : Revision) :=
  match Lead.records[x.index]? with
  | none => false
  | some r => rescue x (revised r a) r

def reserveOK : List Ticket → List Revision → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, a::as => okTicket x a && reserveOK xs as

theorem help (ok : reserveOK xs vars=true) (mem : x∈xs) (found : Lead.records[x.index]?=some r) :
    ∃ d, rescue x d r=true := by
  induction xs generalizing vars with
  | nil => simp at mem
  | cons t ts ih =>
    cases vars with
    | nil => simp [reserveOK] at ok
    | cons a bs =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|mem
      · rw [okTicket,found] at first;exact ⟨_,first⟩
      · exact ih last mem
end Seven.Except
