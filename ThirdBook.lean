import ExceptFused
import ExceptSwap
import ExceptReserve
namespace Seven.Except
structure Third where
  index : Nat
  debt : Nat
  steps : Nat
  best : Option Nat
  card : Revision

def thirds (body : String) :=
  (body.splitOn "\n").filterMap fun s =>
    match s.splitOn " " with
    | [label,cap,nums,b,extra,steps] =>
      some (Third.mk (WholeGate.decimal label) (WholeGate.decimal extra) (WholeGate.decimal steps)
        b.toNat? ⟨WholeGate.decimal cap,0,WholeGate.unpack nums⟩)
    | _ => none

def Third.correct (x : Third) :=
  match Lead.records[x.index]? with
  | none => false
  | some r =>
    let c := revised r x.card
    Sprint.payable c && swapTest c x.debt && LongScan.swapValid c r x.debt x.best x.steps

def GoodList (xs : List Nat) :=
  ∀ i ∈ xs, ∃ x : Third, x.index=i ∧ x.correct=true

def block (xs : List Third) (cols : List Nat) :=
  xs.all Third.correct && xs.map Third.index == cols

theorem block_ok (h : block xs cols=true) : GoodList cols := by
  simp only [block,Bool.and_eq_true,beq_iff_eq] at h
  intro i mem
  rw [←h.2] at mem
  obtain ⟨x,m,e⟩ := List.mem_map.mp mem
  exact ⟨x,e,List.all_eq_true.mp h.1 x m⟩

theorem GoodList.join (h : GoodList xs) (u : GoodList ys) : GoodList (xs++ys) := by
  intro i m
  rcases List.mem_append.mp m with t|t
  · exact h i t
  · exact u i t

def original (excluded : List Nat) (c : WholeGate.Code) :=
  excluded.contains c.pieces || swapTest c 0
end Seven.Except
