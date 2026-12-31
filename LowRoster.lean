import LowBackup
import SevenPlus.Sections
namespace Seven.Except.Low
open Tables WholeGate

def resolved (cs : List Code) := ∀ c ∈ cs, ∀ r, Lead.records[c.pieces]? = some r → LowPass c r

theorem join (s t : List Code) (h : resolved s) (g : resolved t) : resolved (s++t) := by
  intro c m
  exact (List.mem_append.mp m).elim (h c) (g c)

theorem ordinary (m : cs.all screen = true) : resolved cs := by
  intro c hc r e
  have ok := List.all_eq_true.mp m _ hc
  simp only [screen,whichPath,e,Bool.and_eq_true] at ok
  exact Or.inl ok.2

abbrev Fix := Nat → Option (Revision × Nat)
def solve (f : Fix) (c : Code) :=
  match f c.pieces with
  | none => screen c
  | some (v,d) => whichPath (fun _ r => backupLow r v d) c

theorem remedy (h : cs.all (solve f) = true) : resolved cs := by
  intro c hc r find
  have ok := List.all_eq_true.mp h c hc
  cases e : f c.pieces with
  | none =>
    simp only [solve,e,screen,whichPath,find,Bool.and_eq_true] at ok
    exact Or.inl ok.2
  | some w =>
    obtain ⟨v,d⟩ := w
    simp only [solve,e,whichPath,find,Bool.and_eq_true] at ok
    exact Or.inr ⟨v,d,ok.2⟩
end Seven.Except.Low
