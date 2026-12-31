import SevenPlus.StringDemand
namespace Seven.PositiveBridge
open Prefix ClassTree Cuts.Early.Interval

structure Crossing (p : K → Nat) (U : Int) (a : List Row) : Prop where
  over : U < surplus p U a
  proper : ∀ l mid r, a = l++mid++r → mid.length < a.length → surplus p U mid ≤ U

theorem Crossing.up (c : Crossing p U a) (e : a = l++r) (ne : l ≠ []) :
    0 < surplus p U l := by
  have small : r.length < a.length := by
    rw [e,List.length_append];have := List.length_pos_iff.mpr ne;omega
  have low := c.proper l r [] (by simpa using e) small
  have hi := c.over
  rw [e,surplusAdd] at hi
  omega

theorem Crossing.nonempty (c : Crossing p U a) (hu : 0 ≤ U) : a ≠ [] := by
  intro empty
  have := c.over
  simp [empty,surplus,states,Payment.value] at this
  omega

theorem minimal (a : List Row) (over : U < surplus p U a) :
    ∃ l mid r, a = l++mid++r ∧ Crossing p U mid := by
  by_cases fail : ∃ l mid r, a = l++mid++r ∧ mid.length < a.length ∧ U < surplus p U mid
  · obtain ⟨l,m,r,eq,sm,more⟩ := fail
    obtain ⟨i,n,j,split,c⟩ := minimal m more
    exact ⟨l++i,n,j++r,by simp [eq,split,List.append_assoc],c⟩
  · refine ⟨[],a,[],by simp,over,?_⟩
    intro i n j e sm
    by_cases bad : U < surplus p U n
    · exact (fail ⟨i,n,j,e,sm,bad⟩).elim
    · omega
termination_by a.length

structure Proposal (j : List V) (p : K → Nat) (U : Int) : Prop where
  scale : 0 ≤ U
  zero : ∀ c, hits cls j c → p c = 0
  lines : Payment.pureTest p j U 0
  strict : U*(138-cycleCost j) < Payment.full p

structure Duet (j : List V) (mid : List Row) (p : K → Nat) (U A : Int) : Prop where
  scale : 0 ≤ U
  zero : ∀ c, hits cls j c ∨ hits cls (states mid) c → p c = 0
  lines : ∀ v, simple cls v → v.length = 6 → cycleCost v = 1 →
    atMostOne cls j v → atMostOne cls (states mid) v → Payment.newValue p v ≤ U
  strings : ∀ v, Cuts.good v → atMostOne cls j v → atMostOne cls (states mid) v →
    Payment.value p v ≤ U*Cuts.charge v
  arms : ∀ l r, Dense.Valid (l++mid++r) → atMostOne cls j (states (l++mid++r)) →
    surplus p U l + surplus p U r ≤ 2*A
  strict : U*(137-cycleCost j-(mid.length:Int))+2*A < Payment.full p

def CrossTests (j : List V) (p : K → Nat) (U : Int) :=
  ∀ mid : List Row, Dense.Valid mid → atMostOne cls j (states mid) → Crossing p U mid →
    ∃ price unit A, Duet j mid price unit A
end Seven.PositiveBridge
