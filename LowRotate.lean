import SevenPlus.IntervalTests
namespace Seven.LowLoss
open Prefix Cuts.Early.Interval
@[simp] theorem emptySurplus : surplus p U [] = 0 := by simp [surplus,states,Payment.value]
def Rises (N : K → Nat) (B : Int) (rs : List Row) := ∀ a b, rs = a++b → 0 ≤ surplus N B a
def Falls (N : K → Nat) (B : Int) (rs : List Row) := ∀ a b, rs = a++b → surplus N B b ≤ 0

theorem minimum (N : K → Nat) (B : Int) (rs : List Row) :
    ∃ l r, rs = l++r ∧ Falls N B l ∧ Rises N B r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [Falls],by simp [Rises]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : surplus N B (x::l) ≤ 0
    · refine ⟨x::l,r,rfl,?_,hr⟩
      intro a b eq
      cases a with
      | nil => simp at eq; rw [←eq]; exact low
      | cons _ as => exact hl _ _ (List.cons.inj eq).2
    · refine ⟨[],x::(l++r),rfl,by simp [Falls],?_⟩
      intro a b eq
      cases a with
      | nil => simp
      | cons y ys =>
        obtain ⟨rfl,parts⟩ := List.cons.inj eq
        rcases List.append_eq_append_iff.mp parts with ⟨u,e,f⟩|⟨u,e,f⟩
        · have nonneg := hr u b f
          rw [e,←List.cons_append,surplusAdd]
          omega
        · have := hl ys u e
          rw [e,←List.cons_append,surplusAdd] at low
          omega

theorem rotate_mean (h : 0 ≤ surplus N B rs) : ∃ a b, rs = a++b ∧ Rises N B (b++a) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := minimum N B rs
  rw [surplusAdd] at h
  refine ⟨a,b,rfl,?_⟩
  intro u v e
  rcases List.append_eq_append_iff.mp e with ⟨t,eu,ea⟩|⟨t,eb,ev⟩
  · have := ha t v ea
    rw [ea,surplusAdd] at h
    rw [eu,surplusAdd]
    omega
  · exact hb u t eb


end Seven.LowLoss
