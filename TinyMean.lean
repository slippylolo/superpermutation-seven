import SevenPlus.MicroCycle
import TinyCheck

namespace Seven.Tiny
open ShortHoles Prefix ClassTree
open Micro (tokens token)

def deviation (rs : List Row) : Int :=
  20*(states rs).length - 107*rs.length

@[simp] theorem dev_nil : deviation [] = 0 := by simp [deviation,states]
theorem dev_append (a b : List Row) :
    deviation (a++b) = deviation a + deviation b := by
  simp only [deviation,states,List.flatMap_append,List.length_append,Int.natCast_add,Int.mul_add]
  omega

def Rises (rs : List Row) := ∀ a b, rs = a++b → 0 ≤ deviation a
def Falls (rs : List Row) := ∀ a b, rs = a++b → deviation b ≤ 0

theorem minimum (rs : List Row) :
    ∃ l r, rs = l++r ∧ Falls l ∧ Rises r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [Falls],by simp [Rises]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : deviation (x::l) ≤ 0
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
          rw [e,←List.cons_append,dev_append]
          omega
        · have := hl ys u e
          rw [e,←List.cons_append,dev_append] at low
          omega

theorem rotate_mean (h : 0 ≤ deviation rs) : ∃ a b, rs = a++b ∧ Rises (b++a) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := minimum rs
  rw [dev_append] at h
  refine ⟨a,b,rfl,?_⟩
  intro u v e
  rcases List.append_eq_append_iff.mp e with ⟨t,eu,ea⟩|⟨t,eb,ev⟩
  · have := ha t v ea
    rw [ea,dev_append] at h
    rw [eu,dev_append]
    omega
  · exact hb u t eb

theorem viability (x : Word) (ps : List Step)
    (l rs : List Row) (matchRows : tokens x ps = rs.map token)
    (good : Rises (l++rs)) (sz : 5*(l++rs).length+7 ≤ (states (l++rs)).length) :
    viable l.length (states l).length ps := by
  induction ps generalizing x l rs with
  | nil =>
    have : rs=[] := by simpa [tokens] using matchRows.symm
    simpa [this,viable] using sz
  | cons p ps ih =>
    cases rs with
    | nil => simp [tokens] at matchRows
    | cons r rs =>
      have a := (List.cons.inj matchRows).1
      have b := (List.cons.inj matchRows).2
      have k : p.1.val+1 = r.2 := congrArg Prod.snd a
      have eq : l ++ r::rs = (l++[r])++rs := by simp
      rw [eq] at good sz
      have pos := good (l++[r]) rs rfl
      have rest := ih _ _ _ b good sz
      have len : (states (l++[r])).length = (states l).length + (p.1.val+1) := by
        simp [states,visits,k]
      have cnt : (l++[r]).length = l.length+1 := by simp
      rw [deviation,len,cnt] at pos
      rw [len,cnt] at rest
      refine ⟨?_,rest⟩
      omega

end Seven.Tiny
