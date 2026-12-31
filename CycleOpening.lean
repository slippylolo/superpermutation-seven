import SevenPlus.MicroPack
import SevenPlus.SparseCases
namespace Seven.PositiveBridge
open Prefix ClassTree

private def deviation (n b : Int) (rs : List Row) :=
  n*((states rs).length:Int) - b*(rs.length:Int)

@[simp] theorem dev_nil : deviation N B [] = 0 := by simp [deviation,states]
theorem dev_append (a b : List Row) :
    deviation N B (a++b) = deviation N B a + deviation N B b := by
  simp only [deviation,states,List.flatMap_append,List.length_append,Int.natCast_add,Int.mul_add]
  omega

def Rises (N B : Int) (rs : List Row) := ∀ a b, rs = a++b → 0 ≤ deviation N B a
def Falls (N B : Int) (rs : List Row) := ∀ a b, rs = a++b → deviation N B b ≤ 0

theorem minimum (N B : Int) (rs : List Row) :
    ∃ l r, rs = l++r ∧ Falls N B l ∧ Rises N B r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [Falls],by simp [Rises]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : deviation N B (x::l) ≤ 0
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

theorem rotate_mean (h : 0 ≤ deviation N B rs) : ∃ a b, rs = a++b ∧ Rises N B (b++a) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := minimum N B rs
  rw [dev_append] at h
  refine ⟨a,b,rfl,?_⟩
  intro u v e
  rcases List.append_eq_append_iff.mp e with ⟨t,eu,ea⟩|⟨t,eb,ev⟩
  · have := ha t v ea
    rw [ea,dev_append] at h
    rw [eu,dev_append]
    omega
  · exact hb u t eb

private theorem rotateBlocks (a b : List V) (h : Cuts.Rot w (a++b)) :
    Cuts.Rot w (b++a) := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x xs ih =>
    have step : ∀ l : List V, Cuts.Rot w (x::l) → Cuts.Rot w (l++[x]) := by
      intro l hx
      cases l with
      | nil => exact hx
      | cons y ys => exact .step hx
    have hh := step (xs++b) h
    rw [List.append_assoc] at hh
    simpa [List.append_assoc] using ih _ hh

structure Opening (j : List V) (rs : List Row) (y : V) : Prop where
  turn : Cuts.Rot j (states rs)
  route : Micro.Route y rs y
  simple : ClassTree.simple cls (states rs)
  cost : cycleCost j = (rs.length:Int)+1
  mass : (states rs).length = j.length
  mean : ∀ a b, rs = a++b →
    (j.length:Int)*(a.length:Int) ≤ (rs.length:Int)*((states a).length:Int)

theorem opening (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j) : ∃ rs y, Opening j rs y := by
  obtain ⟨sp,two⟩ := Micro.treeCycles q.tree j mem
  have np : cycleCost j ≠ 1 := by
    intro eq;have := (Cuts.purePassive sp two eq).2;omega
  obtain ⟨r,rs,rot,seams⟩ := Micro.packLight j sp two ((Micro.noHeavy q hi lb).2 j mem) np
  have c := Micro.costProfile seams
  rw [rot.cost] at c
  have ne : rs ≠ [] := by
    intro empty
    have len := rot.perm.length_eq
    have := seams.size.2
    simp [empty,states,visits] at len c
    unfold Cuts.gain Cuts.mass at pos
    omega
  have closed := Micro.closedRoute seams ((rot.perm.map cls).nodup_iff.mpr sp) ne
  have z : 0 ≤ deviation ((r::rs).length:Int) (j.length:Int) (r::rs) := by
    rw [deviation,rot.perm.length_eq,Int.mul_comm];omega
  obtain ⟨a,b,e,mean⟩ := rotate_mean z
  rw [e] at closed
  obtain ⟨y,l,t⟩ := (Micro.route_append _ _ _ _).mp closed
  have route := (Micro.route_append y y b a).mpr ⟨r.1,t,l⟩
  have shift : Cuts.Rot j (states (b++a)) := by
    rw [e,states,List.flatMap_append] at rot
    rw [states,List.flatMap_append]
    exact rotateBlocks _ _ rot
  have k : (r::rs).length = (b++a).length := by simp [e,Nat.add_comm]
  refine ⟨b++a,y,shift,route,(shift.perm.map cls).nodup_iff.mpr sp,by omega,
    shift.perm.length_eq,?_⟩
  intro l t eq
  have high := mean l t eq
  rw [deviation,k] at high
  omega

end Seven.PositiveBridge
