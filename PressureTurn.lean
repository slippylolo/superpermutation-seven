import SparsePayment
import CycleOpening
namespace Seven.PositiveBridge.Toll
open Prefix ClassTree Payment

def deviation (p : K → Nat) (n b : Int) (rs : List Row) :=
  n*value p (states rs) - b*(rs.length:Int)

@[simp] theorem dev_nil : deviation p N B [] = 0 := by simp [deviation,states,value]
theorem dev_append (a b : List Row) :
    deviation p N B (a++b) = deviation p N B a + deviation p N B b := by
  simp only [deviation,states,List.flatMap_append,List.length_append,Int.natCast_add,Int.mul_add,valueAppend]
  omega

def Rises (p : K → Nat) (N B : Int) (rs : List Row) := ∀ a b, rs = a++b → 0 ≤ deviation p N B a
def Falls (p : K → Nat) (N B : Int) (rs : List Row) := ∀ a b, rs = a++b → deviation p N B b ≤ 0

theorem minimum (p : K → Nat) (N B : Int) (rs : List Row) :
    ∃ l r, rs = l++r ∧ Falls p N B l ∧ Rises p N B r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [Falls],by simp [Rises]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : deviation p N B (x::l) ≤ 0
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

theorem rotate_mean (h : 0 ≤ deviation p N B rs) : ∃ a b, rs = a++b ∧ Rises p N B (b++a) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := minimum p N B rs
  rw [dev_append] at h
  refine ⟨a,b,rfl,?_⟩
  intro u v e
  rcases List.append_eq_append_iff.mp e with ⟨t,eu,ea⟩|⟨t,eb,ev⟩
  · have := ha t v ea
    rw [ea,dev_append] at h
    rw [eu,dev_append]
    omega
  · exact hb u t eb

def raise (p : K → Nat) (f : Nat) (a : K) := max (p a) f

private theorem raiseSum (xs : List K) (p : K → Nat) (f : Nat) :
    sum (weight p) xs ≤ sum (weight (raise p f)) xs ∧
    (xs ≠ [] → sum (weight p) xs - (Payment.least p xs:Int) + (f:Int) ≤ sum (weight (raise p f)) xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have w : weight p x ≤ weight (raise p f) x ∧ (f:Int) ≤ weight (raise p f) x := by
      unfold Payment.weight raise; omega
    simp only [Payment.cons]
    refine ⟨by omega,?_⟩
    intro _
    have vx : weight p x = p x := rfl
    cases xs with
    | nil => simp only [Payment.nil,Payment.least];omega
    | cons y ys =>
      have := ih.2 (by simp)
      rw [Payment.least]
      omega

theorem weightedOpening {W : Int} (h : Opening j rs y) (ne : j ≠ [])
    (passes : W ≤ pressure p U j) (f : Nat) :
    ∃ ts z, (states ts).Perm j ∧ Micro.Route z ts z ∧ simple cls (states ts) ∧
      cycleCost j = (ts.length:Int)+1 ∧
      ∀ a b, ts = a++b → (a.length:Int)*(W+f) ≤
        (ts.length:Int)*(value (raise p f) (states a)-U*a.length) := by
  have r := (raiseSum (j.map cls) p f).2 (by simpa using ne)
  change newValue p j + f ≤ value (raise p f) j at r
  unfold pressure at passes
  rw [h.cost,Int.add_sub_cancel] at passes
  have eq : value (raise p f) (states rs) = value (raise p f) j :=
    permSum _ (h.turn.perm.map cls)
  let B := U*(rs.length:Int)+W+f
  have ineq : 0 ≤ deviation (raise p f) (rs.length:Int) B rs := by
    rw [deviation,eq,Int.mul_comm B]
    have := Int.mul_le_mul_of_nonneg_left (show B ≤ value (raise p f) j by unfold B;omega)
      (show 0 ≤ (rs.length:Int) by omega)
    omega
  obtain ⟨l,t,e,mean⟩ := rotate_mean ineq
  have closed := h.route
  rw [e] at closed
  obtain ⟨z,u,v⟩ := (Micro.route_append _ _ _ _).mp closed
  have shift : (states (t++l)).Perm (states rs) := by
    simp only [e,states,List.flatMap_append]
    exact List.perm_append_comm
  have size : rs.length = (t++l).length := by simp [e,Nat.add_comm]
  refine ⟨t++l,z,shift.trans h.turn.perm,(Micro.route_append _ _ _ _).mpr ⟨y,v,u⟩,
    (shift.map cls).nodup_iff.mpr h.simple,by rw [←size,h.cost],?_⟩
  intro a b cut
  have high := mean a b cut
  unfold deviation B at high
  rw [←size,Int.mul_sub,←Int.mul_assoc,Int.mul_comm (rs.length:Int) U,Int.mul_comm (a.length:Int)]
  simp only [Int.add_mul] at *
  omega
end Seven.PositiveBridge.Toll
