import SevenPlus.MicroRows

namespace Seven.Micro
open ShortHoles Prefix ClassTree

def deviation (N : Nat) (rs : List Row) : Int :=
  (N:Int) * (states rs).length - (5*(N:Int)+4)*rs.length

@[simp] theorem dev_nil (N : Nat) : deviation N [] = 0 := by simp [deviation,states]
theorem dev_append (N : Nat) (a b : List Row) :
    deviation N (a++b) = deviation N a + deviation N b := by
  simp only [deviation,states,List.flatMap_append,List.length_append,Int.natCast_add,Int.mul_add]
  omega

def Rises (N : Nat) (rs : List Row) := ∀ a b, rs = a++b → 0 ≤ deviation N a
def Falls (N : Nat) (rs : List Row) := ∀ a b, rs = a++b → deviation N b ≤ 0

theorem minimum (N : Nat) (rs : List Row) :
    ∃ l r, rs = l++r ∧ Falls N l ∧ Rises N r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [Falls],by simp [Rises]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : deviation N (x::l) ≤ 0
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

theorem rotate_mean (h : deviation N rs = 0) : ∃ a b, rs = a++b ∧ Rises N (b++a) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := minimum N rs
  rw [dev_append] at h
  refine ⟨a,b,rfl,?_⟩
  intro u v e
  rcases List.append_eq_append_iff.mp e with ⟨t,eu,ea⟩|⟨t,eb,ev⟩
  · have := ha t v ea
    rw [ea,dev_append] at h
    rw [eu,dev_append]
    omega
  · exact hb u t eb

theorem tokens_length (x : Word) (ps : List Step) : (tokens x ps).length = ps.length := by
  induction ps generalizing x <;> simp_all [tokens]

theorem viability (x : Word) (ps : List Step) (N : Nat)
    (l rs : List Row) (matchRows : tokens x ps = rs.map token)
    (good : Rises N (l++rs)) (sz : (states (l++rs)).length = 5*N+4) :
    viable N l.length (states l).length ps := by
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
      have t : (((5*N+4)*(l.length+1) : Nat) : Int) ≤
          ((N*((states l).length + (p.1.val+1)) : Nat) : Int) := by
        simp only [Int.natCast_mul,Int.natCast_add,show (↑(5:Nat):Int)=5 from rfl, show (↑(4:Nat):Int)=4 from rfl] at pos ⊢
        omega
      omega

end Seven.Micro
