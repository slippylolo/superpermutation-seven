import SevenPlus.Mirror
import SevenPlus.Score
import SevenPlus.Cuts

namespace Seven.Dense
open Prefix ClassTree

private theorem cap (p : List V) (h : cheap p) (k : Nat) (hk : 2 ≤ k) :
    path (excess k) p = 0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have := h.1
      rw [path,ih h.2,excess]
      omega

private theorem head (h : packed (r::rs)) : sized r := by
  cases rs with
  | nil => exact h
  | cons => exact h.1

private theorem weightJoin (f : V → V → Nat) (r t : Row) (ts : List Row)
    (sr : sized r) (st : sized t) :
    path f (states (r :: t :: ts)) =
      path f (visits r) + f (last r) t.1 + path f (states (t :: ts)) := by
  obtain ⟨l,eq⟩ := rear r sr.1
  obtain ⟨u,start,_⟩ := endpoints t st.1
  simp only [states_cons,eq,start,List.append_assoc,List.cons_append,List.nil_append]
  rw [Prefix.pathJoin f l]
  simp only [path,Nat.add_assoc]

private theorem validParts (r : Row) (rs : List Row) (pk : packed (r::rs))
    (zero : path (excess 2) (states (r::rs)) = 0) : Sizes (r::rs) ∧ Edges (r::rs) := by
  induction rs generalizing r with
  | nil =>
    refine ⟨by simpa [Sizes] using head pk,?_⟩
    intro l x y z eq
    have := congrArg List.length eq
    simp at this
    omega
  | cons t ts ih =>
    obtain ⟨sr,d,ok⟩ := pk
    rw [weightJoin _ _ _ _ sr (head ok)] at zero
    obtain ⟨sz,es⟩ := ih _ ok (by omega)
    have q : seam r t = 2 := by unfold excess at zero; unfold seam at *; omega
    refine ⟨?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact sr
      · exact sz _ h
    · intro l x y z eq
      cases l with
      | nil => simp at eq; grind
      | cons a l => exact es _ _ _ _ (List.cons.inj eq).2

theorem Valid.cost (h : Valid rs) (nz : rs ≠ []) : openCost (states rs) = rs.length := by
  have one : ∀ v, sized v → path delta (visits v) = v.2-1 := by
    intro v hv; simpa using rowWeight delta 1 (by simp) v hv
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    have sr := h.sizes r (by simp)
    have lo := sr.1
    cases rs with
    | nil => simp [openCost,states,one _ sr]; simp [visits]; omega
    | cons t ts =>
      have sub := (Valid.parts (l := [r]) (r := t::ts) h).2
      have wt := ih sub (by simp)
      have edge : delta (last r) t.1 = 2 := h.edges [] _ _ _ rfl
      unfold openCost at wt ⊢
      rw [weightJoin _ _ _ _ sr (h.sizes t (by simp)),one _ sr,edge,states_cons r]
      simp only [List.length_cons,List.length_append,visits,List.length_map,List.length_range] at *
      omega

theorem packGood (g : Cuts.good s) : ∃ rs, states rs = s ∧ Valid rs ∧ openCost s = rs.length := by
  cases s with
  | nil => exact False.elim (g.1 rfl)
  | cons x xs =>
    have eq : visits (x,1) ++ xs = x::xs := by simp [visits,rotate_zero]
    obtain ⟨k,rs,pk,same⟩ := packTail xs x 1 (by decide) (by decide)
      (eq.symm ▸ g.2.1) (eq.symm ▸ cap _ g.2.2 3 (by decide))
    have e := same.trans eq
    obtain ⟨sz,es⟩ := validParts _ _ pk (by rw [e]; exact cap _ g.2.2 2 (by decide))
    have v : Valid ((x,k)::rs) := ⟨sz,es,by rw [e]; exact g.2.1⟩
    exact ⟨_,e,v,by rw [←e]; exact v.cost (by simp)⟩

def D (rs : List Row) : Int := 3*(states rs).length - 16*rs.length

@[simp] theorem D_nil : D [] = 0 := rfl
theorem D_cons (r : Row) (rs : List Row) : D (r::rs) = 3*(r.2 : Int)-16 + D rs := by
  simp only [D,states,List.flatMap_cons,List.length_append,visits,List.length_map,
    List.length_range,List.length_cons]
  omega
theorem D_append (l r : List Row) : D (l++r) = D l + D r := by
  simp only [D,states,List.flatMap_append,List.length_append]
  omega
theorem D_back (rs : List Row) : D (back rs) = D rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [back_cons,D_append,ih,D_cons,D_cons]; simp [revRow]; omega

def Rising (rs : List Row) := ∀ l r, rs = l++r → l ≠ [] → 0 < D l
def Falling (rs : List Row) := ∀ l r, rs = l++r → D l ≤ 0
def LowSuffix (rs : List Row) := ∀ l r, rs = l++r → D r ≤ 0

theorem minimum (rs : List Row) :
    ∃ l r, rs = l++r ∧ LowSuffix l ∧ Rising r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [LowSuffix],by simp [Rising]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : D (x::l) ≤ 0
    · refine ⟨x::l,r,rfl,?_,hr⟩
      intro a b eq
      cases a with
      | nil => simp at eq; rw [←eq]; exact low
      | cons _ as => exact hl _ _ (List.cons.inj eq).2
    · refine ⟨[],x::(l++r),rfl,by simp [LowSuffix],?_⟩
      intro a b eq ne
      cases a with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨rfl,parts⟩ := List.cons.inj eq
        rcases List.append_eq_append_iff.mp parts with ⟨u,e,f⟩|⟨u,e,f⟩
        · have nonneg : 0 ≤ D u := by
            by_cases z : u=[]
            · simp [z]
            · have := hr u b f z; omega
          rw [e,←List.cons_append,D_append]
          omega
        · have := hl ys u e
          rw [e,←List.cons_append,D_append] at low
          omega

theorem backward_falls (h : LowSuffix l) (sz : Sizes l) : Falling (back l) := by
  intro a b e
  have eq : l = back b ++ back a := by rw [←back_back sz,e,back_append]
  simpa [D_back] using h _ _ eq

structure Split (s : List V) (l r : List Row) : Prop where
  exactStates : states (l++r) = s
  exactCost : openCost s = (l++r).length
  valid : Valid (l++r)
  earlier : LowSuffix l
  falling : Falling (back l)
  rising : Rising r
  reaches : 16 ≤ D r

theorem splitDense (g : Cuts.good s) (dense : 16*(openCost s+1) ≤ 3*(s.length : Int)) :
    ∃ l r, Split s l r := by
  obtain ⟨rs,e,v,c⟩ := packGood g
  obtain ⟨l,r,rfl,a,b⟩ := minimum rs
  have lo := a [] l rfl
  have sum := D_append l r
  have total : 16 ≤ D (l++r) := by unfold D; rw [e]; omega
  exact ⟨l,r,e,c,v,a,backward_falls a v.parts.1.sizes,b,by omega⟩

theorem Split.first (h : Split s l r) : ∃ x rs, r = (x,6)::rs := by
  cases r with
  | nil => have := h.reaches; simp at this
  | cons t ts =>
    have pos := h.rising [t] ts rfl (by simp)
    rw [D_cons,D_nil] at pos
    have hi := (h.valid.parts.2.sizes t (by simp)).2
    have six : t.2 = 6 := by omega
    exact ⟨t.1,ts,by rw [←six]⟩

theorem Split.validArms (h : Split s l (a++b)) :
    Valid (a++b) ∧ Valid (back a ++ back l) := by
  have full : Valid ((l++a)++b) := by rw [List.append_assoc]; exact h.valid
  exact ⟨h.valid.parts.2, by rw [←back_append]; exact full.parts.1.mirror⟩

theorem Split.rowCount (h : Split s l (a++b)) :
    openCost s = (back l).length + a.length + b.length := by
  rw [h.exactCost,back_length,List.length_append,List.length_append]
  omega

theorem Split.armPrices (f : V → Int) (h : Split s l (a++b)) :
    (s.map f).sum = ((states (back l)).map (fun v => f (rev v))).sum +
      ((states a).map f).sum + ((states b).map f).sum := by
  rw [back_prices f h.valid.parts.1.sizes,←h.exactStates]
  simp [states,Int.add_assoc]

end Seven.Dense
