import SevenPlus.Micro

namespace Seven.Micro
open ShortHoles Prefix ClassTree

def Seams (dst : Row) : Row → List Row → Prop
  | r, [] => sized r ∧ seam r dst = 2
  | r, t::ts => sized r ∧ seam r t = 2 ∧ Seams dst t ts

theorem Seams.size (h : Seams dst r rs) : sized r := by cases rs <;> exact h.1

private theorem firstIn (h : sized r) : r.1 ∈ visits r := by
  obtain ⟨ts,e,_⟩ := endpoints r h.1
  simp [e]

private theorem lastIn (h : sized r) : last r ∈ visits r := by
  obtain ⟨ts,e⟩ := rear r h.1
  simp [e]

private theorem separate (h : simple cls (states (r::rs))) :
    simple cls (states rs) ∧ ∀ x ∈ visits r, ∀ y ∈ states rs, cls x ≠ cls y := by
  rw [simple,states_cons,List.map_append,List.nodup_append] at h
  exact ⟨h.2.1,fun x hx y hy => h.2.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩) _
    (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩

private theorem inner (h : Seams dst r rs) (sp : simple cls (states (r::rs)))
    (out : ∀ x ∈ states (r::rs), cls x ≠ cls dst.1) : Route r.1 (r::rs) dst.1 := by
  induction rs generalizing r with
  | nil =>
    refine ⟨rfl,h.1,dst.1,h.2,out _ ?_,rfl⟩
    simpa [states] using lastIn h.1
  | cons t ts ih =>
    obtain ⟨nd,diff⟩ := separate sp
    have mem : t.1 ∈ states (t::ts) := List.mem_append_left _ (firstIn h.2.2.size)
    exact ⟨rfl,h.1,t.1,h.2.1,diff _ (lastIn h.1) _ mem,
      ih h.2.2 nd (fun x hx => out x (List.mem_append_right _ hx))⟩

theorem closedRoute (h : Seams r r rs) (sp : simple cls (states (r::rs)))
    (ne : rs ≠ []) : Route r.1 (r::rs) r.1 := by
  cases rs with
  | nil => contradiction
  | cons t ts =>
    obtain ⟨nd,diff⟩ := separate sp
    have mem : t.1 ∈ states (t::ts) := List.mem_append_left _ (firstIn h.2.2.size)
    exact ⟨rfl,h.1,t.1,h.2.1,diff _ (lastIn h.1) _ mem,
      inner h.2.2 nd (fun x hx => (diff _ (firstIn h.1) x hx).symm)⟩

private theorem seamWeight (h : Seams dst r rs) :
    path delta (states (r::rs) ++ [dst.1]) = (states (r::rs)).length + (r::rs).length := by
  have rowCost : ∀ r, sized r → path delta (visits r) = r.2-1 := by
    intro v hv; simpa using rowWeight delta 1 (by simp) v hv
  induction rs generalizing r with
  | nil =>
    obtain ⟨l,e⟩ := rear r h.1.1
    have eq := h.2
    change delta (last r) dst.1 = 2 at eq
    have lo := h.1.1
    simp only [states,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [e,List.append_assoc,List.singleton_append,pathJoin,←e,rowCost _ h.1]
    simp [path,eq,visits]; omega
  | cons t ts ih =>
    obtain ⟨l,e⟩ := rear r h.1.1
    obtain ⟨z,f,_⟩ := endpoints t h.2.2.size.1
    have tail := ih h.2.2
    have edge : delta (last r) t.1 = 2 := h.2.1
    have lo := h.1.1
    have sz : (visits r).length = r.2 := by simp [visits]
    rw [states_cons r,List.length_append,sz]
    rw [e,List.append_assoc,List.append_assoc,List.singleton_append,pathJoin,←e,rowCost _ h.1]
    simp only [states_cons t,f,List.cons_append,path,edge,List.length_cons] at tail ⊢
    omega

theorem costProfile (h : Seams r r rs) :
    cycleCost (states (r::rs)) = (r::rs).length+1 := by
  have wt := seamWeight h
  obtain ⟨ts,e,_⟩ := endpoints r h.size.1
  have eq : states (r::rs) = r.1 :: (ts++states rs) := by simp [e]
  have via_eq : ∀ (v y : V) (xs : List V), path delta ((v::xs)++[y]) = via delta v xs y := by
    intro v y xs
    induction xs generalizing v with
    | nil => simp [path,via]
    | cons x xs ih => change delta v x + path delta ((x::xs)++[y]) = _; rw [ih]; rfl
  rw [eq,via_eq] at wt
  rw [cycleCost,eq,tour]
  omega

theorem microCycle (r : Row) (rs : List Row) (sz : profile (r::rs))
    (h : Seams r r rs) (sp : simple cls (states (r::rs))) :
    ∃ a b y, r::rs = a++b ∧ Route y (b++a) y ∧ Rises (r::rs).length (b++a) ∧
      normalized y (b++a) ∈ prototypes ∧
      (b++a).map token = (normalized y (b++a)).map (rename (labels (asWord y))) := by
  have ne : rs ≠ [] := by intro e; simp [profile,e] at sz
  exact rotateClassified _ _ sz (closedRoute h sp ne) sp

theorem profileOfCost (h : Seams r r rs)
    (cost : cycleCost (states (r::rs)) = 11 ∨ cycleCost (states (r::rs)) = 13)
    (raw : ((states (r::rs)).length : Int) - 5*(r::rs).length = 4) :
    profile (r::rs) := by
  have := costProfile h
  unfold profile
  omega

end Seven.Micro
