import SevenPlus.Seam

namespace Seven
open ClassTree

def separates (q : Config) (retained : List V) (a : K) :=
  ∃ D : K → Prop, (∀ c, hits cls retained c → D c) ∧ ¬ D a ∧
    ∀ w ∈ q.ws, ¬ crosses cls D w

private theorem fromTree (ws : List (List V)) (R : K → Prop)
    (tree : attaches cls R ws) : connectedFrom cls R ws := by
  classical
  intro D contains gap
  induction ws generalizing R with
  | nil => obtain ⟨a,h⟩ := gap; exact False.elim (h (contains a (tree a)))
  | cons w ws ih =>
    obtain ⟨_,⟨a,one⟩,_,next⟩ := tree
    obtain ⟨seen,mem⟩ := (one a).mpr rfl
    by_cases all : ∀ b, hits cls w b → D b
    · obtain ⟨u,m,h⟩ := ih _ next (fun c hc => hc.elim (contains c) (all c))
      exact ⟨u,.tail _ m,h⟩
    · have ex : ∃ b, hits cls w b ∧ ¬ D b := by grind
      obtain ⟨b,h,notD⟩ := ex
      exact ⟨w,.head _,a,b,mem,h,contains a seen,notD⟩

theorem restore (q : Config) (mn : q.minimal) (retained cycle : List V)
    (sp : simple cls retained) (less : retained.length < q.p.length)
    (cover : ∀ a, hits cls q.p a → hits cls retained a ∨ hits cls cycle a)
    (budget : retained ≠ [] → path delta retained + tour delta cycle ≤ path delta q.p)
    (a : K) (hit : hits cls cycle a) : separates q retained a := by
  classical
  by_cases empty : retained = []
  · refine ⟨fun _ => False, by simp [empty,hits], by simp, ?_⟩
    simp [crosses]
  apply Classical.byContradiction
  intro no
  have conn : connectedFrom cls (hits cls retained) (cycle :: q.ws) := by
    intro D inc gap
    apply Classical.byContradiction
    intro none
    have uncross : ∀ w ∈ q.ws, ¬ crosses cls D w :=
      fun w m h => none ⟨w,.tail _ m,h⟩
    have da : D a := by
      apply Classical.byContradiction
      intro na
      exact no ⟨D,inc,na,uncross⟩
    have old : ∀ c, hits cls q.p c → D c := by
      intro c hc
      rcases cover c hc with h | h
      · exact inc c h
      · apply Classical.byContradiction
        intro nc
        exact none ⟨cycle,.head _,a,c,hit,h,da,nc⟩
    obtain ⟨w,m,h⟩ := fromTree q.ws _ q.tree D old gap
    exact uncross w m h
  obtain ⟨ws,tree,bound⟩ := prune cls delta triangleV _ _ conn
  let t : Config := ⟨retained,ws,empty,sp,tree⟩
  have h := (mn t).2
  have saving := budget empty
  rw [costEqTravel t,costEqTravel q] at h
  simp only [Config.travel,t,tours,List.map_cons,List.sum_cons] at h bound
  omega

private theorem bypass (x a z v y : V) (entry : 2 ≤ delta x a)
    (exit : 2 ≤ delta z y) (first : delta z v = 1) (second : delta v a = 1) :
    delta x y + 2 ≤ delta x a + delta z y := by
  let i := delta x a
  let j := delta z y
  have xa : Fits x.val a.val i := search_ok _ _ _
  have zy : Fits z.val y.val j := search_ok _ _ _
  have zv : Fits z.val v.val (delta z v) := search_ok _ _ _
  have va : Fits v.val a.val (delta v a) := search_ok _ _ _
  rw [first] at zv
  rw [second] at va
  have fit : Fits x.val y.val (i+j-2) := by
    intro u h
    let t : Fin 6 := ⟨j+u.val-2,by omega⟩
    let s : Fin 6 := ⟨j+u.val-1,by omega⟩
    have eq₁ : i+t.val = i+j-2+u.val := by dsimp [t]; omega
    have eq₂ : 1+t.val = s.val := by dsimp [t,s]; omega
    have eq₃ : 1+s.val = j+u.val := by dsimp [s]; omega
    have h₁ := xa t (by omega)
    have h₂ := va t (by omega)
    have h₃ := zv s (by omega)
    rw [eq₁] at h₁
    rw [eq₂] at h₂
    rw [eq₃] at h₃
    exact h₁.trans (h₂.symm.trans (h₃.symm.trans (zy u (by omega))))
  have t : delta x y ≤ i+j-2 := dist_le _ _ _ fit
  omega

def entrySeam (l : List V) (a : V) :=
  ∀ xs x, l = xs ++ [x] → 2 ≤ delta x a

def exitSeam (z : V) (r : List V) :=
  ∀ y ys, r = y :: ys → 2 ≤ delta z y

private theorem saveTwo (l r : List V) (a z v : V) (entry : entrySeam l a)
    (exit : exitSeam z r) (first : delta z v = 1) (second : delta v a = 1)
    (nonempty : l ++ r ≠ []) :
    path delta (l ++ r) + 2 ≤ path delta (l ++ [a]) + path delta (z :: r) := by
  cases hrev : l.reverse with
  | nil =>
    have : l = [] := by simpa using congrArg List.reverse hrev
    subst l
    cases r with
    | nil => contradiction
    | cons y ys =>
      have := exit y ys rfl
      simp only [List.nil_append, path]
      omega
  | cons x rest =>
    let xs := rest.reverse
    have : l = xs ++ [x] := by simpa [xs] using congrArg List.reverse hrev
    subst l
    have en := entry xs x rfl
    simp only [List.append_assoc,List.singleton_append]
    rw [splitPath xs x [a],splitPath xs x r]
    cases r with
    | nil => simp only [path]; omega
    | cons y ys =>
      have h := bypass x a z v y en (exit y ys rfl) first second
      simp only [path]
      omega

theorem missingBranch (q : Config) (mn : q.minimal) (l : List V) (a : V)
    (m r : List V) (split : q.p = l ++ (a :: (m ++ r)))
    (entry : entrySeam l a) (exit : exitSeam (finish a m) r) (v : V)
    (first : delta (finish a m) v = 1) (second : delta v a = 1)
    (absent : ¬ hits cls (a :: m) (cls v)) :
    ¬ hits cls q.p (cls v) ∧ separates q (l ++ r) (cls v) := by
  let w := a :: (m ++ [v])
  have sp : simple cls (l ++ r) := by
    have h := q.distinct
    rw [split] at h
    simp only [simple,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at *
    grind
  have less : (l ++ r).length < q.p.length := by simp [split]; omega
  have cover : ∀ c, hits cls q.p c → hits cls (l ++ r) c ∨ hits cls w c := by
    simp only [hits,split,w,List.map_append,List.map_cons,List.mem_append,List.mem_cons]
    grind
  have budget : l ++ r ≠ [] → path delta (l ++ r) + tour delta w ≤ path delta q.p := by
    intro ne
    have h := saveTwo l r a _ v entry exit first second ne
    rw [split,splitPath l a,splitEnd a]
    simp only [w,tour]
    rw [via_last,via_cost,links_cost,first,second]
    omega
  have sep := restore q mn _ _ sp less cover budget (cls v) (by simp [hits,w])
  refine ⟨?_,sep⟩
  obtain ⟨D,inc,notD,_⟩ := sep
  intro h
  apply notD
  apply inc
  simp only [hits,split,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at h absent ⊢
  grind

theorem disjointOmissions (q : Config) (u v : List V) (a b : K)
    (all : ∀ c, hits cls q.p c → hits cls u c ∨ hits cls v c)
    (ha : separates q u a) (hb : separates q v b) : a ≠ b := by
  obtain ⟨D,du,da,hd⟩ := ha
  obtain ⟨E,ev,eb,he⟩ := hb
  intro eq
  subst b
  obtain ⟨w,m,x,y,hx,hy,seen,miss⟩ :=
    fromTree q.ws _ q.tree (fun c => D c ∨ E c)
      (fun c h => (all c h).imp (du c) (ev c))
      ⟨a,fun h => h.elim da eb⟩
  rcases seen with d | e
  · exact hd w m ⟨x,y,hx,hy,d,fun h => miss (.inl h)⟩
  · exact he w m ⟨x,y,hx,hy,e,fun h => miss (.inr h)⟩

end Seven
