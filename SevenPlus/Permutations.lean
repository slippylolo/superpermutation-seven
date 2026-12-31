import SevenPlus.Signature

namespace Seven

private abbrev Letter := Fin 7
private def six : W := [0,1,2,3,4,5]
private def letters : W := six ++ [6]
private theorem allLetters : ∀ a : Letter, a ∈ letters := by decide
private theorem capacity (xs : W) (nd : xs.Nodup) : xs.length ≤ 7 :=
  nd.length_le_of_subset (l₂ := letters) (fun a _ => allLetters a)

private theorem permOfSubset {xs ys : W} (nx : xs.Nodup)
    (sub : xs ⊆ ys) (eq : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    have ha := sub (List.mem_cons_self ..)
    have t := List.perm_cons_erase ha
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nx
    have u : xs ⊆ ys.erase a := by
      intro b hb
      have := t.mem_iff.mp (sub (List.mem_cons_of_mem _ hb))
      grind
    have sizes := t.length_eq
    exact ((ih nd u (by grind)).cons a).trans t.symm

private theorem mapND {α β : Type} {xs : List α} (f : α → β)
    (nd : xs.Nodup) (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at *
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
      exact nd.1 ((inj b a eq) ▸ hb)
    · exact ih nd.2

private def arrangements : Nat → W → List W
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun a => (arrangements n (xs.erase a)).map (a :: ·)

private theorem arrangeMem (n : Nat) (xs p : W) (len : xs.length = n) :
    p ∈ arrangements n xs ↔ p.Perm xs := by
  induction n generalizing xs p with
  | zero => cases xs <;> simp_all [arrangements]
  | succ n ih =>
    simp only [arrangements, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, q, hq, rfl⟩
      have t := List.perm_cons_erase ha
      have u := (ih (xs.erase a) q (by rw [List.length_erase_of_mem ha, len]; omega)).mp hq
      exact (u.cons a).trans t.symm
    · intro h
      cases p with
      | nil => have := h.length_eq; grind
      | cons a q =>
        have ha := h.mem_iff.mp (List.mem_cons_self ..)
        refine ⟨a, ha, q, ?_, rfl⟩
        apply (ih _ _ (by rw [List.length_erase_of_mem ha, len]; omega)).mpr
        exact (h.trans (List.perm_cons_erase ha)).cons_inv

private def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

private theorem branches (f : Letter → List W) (k : Nat) (ys : W) (nd : ys.Nodup)
    (spec : ∀ a ∈ ys, (f a).length = k ∧ (f a).Nodup) :
    let zs := ys.flatMap fun a => (f a).map (a :: ·)
    zs.length = ys.length * k ∧ zs.Nodup := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨size,distinct⟩ := spec a (by simp)
    obtain ⟨s,d⟩ := ih nd (fun b hb => spec b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, size, s, Nat.add_mul, Nat.one_mul, List.nodup_append]
    refine ⟨by omega, mapND _ distinct (by grind), d, ?_⟩
    simp only [List.mem_map, List.mem_flatMap]
    grind

private theorem arrangeSpec (n : Nat) (xs : W) (len : xs.length = n) (nd : xs.Nodup) :
    (arrangements n xs).length = fact n ∧ (arrangements n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [arrangements, fact]
  | succ n ih =>
    have h := branches (fun a => arrangements n (xs.erase a)) (fact n) xs nd
      (fun a ha => ih _ (by rw [List.length_erase_of_mem ha, len]; omega) (nd.erase a))
    simpa only [len, arrangements, fact] using h

private abbrev Orders (xs : W) := {p : W // p.Perm xs}
private def enumerate (xs : W) : List (Orders xs) :=
  (arrangements xs.length xs).pmap Subtype.mk (fun _ h => (arrangeMem _ _ _ rfl).mp h)

private theorem enumAll (xs : W) (p : Orders xs) : p ∈ enumerate xs := by
  exact List.mem_pmap_of_mem ((arrangeMem _ _ p.val rfl).mpr p.property)

private theorem liftND {pred : W → Prop} (ps : List W) (nd : ps.Nodup)
    (h : ∀ p ∈ ps, pred p) : (ps.pmap Subtype.mk h).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.pmap_cons, List.nodup_cons] at *
    refine ⟨?_, ih nd.2 _⟩
    simp only [List.mem_pmap]
    grind

private theorem enumSpec (xs : W) (nd : xs.Nodup) :
    (enumerate xs).length = fact xs.length ∧ (enumerate xs).Nodup := by
  obtain ⟨s,d⟩ := arrangeSpec _ xs rfl nd
  exact ⟨List.length_pmap.trans s, liftND _ d _⟩

abbrev K := {p : W // p.Perm [0,1,2,3,4,5]}
private abbrev P := Orders letters
private theorem pLen (p : P) : p.val.length = 7 := p.property.length_eq
private theorem pND (p : P) : p.val.Nodup := p.property.nodup_iff.mpr (by decide)
private def mkP (xs : W) (len : xs.length = 7) (nd : xs.Nodup) : P :=
  ⟨xs, permOfSubset nd (fun a _ => allLetters a) len⟩

def missing (v : V) : Fin 7 := (letters.filter (fun a => decide (a ∉ v.val))).headD 0
theorem missing_spec (v : V) : missing v ∉ v.val := by
  unfold missing
  cases hh : letters.filter (fun a => decide (a ∉ v.val)) with
  | nil =>
    have sub : letters ⊆ v.val := by
      intro a ha
      have := List.filter_eq_nil_iff.mp hh a ha
      simpa using this
    have h := (show letters.Nodup by decide).length_le_of_subset sub
    change 7 ≤ v.val.length at h
    have := v.property.1
    omega
  | cons a as =>
    have h : a ∈ letters.filter (fun b => decide (b ∉ v.val)) := by rw [hh]; simp
    simpa using (List.mem_filter.mp h).2

theorem missing_unique (v : V) (a : Fin 7) (ha : a ∉ v.val) : missing v = a := by
  apply Classical.byContradiction; intro h
  have nd : (missing v :: a :: v.val).Nodup := by
    simp [h,ha,missing_spec,v.property.2]
  have := capacity _ nd
  simp [v.property.1] at this

private def right (v : V) : P := mkP (v.val ++ [missing v])
  (by simp [v.property.1])
  (List.perm_append_comm.nodup_iff.mpr (by simp [missing_spec, v.property.2]))
private def left (v : V) : P := mkP (missing v :: v.val)
  (by simp [v.property.1]) (by simp [missing_spec, v.property.2])

def canonical : W → W → W
  | [], acc => acc
  | x :: xs, acc => if x = 6 then xs ++ acc else canonical xs (acc ++ [x])

theorem canonical_split (l r acc : W) (h : (6 : Fin 7) ∉ l) :
    canonical (l ++ 6 :: r) acc = r ++ acc ++ l := by
  induction l generalizing acc with
  | nil => simp [canonical]
  | cons x l ih =>
    have ne : x ≠ 6 := by grind
    have n : (6 : Letter) ∉ l := by grind
    simp [canonical, ne, ih _ n, List.append_assoc]

private theorem splitP (p : P) :
    ∃ l r : W, p.val = l ++ 6 :: r ∧ (6 : Letter) ∉ l := by
  obtain ⟨l,r,h⟩ := List.append_of_mem (p.property.mem_iff.mpr (allLetters 6))
  have nd := pND p
  rw [h,List.nodup_append] at nd
  exact ⟨l,r,h,by grind⟩

private def norm (p : P) : K := ⟨canonical p.val [], by
  obtain ⟨l,r,h,hn⟩ := splitP p
  rw [h,canonical_split _ _ _ hn,List.append_nil]
  have t : (6 :: (r ++ l)).Perm (6 :: six) := by
    have v := p.property
    rw [h] at v
    exact (List.perm_append_comm (l₁ := 6 :: r) (l₂ := l)).trans
      (v.trans (List.perm_append_comm (l₁ := six) (l₂ := [6])))
  exact t.cons_inv⟩

def cls (v : V) : K := norm (right v)
theorem cls_val (v : V) : (cls v).val = canonical (v.val ++ [missing v]) [] := rfl

private theorem turn (v : V) : norm (left v) = cls v := by
  apply Subtype.ext
  change canonical (missing v :: v.val) [] = canonical (v.val ++ [missing v]) []
  by_cases h : missing v = 6
  · have hn := missing_spec v
    rw [h] at hn ⊢
    rw [canonical_split _ [] [] hn]
    simp [canonical]
  · have m := (left v).property.mem_iff.mpr (allLetters 6)
    change (6 : Letter) ∈ missing v :: v.val at m
    obtain ⟨l,r,eq⟩ := List.append_of_mem (by grind : (6 : Letter) ∈ v.val)
    have nd := v.property.2
    rw [eq,List.nodup_append] at nd
    have hn : (6 : Letter) ∉ l := by grind
    rw [canonical, ite_eq_right h, eq, List.append_assoc]
    simp [canonical_split _ _ _ hn,List.append_assoc]

private def src (p : P) : V := ⟨p.val.take 6, by simp [pLen], by
  have := pND p
  rw [←List.take_append_drop 6 p.val, List.nodup_append] at this
  exact this.1⟩
private def dst (p : P) : V := ⟨p.val.drop 1, by simp [pLen], by
  have := pND p
  rw [←List.take_append_drop 1 p.val, List.nodup_append] at this
  exact this.2.1⟩
private def edge (p : P) := (src p, dst p)

private theorem src_right (v : V) : src (right v) = v := by
  apply Subtype.ext
  change (v.val ++ [missing v]).take 6 = v.val
  rw (occs := .pos [1]) [←v.property.1]; exact List.take_left
private theorem dst_left (v : V) : dst (left v) = v := by
  apply Subtype.ext
  rfl

private theorem right_src (p : P) : right (src p) = p := by
  have len : (p.val.drop 6).length = 1 := by simp [pLen]
  obtain ⟨x,hx⟩ : ∃ x, p.val.drop 6 = [x] := by
    cases e : p.val.drop 6 with
    | nil => grind
    | cons a ys => exact ⟨a, by grind⟩
  have eq : (src p).val ++ [x] = p.val := by
    rw [←hx]; exact List.take_append_drop _ _
  have nd := pND p
  rw [←eq,List.nodup_append] at nd
  have m := missing_unique (src p) x (by grind)
  apply Subtype.ext
  change (src p).val ++ [missing (src p)] = p.val
  rw [m,eq]

private theorem left_dst (p : P) : left (dst p) = p := by
  have len := pLen p
  cases eq : p.val with
  | nil => grind
  | cons x xs =>
    have t : (dst p).val = xs := by simp [dst,eq]
    have nd := pND p
    rw [eq,List.nodup_cons] at nd
    have m := missing_unique (dst p) x (by rw [t]; exact nd.1)
    apply Subtype.ext
    change missing (dst p) :: (dst p).val = p.val
    rw [m,t,eq]

private theorem src_inj (p q : P) (h : src p = src q) : p = q := by
  rw [←right_src p,←right_src q,h]
private theorem dst_inj (p q : P) (h : dst p = dst q) : p = q := by
  rw [←left_dst p,←left_dst q,h]

private theorem constant (p : P) : cls (src p) = cls (dst p) := by
  rw [←turn (dst p), cls, right_src, left_dst]

theorem cls_surjective (a : K) : ∃ v : V, cls v = a := by
  let v : V := ⟨a.val,a.property.length_eq,a.property.nodup_iff.mpr (by decide)⟩
  have n : (6 : Letter) ∉ v.val := by
    change (6 : Letter) ∉ a.val
    rw [a.property.mem_iff]; decide
  refine ⟨v,Subtype.ext ?_⟩
  rw [cls_val,missing_unique v 6 n,canonical_split _ [] [] n]
  rfl

private theorem atSum (vs : List V) (nd : vs.Nodup) (v : V) :
    (vs.map (fun u => ClassTree.unitAt u v)).sum = if v ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    have t := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, ih t.2]
    unfold ClassTree.unitAt
    grind

private theorem flowEdges (ps : List P) (v : V) :
    ClassTree.flow (ps.map edge) v =
    ((ps.map src).map (fun u => ClassTree.unitAt u v)).sum -
    ((ps.map dst).map (fun u => ClassTree.unitAt u v)).sum := by
  induction ps with
  | nil => simp [ClassTree.flow]
  | cons p ps ih =>
    simp only [ClassTree.flow, List.map_cons, List.sum_cons, edge] at *
    omega

private theorem balanced : ClassTree.balanced ((enumerate letters).map edge) := by
  intro v
  have nd := (enumSpec letters (by decide)).2
  have hs : v ∈ (enumerate letters).map src :=
    List.mem_map.mpr ⟨right v, enumAll _ _, src_right v⟩
  have hd : v ∈ (enumerate letters).map dst :=
    List.mem_map.mpr ⟨left v, enumAll _ _, dst_left v⟩
  rw [flowEdges, atSum _ (mapND src nd src_inj), atSum _ (mapND dst nd dst_inj)]
  simp only [hs,hd,ite_true,Int.sub_self]

def catalogue : Catalogue K cls where
  univ := enumerate six
  nodup := (enumSpec six (by decide)).2
  full := enumAll six
  size := (enumSpec six (by decide)).1
  marks := (enumerate letters).map edge
  distinct := mapND edge (enumSpec letters (by decide)).2
    (fun p q h => src_inj p q (congrArg Prod.fst h))
  count := by rw [List.length_map]; exact (enumSpec letters (by decide)).1
  balance := balanced
  internal := by
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact constant p
  covers := by
    intro a
    obtain ⟨v,hv⟩ := cls_surjective a
    refine ⟨edge (right v), List.mem_map.mpr ⟨_,enumAll _ _,rfl⟩,?_⟩
    change cls (src (right v)) = a
    rw [src_right,hv]
  required := by
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact ⟨p.val,pLen p,pND p,rfl,rfl⟩

theorem marked (p : W) (len : p.length = 7) (nd : p.Nodup) :
    ∃ e ∈ catalogue.marks, p.take 6 = e.1.val ∧ p.drop 1 = e.2.val := by
  exact ⟨edge (mkP p len nd), List.mem_map.mpr ⟨_,enumAll _ _,rfl⟩,rfl,rfl⟩

private theorem swapNorm (x y : W) (nd : (x ++ y).Nodup) (hm : (6 : Letter) ∈ x) :
    canonical (x ++ y) [] = canonical (y ++ x) [] := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hm
  have n : (6 : Letter) ∉ l := by grind
  have m : (6 : Letter) ∉ y ++ l := by grind
  rw [List.append_assoc l, List.cons_append, ←List.append_assoc y,
    canonical_split _ _ _ n, canonical_split _ _ _ m]
  simp [List.append_assoc]

theorem cls_eq_iff_turn (u v : V) : cls u = cls v ↔
    ∃ x y : W, u.val ++ [missing u] = x ++ y ∧ v.val ++ [missing v] = y ++ x := by
  change norm (right u) = norm (right v) ↔
    ∃ x y : W, (right u).val = x ++ y ∧ (right v).val = y ++ x
  generalize right u = p
  generalize right v = q
  constructor
  · intro eq
    obtain ⟨l,r,h,n⟩ := splitP p
    obtain ⟨s,t,j,m⟩ := splitP q
    have e := congrArg Subtype.val eq
    change canonical p.val [] = canonical q.val [] at e
    simp only [h,j,canonical_split _ _ _ n,canonical_split _ _ _ m,List.append_nil] at e
    rcases List.append_eq_append_iff.mp e with ⟨as,a,b⟩ | ⟨bs,a,b⟩
    · exact ⟨as,s ++ 6 :: r,by simp [h,b,List.append_assoc],by simp [j,a,List.append_assoc]⟩
    · exact ⟨l ++ 6 :: t,bs,by simp [h,a,List.append_assoc],by simp [j,b,List.append_assoc]⟩
  · rintro ⟨x,y,h,j⟩
    apply Subtype.ext
    change canonical p.val [] = canonical q.val []
    rw [h,j]
    have hm := p.property.mem_iff.mpr (allLetters 6)
    rw [h,List.mem_append] at hm
    rcases hm with hx | hy
    · exact swapNorm x y (h ▸ pND p) hx
    · exact (swapNorm y x (j ▸ pND q) hy).symm

end Seven
