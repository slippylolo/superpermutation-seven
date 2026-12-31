import SevenPlus.Packing
namespace Seven.Dense
open Prefix ClassTree

def rev (v : V) : V := ⟨v.val.reverse, by
  exact ⟨by simp [v.property.1],(List.reverse_perm _).nodup_iff.mpr v.property.2⟩⟩

@[simp] theorem rev_rev (x : V) : rev (rev x) = x := Subtype.ext (by simp [rev])

theorem rev_missing (x : V) : missing (rev x) = missing x := by
  apply missing_unique
  simpa [rev] using missing_spec x

theorem rev_cls (x : V) : (cls (rev x)).val = (cls x).val.reverse := by
  rw [cls_val, cls_val, rev_missing]
  change canonical (x.val.reverse ++ [missing x]) [] = _
  by_cases h : (6 : Fin 7) ∈ x.val
  · obtain ⟨l,r,eq⟩ := List.append_of_mem h
    have nd := x.property.2
    rw [eq,List.nodup_append] at nd
    have nl : (6 : Fin 7) ∉ l := fun h => nd.2.2 _ h _ (.head _) rfl
    have nr : (6 : Fin 7) ∉ r.reverse := by simpa using (List.nodup_cons.mp nd.2.1).1
    simp only [eq,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    rw [canonical_split _ _ _ nr, canonical_split _ _ _ nl]
    simp
  · have eq := missing_unique x 6 h
    have nr : (6 : Fin 7) ∉ x.val.reverse := by simpa
    rw [eq,canonical_split _ _ _ nr,canonical_split _ _ _ h]
    simp

theorem rev_ne (x y : V) (h : cls x ≠ cls y) : cls (rev x) ≠ cls (rev y) := by
  intro eq
  have := congrArg (fun c : K => c.val.reverse) eq
  simp only [rev_cls,List.reverse_reverse] at this
  exact h (Subtype.ext this)

theorem rev_simple (xs : List V) (h : simple cls xs) :
    simple cls (xs.reverse.map rev) := by
  have hh : (xs.reverse.map cls).Pairwise (· ≠ ·) :=
    ((List.reverse_perm xs).map cls).nodup_iff.mpr h
  change ((xs.reverse.map rev).map cls).Pairwise (· ≠ ·)
  simp only [List.pairwise_map] at hh ⊢
  exact List.Pairwise.imp (fun ne => rev_ne _ _ ne) hh

private theorem rev_le (x y : V) : delta (rev y) (rev x) ≤ delta x y := by
  have h : Fits x.val y.val (delta x y) := search_ok _ _ 6
  have b : delta x y ≤ 6 := dist_le _ _ 6 (by intro i h; omega)
  apply dist_le
  rw [fits_iff] at h ⊢
  simp only [rev,List.drop_reverse,List.take_reverse,x.property.1,y.property.1,
    show 6-(6-delta x y)=delta x y by omega,h]

theorem rev_delta (x y : V) : delta (rev y) (rev x) = delta x y := by
  have := rev_le (rev y) (rev x)
  simp only [rev_rev] at this
  exact Nat.le_antisymm (rev_le _ _) this

def revRow (r : Row) : Row := (rev (last r),r.2)
def back (rs : List Row) := rs.reverse.map revRow

set_option maxHeartbeats 2000000 in
theorem rev_visits (r : Row) (h : sized r) :
    visits (revRow r) = (visits r).reverse.map rev := by
  obtain ⟨v,n⟩ := r
  obtain ⟨a,b,c,d,e,f,hv⟩ := sixLetters v
  have : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by unfold sized at h; omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [visits,revRow,last,List.range_succ,rotate,rev,List.rotateLeft,hv]

theorem rev_last (r : Row) (h : sized r) : last (revRow r) = rev r.1 := by
  obtain ⟨v,n⟩ := r
  obtain ⟨a,b,c,d,e,f,hv⟩ := sixLetters v
  have : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by unfold sized at h; omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [revRow,last,rotate,rev,List.rotateLeft,hv]

theorem rev_row (h : sized r) : revRow (revRow r) = r := by
  change (rev (last (revRow r)),r.2) = r
  rw [rev_last _ h,rev_rev]

theorem rev_seam (r t : Row) (h : sized t) : seam (revRow t) (revRow r) = seam r t := by
  unfold seam
  rw [rev_last _ h]
  exact rev_delta _ _

def Sizes (rs : List Row) := ∀ r ∈ rs, sized r
def Edges (rs : List Row) := ∀ l r t z, rs = l++r::t::z → seam r t = 2

structure Valid (rs : List Row) : Prop where
  sizes : Sizes rs
  edges : Edges rs
  simple : ClassTree.simple cls (states rs)

@[simp] theorem back_append (l r : List Row) : back (l++r) = back r ++ back l := by simp [back]
@[simp] theorem back_cons (r : Row) (rs : List Row) : back (r::rs) = back rs ++ [revRow r] := by
  simp [back]
@[simp] theorem back_nil : back [] = [] := rfl
@[simp] theorem back_length (rs : List Row) : (back rs).length = rs.length := by simp [back]

theorem back_sizes (h : Sizes rs) : Sizes (back rs) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact h t (by simpa using ht)

theorem back_back (h : Sizes rs) : back (back rs) = rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have rest := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
    simp [rest,rev_row (h r (by simp))]

theorem states_back (h : Sizes rs) : states (back rs) = (states rs).reverse.map rev := by
  induction rs with
  | nil => simp [states]
  | cons r rs ih =>
    have rest := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
    simp [states,rev_visits _ (h r (by simp))] at rest ⊢
    exact rest

theorem Valid.mirror (h : Valid rs) : Valid (back rs) := by
  have sz := back_sizes h.sizes
  refine ⟨sz,?_,by rw [states_back h.sizes]; exact rev_simple _ h.simple⟩
  intro l r t z eq
  have hr := sz r (by simp [eq])
  have ep : rs = back z ++ revRow t :: revRow r :: back l := by
    rw [←back_back h.sizes,eq]
    simp
  have := h.edges _ _ _ _ ep
  rw [rev_seam _ _ (sz t (by simp [eq]))] at this
  exact this

theorem Valid.parts (h : Valid (l++r)) : Valid l ∧ Valid r := by
  have nd := h.simple
  simp only [ClassTree.simple, states,List.flatMap_append,List.map_append,List.nodup_append] at nd
  constructor
  · refine ⟨fun t ht => h.sizes _ (List.mem_append_left _ ht),?_,nd.1⟩
    intro pre a b post eq
    exact h.edges pre a b (post++r) (by simp [eq,List.append_assoc])
  · refine ⟨fun t ht => h.sizes _ (List.mem_append_right _ ht),?_,nd.2.1⟩
    intro pre a b post eq
    exact h.edges (l++pre) a b post (by simp [eq,List.append_assoc])

theorem back_prices (f : V → Int) (h : Sizes rs) :
    ((states (back rs)).map (fun v => f (rev v))).sum = ((states rs).map f).sum := by
  rw [states_back h]
  simp [Function.comp_def]

end Seven.Dense
