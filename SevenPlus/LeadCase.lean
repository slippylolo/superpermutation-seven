import SevenPlus.LeadRows
import SevenPlus.IntervalTests

namespace Seven.Lead
open Prefix ClassTree Cuts.Early.Interval

def Top (c : Record) (b a : List Row) :=
  b.length + c.pos ≤ a.length ∨ ∃ u s, b = u++s ∧ Ends.D s ≤ -(c.crest:Int)

structure Ready (c : Record) (b a e : List Row) : Prop where
  first : ∃ x xs, a = x :: xs ∧ Index.vId x.1 = 0
  endpoint : ∃ xs x, a = xs ++ [x] ∧ Index.vId (last x) = c.last
  rows : a.length = c.size
  drift : Ends.D a = c.drift
  mask : ∀ i, c.mask.testBit i = true ↔ ∃ k, hits cls (states a) k ∧ Index.cId k = i
  scope : c.mode = 1 ∨ e = [] ∧ (c.mode = 2 ∨ c.mode = 3 ∧ Top c b a)

private theorem take_height (xs : List Row) (n : Nat) :
    height ((ids xs).take n) = Ends.D (xs.take n) := by
  rw [←height_rows]; simp [ids]

theorem top_sound (c : Record) (h : Case k z l f b a)
    (hd : Ends.D a = c.drift) (ok : topOK c (ids a) = true) : Top c b a := by
  have v := h.valid
  rw [h.cuts.right] at v
  obtain ⟨peak,tail,m,n,g⟩ := Ends.extrema a v.parts.2
  have bounds : c.pos ≤ peak.length ∧ (c.crest:Int) ≤ Ends.D peak := by
    unfold topOK at ok
    split at ok
    · have := g.peaks.1
      simp only [decide_eq_true_eq] at ok
      omega
    · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,take_height] at ok
      have le := (g.firstMaximum (List.take_append_drop c.pos a).symm).1
      have ge : (c.crest:Int) ≤ Ends.D peak := by omega
      refine ⟨?_,ge⟩
      apply Classical.byContradiction
      intro no
      have bad := ok.2 _ (List.mem_range.mpr (show peak.length < c.pos by omega))
      rw [g.left,List.take_left] at bad
      omega
  rcases h.cuts.stopping h.longer g with le | ⟨u,s,e,le⟩
  · exact .inl (by omega)
  · exact .inr ⟨u,s,e,by omega⟩

private theorem numeric (cs : Array Record) (ok : checked cs = true)
    (h : Case k z l f b t) (len : 21 ≤ t.length)
    (norm : ∀ x xs, t = x::xs → Index.vId x.1 = 0) : Covered cs (ids t) := by
  have v := h.valid
  rw [h.cuts.right] at v
  have vh := Rename.plain_valid Dense.encoding Rename.faithful _ v.parts.2
  change Fast.valid plain (ids t) at vh
  have high : 22 ≤ Ends.D t := by
    have := h.cuts.peaks.2
    have := h.mode
    omega
  have climb := climbs_rows t 0 (by simpa [Ends.Rising] using h.cuts.last) (by simpa using high)
  cases t with
  | nil => simp at len
  | cons x xs =>
    have eq : ids (x::xs) = (0,x.2)::ids xs := by
      change (Index.vId x.1,x.2)::ids xs = _
      rw [norm _ _ rfl]
    rw [eq] at vh climb ⊢
    exact sound _ ok _ _ vh climb (by simpa [ids] using len)

theorem anchor (cs : Array Record) (ok : checked cs = true)
    (h : Case k z l f b t) (len : 21 ≤ t.length)
    (norm : ∀ x xs, t = x::xs → Index.vId x.1 = 0) :
    ∃ (i : Nat) (c : Record) (a e : List Row), cs[i]? = some c ∧ t = a++e ∧ Ready c b a e := by
  obtain ⟨i,c,pre,rest,mem,eq,nz,matchMark,sc⟩ := numeric cs ok h len norm
  let a := t.take pre.length
  let e := t.drop pre.length
  have split : t = a++e := (List.take_append_drop ..).symm
  have ea : ids a = pre := by
    change (t.take _).map _ = pre
    rw [List.map_take,show t.map _ = _ from eq,List.take_left]
  have ee : ids e = rest := by
    change (t.drop _).map _ = rest
    rw [List.map_drop,show t.map _ = _ from eq,List.drop_left]
  have ne : a ≠ [] := by intro empty; simp [←ea,empty,ids] at nz
  have mark_eq : c.toMark = profile a := by rw [profile,ea]; exact matchMark
  have v := h.valid
  rw [h.cuts.right,split] at v
  have sz := v.parts.2.parts.1.sizes
  have drift : Ends.D a = c.drift := by rw [mark_eq,drift_rows]
  refine ⟨i,c,a,e,mem,split,?_,?_,?_,drift,?_,?_⟩
  · cases ex : a with
    | nil => exact False.elim (ne ex)
    | cons x xs => exact ⟨x,xs,rfl,norm x (xs++e) (by rw [split,ex];rfl)⟩
  · rw [mark_eq]; exact last_rows a sz ne
  · rw [mark_eq,size_rows]
  · rw [mark_eq]; exact mask_rows a sz
  · rcases sc with m | ⟨end0,m⟩
    · exact .inl m
    · have empty : e = [] := by simpa [←ee,ids] using end0
      refine .inr ⟨empty,?_⟩
      cases m with
      | inl x => exact .inl x
      | inr x =>
        have et : t = a := by simpa [empty] using split
        have hh : Case k z l f b a := et ▸ h
        exact .inr ⟨x.1,top_sound c hh drift (by rw [ea];exact x.2)⟩

def Tests (cs : Array Record) :=
  ∀ (i : Nat) c k z l f b a e, cs[i]? = some c → Case k z l f b (a++e) →
    21 ≤ (a++e).length → Ready c b a e → armsPass k b a e

theorem normal (cs : Array Record) (ok : checked cs = true) (prices : Tests cs) :
    NormalLongTests := by
  intro k z l f b t h sz first
  obtain ⟨i,c,a,e,mem,rfl,matchA⟩ := anchor cs ok h sz first
  exact ⟨a,e,rfl,prices _ _ _ _ _ _ _ _ _ mem h sz matchA⟩

end Seven.Lead
