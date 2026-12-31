import NearFiveMasks

namespace Seven.NearFive
open Fast

def mask (t : Table) (rs : List Row) (used := 0) :=
  rs.foldl (fun a r => a ||| (info t r).mask) used

def branch (t : Table) (f : Search) (v used gas n k : Nat) : Bool :=
  let a := t.get v k
  if gas + a.pay < t.unit then true
  else if used &&& a.mask ≠ 0 then true else
  let z := gas + a.pay - t.unit
  let u := used ||| a.mask
  (decide (z < t.m) || patterns.contains (n+1,u)) &&
    all5 (fun i => f (t.next a.last i) u z (n+1))

def firstIncluded (t : Table) :=
  (List.range 5040).all fun v => [1,2,3,4,5,6].all fun k =>
    decide ((t.get v k).mask &&& (t.get v 1).mask = (t.get v 1).mask)

def scan (t : Table) : Nat → Search
  | 0 => fun _ _ _ _ => false
  | h+1 => fun v used gas n =>
    if used &&& (t.get v 1).mask ≠ 0 then true else
    [1,2,3,4,5,6].all (branch t (scan t h) v used gas n)

theorem sound (t : Table) (first : firstIncluded t = true) (fuel used gas n : Nat) (r : Row) (rs : List Row)
    (h : scan t fuel r.1 used gas n = true) (hv : valid t (r::rs))
    (clearMask : ∀ a ∈ r::rs, used &&& (info t a).mask = 0)
    (later : suffixes t rs)
    (high : (r::rs).length*t.unit + t.m ≤ gas + payments t (r::rs)) :
    (n+(r::rs).length,mask t (r::rs) used) ∈ patterns := by
  induction fuel generalizing r rs used gas n with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [payments_cons,List.length_cons,Nat.succ_mul] at high
    have tail := later [] rs rfl
    unfold bounded at tail
    have live : ¬ gas + (info t r).pay < t.unit := by omega
    obtain ⟨lt,pos,le,_⟩ := hv.1 r (by simp)
    have k : r.2 ∈ [1,2,3,4,5,6] := by simp;omega
    have eq := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp first _ (List.mem_range.mpr lt)) _ k)
    have clean : used &&& (t.get r.1 1).mask = 0 := by
      rw [←eq,←Nat.and_assoc,show used &&& (t.get r.1 r.2).mask=0 from clearMask r (.head _)]
      simp
    simp only [scan,clean,ne_eq,not_true_eq_false,↓reduceIte] at h
    have pass := List.all_eq_true.mp h r.2 k
    have clear := clearMask r (.head _)
    unfold info at live clear
    simp only [branch,live,clear,ne_eq,not_true_eq_false,↓reduceIte,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at pass
    obtain ⟨done,child⟩ := pass
    change (gas+(info t r).pay-t.unit < t.m ∨ (n+1,used ||| (info t r).mask) ∈ patterns) at done
    cases rs with
    | nil =>
      simp only [payments,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul] at high
      exact done.resolve_left (by omega)
    | cons a xs =>
      obtain ⟨i,hi,e⟩ := hv.2.2 [] r a xs rfl
      have node := all5_ok child i hi
      change scan t fuel (t.next (info t r).last i) (used ||| (info t r).mask)
        (gas+(info t r).pay-t.unit) (n+1) = true at node
      rw [e] at node
      have clean : ∀ b ∈ a::xs, (used ||| (info t r).mask) &&& (info t b).mask = 0 := by
        intro b hb
        rw [Nat.and_or_distrib_right,clearMask b (.tail _ hb),
          (List.pairwise_cons.mp hv.2.1).1 b hb]
        rfl
      have next := ih _ _ _ a xs node (tailValid hv) clean
        (fun l z eq => later (a::l) z (by simp [eq])) (by omega)
      rw [show n+(r::a::xs).length = n+1+(a::xs).length by simp;omega]
      exact next
end Seven.NearFive
