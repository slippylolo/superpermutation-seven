import SoloPeaks
namespace Seven.SoloPeak
open Lead Prefix
private theorem pick (f : Nat → Bool) (h : all6 f = true) (k : Nat)
    (lo : 1 ≤ k) (hi : k ≤ 6) : f k = true := by
  have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  simp only [all6,Bool.and_eq_true] at h
  grind

private theorem cap (v : Fast.valid plain rs) : height rs ≤ 3*(rs.length:Int) := by
  induction rs with
  | nil => simp [height]
  | cons x xs ih =>
    have := (v.1 _ (.head _)).2.2.1
    have := ih (Fast.tailValid v)
    change change x + height xs ≤ _
    unfold change
    rw [List.length_cons]
    omega

theorem valid_walk (ps : List Path) (pre : Path) (r : Fast.Row) (rest : Path)
    (ok : SoloPeak.walk ps (rest.length+1) r.1 (mark pre) pre.reverse = true)
    (v : Fast.valid plain (r::rest)) (d : climbs (mark pre).drift (r::rest))
    (hi : 29 ≤ (mark pre).drift + height (r::rest))
    (free : ∀ s ∈ r::rest, (mark pre).mask &&& (cell s).mask = 0) :
    pre++r::rest ∈ ps := by
  obtain ⟨lt,lo,high,_⟩ := v.1 r (by simp)
  have go := pick _ ok _ lo high
  have gi : get r = cell r := get_eq _ _ lt lo high
  let head := pre++[r]
  have ex : pre++r::rest = head++rest := by simp [head]
  have rev : r::pre.reverse = head.reverse := by simp [head]
  have upd : add (mark pre) r (cell r) = mark head := (mark_snoc ..).symm
  have pos : 0 < (mark head).drift := by rw [←upd];exact d.1
  have tail : climbs (mark head).drift rest := by rw [← upd]; exact d.2
  have bet : 29 ≤ (mark head).drift + height rest := by
    change 29 ≤ (mark pre).drift+(change r+height rest) at hi
    rw [←upd]
    change 29 ≤ (mark pre).drift + change r + height rest
    omega
  have possible : ¬ (mark head).drift + 3*(rest.length:Int)<29 := by
    have := cap (Fast.tailValid v)
    omega
  rw [ex]
  simp [SoloPeak.step,gi,free r (by simp),upd,rev,possible,show ¬(mark head).drift ≤ 0 by omega] at go
  cases rest with
  | nil => simpa using go
  | cons t ts =>
    simp only [List.length_cons] at go
    obtain ⟨j,hj,e⟩ := v.2.2 [] r t ts rfl
    have call := Fast.all5_ok go _ hj
    have link : Index.next (mark head).last j = t.1 := by rw [← upd]; exact e
    rw [link] at call
    apply valid_walk ps head t ts call (Fast.tailValid v) tail bet
    intro s hs
    have disj := (List.pairwise_cons.mp v.2.1).1 s hs
    rw [← upd]
    change ((mark pre).mask ||| (cell r).mask) &&& (cell s).mask = 0
    rw [Nat.and_or_distrib_right,free _ (.tail _ hs),disj];rfl
termination_by structural rest
end Seven.SoloPeak
