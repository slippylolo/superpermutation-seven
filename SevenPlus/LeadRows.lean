import SevenPlus.LeadProof
import SevenPlus.AnchorTagged
import SevenPlus.Stopping
namespace Seven.Lead
open Prefix ClassTree

def ids (rs : List Row) := rs.map Dense.liftRow
def profile (rs : List Row) := mark (ids rs)

@[simp] theorem height_rows (rs : List Row) : height (ids rs) = Ends.D rs := by
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    rw [Ends.D_cons,← ih]
    simp [ids,height,change,Dense.liftRow,Dense.Encoding.lift]

theorem climbs_rows (rs : List Row) (d : Int)
    (pos : ∀ l r, rs = l++r → l ≠ [] → 0 < d + Ends.D l)
    (high : 22 ≤ d + Ends.D rs) : climbs d (ids rs) := by
  induction rs generalizing d with
  | nil => simpa [climbs,ids] using high
  | cons x xs ih =>
    have first := pos [x] xs rfl (by simp)
    rw [Ends.D_cons,Ends.D_nil] at first
    change 0 < d+(4*(x.2:Int)-21) ∧ climbs (d+(4*(x.2:Int)-21)) (ids xs)
    refine ⟨by omega,ih _ ?_ ?_⟩
    · intro l r e _
      have h := pos (x::l) r (by simp [e]) (by simp)
      rw [Ends.D_cons] at h
      omega
    · rw [Ends.D_cons] at high
      omega

@[simp] theorem profile_snoc (rs : List Row) (x : Row) :
    profile (rs++[x]) = add (profile rs) (Dense.liftRow x) (cell (Dense.liftRow x)) := by
  simp [profile,ids]

theorem drift_rows (rs : List Row) : (profile rs).drift = Ends.D rs := by
  suffices ∀ xs : List Row, (profile xs.reverse).drift = Ends.D xs.reverse by
    simpa using this rs.reverse
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [add,ih,Ends.D_append,Ends.D_cons,change,Dense.liftRow,Dense.Encoding.lift]

theorem size_rows (rs : List Row) : (profile rs).size = rs.length := by
  simp [profile,size_mark,ids]

private theorem bit_row (r : Row) (h : sized r) (i : Nat) :
    (cell (Dense.liftRow r)).mask.testBit i = true ↔
    i ∈ (visits r).map (fun v => Index.cId (cls v)) := by
  have m := (Dense.encoding.accurate Index.cls (fun _ => 1) r.1 r.2 h.2).1 i
  change (cell (Dense.liftRow r)).mask.testBit i = true ↔
      i ∈ (visits r).map (fun v => Index.cls (Index.vId v)) at m
  simpa only [Index.cls_eq] using m

theorem mask_rows (rs : List Row) (h : Dense.Sizes rs) (i : Nat) :
    (profile rs).mask.testBit i = true ↔
    ∃ k, hits cls (states rs) k ∧ Index.cId k = i := by
  have aux (xs : List Row) (sz : Dense.Sizes xs.reverse) :
      (profile xs.reverse).mask.testBit i = true ↔
      i ∈ (states xs.reverse).map (fun v => Index.cId (cls v)) := by
    induction xs with
    | nil => simp [profile,mark,states,ids]
    | cons x xs ih =>
      have ss : Dense.Sizes xs.reverse := fun y hy => sz _ (by simp_all)
      have hx := sz x (by simp)
      rw [List.reverse_cons,profile_snoc,add,Nat.testBit_or,Bool.or_eq_true,ih ss,bit_row _ hx]
      simp [states]
  have m := aux rs.reverse (by simpa using h)
  rw [List.reverse_reverse] at m
  rw [m]
  simp only [hits,List.mem_map]
  grind

theorem last_rows (rs : List Row) (h : Dense.Sizes rs) (nonempty : rs ≠ []) :
    ∃ xs x, rs = xs++[x] ∧ Index.vId (last x) = (profile rs).last := by
  cases eq : rs.reverse with
  | nil => simp_all
  | cons x xs =>
    have e : rs = xs.reverse++[x] := by simpa using congrArg List.reverse eq
    have hx := h x (by simp [e])
    refine ⟨xs.reverse,x,e,?_⟩
    rw [e,profile_snoc]
    exact ((Dense.encoding.accurate Index.cls (fun _ => 1) x.1 x.2 hx.2).2.2.1 hx.1).symm
end Seven.Lead
