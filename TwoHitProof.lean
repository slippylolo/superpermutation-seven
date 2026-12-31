import TwoHits
import SevenPlus.SprintSound
namespace Seven.PositiveBridge.High.Hits
open Fast

theorem adjacent (b : Bool) : neighbors b = raw b := by
  cases b <;> simp only [neighbors,Bool.false_eq_true,↓reduceIte,ahead,behind,Sole.read_eq]

def track (c : Search) : Row → Path → Prop
  | _, [] => True
  | r, a::xs => a∈raw c.back r.1 r.2 ∧ track c a xs

def slope (c : Search) (n m : Nat) (xs : Path) : Prop :=
  ∀ u v, xs=u++v → correct c (n+u.length) (m+size u)=true

theorem finds (c : Search) (h : test c i a used n m d)
    (ok : track c a xs) (unseen : clearOf used xs)
    (apart : xs.Pairwise (fun a b=>claim a &&& claim b=0))
    (long : i≤xs.length) (angle : slope c n m xs) :
    ∃ u v, xs=u++v ∧ u.length≤i ∧ d+charge c.t u≤0 := by
  induction i generalizing xs a used n m d with
  | zero => exact ⟨[],xs,rfl,by simp,by simpa [test,charge] using h⟩
  | succ i ih =>
    rw [test] at h
    rcases Bool.or_eq_true_iff.mp h with paid|more
    · exact ⟨[],xs,rfl,by simp,by simpa [charge] using paid⟩
    cases xs with
    | nil => simp at long
    | cons r ys =>
      have conn : r∈neighbors c.back a.1 a.2 := by rw [adjacent];exact ok.1
      have hit := List.all_eq_true.mp more r conn
      have ang : correct c (n+1) (m+r.2)=true := by simpa [size] using angle [r] ys rfl
      have avail := unseen r (.head _)
      rw [←shadow_eq] at avail
      simp only [ang,avail,Bool.not_true,bne_self_eq_false,Bool.false_or] at hit
      obtain ⟨one,rest⟩ := List.pairwise_cons.mp apart
      have av : clearOf (used ||| shadow r) ys := by
        intro v mem
        rw [Nat.and_or_distrib_right,shadow_eq,unseen _ (.tail _ mem),one _ mem]
        simp
      have al : slope c (n+1) (m+r.2) ys := by
        intro p q e
        have m := angle (r::p) q (by simp [e])
        simpa [size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using m
      obtain ⟨u,v,e,b,t⟩ := ih hit ok.2 av rest (by simp at long;omega) al
      refine ⟨r::u,v,by simp [e],by simp;omega,?_⟩
      change d+(weight c.t r+charge c.t u)≤0
      omega

theorem frontTrack (a : Row) (arc : passage a xs b) : track (forward t) a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons r xs ih => exact ⟨arc.1,ih r arc.2⟩

theorem backTrack (c : Search) (dir : c.back=true) (b : Row)
    (arc : passage a xs.reverse b) (ok : ∀ j∈xs,j.1<5040 ∧ j∈widths j.1) : track c b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons r xs ih =>
    rw [List.reverse_cons] at arc
    obtain ⟨pre,link⟩ := passage_last arc
    obtain ⟨idx,w⟩ := ok r (.head _)
    refine ⟨?_,ih r pre (fun z m=>ok z (.tail _ m))⟩
    simpa [raw,dir] using previous w idx link

theorem backDir (j p t) : (backward j p t).back=true := by unfold backward;split <;>rfl
theorem backTable (j p t) : (backward j p t).t=t := by unfold backward;split <;>rfl

end Seven.PositiveBridge.High.Hits
