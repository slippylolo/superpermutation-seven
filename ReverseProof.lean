import ReverseWalk
import ReverseApply
import DEqual
namespace Seven.ReverseArm
open Tile DTable EndNames
set_option maxRecDepth 768

theorem stop (d : Code) {n l s : Nat} {N D S : Int}
    (hn : (n:Int)=N) (hl : D+l=0) (hs : S+d.c.cap+d.c.score=s)
    (h : good (book d) (d.c.cap+d.c.score) n l s=true) :
    decide (S ≤ (simple d d.c.score).bill N D low)=true := by
 have hm : s≤d.c.cap ∨ (n<l+10 ∧ s≤d.c.cap+d.c.score) := of_decide_eq_true h
 apply decide_eq_true
 change S ≤ (if 10 ≤ N+D then -(d.c.score:Int) else 0)
 split <;> omega

theorem aux (d : Code) {n l s : Nat} {N D S : Int}
    (hn : (n:Int)=N) (hl : D+l=0) (hs : S+d.c.cap+d.c.score=s) (hu : Inside u m)
    (h : ok (ReverseArm.walk (book d) (137-d.cost) (d.c.cap+d.c.score) k v u n l s)) :
    DDelta.back (Tight.dues d) (simple d d.c.score) d.c.unit d.c.cap (137-(d.cost:Int))
       k v m N D low S=true := by
 induction k generalizing v m u n l s N D low S with
 | zero =>
   rw [ReverseArm.walk] at h
   by_cases e : good (book d) (d.c.cap+d.c.score) n l s=true
   · exact stop d hn hl hs e
   · rw [ite_eq_right e] at h;simp [ok] at h
 | succ k ih =>
   obtain ⟨a,b,c,_⟩ := pass _ _ h
   rw [DDelta.back,Bool.and_eq_true]
   refine ⟨stop d hn hl hs a,List.all_eq_true.mpr ?_⟩
   intro y _
   let go := ReverseArm.walk (book d) (137-d.cost) (d.c.cap+d.c.score) k
   have clean : Law go := walk_clean _ _ _ _
   have check : ∃ w,Inside w m ∧ ok (side (book d) (137-d.cost) y go v w n l s) := by
     cases y
     · exact ⟨u,hu,b⟩
     · exact ⟨_,(clean.side _ _ _ _ _ b).inside hu,c⟩
   obtain ⟨w,weak,seen⟩ := check
   let base := if y then 2*d.c.unit else d.c.unit
   let e := l+(if y then 52 else 26)
   let cost := n+bump y
   have ct : (cost:Int) = N+(bump y:Int) := by unfold cost;omega
   have money : (base:Int) = d.c.unit+DTable.charge d.c.unit y := by
     cases y <;> simp [base,DTable.charge]; omega
   let gate := decide (137-d.cost<cost) || (y && decide (s≤d.c.unit))
   change ok (if gate then w else ReverseArm.scan (book d)
     (ReverseArm.next go base cost e s) w (if e<30 then 5 else 6) (base+1-s)
     (Tight.read (ReverseArm.choices y) v)) at seen
   apply Bool.or_eq_true_iff.mpr
   by_cases g : gate=true
   · left
     apply decide_eq_true
     change S-DTable.charge d.c.unit y+d.c.cap ≤ -(d.c.score:Int) ∨ 137-(d.cost:Int)<N+bump y
     simp only [gate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
     rcases g with h₁|⟨hy,h₁⟩
     · right; omega
     · left; simp only [DTable.charge,hy,↓reduceIte];omega
   rw [ite_eq_right g] at seen
   right
   apply List.all_eq_true.mpr
   intro q hq
   simp only [Bool.or_eq_true,decide_eq_true_eq]
   let amt := (Tight.read (Tight.dues d) q.idx).read q.width
   by_cases cheap : amt < base+1-s
   · left;left
     change amt < (1+(-(d.c.score:Int))-d.c.cap-(S-DTable.charge d.c.unit y-d.c.unit)).toNat
     omega
   by_cases clash : m &&& q.mask ≠ 0
   · exact .inl (.inr clash)
   right
   by_cases pos : 0 < D + DTable.drift y q
   · exact .inl pos
   right
   have hy : D+DTable.drift y q = 5*(q.width:Int)-e := by
      cases y <;> simp [DTable.drift,e] <;> omega
   have wide : q.width≤ (if e<30 then 5 else 6) := by
      have hi := (move hq).2.1
      split <;> omega
   obtain ⟨x,hit,accept⟩ := apply_menu weak clean.next seen hq wide (by omega) (Nat.le_of_not_gt cheap)
   change ok (go q.next x cost (e-5*q.width) (s+amt-base)) at accept
   exact ih ct (by omega) (by dsimp only [amt] at cheap ⊢;omega) hit accept

theorem back_ok (d : Code) (h : ReverseArm.testBack d (start d) (book d)=true) :
    DTable.testBack d (Tight.dues d) (simple d d.c.score)=true := by
 have yes : ok (ReverseArm.walk (book d) (137-d.cost) (d.c.cap+d.c.score) 137
    (EndCost.first d.label) (start d) 0 0 (d.c.cap+d.c.score)) := by
   simpa only [ReverseArm.testBack,Bool.not_eq_true',Tile.ok,book] using h
 exact DDelta.closeB _ (aux d rfl rfl (by omega) (start_safe d) yes)
end Seven.ReverseArm
