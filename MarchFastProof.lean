import MarchFast
import BreakerProof
namespace Seven.MarchFast
open EndNames EndCost DTable
open Fleet (Board Book)
private theorem bound (k : Nat) : 0 ≤ budgetBound k := by
 induction k with
 | zero => simp [budgetBound]
 | succ k ih => rw [budgetBound]; omega

private theorem enter (D : Int) (n f : Nat) :
    (0<D.toNat ∧ n+f≤137 ∧ 38+f≤D.toNat+Tight.read room (n+f)) ↔ Front.good n f D=true := by
 simp only [room,Tight.rd,EndCost.build_eq,Front.good,decide_eq_true_eq,budget]
 rw [show 137 - (n+f) = 137-n-f by omega]
 have h := bound (137-n-f)
 omega

def lift (t : Book) (x s : Int) := (s+t.cap-x).toNat
private theorem yes_iff (c a n f s D : Nat) : valid c a n f s D=true ↔
  (s≤c ∨ n<31 ∨ D<38+f ∨ n+f>137 ∨ (D+n<170 ∧ s≤c+a)) := by
 simp only [valid,decide_eq_true_eq]

theorem stop (d : Code) (t : Book) (a n f : Nat) (s D : Int)
    (e : d.c.excess=0) (h : 0≤D) :
 valid t.cap a n f (lift t d.x s) D.toNat = validStop (simple d a) n f s D := by
 apply Bool.eq_iff_iff.mpr
 simp only [yes_iff,lift,validStop,simple,smallClaim,e,↓reduceIte,Int.natCast_zero,
    Int.mul_zero,Int.sub_zero,decide_eq_true_eq]
 split <;> omega

def Same (go : Walk) (old : Fleet.Walk) (t : Book) (x : Int) :=
 ∀ (v : Nat) (u : Board) (s D : Int) (n f : Nat), 0≤D →
    go v u (lift t x s) D.toNat n f = old v u s D n f

private theorem advance (ih : Same go old t x) (s D : Int) (fee cut n f : Nat)
    (pos : 0<lift t x s) (h : 0≤D) :
    next go (lift t x s) fee D.toNat cut n f =
    Fleet.next old (s-fee) (D-cut) n f := by
 funext v w a u
 have y : D.toNat+5*w-cut = (D-cut+5*(w:Int)).toNat := by omega
 have r : lift t x s + a-fee = lift t x (s-fee+a) := by
   unfold lift at pos ⊢;omega
 simp only [next,Fleet.next,y,r,enter]
 split <;> rename_i g
 · exact ih _ _ _ _ _ _ (by simp only [Front.good,decide_eq_true_eq] at g;omega)
 · rfl

private theorem move (d : Code) (t : Book) (a : Nat) (e : d.c.excess=0)
    (b : Bool) (ih : Same go old t d.x) :
    Same (side t b go) (Fleet.side t (simple d a) b old) t d.x := by
 intro v u s D n f h
 let extra := if b then t.unit else 0
 let cut := if b then 52 else 26
 have e1 : charge t.unit b=(extra:Int) := by cases b <;> rfl
 have e2 : (if b then 52 else 26:Int)=(cut:Int) := by cases b <;> rfl
 have e3 : (simple d a).minimum=d.x := by simp [simple,e]
 have gate : (lift t d.x s ≤ extra ∨ (b=true ∧ D.toNat≤26)) ↔
      (s-extra+t.cap≤d.x ∨ (b=true ∧ D≤26)) := by
    have left : lift t d.x s ≤ extra ↔ s-extra+t.cap ≤ d.x := by unfold lift;omega
    have right : D.toNat ≤ 26 ↔ D ≤ 26 := by omega
    rw [left,right]
 have eq : s-(extra:Int)-t.unit = s-(↑(t.unit+extra):Int) := by omega
 simp only [side,Breaker.eq_go,Fleet.side,e1,e2,e3,←gate,eq,show (if b then t.unit else 0)=extra from rfl,
   show (if b then 52 else 26:Nat)=cut from rfl]
 split <;> rename_i g
 · rfl
 · have pos : 0 < lift t d.x s := by omega
   have le : 1+(t.unit+extra)-lift t d.x s =
       (1+d.x-t.cap-(s-(↑(t.unit+extra):Int))).toNat := by
      unfold lift at pos ⊢; omega
   rw [advance ih _ _ _ _ _ _ pos h,le]

theorem walk_eq (d : Code) (t : Book) (a k : Nat) (e : d.c.excess=0) :
    Same (walk t a k) (Fleet.walk t (simple d a) k) t d.x := by
 induction k with
 | zero =>
   intro v u s D n f h
   rw [walk,Fleet.walk,stop d t _ _ _ _ _ e h]
 | succ k ih =>
   intro v u s D n f h
   rw [walk,Fleet.walk,stop d t _ _ _ _ _ e h]
   dsimp only
   rw [move d t a e false ih _ _ _ _ _ _ h,move d t a e true ih _ _ _ _ _ _ h]

theorem front_ok (d : Code) (u : Board) (t : Book) (a : Nat)
    (yes : testFront d u t a=true) :
    Fleet.testFront d u t (simple d a)=true := by
 simp only [testFront,Bool.and_eq_true,decide_eq_true_eq] at yes
 obtain ⟨⟨e,h⟩,yes⟩ := yes
 have eq := walk_eq d t a 137 e (Front.finalNode d.label) u 0
   (d.ceiling+d.offset) d.cost (count d.label) h
 simp only [lift,Int.zero_add] at eq
 unfold Fleet.testFront
 rw [←eq]
 exact yes
end Seven.MarchFast
