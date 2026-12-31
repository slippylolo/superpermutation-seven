import DartStep
import DashProof

namespace Seven.Dart
open Turbo Breaker
def sequence (t : Fleet.Book) (f : Fleet.Action) (u : Board) (s : Nat) : Breaker.Nav → Board
 | .done => u
 | .fail => u.set 1024 true
 | .more g gs =>
   let a:=one t f u s g
   if a[1024] then a else sequence t f a s gs

theorem follows (xs : Breaker.Nav) {u : Board} (h : u[1024]=false) :
 Breaker.scan t f u s xs=sequence t f u s xs := by
 induction xs generalizing u with
 | done => rfl
 | fail => rfl
 | more g gs ih =>
   rw [scan_step h,sequence]
   dsimp only
   split <;>rename_i e
   · rfl
   · exact ih (Bool.eq_false_iff.mpr e)

theorem packed (xs : Breaker.Nav) {u : Board} (h : u[1024]=false) :
 check t f u s (pack xs)=Breaker.scan t f u s xs := by
 unfold pack
 split
 · split <;>rename_i e
   · rw [follows _ h]
     simp only [check,sequence,p6 e.1,p4 e.2,ite_self]
   · rfl
 · split <;>rename_i e
   · rw [follows _ h]
     simp only [check,sequence,p4 e.1,p5 e.2.1,p6 e.2.2.1,p6 e.2.2.2.1,p4 e.2.2.2.2,ite_self]
   · rfl
 · rfl

theorem apply_eq (t : Fleet.Book) (f : Fleet.Action) (u : Board) (s : Nat) (b : Bool) (v : Nat) :
 applyTo t f u s b v=Breaker.go t f u s b v := by
 unfold applyTo
 cases b
 · cases h : u[1024]
   · simp only [Bool.false_or,Bool.false_eq_true,↓reduceIte,small,Tight.rd,EndCost.build_eq,packed _ h,Breaker.go]
   · simp only [Bool.false_or,↓reduceIte]
 · simp only [Bool.true_or,↓reduceIte]

theorem side_eq (t : Fleet.Book) (b : Bool) (f : Dash.Walk) (g : MarchFast.Walk) :
 side t b f g=Dash.side t b f g := by
 funext v u s D n a
 simp only [side,apply_eq,Dash.side]

theorem walk_eq (t : Fleet.Book) (a : UInt32) (k : Nat) : walk t a k=Dash.walk t a k := by
 induction k with
 | zero => rfl
 | succ k ih =>
   funext v u s D n f
   simp only [walk,Dash.walk,ih,side_eq]

theorem front_ok (d : EndNames.Code) (u : Board) (t : Fleet.Book) (a : Nat)
 (yes : testFront d u t a=true) : Fleet.testFront d u t (DTable.simple d a)=true := by
 apply Dash.front_ok
 simpa only [Dash.testFront,testFront,walk_eq] using yes
end Seven.Dart
