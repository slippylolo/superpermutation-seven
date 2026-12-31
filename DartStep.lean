import Dart
import TurboMask

namespace Seven.Dart
open Turbo Breaker

def act (go : Fleet.Action) (p : Rates) (g : Item) (u : Board) (s k : Nat) :=
 if Fleet.cash p k<s then u else Breaker.down go p g s k (change u g.cls k true)

theorem zero (go : Fleet.Action) (p : Rates) (g : Item) (u : Board) (s : Nat) :
 act go p g u s 0=u := by
 simp only [act,Breaker.down,change,Nat.reduceEqDiff,↓reduceIte,ite_self]

def one (t : Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) (g : Item) :=
 let p := t.table.dues.uget g.idx.val g.idx.property
 if p.f.toNat≥1000000 then u.set 1024 true else
 if p.hi.toNat<s then u else act go p g u s (span g u)

private theorem failed (u : Board) : (u.set 1024 true)[1024]=true := by
 rw [←Turbo.look,Turbo.mark,Vector.getElem_set_self]

theorem scan_step {u : Board} (h : u[1024]=false) : Breaker.scan t f u s (.more g gs) =
    let a:=one t f u s g
    if a[1024] then a else Breaker.scan t f a s gs := by
 rw [Breaker.scan]
 simp only [one,act]
 split
 · simp [failed]
 · split
   · simp [h]
   · split
     · simp [h]
     · rfl

theorem p4 (h : g.w=4) : probe4 t f u s g = one t f u s g := by
 simp only [probe4,one,span,h,Nat.reduceEqDiff,decide_false,decide_true,Bool.or_false,
     Bool.true_or,↓reduceIte]
 split <;> first | rfl | skip
 split <;> first | rfl | skip
 split
 · rw [zero]
 split
 · rfl
 split
 · rfl
 split
 · rfl
 rfl

theorem p5 (h : g.w=5) : probe5 t f u s g = one t f u s g := by
 simp only [probe5,one,span,h,Nat.reduceEqDiff,decide_false,Bool.or_false,
     Bool.false_or,↓reduceIte]
 split <;> first | rfl | skip
 split <;> first | rfl | skip
 split
 · rw [zero]
 split
 · rfl
 split
 · rfl
 split
 · rfl
 split
 · rfl
 rfl

theorem p6 (h : g.w=6) : probe6 t f u s g = one t f u s g := by
 simp only [probe6,one,span,h,Nat.reduceEqDiff,decide_false,Bool.or_false,
     Bool.false_or,↓reduceIte]
 split <;> first | rfl | skip
 split <;> first | rfl | skip
 split
 · rw [zero]
 split
 · rfl
 split
 · rfl
 split
 · rfl
 split
 · rfl
 rfl

end Seven.Dart
