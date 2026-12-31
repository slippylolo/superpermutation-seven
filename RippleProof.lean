import Ripple
import BreakerProof
namespace Seven.Ripple
open Turbo Breaker
private theorem d1 (f : Recoil.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Ripple.down1 f p g s u = Recoil.down1 f p g.group s u := by
 simp only [Ripple.down1,Recoil.down1,Item.group]
 rfl
private theorem d2 (f : Recoil.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Ripple.down2 f p g s u = Recoil.down2 f p g.group s u := by
 simp only [Ripple.down2,Recoil.down2,d1,Item.group]
 rfl
private theorem d3 (f : Recoil.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Ripple.down3 f p g s u = Recoil.down3 f p g.group s u := by
 simp only [Ripple.down3,Recoil.down3,d2,Item.group]
 rfl
private theorem d4 (f : Recoil.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Ripple.down4 f p g s u = Recoil.down4 f p g.group s u := by
 simp only [Ripple.down4,Recoil.down4,d3,Item.group]
 rfl
private theorem d5 (f : Recoil.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Ripple.down5 f p g s u = Recoil.down5 f p g.group s u := by
 simp only [Ripple.down5,Recoil.down5,d4,Item.group]
 rfl
private theorem d6 (f : Recoil.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Ripple.down6 f p g s u = Recoil.down6 f p g.group s u := by
 simp only [Ripple.down6,Recoil.down6,d5,Item.group]
 rfl
theorem branch (go : Recoil.Action) (k : Nat) (_hi : k≤6) :
 Ripple.down go p g s k u = Recoil.down go p g.group s k u := by
 simp only [Ripple.down,Recoil.down,d1,d2,d3,d4,d5,d6]

theorem run (t : Recoil.Book) (f : Recoil.Action) (gs : List Tile.Group) (u : Board) (height s : Nat) :
 Ripple.scan t f u height s (layout gs) = Recoil.scan t f u height s gs := by
 induction gs generalizing u with
 | nil => rfl
 | cons g gs ih =>
   by_cases h : g.idx<5040
   · have hi : min height (span (item g) u) ≤ 6 := by
       rw [spans,←allow]
       have upper := Tile.allowed_le (shadow u) (item g).cls
       omega
     have down (p : Rates) (w : Board) :=
       Ripple.branch (p:=p) (g:=item g) (u:=w) (s:=s) f _ hi
     simp only [layout,h,↓reduceIte,↓reduceDIte,Ripple.scan,Recoil.scan,elem,Breaker.id g h,ih]
     simp only [down,Breaker.restore g h]
     simp only [Breaker.spans,Breaker.classes]
     rfl
   · simp only [layout,h,↓reduceIte,↓reduceDIte,Ripple.scan,Recoil.scan]

theorem choice (b : Bool) (v : Nat) :
 Tight.read (Ripple.choices b) v=layout (Tight.read (ReverseArm.choices b) v) := by
 cases b <;> simp [Ripple.choices,Ripple.light,Ripple.heavy,Ripple.scale,Tight.rd,EndCost.build_eq]

theorem same_side (t : Recoil.Book) (limit : Nat) (b : Bool) (go : Recoil.Walk) (v : Nat) (u : Board) (n l s : Nat) :
 Ripple.side t limit b go v u n l s = Recoil.side t limit b go v u n l s := by
 simp only [Ripple.side,Recoil.side,choice,Ripple.run]

theorem same_walk (t : Recoil.Book) (limit total k : Nat) :
 Ripple.walk t limit total k = Recoil.walk t limit total k := by
 induction k with
 | zero => rfl
 | succ k ih =>
   funext v u n l s
   simp only [Ripple.walk,Recoil.walk,ih,same_side]

theorem same (d : EndNames.Code) (u : Board) (t : Recoil.Book) :
 Ripple.testBack d u t = Recoil.testBack d u t := by
 simp only [Ripple.testBack,Recoil.testBack,same_walk]
end Seven.Ripple
