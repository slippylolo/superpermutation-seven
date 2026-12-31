import Breaker
import TurboMask
namespace Seven.Breaker
open Turbo

theorem id (g : Tile.Group) (h : g.idx<5040) : (item g).idx.val.toNat = g.idx := by
 simp only [item,address,h,↓reduceDIte];rfl
theorem classes (g : Tile.Group) : (item g).cls = g.cls := by
 simp only [Item.cls,item,rebake]
theorem restore (g : Tile.Group) (h : g.idx<5040) : (item g).group=g := by
 unfold Item.group
 rw [id g h,classes];rfl
theorem elem (a : Address) (b : Vector Rates 5040) : b.uget a.val a.property =
 b[a.val.toNat]'a.property := rfl

private theorem width (a b c d e f : Bool) (w : Nat) :
 (if a || w=0 then 0 else if b || w=1 then 1 else if c || w=2 then 2 else
 if d || w=3 then 3 else if w=4 || e || f then 4 else if w=5 then 5 else 6) =
 min w (if a then 0 else if b then 1 else if c then 2 else if d then 3 else if e||f then 4 else 6) := by
 simp only [Bool.or_eq_true,decide_eq_true_eq]
 grind (splits := 20)

theorem spans (g : Item) (u : Board) : span g u=min g.w (allowed u g.cls) :=
 width _ _ _ _ _ _ _


private theorem d1 (f : Fleet.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Breaker.down1 f p g s u = Fleet.down1 f p g.group s u := by
 simp only [Breaker.down1,Fleet.down1,Item.group]
 rfl
private theorem d2 (f : Fleet.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Breaker.down2 f p g s u = Fleet.down2 f p g.group s u := by
 simp only [Breaker.down2,Fleet.down2,d1,Item.group]
 rfl
private theorem d3 (f : Fleet.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Breaker.down3 f p g s u = Fleet.down3 f p g.group s u := by
 simp only [Breaker.down3,Fleet.down3,d2,Item.group]
 rfl
private theorem d4 (f : Fleet.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Breaker.down4 f p g s u = Fleet.down4 f p g.group s u := by
 simp only [Breaker.down4,Fleet.down4,d3,Item.group]
 rfl
private theorem d5 (f : Fleet.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Breaker.down5 f p g s u = Fleet.down5 f p g.group s u := by
 simp only [Breaker.down5,Fleet.down5,d4,Item.group]
 rfl
private theorem d6 (f : Fleet.Action) (p : Rates) (g : Item) (s : Nat) (u : Board) :
 Breaker.down6 f p g s u = Fleet.down6 f p g.group s u := by
 simp only [Breaker.down6,Fleet.down6,d5,Item.group]
 rfl
theorem branch (go : Fleet.Action) (k : Nat) (_hi : k≤6) :
 Breaker.down go p g s k u = Fleet.down go p g.group s k u := by
 simp only [Breaker.down,Fleet.down,d1,d2,d3,d4,d5,d6]

theorem run (t : Fleet.Book) (f : Fleet.Action) (gs : List Tile.Group) (u : Board) (s : Nat) :
 Breaker.scan t f u s (layout gs) = Fleet.scan t f u s gs := by
 induction gs generalizing u with
 | nil => rfl
 | cons g gs ih =>
   by_cases h : g.idx<5040
   · have hi : span (item g) u ≤ 6 := by
       rw [spans,←allow]
       exact Nat.le_trans (Nat.min_le_right _ _) (Tile.allowed_le _ _)
     have down (p : Rates) (w : Board) :=
       branch (p:=p) (g:=item g) (u:=w) (s:=s) f _ hi
     simp only [layout,h,↓reduceIte,↓reduceDIte,Breaker.scan,Fleet.scan,elem,id g h,ih]
     simp only [down,restore g h]
     simp only [spans,classes]
     rfl
   · simp only [layout,h,↓reduceIte,↓reduceDIte,Breaker.scan,Fleet.scan]

theorem eq_go (t : Fleet.Book) (f : Fleet.Action) (u : Board) (s : Nat) (b : Bool) (v : Nat) :
 go t f u s b v = Fleet.scan t f u s (Tight.read (Stride.choices b) v) := by
 have c : Tight.read (choices b) v=layout (Tight.read (Stride.choices b) v) := by
   cases b <;> simp [choices,light,heavy,scale,Tight.rd,EndCost.build_eq]
 rw [go,c,run]
end Seven.Breaker
