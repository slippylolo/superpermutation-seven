import TurboProbe
namespace Seven.Turbo
open Tight

def Mono (t : Tile.Book) :=
  ∀ v i j, i≤j → j≤6 →
   Tile.cash (Tight.read t.dues v).paid i ≤ Tile.cash (Tight.read t.dues v).paid j

theorem monotone (d : EndNames.Code) : Mono (Tile.book d) := by
  intro v i j ij hi
  change Tile.cash (Tight.read (Tile.prices d (Tile.start d)) v).paid i ≤ _
  simp only [Tile.book,Tile.price]
  by_cases h : i=0
  · simp [Tile.cash,h]
  have pos : 0<i := by omega
  have le := Tile.pay_le d v i j pos hi ij
  have eq : Tile.cash (Tight.read (Tight.dues d) v) i = Tile.value d v i := by
    rw [Tile.cash,ite_eq_right h,Tight.dues_eq d _ _ pos (by omega)]
    rfl
  rw [eq]
  exact le

structure Premises (t : Tile.Book) (go : Go) (slow : Tile.Go) (s : Nat) : Prop where
  hu : t.unit ≤ 100000
  hm : t.cap ≤ 100000
  hs : s ≤ 100000
  sim : Sim t.cap go slow
  su : s≤t.unit
  mono : Mono t

def good (g : Tile.Group) := (∃ v r, g = Tile.group v r) ∧ g.idx < 5040

def one (t : Tile.Book) (slow : Tile.Go) (s : Nat) (u : Tile.Board) (g : Tile.Group) :=
  let p := Tight.read t.dues g.idx
  let k := min g.max (Tile.allowed u g.cls)
  if s+p.hi ≤ t.unit then u else
  if s+Tile.cash p.paid k ≤ t.unit then u else
  Tile.down t.unit t.cap slow p.paid g s k (Tile.change u g.cls k true)

theorem ignore (h : u[g.cls.a.val]=true) : one t slow s u g=u := by
  simp [one,Tile.allowed,h,Tile.down,Tile.change]

theorem fast_one (pr : Premises t go slow s) (gg : good g)
    (hw : 4≤w ∧ w≤6) (fit : min w (allowed u g.cls) = min g.max (allowed u g.cls))
    (ok0 : ok (probe w (stage t) go (small s) u (address g))) :
    shadow (probe w (stage t) go (small s) u (address g)) = one t slow s (shadow u) g := by
  let p := Tight.read t.dues g.idx
  let q := load g.cls (exits g.pick) p.paid p.hi
  let k := min w (allowed u g.cls)
  have kw : k≤w := Nat.min_le_left _ _
  have hi : k≤6 := Nat.le_trans kw hw.2
  let z := spec (small t.unit) (small t.cap) go (Pace.load p.paid p.hi) g (small s) k (change u g.cls k true)
  let y := Tile.down t.unit t.cap slow p.paid g s k (Tile.change (shadow u) g.cls k true)
  have full : one t slow s (shadow u) g =
      if s+p.hi ≤ t.unit then shadow u else
      if s+Tile.cash p.paid k ≤ t.unit then shadow u else y := by
    simp only [one,allow,←fit]
    rfl
  have get : q.get k = small (Tile.cash p.paid k) := by
    change (Pace.load p.paid p.hi).get k = _
    exact Pace.get_load _ _ _ hi
  have cl : q.cls=g.cls := restored _ _ _
  have key : down (stage t).unit (stage t).cap go q (small s) k (change u q.cls k true)=z := by
    rw [cl]
    exact down_eq _ hi
  have price : top q w=small (min p.hi (Tile.cash p.paid w)) := top_eq p g hw
  have un : (stage t).unit = small t.unit := rfl
  have fast : probe w (stage t) go (small s) u (address g) =
      if s+min p.hi (Tile.cash p.paid w) ≤ t.unit then u else
      if k=0 then u else if k=w then z else if s+Tile.cash p.paid k ≤ t.unit then u else z := by
    rw [probe_eq hw,staged t g gg.2 gg.1]
    change (if small s+top q w ≤ (stage t).unit then u
      else handle (stage t) go q (small s) u (min w (allowed u q.cls)) w) = _
    rw [cl]
    change (if small s+top q w ≤ (stage t).unit then u
      else handle (stage t) go q (small s) u k w) = _
    simp only [handle,key]
    simp only [un,price,get,small,Pace.below _ _ _ pr.hs pr.hu]
  rw [fast] at ok0 ⊢
  rw [full]
  have mo : Tile.cash p.paid k ≤ Tile.cash p.paid w := pr.mono g.idx k w kw hw.2
  by_cases a : s+p.hi ≤ t.unit
  · have b : s+min p.hi (Tile.cash p.paid w) ≤ t.unit := by omega
    simp only [a,b,↓reduceIte]
  by_cases b : s+min p.hi (Tile.cash p.paid w) ≤ t.unit
  · have c : s+Tile.cash p.paid k ≤ t.unit := by omega
    simp only [a,b,c,↓reduceIte]
  simp only [a,b,↓reduceIte] at ok0 ⊢
  by_cases h0 : k=0
  · have yz : y=shadow u := by simp [y,h0,Tile.down,Tile.change]
    simp only [h0,↓reduceIte,yz,ite_self]
  by_cases c : s+Tile.cash p.paid k ≤ t.unit
  · have ne : k≠w := by intro e;rw [e] at c;omega
    simp only [c,h0,ne,↓reduceIte]
  simp only [c,h0,↓reduceIte,ite_self] at ok0 ⊢
  unfold y
  rw [←mutate]
  exact simulation pr.sim pr.hu pr.hm pr.hs hi ok0
end Seven.Turbo
