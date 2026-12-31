import ArmSimulation
namespace Seven.Fleet
open ArmPricing Turbo
theorem roll (go : Action) (k : Nat) (hi : k+1≤6) :
 Fleet.down go p g s (k+1) u =
   if Fleet.cash p (k+1) < s then Turbo.change u g.cls (k+1) false else
   let a := go (g.pick.read (k+1)) (k+1) (Fleet.cash p (k+1)) u
   if a[1024] then a else Fleet.down go p g s k (Turbo.shrink a g.cls (k+1)) := by
 have opts : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
 rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem descending (h : Link go old) (a : accurate p q) (hi : k≤6) :
 S (Fleet.down go p g s k u) (Stride.down old q.paid g s k (shadow u)) := by
 induction k generalizing u with
 | zero => exact fun _=>rfl
 | succ k ih =>
   rw [roll go k hi,Stride.down,forward a (by omega) hi]
   by_cases small : q.paid.read (k+1) < s
   · rw [ite_eq_left small,ite_eq_left small]
     exact fun _=>mutate _ _ _ _
   rw [ite_eq_right small,ite_eq_right small]
   apply compose (h _ _ _ u)
       (g:=fun z=>Fleet.down go p g s k (Turbo.shrink z g.cls (k+1)))
       (f:=fun z=>Stride.down old q.paid g s k (Tile.shrink z g.cls (k+1)))
   intro z
   rw [←retreat]
   exact ih (by omega)

theorem traverse (a : Fleet.Book) (t : Tile.Book) (valid : Valid a.table t) (h : Link go old) :
 S (Fleet.scan a go u s gs) (Stride.scan t old (shadow u) s gs) := by
 induction gs generalizing u with
 | nil => exact fun _=>rfl
 | cons g gs ih =>
   rw [Fleet.scan,Stride.scan]
   by_cases miss : ¬g.idx<5040
   · rw [dite_eq_right miss];exact failure
   have hit : g.idx<5040 := by omega
   rw [dite_eq_left hit]
   let p := a.table.dues[g.idx]'hit
   let q := Tight.read t.dues g.idx
   by_cases clip : p.f.toNat≥1000000
   · rw [ite_eq_left clip];exact failure
   rw [ite_eq_right clip]
   have has : accurate p q := valid _ hit (Nat.lt_of_not_ge clip)
   have cashHi : p.hi.toNat=q.hi := has.1
   rw [cashHi]
   by_cases weak : q.hi < s
   · rw [ite_eq_left weak,ite_eq_left weak];exact ih
   rw [ite_eq_right weak,ite_eq_right weak,allow]
   let k := min g.max (Turbo.allowed u g.cls)
   have hi : k≤6 := by
     have a := Tile.allowed_le (shadow u) g.cls
     rw [allow] at a
     unfold k;omega
   have rate : Fleet.cash p k = Tile.cash q.paid k := has.2 k hi
   dsimp only
   rw [rate]
   by_cases low : Tile.cash q.paid k < s
   · rw [ite_eq_left low,ite_eq_left low];exact ih
   rw [ite_eq_right low,ite_eq_right low,←mutate]
   exact compose (g:=fun x=>Fleet.scan a go x s gs)
      (f:=fun x=>Stride.scan t old x s gs) (descending h has hi) (fun _=>ih)
end Seven.Fleet
