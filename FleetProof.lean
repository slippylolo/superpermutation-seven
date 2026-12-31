import FleetScan
namespace Seven.Fleet
open ArmPricing
def Linked (go : Walk) (slow : Stride.Walk) := ∀ v u s D n f,
 S (go v u s D n f) (slow v (Turbo.shadow u) s D n f)
theorem act (sim : Linked go slow) : Link (Fleet.next go x D n f) (Stride.next slow x D n f) := by
   intro v w p u
   unfold Fleet.next Stride.next
   dsimp only
   split
   · exact sim _ _ _ _ _ _
   · exact fun _=>rfl
theorem round (z : DTable.Plan d) (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t) (b : Bool) (sim : Linked go slow) :
 Linked (Fleet.side ⟨a,t.unit,t.cap⟩ z b go) (Stride.side t z b slow) := by
 intro v u s D n f
 unfold Fleet.side Stride.side
 dsimp only
 by_cases gate : s-DTable.charge t.unit b+t.cap ≤ z.minimum ∨ (b=true ∧ D≤26)
 · rw [ite_eq_left gate,ite_eq_left gate];exact fun _=>rfl
 · rw [ite_eq_right gate,ite_eq_right gate]
   exact traverse _ _ valid (act sim)

theorem follow (z : DTable.Plan d)  (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t) (k : Nat) :
 Linked (Fleet.walk ⟨a,t.unit,t.cap⟩ z k) (Stride.walk t z k) := by
 induction k with
 | zero =>
   intro v u s D n f
   simp only [Fleet.walk,Stride.walk]
   by_cases gate : DTable.validStop z n f s D=true
   · rw [ite_eq_left gate,ite_eq_left gate];exact fun _=>rfl
   · rw [ite_eq_right gate,ite_eq_right gate];exact failure
 | succ k ih =>
   intro v u s D n f
   simp only [Fleet.walk,Stride.walk]
   by_cases gate : DTable.validStop z n f s D=true
   · rw [ite_eq_left gate,ite_eq_left gate]
     exact compose (round z t a valid false ih v u s D n f)
       (g := fun b=>Fleet.side ⟨a,t.unit,t.cap⟩ z true (Fleet.walk ⟨a,t.unit,t.cap⟩ z k) v b s D n f)
       (f := fun b=>Stride.side t z true (Stride.walk t z k) v b s D n f)
       (fun b=>round z t a valid true ih v b s D n f)
   · rw [ite_eq_right gate,ite_eq_right gate];exact failure

theorem same (d : EndNames.Code) (z : DTable.Plan d) (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t) (u : Turbo.Board)
    (h : Fleet.testFront d u ⟨a,t.unit,t.cap⟩ z=true) :
    Stride.testFront d (Turbo.shadow u) t z=true :=
 agree (follow z t a valid 137 (Front.finalNode d.label) u 0 (d.ceiling+d.offset) d.cost (EndCost.count d.label)) h

theorem check_ok (d : EndNames.Code) (z : DTable.Plan d) (u : Turbo.Board) (hu : Turbo.shadow u = Tile.start d)
 (h : Fleet.testFront d u (Fleet.stage (Tile.book d)) z=true) :
 Stride.testFront d (Tile.start d) (Tile.book d) z=true := by
 rw [←hu]
 exact same d z (Tile.book d) _ (table d) u h

end Seven.Fleet
