import AStageProof
namespace Seven.AStage
open Turbo Tight EndNames

def plain (d : Code) (u : Tile.Board) : Tile.Book := ⟨Tile.prices d u,d.c.unit,d.c.cap⟩

theorem full (q : EndCost.Memo Nat) (v : Six) (k : Nat) (hk : k≤6) :
    Tile.cash (amounts q v) k ≤ (amounts q v).f := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Tile.cash,Tight.amounts,Six.read] <;> omega

theorem limit (d : Code) (u : Tile.Board) (i : Nat) :
    (Tight.read (Tile.prices d u) i).hi ≤ (Tight.read (Tight.dues d) i).f := by
  simp only [Tile.price,←total,allRows]
  exact full _ _ _ (Tile.allowed_le _ _)

theorem put (g : Tile.Tags) (e : Exits) (p : Six) (w : Nat) (hw : w≤6) (hn : w≠5)
    (h : Tile.cash p w ≤ p.f) :
    write (load g e ⟨0,0,0,0,0,0⟩ 0) (Pace.small p.a) (Pace.small p.b) (Pace.small p.c)
        (Pace.small p.d) (Pace.small p.e) (Pace.small p.f) w = load g e p (Tile.cash p w) := by
  simp only [write,select p w hw hn,minimum,Turbo.load,Turbo.small,Nat.min_eq_left h]

theorem prepare (d : Code) (u : Tile.Board) (i : Nat) :
    tally (base i) (costs d) u = Turbo.convert i (Tight.read (Tile.prices d u) i) := by
  have h := limit d u i
  simp only [Tile.price] at h
  rw [compute,total,base_cls,Tile.price]
  simp only [base,Turbo.convert,put _ _ _ _ (Tile.allowed_le _ _) (complete _ _) h]

theorem same (d : Code) (u : Tile.Board) : direct d u = Turbo.stage (plain d u) := by
  have rows : (direct d u).dues=(Turbo.stage (plain d u)).dues := by
    ext i hi
    simp only [direct,Turbo.stage,Vector.getElem_map,scheme,Vector.getElem_ofFn,prepare,plain]
  change Turbo.Book.mk _ _ _ = Turbo.Book.mk _ _ _
  exact congrArg (fun q => Turbo.Book.mk q (Pace.small d.c.unit) (Pace.small d.c.cap)) rows

theorem entry (d : Code) (u : Tile.Board) (v : Nat) (h : v<5040) :
    (direct d u).dues[v] = Turbo.convert v (Tight.read (Tile.prices d u) v) := by
  simp only [same,Turbo.stage,Vector.getElem_ofFn,plain]
theorem at_load (c : Tile.Tags) (e : Exits) (p : Six) (h k : Nat) (hk : k≤6) :
    (load c e p h).get k=Pace.small (Tile.cash p k) := by
  change (Pace.load p h).get k = _
  exact Pace.get_load _ _ _ hk
theorem get (d : Code) (u : Tile.Board) (v k : Nat) (h : v<5040) (hk : k≤6) :
    (direct d u).dues[v].get k = Pace.small (Tile.cash (Tight.read (Tight.dues d) v) k) := by
  simp only [entry,Tile.price,Turbo.convert,at_load _ _ _ _ _ hk]
theorem high (d : Code) (u : Tile.Board) (v : Nat) (h : v<5040) :
    (direct d u).dues[v].hi = Pace.small (Tight.read (Tile.prices d u) v).hi := by
  have l := limit d u v
  rw [Tile.price] at l
  rw [entry,Tile.price]
  simp only [Turbo.convert,Turbo.load,Turbo.small,Nat.min_eq_left l]
theorem tags (d : Code) (u : Tile.Board) (v : Nat) (h : v<5040) :
    (direct d u).dues[v].cls = Tight.read Tile.classes v := by
  have e (g : Tile.Tags) (p : Six) (h : Nat) (z : Exits) : (load g z p h).cls=g := by
    simp only [Turbo.load,Turbo.Rates.cls,rebake]
  simp only [entry,Turbo.convert,e]

theorem check_eq (d : Code) : check d = Turbo.check d := by
  simp only [check,generic,Turbo.check,Turbo.run,same,plain]
theorem check_ok (d : Code) (h : check d = true) : EndCost.generic (Front.graph d) = true :=
  Turbo.check_ok d (by rw [←check_eq];exact h)
end Seven.AStage
