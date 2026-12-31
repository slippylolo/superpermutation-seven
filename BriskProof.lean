import Brisk
import PaceProof

namespace Seven.Brisk
open EndNames Tight

theorem descending (go : Go) (c : Tile.Tags) (a p : Six) (h k : Nat) (hk : k≤6) (t : Book) (s : UInt32) (u : Tile.Board) :
  down t.unit t.cap go (load c a p h) s k u =
    Pace.wide t.unit t.cap go (Pace.load p h) ⟨v,w,c,a⟩ s k u := by
  have hq : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem staged (t : Tile.Book) (i : Nat) (h : i < (stage t).dues.data.size) :
    (stage t).dues.data[i] = convert i (Tight.read t.dues i) := by
  have hh : Tight.read (stage t).dues i = (stage t).dues.data[i] := by simp [Tight.read,h]
  rw [←hh]
  simp only [stage,Tight.rd,EndCost.build_eq]

def canonical (gs : List Tile.Group) := ∀ g∈gs, ∃ v w, g=Tile.group v w

theorem c_lead : canonical Tile.starts := by
  intro _ h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,_,rfl⟩

theorem c_moves (v : Nat) (hv : v<Tile.moves.data.size) : canonical Tile.moves.data[v] := by
  have hh : Tight.read Tile.moves v = Tile.moves.data[v] := by simp [Tight.read,hv]
  rw [←hh,Tight.rd,Tile.moves,EndCost.build_eq]
  intro _ h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,_,rfl⟩
theorem stage_size (t : Tile.Book) : (stage t).dues.data.size=(Pace.stage t).dues.data.size := by
  simp [stage,Pace.stage,EndCost.build]

theorem scan_eq (t : Tile.Book) (go : Go) (s : UInt32) (u : Tile.Board) (cg : canonical gs) :
  scan (stage t) go s u (nav gs) = Pace.scan (Pace.stage t) go u s gs := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih =>
    have rest : canonical gs := fun i h => cg i (by simp [h])
    obtain ⟨v,r,hg⟩ := cg g (by simp)
    have cl : Tight.read Tile.classes g.idx = g.cls := by simp only [hg,Tile.group]
    have pk : Tight.read Tile.ends g.idx = g.pick := by simp only [hg,Tile.group]
    by_cases h : g.idx < (stage t).dues.data.size
    · have h' := h
      rw [stage_size] at h'
      let p := Tight.read t.dues g.idx
      let q := load g.cls g.pick p.paid p.hi
      let a := Pace.load p.paid p.hi
      let k := min g.max (Tile.allowed u g.cls)
      let m := Tile.change u g.cls k true
      have hk : k≤6 := Nat.le_trans (Nat.min_le_right _ _) (Tile.allowed_le _ _)
      have get : q.get k = a.get k := rfl
      have dh : down (stage t).unit (stage t).cap go q s k m =
                Pace.wide (Pace.stage t).unit (Pace.stage t).cap go a g s k m :=
        descending (v:=g.idx) (w:=g.max) go g.cls g.pick p.paid p.hi k hk _ _ _
      have eqs (x : Tile.Board) := ih x rest
      simp only [nav,scan,Pace.scan,h,h',↓reduceDIte,staged,Pace.staged,convert,Pace.convert,cl,pk,eqs]
      have cls : q.cls=g.cls := rfl
      unfold m k q a p at dh
      unfold q a p k at get
      unfold q p at cls
      simp only [cls,dh,get]
      rfl
    · have h' := h
      rw [stage_size] at h'
      simp only [nav,scan,Pace.scan,h,h',↓reduceDIte]

theorem walk_eq (t : Tile.Book) (k : Nat) :
  walk (stage t) k = Pace.walk (Pace.stage t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v u s
    by_cases h : v < Tile.moves.data.size
    · simp only [walk,Pace.walk,steps,Array.size_map,Array.getElem_map,h,↓reduceDIte,ih]
      exact scan_eq _ _ _ _ (c_moves v h)
    · simp only [walk,Pace.walk,steps,Array.size_map,h,↓reduceDIte]

theorem run_eq (t : Tile.Book) (u : Tile.Board) : run t u = Pace.run t u := by
  simp only [run,Pace.run,lead,walk_eq,scan_eq _ _ _ _ c_lead]

theorem same (d : Code) (h : check d=true) : Tile.check d=true :=
  Pace.same d (show Pace.run (Tile.book d) (Tile.start d)=true by rw [←run_eq];exact h)

theorem check_ok (d : Code) (h : check d=true) : EndCost.generic (Front.graph d)=true :=
  Tile.check_ok d (same d h)
end Seven.Brisk
