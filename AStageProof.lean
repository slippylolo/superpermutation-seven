import AStage
import TurboProof
namespace Seven.AStage
open Turbo Tight EndNames

theorem min_eq_left {a b : UInt32} (h : a≤b) : min a b=a := by rw [UInt32.min_def,ite_eq_left h]
theorem min_eq_right {a b : UInt32} (h : b≤a) : min a b=b := by
  rw [UInt32.min_def]
  split
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.le_iff_toNat_le] at *
    omega
  · rfl
theorem minimum (a b : Nat) : min (Pace.small a) (Pace.small b) = Pace.small (min a b) := by
  by_cases h : a ≤ b
  · have le : Pace.small a ≤ Pace.small b := by
      rw [UInt32.le_iff_toNat_le,Pace.small_nat,Pace.small_nat]
      omega
    rw [min_eq_left le,Nat.min_eq_left h]
  · have le : Pace.small b ≤ Pace.small a := by
      rw [UInt32.le_iff_toNat_le,Pace.small_nat,Pace.small_nat]
      omega
    rw [min_eq_right le,Nat.min_eq_right (by omega)]

theorem add (a b : Nat) : clip (Pace.small a + Pace.small b) = Pace.small (a+b) := by
  have hh : (Pace.small a + Pace.small b).toNat = min 1000000 a + min 1000000 b := by
    rw [UInt32.toNat_add,Pace.small_nat,Pace.small_nat]; omega
  apply UInt32.toNat_inj.mp
  by_cases h : 1000000 ≤ Pace.small a + Pace.small b
  · rw [clip,min_eq_left h,Pace.small_nat]
    have he := UInt32.le_iff_toNat_le.mp h
    rw [hh] at he
    change 1000000 ≤ _ at he
    change 1000000 = _
    omega
  · have he : Pace.small a + Pace.small b ≤ 1000000 := by
      simp only [UInt32.le_iff_toNat_le] at h ⊢;omega
    rw [clip,min_eq_right he,Pace.small_nat,hh]
    simp only [UInt32.le_iff_toNat_le,hh] at h
    change ¬1000000 ≤ _ at h
    omega

def indices (c : Tile.Tags) : Six := ⟨c.a.val,c.b.val,c.c.val,c.d.val,c.e.val,c.f.val⟩
theorem decode (v : Nat) : indices (Tight.read Tile.classes v) = Tight.read Tight.vectors v := by
  simp only [indices,Tight.rd,Tile.classes,EndCost.build_eq,Tile.tags,vectors,vector,
    LongScan.forwardClasses,LongScan.cache_eq,Tile.tag_cl]

theorem base_cls (i : Nat) : (base i).cls = Tight.read Tile.classes i := by
  have a (c : Tile.Tags) (e : Turbo.Exits) (p : Tight.Six) (h : Nat) :
      (load c e p h).cls = c := by simp only [load,Rates.cls,rebake]
  simp only [base,a]

def allRows (d : Code) (g : Rates) := Tight.amounts (EndCost.build 720 d.c.p) (indices g.cls)
theorem total (d : Code) (i : Nat) : allRows d (base i) = Tight.read (Tight.dues d) i := by
  simp only [allRows,base_cls,decode]
  simp only [Tight.dues,Tight.rd,EndCost.build_eq]

theorem compute (d : Code) (g : Rates) (u : Tile.Board) :
    tally g (costs d) u =
      let p := allRows d g
      write g (Pace.small p.a) (Pace.small p.b) (Pace.small p.c)
        (Pace.small p.d) (Pace.small p.e) (Pace.small p.f) (Tile.allowed u g.cls) := by
  simp only [tally,costs,Vector.getElem_ofFn,add,allRows,Tight.amounts,Tight.rd,EndCost.build_eq,indices]

theorem complete (u : Tile.Board) (g : Tile.Tags) : Tile.allowed u g ≠ 5 := by
  unfold Tile.allowed;grind

theorem select (p : Six) (w : Nat) (hk : w≤6) (hw : w≠5) :
    (if w=6 then Pace.small p.f else if w=4 then Pace.small p.d else if w=3 then Pace.small p.c else
     if w=2 then Pace.small p.b else if w=1 then Pace.small p.a else 0) = Pace.small (Tile.cash p w) := by
  have h : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Seven.AStage
