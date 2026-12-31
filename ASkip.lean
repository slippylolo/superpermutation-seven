import ASweep
namespace Seven.ALane
open Turbo ARoute

theorem union_clear (u : Board) (c : Tile.Tags) :
  change (shrink u c 5) c 4 false = change u c 5 false := by
  apply ACells.ext
  intro i
  rw [ACells.enlist 4 (by decide),ACells.filled,ACells.release 4 (by decide),
      ACells.filled,ACells.enlist 5 (by decide),ACells.filled]
  have eq : ACells.slots c 4 ++ (ACells.slots c 5).drop (ACells.length 4) = ACells.slots c 5 := by
    rw [←ACells.smaller c 4]
    exact List.take_append_drop _ _
  have jf := @List.mem_append _ i (ACells.slots c 4) ((ACells.slots c 5).drop (ACells.length 4))
  rw [eq] at jf
  grind

theorem terminal5 (m : Hint) (h : m≠.fresh) : after m 5=.stop := by simp [after,h]
theorem skip5 (mono : Increases s p) (m : Hint) (h : m≠.fresh)
   (o : u[1024]=false) (pos : ¬s+p.f≤unit) (paid : ¬s+p.f-unit>cap) :
    down5 unit cap go p s u m = down4 unit cap go p s (shrink u p.cls 5) m := by
  have l : s+p.d≤s+p.e := mono 4 5 (by decide) (by decide)
  have r : s+p.e≤s+p.f := mono 5 6 (by decide) (by decide)
  by_cases c : s+p.e≤unit
  · have a : s+p.d≤unit := by
      simp only [UInt32.le_iff_toNat_le] at l c ⊢;omega
    rw [down5,ite_eq_left c,down4,ite_eq_left a,union_clear]
  have b : ¬s+p.e-unit>cap := by
    have a1 : unit ≤ s+p.e := by simp only [UInt32.le_iff_toNat_le] at c ⊢;omega
    have a2 : unit ≤ s+p.f := by simp only [UInt32.le_iff_toNat_le] at pos ⊢;omega
    simp only [UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,UInt32.toNat_sub_of_le _ _ a1,
        UInt32.toNat_sub_of_le _ _ a2] at r paid ⊢
    omega
  rw [down5,ite_eq_right c,ite_eq_right b]
  simp only [hop,terminal5 m h,↓reduceIte,o,Bool.false_eq_true]

theorem join5 (a b : Prop) [Decidable a] [Decidable b] (u v z j k : Board)
    (m : Hint) (h : ¬a → ¬b → z[1024]=false → m≠.fresh → j=k) :
    (if a then u else if b then v else if z[1024] then z else if m=.fresh then j else k)=
    (if a then u else if b then v else if z[1024] then z else j) := by
  grind

theorem accelerated (mono : Increases s p) :
    fast6 unit cap go p s u m = down6 unit cap go p s u m := by
  let z := hop go m p 6 u (s+p.f-unit)
  exact join5 (s+p.f≤unit) (s+p.f-unit>cap) (change u p.cls 6 false)
    (u.set 1024 true) z (down5 unit cap go p s z m)
    (down4 unit cap go p s (shrink z p.cls 5) m) m (fun a b o h=>skip5 mono m h o a b)

end Seven.ALane
