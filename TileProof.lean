import TileSearch
import Target
namespace Seven.Tile
open EndNames Tight

def book (d : Code) : Book := ⟨prices d (start d),d.c.unit,d.c.cap⟩
def track (d : Code) (k v m : Nat) (s : Int) :=
  Inside (start d) m ∧ ∃ u, Inside u m ∧ ok (walk (book d) k v u s.toNat) ∧ 0 ≤ s

theorem Inside.more (h : Inside u m) (b : Nat) : Inside u (m ||| b) := by
  intro i hi
  simp [Nat.testBit_or,h i hi]

private theorem pay_pos (s y unit : Nat) (h : 0 < (s:Int)+((y:Int)-unit)) : unit < s+y := by omega
private theorem gain_eq (s y unit : Nat) (h : unit<s+y) : (s:Int)+((y:Int)-unit)=(↑(s+y-unit):Int) := by omega

theorem played' (c : Clean go) (p : Six) (n : Nat) (up : n ≤ 6)
    (test : ok (down unit cap go p ⟨v,a,cs,picks⟩ s n (change w cs n true)))
    (lo : 1 ≤ j) (there : j≤n) (earn : ∀ i, j≤i → i≤6 → unit<s+p.read i) :
    s+p.read j-unit ≤ cap ∧
      ∃ q, Held q w cs j ∧ ok (go (picks.read j) q (s+p.read j-unit)) :=
  played (g:={idx:=v,max:=a,cls:=cs,pick:=picks}) c (marked w cs n up) up test lo there earn

theorem moves_safe (h₀ : Inside (start d) m) (hu : Inside u m)
    (test : ok (scan (book d) (walk (book d) k) u s gs))
    (hz : group v width ∈ gs) (lo : 1 ≤ j) (hi : j ≤ 6) (jw : j≤width) :
    RapidTarget.Step (Front.graph d) (track d) k m (s:Int) (row d v j) := by
  intro dis pos
  obtain ⟨xn,mask,cost⟩ := row_ok d v j lo hi
  rw [mask] at dis
  rw [cost] at pos
  let p := Tight.read (Tight.dues d) v
  have eqv : p.read j = value d v j := Tight.dues_eq d v j lo hi
  have due (a : Nat) (big : j ≤ a) (small : a ≤ 6) :
      d.c.unit < s + cash p a := by
    have be : value d v j ≤ cash p a := pay_le d v j a lo small big
    exact Nat.lt_of_lt_of_le (pay_pos _ _ _ pos) (Nat.add_le_add_left be _)
  let t := book d
  have clean := walk_clear t k
  obtain ⟨w,sub,here⟩ := selected clean test hz
  have local' := sub.inside hu
  let c := Tight.read classes v
  let n := min width (allowed w c)
  have up : n≤6 := Nat.le_trans (Nat.min_le_right _ _) (allowed_le w c)
  have base : j≤allowed (start d) c := free _ h₀ lo hi dis
  have there : j≤n := Nat.le_min.mpr ⟨jw,free _ local' lo hi dis⟩
  change Checked (book d) (walk t k) w s (group v width) at here
  simp only [Checked,book,group,price] at here
  have accept := here (due _ base (allowed_le _ _)) (due n there up)
  have earn (a : Nat) (large : j ≤ a) (small : a ≤ 6) : d.c.unit < s+p.read a := by
    simpa only [cash, ite_eq_right (show a ≠ 0 by omega)] using due a large small
  obtain ⟨paid,z,held,valid⟩ :=
    played' clean p n up accept lo there earn
  have conv : (s:Int)+(row d v j).value = (↑(s+p.read j-d.c.unit):Int) := by
    rw [cost,←eqv]
    exact gain_eq s (p.read j) d.c.unit (earn j (Nat.le_refl _) hi)
  rw [conv,xn,mask]
  refine ⟨?_,h₀.more _,z,held.inside local' lo hi,?_,Int.natCast_nonneg _⟩
  · change (↑(s+p.read j-d.c.unit):Int) ≤ d.c.cap
    exact Int.ofNat_le.mpr paid
  · exact valid

theorem check_ok (d : Code) (h : check d=true) : EndCost.generic (Front.graph d)=true := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  have valid : ok (scan (book d) (walk (book d) 137) (start d) 0 Tile.starts) := h.2
  apply RapidTarget.of_sim _ (track d)
  · change (0:Int) ≤ d.c.cap ∧ (d.c.cap:Int) ≤ d.c.unit
    omega
  · intro z hz
    rw [Tight.fixed_eq,index_row]
    exact moves_safe (start_safe d) (start_safe d) valid (in_starts z hz)
      (by omega) (by omega) (by omega)
  · intro k v m s h r mem
    obtain ⟨ini,u,local',test,non⟩ := h
    obtain ⟨z,hz,rfl⟩ := Tight.choices_ok _ _ mem
    obtain ⟨n,memb,big⟩ := in_choices z hz
    simp only [walk,Tight.rd,moves,EndCost.build_eq] at test
    rw [index_row,←Int.toNat_of_nonneg non]
    exact moves_safe ini local' test memb (by omega) (by omega) big
end Seven.Tile
