import StrideWalk
import TileProof
import DEqual

namespace Seven.Stride
set_option maxRecDepth 4096
open Tile DTable

theorem run (c : Stride.Clean go) (g : Group) (hi : k ≤ 6)
    (yes : ok (Stride.down go p g s k (change w g.cls k true))) (pos : 1 ≤ j) (low : j≤k)
    (earn : ∀ a, j ≤ a → a ≤ 6 → s ≤ p.read a) :
    ∃ q, Held q w g.cls j ∧ ok (go (g.pick.read j) j (p.read j) q) :=
  Stride.played c (Tile.marked w g.cls k hi) hi yes pos low earn

theorem apply_menu (h₀ : Inside (start d) m) (hu : Inside u m)
    (c : Stride.Clean go)
    (test : ok (Stride.scan (book d) go u s (Tight.read (Stride.choices b) v)))
    (hit : r ∈ Tight.read (catalog true b) v)
    (dis : m &&& r.mask = 0) (enough : s≤(Tight.read (Tight.dues d) r.idx).read r.width) :
    ∃ x, Inside x (m ||| r.mask) ∧
      ok (go r.next r.width ((Tight.read (Tight.dues d) r.idx).read r.width) x) := by
  obtain ⟨width,hz,lo,hi,jw,mask,xn⟩ := Stride.move d hit
  rw [mask] at dis
  have eqv : (Tight.read (Tight.dues d) r.idx).read r.width = Tile.value d r.idx r.width := Tight.dues_eq d _ _ lo hi
  have due (a : Nat) (big : r.width ≤ a) (small : a ≤ 6) : s ≤ cash (Tight.read (Tight.dues d) r.idx) a := by
    have be : Tile.value d r.idx r.width ≤ cash (Tight.read (Tight.dues d) r.idx) a := pay_le d _ _ a lo small big
    rw [←eqv] at be;exact Nat.le_trans enough be
  obtain ⟨w,sub,here⟩ := Stride.selected c test hz
  have local' := sub.inside hu
  have up : (min width (allowed w (Tight.read classes r.idx)))≤6 := Nat.le_trans (Nat.min_le_right _ _) (allowed_le w (Tight.read classes r.idx))
  have base : r.width≤allowed (start d) (Tight.read classes r.idx) := free _ h₀ lo hi dis
  have there : r.width≤(min width (allowed w (Tight.read classes r.idx))) := Nat.le_min.mpr ⟨jw,free _ local' lo hi dis⟩
  simp only [Stride.Checked,book,group,price] at here
  have accept := here (due _ base (allowed_le _ _)) (due (min width (allowed w (Tight.read classes r.idx))) there up)
  have earn (a : Nat) (large : r.width ≤ a) (small : a ≤ 6) : s ≤ (Tight.read (Tight.dues d) r.idx).read a := by
    simpa only [cash, ite_eq_right (show a ≠ 0 by omega)] using due a large small
  generalize hc : Tight.read Tile.classes r.idx = cs at up there accept
  obtain ⟨z,held,valid⟩ := Stride.run c ⟨r.idx,width,cs,Tight.read ends r.idx⟩ up accept lo there earn
  change Held z w cs r.width at held
  rw [←hc] at held
  dsimp only at valid
  rw [xn,mask]
  exact ⟨z,held.inside local' lo hi,valid⟩

theorem stride_ok (z : Plan d) (h₀ : Inside (start d) m) (hu : Inside u m)
    (h : ok (Stride.walk (book d) z k v u s D n f)) :
    DDelta.front (Tight.dues d) z d.c.unit d.c.cap k v m s D n f=true := by
 induction k generalizing v m u s D n f with
 | zero =>
   rw [Stride.walk] at h
   by_cases e : validStop z n f s D=true
   · exact e
   · rw [ite_eq_right e] at h;simp [ok] at h
 | succ k ih =>
   obtain ⟨a,b,c,_⟩ := pass z h
   rw [DDelta.front,Bool.and_eq_true]
   refine ⟨a,List.all_eq_true.mpr ?_⟩
   intro y _
   have clean := walk_clean (book d) z k
   have check : ∃ w,Inside w m ∧ ok (side (book d) z y (Stride.walk (book d) z k) v w s D n f) := by
     cases y
     · exact ⟨u,hu,b⟩
     · exact ⟨_,(clean.side _ _ _ _ _ _ b).inside hu,c⟩
   obtain ⟨w,weak,pass⟩ := check
   unfold side at pass
   dsimp only at pass
   apply Bool.or_eq_true_iff.mpr
   split at pass <;> rename_i gate
   · exact .inl (decide_eq_true gate)
   right
   apply List.all_eq_true.mpr
   intro q hq
   simp only [Bool.or_eq_true,decide_eq_true_eq]
   by_cases low : (Tight.read (Tight.dues d) q.idx).read q.width <
     (1+z.minimum-d.c.cap-(s-DTable.charge d.c.unit y-d.c.unit)).toNat
   · exact .inl (.inl low)
   by_cases clash : m &&& q.mask ≠ 0
   · exact .inl (.inr clash)
   obtain ⟨x,hit,go⟩ := apply_menu h₀ weak clean.next pass hq (by omega) (Nat.le_of_not_gt low)
   have eq : D-(if y then 52 else 26)+5*(q.width:Int) = D+DTable.drift y q := by
     unfold DTable.drift;split <;> omega
   unfold next at go
   dsimp only at go
   rw [eq] at go
   split at go <;> rename_i allow
   · exact .inr (.inr (ih (h₀.more _) hit go))
   · exact .inr (.inl (.inr (by simp [allow])))

theorem front_ok (z : Plan d) (h : Stride.testFront d (start d) (book d) z=true) :
    DTable.testFront d (Tight.dues d) z=true :=
 DDelta.closeF z (stride_ok z (start_safe d) (start_safe d) (by simpa only [Stride.testFront,Bool.not_eq_true',Tile.ok] using h))
end Seven.Stride
