import DCouple
import DiscountBack

namespace Seven.DTable
open EndNames EndCost
theorem paidBack (d : Code) (z : Plan d) (ok : testBack d (Tight.dues d) z=true) :
    Discount.backward d z.rate=true := by
  have eq : (EndCost.graph d).fixed = Tight.fixed d.label := fixed d false
  unfold testBack at ok
  unfold Discount.backward
  simp only [eq]
  exact backwards (EndCost.graph d) (Tight.dues d) z (covered d false) ok

theorem paidFront {N F : Nat} (g : Graph) (t : Sheet) (z : Plan d) (cv : Covered g t true)
    (gen : generic g=true)
    (lo : 31≤N) (hi : N+F≤137) (score : 38+(F:Int)≤S)
    (way : route g v u xs) (w : within g.fixed u) (lim : xs.length ≤ 137)
    (l : Front.live N F S n f D xs) (size : xs.length ≤ k)
    (gt : z.minimum < s+money g xs)
    (ok : front t z g.unit g.limit k v u s D n f=true) :
    s+money g xs ≤ z.target N S := by
  induction xs generalizing v u s D n f k with
  | nil =>
    obtain ⟨e,eq,y⟩ := l
    have st : validStop z n f s D=true := by
      cases k with
      | zero => exact ok
      | succ k => exact (Bool.and_eq_true_iff.mp ok).1
    rw [e,eq,y,validStop,decide_eq_true_eq] at st
    simp only [money,Int.add_zero] at gt ⊢
    omega
  | cons a xs ih =>
    obtain ⟨b,r⟩ := a
    simp only [List.length_cons] at size lim
    cases k with
    | zero => omega
    | succ k =>
      have hi := first_cap gen (by omega) w way
      have endCap := cap gen _ (by omega) (w.more _) way.2.2.2 (.inl (Int.le_refl 0))
      obtain ⟨x,m,shape⟩ := cv _ _ _ way.1
      have req := l.1
      have reach := l.2.1
      have plus : 0 < D+EndCost.drift b r := (of_decide_eq_true reach).1
      have free := way.2.2.1
      rw [front,Bool.and_eq_true] at ok
      have ready := List.all_eq_true.mp ok.2 b (by cases b <;> simp)
      rw [money] at gt ⊢
      rcases Bool.or_eq_true_iff.mp ready with skip|go
      · rcases of_decide_eq_true skip with funds|gate
        · change s - toll g b + g.limit ≤ z.minimum at funds
          omega
        · have := req gate.1;omega
      have ready := List.all_eq_true.mp go x m
      have dw : DTable.drift b x = EndCost.drift b r := by unfold DTable.drift EndCost.drift;rw [shape.drift]
      have plusCash : s-charge g.unit b+value g.unit t x = s+(r.value-toll g b) := by
        rw [←shape.cash]; change s-toll g b+r.value = _;omega
      have equivalent : bump b=weight b := rfl
      simp only [dw,equivalent,plusCash,←shape.five,←shape.mask,←shape.next,Bool.or_eq_true,reach,
                 Bool.not_true, Bool.false_eq_true, or_false, decide_eq_true_eq] at ready
      rcases ready with no|go
      · omega
      have r := ih way.2.2.2 (w.more _) (by omega) l.2.2 (by omega) (by omega) go
      omega

open Prefix
theorem front_ok (d : Code) (z : Plan d) (gen : generic (Front.graph d)=true)
    (ok : testFront d (Tight.dues d) z=true) (h : Front.Context (a++f)) (ne : a≠[])
    (named : a.map (token Fin.val)=d.label) (cost : units a=d.cost)
     (pts : score a=d.ceiling+d.offset) :
    Front.payment d a f ≤ target d z.rate (units (a++f)) (score (a++f)) := by
  obtain ⟨xs,len,pay,way,loc⟩ := Front.routeStart d h ne named cost pts
  rw [←pay,←z.amount]
  by_cases low : money (Front.graph d) xs ≤ z.minimum
  · exact Int.le_trans low (z.floor ..)
  · have gt : z.minimum < 0+money (Front.graph d) xs := by omega
    have eq : (Front.graph d).fixed=Tight.fixed d.label := fixed d true
    unfold testFront at ok
    rw [←eq] at ok
    have be := paidFront (Front.graph d) (Tight.dues d) z (covered d true) gen h.long h.total h.high way
      (fun _ y=>y) len loc len gt ok
    simpa only [Int.zero_add] using be
end Seven.DTable
