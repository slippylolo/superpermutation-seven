import DSpeed
namespace Seven.DTable
open EndNames EndCost

structure Match (g : Graph) (pay : Sheet) (r : Item) (q : arc) : Prop where
  next : r.next=q.next
  mask : r.mask=q.mask
  cash : r.value=value g.unit pay q
  drift : r.score=5*(q.width:Int)-26
  five : r.five=(q.width==5).toNat

def Covered (g : Graph) (pay : Sheet) (fw : Bool) :=
  ∀ v b r, r ∈ choices g v b → ∃ q ∈ Tight.read (catalog fw b) v, Match g pay r q

theorem covered (d : Code) (f : Bool) :
    Covered (abstract d f) (Tight.dues d) f := by
  intro v b r mem
  obtain ⟨q,m,rfl⟩ := choice d f b v mem
  refine ⟨q,m,rfl,rfl,?_,rfl,rfl⟩
  cases f <;> rfl

private theorem bill_room (s L u v p : Int)
   (h : s-u+v+L≤p) : s+(min L (v+L)-u) ≤ p := by omega

theorem backwards (g : Graph) (t : Sheet) (z : Plan d) (cv : Covered g t false)
    (ok : back t z g.unit g.limit lim k v u n D low s = true) :
    ScaleBack.run z.rate g (fun _=>g.limit) lim k v u n D low s=true := by
  induction k generalizing v u n D low s with
  | zero => simpa only [back,ScaleBack.run,z.same] using ok
  | succ k ih =>
    rw [back,Bool.and_eq_true] at ok
    rw [ScaleBack.run,Bool.and_eq_true]
    refine ⟨by simpa only [z.same] using ok.1, List.all_eq_true.mpr ?_⟩
    intro b mb
    have ready := List.all_eq_true.mp ok.2 _ mb
    rcases Bool.or_eq_true_iff.mp ready with skip|hit
    · rcases of_decide_eq_true skip with low|cost
      · apply Bool.or_eq_true_iff.mpr;left
        apply decide_eq_true
        unfold charge at low
        omega
      · apply Bool.or_eq_true_iff.mpr;right
        apply List.all_eq_true.mpr
        intro r _
        apply Bool.or_eq_true_iff.mpr;left
        exact decide_eq_true (.inr (.inl cost))
    apply Bool.or_eq_true_iff.mpr;right
    apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨x,m,shape⟩ := cv _ _ _ mem
    have o := List.all_eq_true.mp hit _ m
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp o with rej|further
    · left
      apply decide_eq_true
      simp only [EndCost.step,shape.drift,shape.cash,shape.mask]
      rcases of_decide_eq_true rej with y|p|m
      · exact .inr (.inr (.inl y))
      · exact .inl (bill_room _ _ _ _ _ p)
      · exact .inr (.inr (.inr m))
    right
    have ok' := ih further
    have eq : s-charge g.unit b+value g.unit t x = s+(value g.unit t x-charge g.unit b) := by omega
    unfold charge at eq
    simp only [bump,DTable.drift,charge,eq] at ok'
    simp only [EndCost.step,shape.drift,shape.cash,shape.mask,shape.next]
    exact ok'

end Seven.DTable
