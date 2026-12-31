import SevenPlus.LongMake
import SevenPlus.LongGate
import SevenPlus.WholeSound
import SevenPlus.LeadCase

namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem idsND (h : Valid rs) : (ids false rs).Nodup := by
  rw [idsF]
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Index.cId_inj eq)) h.simple

theorem idsHit : Index.cId i ∈ ids false r ↔ ClassTree.hits Seven.cls (states r) i := by
  rw [idsF,List.mem_map]
  exact ⟨fun ⟨j,m,e⟩ => Index.cId_inj e ▸ m, fun h => ⟨i,h,rfl⟩⟩

theorem fix_of_ready (c : WholeGate.Code) (h : Lead.Ready rec b a e) (m : c.mask=rec.mask) :
    c.fixed (states a) := by
  intro i
  rw [m,h.mask]
  exact ⟨fun ⟨j,g,f⟩ => Index.cId_inj f ▸ g, fun f => ⟨i,f,rfl⟩⟩

theorem noAnchor (c : WholeGate.Code) (fix : c.fixed (states a))
    (f : free c.mask (ids false t)) : ClassTree.atMostOne Seven.cls (states a) (states t) :=
  fun i _ h g _ _ => False.elim (f _ (idsHit.mpr g) ((fix i).mpr h))

theorem forwardCap (c : WholeGate.Code) (ok : Prices (price c.p) (states a) c.unit c.cap)
    (fix : c.fixed (states a)) (v : Valid t) (f : free c.mask (ids false t)) :
    capped c false t := by
  intro l r e
  rw [cashF]
  exact BridgePrice.intervalLimit ok (by omega) v (noAnchor c fix f) (l:=l) (r:=[]) (by simpa using e)

theorem backwardCap (c : WholeGate.Code) (ok : Prices (price c.p) (states a) c.unit c.cap)
    (fix : c.fixed (states a)) (v : Valid t) (f : free c.mask (ids false t)) :
    capped c true (back t) := by
  intro l r e
  have rv := (e ▸ v.mirror).parts.2
  have eq : t = back r ++ back l := by rw [←back_append,←e,back_back v.sizes]
  rw [←back_back rv.sizes,cashB c rv.mirror.sizes,cashF]
  exact BridgePrice.intervalLimit ok (by omega) v (noAnchor c fix f) (l:=[]) (r:=back l) eq

theorem separation (c : WholeGate.Code) (ready : Lead.Ready rec b a e) (m : c.mask=rec.mask)
    (h : Valid (b++(a++e))) :
    free c.mask (ids false e) ∧ free c.mask (ids false b) ∧
      ∀ U, covered U c.mask (ids false e) → free U (ids true (back b)) := by
  have nd := idsND h
  rw [ids_append,ids_append,List.nodup_append,List.nodup_append] at nd
  have sub (i) (hi : c.mask.testBit i=true) : i ∈ ids false a := by
    rw [m,ready.mask] at hi
    obtain ⟨k,g,rfl⟩ := hi
    exact idsHit.mpr g
  have fb : free c.mask (ids false b) := fun i g hi =>
    nd.2.2 _ g _ (List.mem_append_left _ (sub i hi)) rfl
  refine ⟨fun i g hi => nd.2.1.2.2 _ (sub i hi) _ g rfl,fb,?_⟩
  intro U cv i g hi
  rw [idsB h.parts.1.sizes,List.mem_reverse] at g
  rcases cv _ hi with bad|bad
  · exact fb _ g bad
  · exact nd.2.2 _ g _ (List.mem_append_right _ bad) rfl

theorem ends (ready : Lead.Ready rec b a e) (v : Valid (b++(a++e))) :
    (∃ prev, Valid (prev::e) ∧ Index.vId (last prev)=rec.last) ∧
    (∃ prev, Valid (prev::back b) ∧ Index.vId (last prev)=Index.reverse 0) := by
  constructor
  · obtain ⟨xs,r,eq,h⟩ := ready.endpoint
    have := v.parts.2
    rw [eq,List.append_assoc] at this
    exact ⟨r,this.parts.2,h⟩
  · obtain ⟨r,rs,eq,h⟩ := ready.first
    have g : Valid ((b++[r])++(rs++e)) := by simpa [eq,List.append_assoc] using v
    have sz := g.parts.1.sizes r (by simp)
    have mirror := g.parts.1.mirror
    rw [back_append] at mirror
    refine ⟨revRow r,mirror,?_⟩
    rw [rev_last r sz,←Index.reverse_eq r.1 (rev r.1) rfl,h]
end Seven.LongScan
