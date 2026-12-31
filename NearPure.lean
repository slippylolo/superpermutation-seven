import NearNeed
import ThreeResult
import SevenPlus.RejectLong
import SevenPlus.PBounds
import SevenPlus.NormalIntervals

namespace Seven.NearTri
open Prefix ClassTree Cuts.Early.Whole Cuts.Early.LossTest Cuts.Early.Interval Reflection
set_option maxHeartbeats 900000

def disjoint (a w : List V) := ∀ i, hits cls a i → ¬ hits cls w i

theorem threePaid (h : Reflection.Eligible q rs b) (mem : w ∈ q.ws) (three : cycleCost w=3)
    (no : disjoint a w) (pure : Payment.pureTest p a U eps) :
    Payment.newValue p w ≤ 2*(U+eps) := by
  obtain ⟨v,y,_,perm,_,_⟩ := SoloLoss.threeDetailed h mem three
  have row (r : V) (sub : within (visits (r,5)) w) : Payment.value p (visits (r,5)) ≤ U+eps := by
    have per (i) (on : hits cls a i) (hit : hits cls (visits (r,6)) i) : i=cls (rotate r 5) := by
      have endEq : visits (r,6) = visits (r,5) ++ [rotate r 5] := by
        unfold visits; rw [show List.range 6 = List.range 5 ++ [5] from List.range_succ,List.map_append];rfl
      simp only [endEq,hits,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hit
      exact hit.resolve_left (fun t => no _ on (sub _ t))
    have only : atMostOne cls a (visits (r,6)) :=
      fun i j x y z t => (per i x y).trans (per j z t).symm
    exact Int.le_trans (SoloLoss.paid5 p r)
      (pure _ (SoloLoss.lineSimple r) (by simp [visits]) (MicroGate.lineCost r) only)
  have x := row v (fun i hi => (perm.map cls).mem_iff.mp (by rw [List.map_append];exact List.mem_append_left _ hi))
  have yBound := row y (fun i hi => (perm.map cls).mem_iff.mp (by rw [List.map_append];exact List.mem_append_right _ hi))
  have sum : Payment.value p (visits (v,5)++visits (y,5)) = Payment.value p w :=
    Payment.permSum _ (perm.map cls)
  rw [Payment.valueAppend] at sum
  unfold Payment.newValue
  omega

private theorem pressure (h : Eligible q rs b) (ct : Account q w ks s ell)
    (three : cycleCost w=3) (no : disjoint u w)
    (mem : u ∈ ks) (count : 3 ≤ ks.length)
    (sub : within a u) (ok : Prices p a U M) :
    target p U M 2 0 ≤ Payment.value p u - U*openCost u := by
  have paid := threePaid h ct.mem three (fun _ t=>no _ (sub _ t)) ok.test.2.2
  have := ok.limit
  have cap : credit p U M 0 w := by unfold credit;rw [three];omega
  simpa using demand ct mem count sub ok cap
private theorem needed (h : Eligible q rs b) (ct : Account q cw ks s ell)
    (three : cycleCost cw=3) (no : disjoint u cw)
    (mem : u ∈ ks) (count : 3 ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) :
    Cuts.Early.Interval.Required 2 z := by
  intro p a U M sub ok
  rcases dir with E|E
  · rw [E,repr] at sub
    simpa [E,surplus,repr,cost] using pressure h ct three no mem count sub ok
  · rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := pressure h ct three no mem count backSub backTest
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
theorem threeTouch (h : Eligible q rs b) (a : Account q cyc ks s ell)
    (three : cycleCost cyc=3) (count : 3 ≤ ks.length) (mem : u ∈ ks)
    (lo : 29 ≤ openCost u) (pos : 0 < Cuts.score u) : ∃ i, hits cls u i ∧ hits cls cyc i := by
  by_cases hit : ∃ i, hits cls u i ∧ hits cls cyc i
  · exact hit
  have no : disjoint u cyc := fun i a b => hit ⟨i,a,b⟩
  have hi : openCost u ≤ 136 := by
    have h := (Cuts.Early.feasible _ a.cut.allGood).2 _ mem
    have := a.charges
    have := a.cost
    have := a.restCost
    change openCost u+1 ≤ Cuts.total Cuts.charge ks at h
    omega
  obtain ⟨w,z,l,f,b,t,v,repr,cost,drift,d⟩ :=
    Ends.goodEnds u (a.cut.allGood u mem) (by omega) (by omega)
  have sz := d.sameLength
  have same := d.sameDrift
  have mass : (states z).length = u.length := by
    unfold Ends.D at same
    rw [repr] at same
    omega
  have c : Case 2 z l f b t :=
    ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
  exact (Cuts.Early.Interval.rejectCase (longOfNormal Tables.longEnds) Tables.shortEnds c d.cases
    (needed h a three no mem count v repr cost d.direction)).elim

theorem onlyLong (h : Eligible q rs b) (ct : Account q w ks s ell)
    (three : cycleCost w=3) (count : 3 ≤ ks.length) (perm : ks.Perm (u::rest))
    (long : 29 ≤ openCost u) (pos : 0 < Cuts.score u) : disjoint rest.flatten w := by
  obtain ⟨i,a,b⟩ := threeTouch h ct three count (perm.mem_iff.mpr (.head _)) long pos
  have one := (Payment.rerootBound (fun _=>0) q.p q.ws q.tree q.p q.ws (.refl _)).2 w ct.mem
  have join : (u++rest.flatten).Perm q.p := by
    rw [←ct.cut.flatten]; exact perm.symm.flatten
  have re := join.map cls
  rw [List.map_append] at re
  have sep := (List.nodup_append.mp (re.nodup_iff.mpr q.distinct)).2.2
  intro j c d
  exact sep _ a _ c (one i j (re.mem_iff.mp (List.mem_append_left _ a)) b
    (re.mem_iff.mp (List.mem_append_right _ c)) d)
end Seven.NearTri
