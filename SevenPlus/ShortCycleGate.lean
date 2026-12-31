import SevenPlus.MicroLineSound
import SevenPlus.Active
import SevenPlus.ZeroCycles
namespace Seven.MicroGate
open ClassTree Prefix Reflection WholeGate

private theorem bounds (ws : Cuts.Strings)
    (nonneg : ∀ w ∈ ws, 0 ≤ cycleCost w ∧ Cuts.gain w ≤ 0) :
    0 ≤ Cuts.total cycleCost ws ∧ Cuts.total Cuts.gain ws ≤ 0 ∧
    ∀ w ∈ ws, cycleCost w ≤ Cuts.total cycleCost ws ∧
      Cuts.total Cuts.gain ws ≤ Cuts.gain w := by
  induction ws with
  | nil => simp [Cuts.total]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := nonneg w (.head _)
    obtain ⟨c,d,all⟩ := ih (fun z m => nonneg z (.tail _ m))
    rw [Cuts.total_cons,Cuts.total_cons]
    refine ⟨by omega,by omega,?_⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|m
    · omega
    · have := all z m; omega

theorem shortProfiles (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
    (mem : w ∈ q.ws) : cycleCost w = 1 ∨ (cycleCost w = 6 ∧ Micro.loss w = 1) := by
  obtain ⟨_,_,limit,low,np,p⟩ := h
  have split : b ++ terminal rs ++ [] = rs := by simpa using p.split.symm
  have high := intervalScoreBudget b (terminal rs) []
    (by rw [split];exact p.allowed) (by rw [split,p.represents];exact q.distinct) short
  rw [Q30] at high
  have best := bestScore rs
  have exactScore := p.exactScore
  have eq := Payment.treeCost q.p q.ws
  have total : Cuts.total cycleCost q.ws = attached q := by
    change Payment.sum cycleCost q.ws = attached q
    unfold ClassTree.cost openCost attached at *
    omega
  have nonneg : ∀ v ∈ q.ws, 0 ≤ cycleCost v ∧ Cuts.gain v ≤ 0 := by
    intro v m
    obtain ⟨sp,n⟩ := Payment.cycleInfo _ _ q.tree v m
    have := (pureSize v sp n).1
    exact ⟨by omega,np v m⟩
  have a := nonneg w mem
  have t := (bounds _ nonneg).2.2 w mem
  have negloss : Micro.loss w = -Cuts.gain w := by unfold Micro.loss Cuts.gain Cuts.mass;omega
  unfold Reflection.loss at exactScore
  by_cases pure : cycleCost w = 1
  · exact .inl pure
  have result := ZeroLoss.alternatives q (by omega) low mem pure (by omega) (by omega)
  omega

open Micro in
private theorem fullWidths (r : List Row) (h : Realization w r y proto) (d : Micro.loss w = 1) :
    r.length = 5 ∧ ∀ t ∈ r, t.2 = 6 := by
  have eq : proto = five := by
    rcases h.byLoss with a|b
    · exact a.2
    · omega
  have matchWidths := congrArg (List.map Prod.snd) h.original
  have same : r.map Prod.snd = [6,6,6,6,6] := by
    simpa [List.map_map,Function.comp_def,Micro.token,eq,five,rename] using matchWidths
  constructor
  · simpa using congrArg List.length same
  · intro t ht
    have mem : t.2 ∈ r.map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
    simpa [same] using mem

theorem shortFromLines (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
    (lines : Payment.pureTest p a U eps) :
    ∀ w ∈ q.ws, atMostOne cls a w → Payment.newValue p w ≤ (U+eps)*cycleCost w := by
  intro w mem one
  obtain ⟨sp,len⟩ := Payment.cycleInfo _ _ q.tree w mem
  rcases shortProfiles h short mem with pure | ⟨cost,d⟩
  · simpa [pure] using lines w sp ((pureSize w sp len).2 pure) pure one
  · obtain ⟨rs,y,proto,h⟩ := Micro.configSmallCycle q (by simp [h.2.2.1]) h.2.2.2.1 w mem (.inl ⟨cost,d⟩)
    obtain ⟨n,sizes⟩ := fullWidths rs h d
    have perm : (rs.map visits).flatten.Perm w := h.rotation.perm
    apply Payment.fiveRows p w (rs.map visits) (U+eps) (by simpa using n) perm cost
    intro z hz
    have overlap := Payment.pieceOne a w _ perm one z hz
    have simpleRow : simple cls z := by
      obtain ⟨l,r,eq⟩ := List.append_of_mem hz
      have nd := (perm.map cls).nodup_iff.mpr sp
      rw [eq] at nd
      simp only [List.flatten_append,List.flatten_cons,List.map_append,List.nodup_append] at nd
      exact nd.2.1.1
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have row : r = (r.1,6) := Prod.ext rfl (sizes r hr)
    rw [row] at overlap simpleRow ⊢
    have width : (visits (r.1,6)).length = 6 := by simp [visits]
    exact ⟨width,lines _ simpleRow width (lineCost r.1) overlap⟩

theorem shortCyclePass (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
    (fixed : Code.fixed c a) (check : lineCheck c = true) :
    ∀ w ∈ q.ws, atMostOne cls a w →
      Payment.newValue (Dense.price c.p) w ≤ ((c.unit:Int)+c.excess)*cycleCost w :=
  shortFromLines h short (pureLines c a check fixed)

theorem shortCycleRename (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
    (P : Rename.Perm) (fixed : Code.fixed c (a.map (Rename.state P))) (check : lineCheck c = true) :
    ∀ w ∈ q.ws, atMostOne cls a w →
      Payment.newValue (Rename.pull P (Dense.price c.p)) w ≤ ((c.unit:Int)+c.excess)*cycleCost w :=
  shortFromLines h short (pureRename P (pureLines c _ check fixed))
end Seven.MicroGate
