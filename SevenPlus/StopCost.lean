import SevenPlus.ScopedLoss
import SevenPlus.EndResult
import SevenPlus.EndUnit
import SevenPlus.EndTrace

namespace Seven.MicroGate
open ClassTree Prefix Reflection WholeGate

private theorem boundedBounds (ws : Cuts.Strings)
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

theorem boundedProfiles (h : Eligible q rs b) (bounded : Prefix.score (terminal rs) ≤ 58)
    (mem : w ∈ q.ws) : cycleCost w = 1 ∨ (cycleCost w = 6 ∧ Micro.loss w = 1) := by
  obtain ⟨_,_,limit,low,np,p⟩ := h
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
  have t := (boundedBounds _ nonneg).2.2 w mem
  have negloss : Micro.loss w = -Cuts.gain w := by unfold Micro.loss Cuts.gain Cuts.mass;omega
  unfold Reflection.loss at exactScore
  by_cases pure : cycleCost w = 1
  · exact .inl pure
  have result := ZeroLoss.alternatives q (by omega) low mem pure (by omega) (by omega)
  omega

open Micro in
private theorem boundedFullWidths (r : List Row) (h : Realization w r y proto) (d : Micro.loss w = 1) :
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

theorem boundedFromLines (h : Eligible q rs b) (bounded : Prefix.score (terminal rs) ≤ 58)
    (lines : Payment.pureTest p a U eps) :
    ∀ w ∈ q.ws, atMostOne cls a w → Payment.newValue p w ≤ (U+eps)*cycleCost w := by
  intro w mem one
  obtain ⟨sp,len⟩ := Payment.cycleInfo _ _ q.tree w mem
  rcases boundedProfiles h bounded mem with pure | ⟨cost,d⟩
  · simpa [pure] using lines w sp ((pureSize w sp len).2 pure) pure one
  · obtain ⟨rs,y,proto,h⟩ := Micro.configSmallCycle q (by simp [h.2.2.1]) h.2.2.2.1 w mem (.inl ⟨cost,d⟩)
    obtain ⟨n,sizes⟩ := boundedFullWidths rs h d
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

theorem boundedCycleRename (h : Eligible q rs b) (bounded : Prefix.score (terminal rs) ≤ 58)
    (P : Rename.Perm) (fixed : Code.fixed c (a.map (Rename.state P))) (check : lineCheck c = true) :
    ∀ w ∈ q.ws, atMostOne cls a w →
      Payment.newValue (Rename.pull P (Dense.price c.p)) w ≤ ((c.unit:Int)+c.excess)*cycleCost w :=
  boundedFromLines h bounded (pureRename P (pureLines c _ check fixed))
end Seven.MicroGate
namespace Seven.EndNames
open ClassTree Prefix Reflection

private theorem boundedSmallSum (ws : List (List V))
    (h : ∀ w ∈ ws, (cycleCost w = 1 ∧ Cuts.gain w = 0) ∨ cycleCost w = 6) :
    0 ≤ Cuts.total cycleCost ws ∧ (Cuts.total cycleCost ws < 6 → Cuts.total Cuts.gain ws = 0) := by
  induction ws with
  | nil => simp [Cuts.total]
  | cons w ws ih =>
    have w0 := h w (.head _)
    have := ih (fun x hx => h _ (.tail _ hx))
    rw [Cuts.total_cons,Cuts.total_cons]
    omega

theorem boundedSmallLoss (h : Eligible q rs b) (bounded : Prefix.score (terminal rs) ≤ 58)
    (lt : attached q < 6) : loss q = 0 := by
  have hcost := Payment.treeCost q.p q.ws
  have total : Cuts.total cycleCost q.ws = attached q := by
    change Payment.sum cycleCost q.ws = attached q
    unfold ClassTree.cost openCost attached at *
    omega
  have cases : ∀ w ∈ q.ws, (cycleCost w = 1 ∧ Cuts.gain w = 0) ∨ cycleCost w = 6 := by
    intro w hw
    rcases MicroGate.boundedProfiles h bounded hw with pure | ⟨six,_⟩
    · obtain ⟨sm,sz⟩ := Payment.cycleInfo _ _ q.tree w hw
      have := (pureSize w sm sz).2 pure
      exact .inl ⟨pure,by unfold Cuts.gain Cuts.mass;omega⟩
    · exact .inr six
  have := (boundedSmallSum _ cases).2 (by omega)
  unfold loss; omega

theorem boundedContext (d : Code) (h : Eligible q rs b) (bounded : Prefix.score (terminal rs) ≤ 58)
    (P : Rename.Perm) (r prior : List Row) (parts : b = r++prior)
    (fit : fits d heavy (names (move P prior)) (names (move P (terminal rs))) = true)
    (entry : heavy = true → Heavy r (prior ++ terminal rs)) :
    Context d (move P r) (move P (prior++terminal rs)) (attached q) (loss q) := by
  let a := prior++terminal rs
  have hp := h.2.2.2.2.2
  have sep : rs = r++a := by rw [hp.split,parts,List.append_assoc]
  have mp : move P r ++ move P a = move P rs := by rw [← move_append,← sep]
  have tlaw := lawful_move P _ (suffix_law hp.allowed ⟨b,hp.split.symm⟩)
  have alaw := lawful_move P _ (suffix_law hp.allowed ⟨r,sep.symm⟩)
  have un : names (move P prior) ++ names (move P (terminal rs)) = names (move P a) := by
    simp [a,names]
  simp only [fits,Bool.and_eq_true,beq_iff_eq,un,weight_named _ alaw,height_named _ tlaw,
    height_named _ alaw] at fit
  obtain ⟨⟨⟨⟨heavyEq,name⟩,cost⟩,ceiling⟩,offset⟩ := fit
  change Context d (move P r) (move P a) _ _
  have nonneg := (profile q h.2.2.1 h.2.2.2.2.1 rs hp.represents hp.allowed).2.2.1
  refine ⟨name.symm,cost.symm,by omega,fun e => heavy_move P (entry (heavyEq.symm.trans e)),
    ?_,?_,?_,?_,?_,?_,nonneg,?_,boundedSmallLoss h bounded,?_⟩
  · rw [mp]; exact lawful_move P _ hp.allowed
  · rw [mp]; exact apart_move P _ hp.distinctClaims
  · rw [mp,units_move];exact hp.total
  · rw [mp,ceiling,score_move]; exact suffix_move P rs
  · rw [mp,score_move]; exact hp.exactScore
  · rw [mp,fives_move];exact hp.fivesCost h.1
  · have high := bestScore rs
    have top := hp.top
    intro empty
    have nil : terminal rs = [] := by simp [move,a] at empty; exact empty.2
    rw [nil] at high
    change score rs ≤ 0 at high
    omega

  · rw [mp,move_states,Rename.simple_map,hp.represents]; exact q.distinct

theorem boundedPass (d : Code) (P : Rename.Perm) (h : Eligible q rs b)
    (bounded : Prefix.score (terminal rs) ≤ 58)
    (ctx : Context d (move P r) (move P a) (attached q) (loss q))
    (g : gate d = true) (bk : Back d) :
    EndPass q r a (price P d) d.c.unit d.c.excess d.x := by
  simp only [gate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at g
  obtain ⟨⟨⟨mask,zero⟩,strict⟩,lines⟩ := g
  have fix := fixed d (suffix_law ctx.law ⟨_,rfl⟩) ctx.named mask
  rw [move_states] at fix
  refine ⟨by omega,?_,MicroGate.boundedCycleRename h bounded P fix lines,?_,?_⟩
  · intro k mem
    have hit : hits cls ((states a).map (Rename.state P)) (Rename.cell P k) := by
      unfold hits
      rw [Rename.classes_map]
      exact List.mem_map.mpr ⟨k,mem,rfl⟩
    have bit := (fix _).mpr hit
    have test := zero _ (List.mem_range.mpr (Index.cId_lt (Rename.cell P k)))
    change d.c.p (Index.cId (Rename.cell P k)) = 0
    simpa [bit] using test
  · unfold price
    rw [Rename.full_map,d.c.full,← units_move P a,ctx.cost]
    exact strict
  · have arm := bk _ _ _ _ ctx
    rw [move_states,← Rename.value_map,cost_move] at arm
    exact arm

end Seven.EndNames
