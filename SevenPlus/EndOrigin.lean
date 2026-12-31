import SevenPlus.EndMatch
import SevenPlus.ShortCycleGate
namespace Seven.EndNames
open ClassTree Prefix Reflection

private theorem smallSum (ws : List (List V))
    (h : ∀ w ∈ ws, (cycleCost w = 1 ∧ Cuts.gain w = 0) ∨ cycleCost w = 6) :
    0 ≤ Cuts.total cycleCost ws ∧ (Cuts.total cycleCost ws < 6 → Cuts.total Cuts.gain ws = 0) := by
  induction ws with
  | nil => simp [Cuts.total]
  | cons w ws ih =>
    have w0 := h w (.head _)
    have := ih (fun x hx => h _ (.tail _ hx))
    rw [Cuts.total_cons,Cuts.total_cons]
    omega

theorem smallLoss (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
    (lt : attached q < 6) : loss q = 0 := by
  have hcost := Payment.treeCost q.p q.ws
  have total : Cuts.total cycleCost q.ws = attached q := by
    change Payment.sum cycleCost q.ws = attached q
    unfold ClassTree.cost openCost attached at *
    omega
  have cases : ∀ w ∈ q.ws, (cycleCost w = 1 ∧ Cuts.gain w = 0) ∨ cycleCost w = 6 := by
    intro w hw
    rcases MicroGate.shortProfiles h short hw with pure | ⟨six,_⟩
    · obtain ⟨sm,sz⟩ := Payment.cycleInfo _ _ q.tree w hw
      have := (pureSize w sm sz).2 pure
      exact .inl ⟨pure,by unfold Cuts.gain Cuts.mass;omega⟩
    · exact .inr six
  have := (smallSum _ cases).2 (by omega)
  unfold loss; omega

theorem suffix_le (rs u : List Row) (suffix : u.IsSuffix rs) :
    score u ≤ score (terminal rs) := by
  obtain ⟨z,rfl⟩ := suffix
  induction z with
  | nil => exact bestScore _
  | cons s z ih =>
    simp only [List.cons_append,terminal]
    split <;> omega

theorem suffix_move (P : Rename.Perm) (rs u : List Row) (s : u.IsSuffix (move P rs)) :
    score u ≤ score (terminal rs) := by
  obtain ⟨l,eq⟩ := s
  have e := congrArg (move P.symm) eq
  rw [move_append,show move P.symm (move P rs) = rs from Rename.rows_left ..] at e
  simpa using suffix_le rs (move P.symm u) ⟨_,e⟩

theorem context (d : Code) (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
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
    ?_,?_,?_,?_,?_,?_,nonneg,?_,smallLoss h short,?_⟩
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

end Seven.EndNames
