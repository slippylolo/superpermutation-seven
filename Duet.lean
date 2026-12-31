import OpenOthers
import Crossing
namespace Seven.PositiveBridge
open ClassTree Prefix Cuts Cuts.Early.Whole Cuts.Early.Interval

private theorem pureSum (ps : Strings) (ok : ∀ v ∈ ps, Payment.newValue p v ≤ U) :
    total (Payment.newValue p) ps ≤ U*(ps.length:Int) := by
  induction ps with
  | nil => simp [total]
  | cons x xs ih =>
    have := ok x (.head _)
    have := ih (fun v m => ok v (.tail _ m))
    rw [total_cons,List.length_cons,Int.natCast_add,Int.mul_add]
    omega

theorem Bank.violator (h : Bank q j gs ps) (lim : q.cost ≤ 137) (ok : Proposal j p U) :
    ∃ u ∈ strings gs, U*charge u < Payment.value p u := by
  apply Classical.byContradiction
  intro no
  have cheap := Payment.paySum (Payment.value p) charge U (strings gs) (by
    intro v m
    by_cases yes : Payment.value p v ≤ U*charge v
    · exact yes
    · exact (no ⟨v,m,by omega⟩).elim)
  change total (Payment.value p) _ ≤ U*total charge (strings gs) at cheap
  have lines := pureSum ps (p := p) (U := U) (by
    intro v m; obtain ⟨sp,n,c⟩ := h.pure v m
    simpa using ok.lines v sp n c (h.one _ (List.mem_append_right _ m)))
  have cover := h.value p
  rw [Payment.zeroValue p _ ok.zero] at cover
  have cap := h.cap
  have b := Int.mul_le_mul_of_nonneg_left
    (show total charge (strings gs) + ps.length ≤ 138-cycleCost j by omega) ok.scale
  rw [Int.mul_add] at b
  have strict := ok.strict
  omega

theorem insideRows (l m r : List Row) : within (states m) (states (l++m++r)) := by
  simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
  exact fun _ hi => .inl (.inr hi)

theorem Bank.block (h : Bank q j gs ps) (lim : q.cost ≤ 137) (m : u ∈ strings gs)
    (v : Dense.Valid (l++mid++r)) (repr : states (l++mid++r) = u)
    (cost : openCost u = (l++mid++r).length) (ok : Duet j mid p U A) : False := by
  obtain ⟨rest,re,one⟩ := h.pick m
  have sub : within (states mid) u := by rw [←repr];exact insideRows l mid r
  have only (s : List V) (hit : s ∈ rest++ps) : atMostOne cls (states mid) s :=
    fun i k a b c d => one s hit i k (sub i a) b (sub k c) d
  have cheap := Payment.paySum (Payment.value p) charge U rest (by
    intro s hit
    have ins := re.mem_iff.mpr (.tail _ hit)
    exact ok.strings s (h.goodAll _ ins) (h.one _ (List.mem_append_left _ ins))
      (only _ (List.mem_append_left _ hit)))
  change total (Payment.value p) rest ≤ U*total charge rest at cheap
  have lines := pureSum ps (p := p) (U := U) (by
    intro s hit;obtain ⟨sp,n,c⟩ := h.pure s hit
    exact ok.lines s sp n c (h.one _ (List.mem_append_right _ hit))
      (only _ (List.mem_append_right _ hit)))
  have arms := ok.arms l r v (by rw [repr];exact h.one _ (List.mem_append_left _ m))
  have fixed := Payment.zeroValue p (states mid) (fun i hi => ok.zero i (.inr hi))
  have eq := surplusAdd p U (l++mid) r
  rw [surplusAdd p U l mid] at eq
  unfold Early.Interval.surplus at eq arms
  rw [repr,←cost,fixed] at eq
  have all (f : List V → Int) : total f (strings gs) = f u + total f rest :=
    (Payment.permSum f re).trans (total_cons f u rest)
  have cover := h.value p
  rw [Payment.zeroValue p _ (fun i hi => ok.zero i (.inl hi)),all] at cover
  have cap := h.cap
  rw [all] at cap
  change openCost u+1+total charge rest + ps.length + cycleCost j ≤ q.cost+1 at cap
  have b := Int.mul_le_mul_of_nonneg_left
    (show openCost u + total charge rest + ps.length ≤ 137-cycleCost j by omega) ok.scale
  rw [Int.mul_add,Int.mul_add] at b
  have strict := ok.strict
  rw [Int.mul_sub] at strict
  omega

theorem reject (q : Config) (lim : q.cost ≤ 137) (m : j ∈ q.ws)
    (start : Proposal j p U) (cover : CrossTests j p U) : False := by
  obtain ⟨gs,ps,h⟩ := bank q m
  obtain ⟨u,mu,over⟩ := h.violator lim start
  obtain ⟨rows,e,v,c⟩ := Dense.packGood (h.goodAll u mu)
  have bad : U < Early.Interval.surplus p U rows := by
    rw [Early.Interval.surplus,e,←c]
    rw [charge,Int.mul_add] at over
    omega
  obtain ⟨l,mid,r,eq,hit⟩ := minimal rows bad
  rw [eq] at e v c
  have sub : within (states mid) u := by rw [←e]; exact insideRows l mid r
  have one := h.one u (List.mem_append_left _ mu)
  have only : atMostOne cls j (states mid) :=
    fun i k a b s t => one i k a (sub i b) s (sub k t)
  obtain ⟨price,unit,A,test⟩ := cover mid v.parts.1.parts.2 only hit
  exact h.block lim mu v e c test
end Seven.PositiveBridge
