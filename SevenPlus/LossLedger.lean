import SevenPlus.LostUnit
import SevenPlus.Extremal
import SevenPlus.MicroFive
namespace Seven.Cuts.Early.LossTest
open ClassTree

structure Account (q : Config) (w : List V) (ks : Strings) (s ell : Int) : Prop where
  mem : w ∈ q.ws
  cut : Partition q.p ks
  other : ∃ rest, q.ws.Perm (w::rest) ∧ total cycleCost rest = s ∧ total gain rest = -ell
  cost : 2 ≤ cycleCost w
  loss : 0 ≤ Micro.loss w
  costBound : cycleCost w + 2*Micro.loss w ≤ 72
  feasible : 35 ≤ 137-cycleCost w-Micro.loss w
  restCost : 0 ≤ s
  restLoss : 0 ≤ ell
  charges : total charge ks = 138-cycleCost w-s
  gains : total earning ks = 30+Micro.loss w+ell
  scores : total score ks = -18+cycleCost w+4*Micro.loss w+s+4*ell

private theorem restBounds (ws : Strings) (h : ∀ w ∈ ws, 0 ≤ cycleCost w ∧ gain w ≤ 0) :
    0 ≤ total cycleCost ws ∧ total gain ws ≤ 0 := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    have := h w (.head _)
    have := ih (fun x m => h x (.tail _ m))
    rw [total_cons,total_cons]
    omega

theorem account (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ discounted q.p q.ws)
    (np : ∀ w ∈ q.ws, gain w ≤ 0) (mem : w ∈ q.ws) (nonpure : cycleCost w ≠ 1) :
    ∃ ks s ell, Account q w ks s ell := by
  obtain ⟨ks,ss,ps,act,h⟩ := treeLedger q.p q.ws q.nonempty q.distinct q.tree
  obtain ⟨es,ep,ea,_⟩ := h.extremal lb lim np
  have disc := h.discount
  change discounted q.p q.ws ≤ q.cost at disc
  have e : discounted q.p q.ws = 137 := by omega
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  let rest := l++r
  have re : q.ws.Perm (w::rest) := by rw [eq]; exact List.perm_middle
  have separates (f : List V → Int) : total f q.ws = f w + total f rest :=
    (Payment.permSum f re).trans (total_cons f w rest)
  have pos (v : List V) (m : v ∈ q.ws) : 1 ≤ cycleCost v := by
    obtain ⟨sp,len⟩ := Payment.cycleInfo _ _ q.tree v m
    exact (pureSize v sp len).1
  have other := restBounds rest (by
    intro v m
    have hit := re.mem_iff.mpr (.tail _ m)
    have := pos v hit
    exact ⟨by omega,np v hit⟩)
  have a := pos w mem
  have b := np w mem
  have bounds := range q lim mem
  unfold slack at bounds
  have lossEq : Micro.loss w = -gain w := by unfold Micro.loss gain mass;omega
  have costs := h.charges
  have gains := h.earnings
  have scores := h.scores
  simp only [es,ep,ea,e,List.append_nil,List.length_nil,separates] at costs gains scores
  exact ⟨ks,total cycleCost rest,-total gain rest,mem,h.kernel,⟨rest,re,rfl,by omega⟩,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end Seven.Cuts.Early.LossTest
