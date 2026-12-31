import SevenPlus.WholePass
import SevenPlus.SoleBudget
namespace Seven.WholeGate
open ClassTree Required Cuts Cuts.Early

private theorem unit_sum (xs : Strings) (h : ∀ x ∈ xs, good x) :
    (xs.length : Int) ≤ total charge xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have g := h x (by simp)
    have k := openBound x g.2.1
    have h' := ih (fun v hv => h v (.tail _ hv))
    rw [List.length_cons,total_cons,charge,openCost]
    omega

private theorem shortCount (h : Ledger p ws ks ss ps act)
    (low : discounted p ws ≤ 136) : (ks++ss).length ≤ 137 := by
  have := unit_sum _ h.allGood
  have := h.charges
  have := h.nonnegative.1
  omega

private theorem branches1 (s : Shape) (t : Nat) (b : Int) (n : s.pieces=1)
    (r : (s.rows:Int)=openCost u) (x : (s.score:Int)=score u)
    (win : Cuts.Early.window t 1 (score u) (max 3 (score u)) b (21 ≤ openCost u)) :
    ∃ flag, candidate s t b flag := by
  rcases win with other|pos
  · exact ⟨false,by simpa [candidate,n,x] using other⟩
  refine ⟨true,?_⟩
  have sizes : t=4 → 21 ≤ s.rows := by intro z; have := pos.2.2 z; omega
  simpa [candidate,n,x] using And.intro pos.1 (And.intro pos.2.1 sizes)

private theorem branches2 (s : Shape) (t : Nat) (b : Int) (n : s.pieces=2)
    (x : (s.score:Int)=score u+score v)
    (win : Cuts.Early.window t 2 (score u+score v) 3 b True) :
    ∃ flag, candidate s t b flag := by
  rcases win with other|pos
  · exact ⟨false,by simpa [candidate,n,x] using other⟩
  exact ⟨true,by simpa [candidate,n,x] using pos⟩

theorem single (ok : ready book) (cov : matched book pick)
    (q : Config) (h : Ledger q.p q.ws ks ss ps act) (low : discounted q.p q.ws ≤ 136)
    (bad : singleTest (ks++ss) (total cycleCost ps) u) : False := by
  obtain ⟨m,pos,lo,hi,win⟩ := bad
  obtain ⟨P,s,hit,n,r,x,mask⟩ := medium u (h.allGood u m) lo hi pos
  obtain ⟨flag,accept⟩ := branches1 s _ _ n r x win
  have pay := supply ok cov s (List.mem_append_left _ hit) P [u] (by simpa using mask)
    (by simpa [total] using r) n accept h.nonnegative.1 (shortCount h low)
  exact Whole.rejectSingle q h low pay ⟨m,pos,lo,hi,win⟩

theorem double (ok : ready book) (cov : matched book pick)
    (q : Config) (h : Ledger q.p q.ws ks ss ps act) (low : discounted q.p q.ws ≤ 136)
    (bad : pairTest ks ss q.ws (total cycleCost ps) u v) : False := by
  obtain ⟨same,sp,tu,tv,win⟩ := bad
  obtain ⟨_,_,_,tail,pm⟩ := joint h q.distinct q.tree same
  have gu := h.allGood u (pm.mem_iff.mpr (by simp))
  have gv := h.allGood v (pm.mem_iff.mpr (by simp))
  obtain ⟨P,s,hit,n,r,x,mask⟩ := Required.pair u v gu gv sp tu tv
  obtain ⟨flag,accept⟩ := branches2 s _ _ n x win
  have pay := supply ok cov s (List.mem_append_right _ hit) P [u,v] (by simpa using mask)
    (by simpa [total] using r) n accept h.nonnegative.1 (shortCount h low)
  exact Whole.rejectPair q h low pay ⟨same,sp,tu,tv,win⟩

theorem leavesLong (ok : ready book) (cov : matched book pick)
    (four : Sole.tests cs) (pass : cs.all Sole.valid = true)
    (q : Config) (h : Ledger q.p q.ws ks ss ps act) (low : discounted q.p q.ws ≤ 136) :
    ∃ u, longTest (ks++ss) u := by
  rcases Sole.firstThree cs four pass h q.distinct q.tree low with hit|⟨u,yes⟩|⟨u,v,yes⟩
  · exact hit
  · exact (single ok cov q h low yes).elim
  · exact (double ok cov q h low yes).elim

end Seven.WholeGate
