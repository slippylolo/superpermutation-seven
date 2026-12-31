import MultiTollGate
import SoloBoundary
namespace Seven.SoloMulti
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense Cuts.Early.Interval

def Covered (n : Nat) := ∃ ps f, prices ps n f = true ∧ margin ps f = true ∧
  ∀ t, Valid t → Ends.Rising t → t.length=n → 29 ≤ Ends.D t →
    ∃ p, Lead.ids (permute p t) ∈ ps

theorem reject (cert : Covered t.length) (v : Valid z) (eq : z=b++t)
    (h : Reserve (Ends.D t-29) z) (up : Ends.Rising t) (low : Ends.LowSuffix b)
    (hi : 29 ≤ Ends.D t) (ge : 1 ≤ t.length) : False := by
  obtain ⟨ps,f,ok,side,place⟩ := cert
  have found := place t (eq ▸ v).parts.2 up rfl hi
  exact avoid v eq h low found _ ge ok side rfl

theorem shoulder (a : Account q w ks s ell) (pm : ks.Perm (u::vs))
    (heavy : 8 ≤ score u) (afford : s ≤ score u - 8 + 4*(vs.length:Int))
    (tests : ∀ n, 23 ≤ n → n < N → Covered n) :
    ∃ original z l f b t, Valid original ∧ states original=u ∧ (z=original ∨ z=back original) ∧
      Valid z ∧ Ends.Extrema z l f b t ∧ Ends.D z = score u + 21 ∧
      N ≤ l.length ∧ l.length ≤ t.length := by
  have g := a.cut.allGood u (pm.mem_iff.mpr (.head _))
  obtain ⟨rs,eq,v,len⟩ := packGood g
  obtain ⟨z,l,f,b,t,dir,valid,d,_,cuts,longer⟩ := Ends.orient rs v
  have de : Ends.D rs = Cuts.score u + 21 := by
    unfold Ends.D Cuts.score earning charge
    rw [eq,len];omega
  have nz : rs ≠ [] := by
    intro e
    have : Ends.D rs = 0 := by simp [e,Ends.D,states]
    omega
  have high := cuts.peaks.1
  have left : 23 ≤ l.length := by
    apply Classical.byContradiction; intro bad
    have bound := LongScan.height_bound (cuts.left ▸ valid).parts.1 (n:=22) (by omega)
    change Ends.D l ≤ 28 at bound
    omega
  have big : N ≤ l.length := by
    apply Classical.byContradiction; intro bad
    have ub : s ≤ Ends.D (back l)-29+4*(vs.length:Int) := by rw [Ends.D_back];omega
    have pay := reserve a pm ub v eq nz
    have take : Reserve (Ends.D (back l)-29) z := by
      rcases dir with e|e <;> rw [e]
      · exact pay
      · exact pay.mirror v.sizes
    have past := cuts.mirror valid
    have dist := back_length l
    exact reject (tests _ (by omega) (by omega)) valid.mirror past.right (take.mirror valid.sizes)
      past.last past.before (by rw [Ends.D_back];omega) (by omega)
  exact ⟨rs,z,l,f,b,t,v,eq,dir,valid,cuts,by omega,big,longer⟩

theorem affordable (a : Account q w ks s ell) (pm : ks.Perm (u::vs))
    (under : total score vs ≤ 4*(vs.length:Int)) (cost : q.cost ≤ 137)
    (discount : 137 ≤ Cuts.discounted q.p q.ws) (above : 25 ≤ cycleCost w+4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    s ≤ score u - 8 + 4*(vs.length:Int) := by
  have bd := SoloLoss.boundary q cost discount a.mem a.cost a.loss above
  have h := a.scores
  have := a.restLoss
  change Payment.sum Cuts.score ks = _ at h
  change Payment.sum Cuts.score vs ≤ _ at under
  rw [Payment.permSum _ pm,Payment.cons] at h
  omega
end Seven.SoloMulti
