import SevenPlus.LongGood
import SevenPlus.NormalIntervals
import SevenPlus.LossLedger
import SevenPlus.LeadChecked
namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Cuts.Early.Interval Dense Prefix

structure Solo (q : Config) (w : List V) (s ell : Int) (original z l f b t : List Row) : Prop where
  valid : Valid original
  path : states original = q.p
  dir : z = original ∨ z = back original
  cnt : (z.length:Int) = 137-cycleCost w-s
  value : Ends.D z = 3+cycleCost w+4*Micro.loss w+s+4*ell
  drift : 29 ≤ Ends.D z
  shoulder : 23 ≤ l.length
  interval : Case 2 z l f b t

theorem solo (a : Account q w [u] s ell) (bd : 26 ≤ cycleCost w+4*Micro.loss w) :
    ∃ original z l f b t, Solo q w s ell original z l f b t := by
  have g := a.cut.allGood u (by simp)
  obtain ⟨rs,eq,v,len⟩ := packGood g
  have path : u=q.p := by simpa using a.cut.flatten
  have cnt := a.charges
  have pts := a.scores
  have gain := a.gains
  simp only [total,List.map_singleton,List.sum_singleton] at cnt pts gain
  obtain ⟨z,l,f,b,t,dir,valid,d,h,cuts,longer⟩ := Ends.orient rs v
  have de : Ends.D rs = Cuts.score u + 21 := by
    unfold Ends.D Cuts.score earning charge
    rw [eq,len];omega
  have lo := a.cost
  have more := a.restCost
  have rest := a.restLoss
  have loss := a.loss
  have ub := LongScan.height_bound valid (n:=z.length) (by omega)
  unfold LongScan.height at ub
  unfold charge at cnt
  have drift : 29 ≤ Ends.D z := by omega
  have left : 23 ≤ l.length := by
    apply Classical.byContradiction; intro bad
    have bound := LongScan.height_bound (cuts.left ▸ valid).parts.1 (n:=22) (by omega)
    change Ends.D l ≤ 28 at bound
    have := cuts.peaks.1
    omega
  refine ⟨rs,z,l,f,b,t,v,eq.trans path,dir,by omega,by omega,drift,left,
    valid,cuts,longer,?_,by omega,.inr ⟨rfl,by omega⟩⟩
  split at ub <;> first | omega | (split at ub <;> first | omega | (split at ub <;> omega))

theorem Solo.anchor (v : Solo q w s ell rs z l f b t) :
    ∃ (P : Rename.Perm) (i : Nat) (rec : Lead.Record) (a e : List Row), Lead.records[i]? = some rec ∧
    permute P t = a++e ∧ Lead.Ready rec (permute P b) a e ∧
    (rec.mode = 1 ∨ (23 ≤ rec.size ∧ Ends.D z ≤ rec.drift)) := by
  have big : 23 ≤ t.length := Nat.le_trans v.shoulder v.interval.longer
  cases t with
  | nil => simp at big
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys h
      rw [←(List.cons.inj h).1]
      exact Index.vId_zero _ (Rename.normalized x.1)
    have ok := v.interval.rename P
    have len : 23 ≤ (permute P (x::xs)).length := by simpa [permute] using big
    obtain ⟨i,rec,a,e,hit,split,m⟩ := Lead.anchor Lead.records Lead.ok.2 ok (by omega) start
    refine ⟨P,i,rec,a,e,hit,split,m,?_⟩
    rcases m.scope with one | ⟨nil,_⟩
    · exact .inl one
    · have h := ok.cuts.peaks.2
      rw [driftRename,split,nil,List.append_nil,m.drift] at h
      rw [split,nil,List.append_nil,m.rows] at len
      exact .inr ⟨len,h⟩
end Seven.SoloLoss
