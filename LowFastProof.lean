import SevenPlus.QuickValidated
import LowFastArm
import LowScanFusion
namespace Seven.SwiftArms
open LongScan Slab
open Except.Low (profile)
set_option maxHeartbeats 600000
theorem returnOld (c : WholeGate.Code) (q : Task) (_md : q.mode=1)
    (eq : bm.get.read = (motions true (returnMenu b c.mask hb)).read)
    (cv : contains c.mask u) (ok : nextBoth c q (bm : Thunk _) (pack u) s D n y=true) :
    rightStop c q 1 (leftRule b hb q 1 (target c 1)) u s D n y=true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases short : beforeOld D n = true
  · exact .inl short
  right
  have yes := (Bool.or_eq_true_iff.mp ok).resolve_left
    (fun no => short (Bool.and_eq_true_iff.mp no).1)
  let a := leftRule b hb q 1 (target c 1)
  let m := Plant.mk bm.get (target c 1) (lo q 1) true
    (twoChecks c q D (beforeOld D n) (beforeNew D n))
  have rel : Matches m a (returnMenu b c.mask hb) (leftStop c q 1 D) c.mask := by
    refine ⟨eq,rfl,rfl,rfl,?_⟩
    intro j price x i v _ pass
    exact (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).resolve_left short
  exact backscan cv (launch_ok rel cv yes)

theorem returnNew (c : WholeGate.Code) (q : Task) (md : q.mode=1)
    (eq : bm.get.read = (motions true (returnMenu b c.mask hb)).read)
    (cv : contains c.mask u) (ok : nextBoth c q (bm : Thunk _) (pack u) s D n y=true) :
    boundNext c q profile (leftRule b hb q 2 (target c 1)) u s D n y=true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases short : beforeNew D n = true
  · exact .inl short
  right
  have yes := (Bool.or_eq_true_iff.mp ok).resolve_left
    (fun no => short (Bool.and_eq_true_iff.mp no).2)
  let a := leftRule b hb q 2 (target c 1)
  let m := Plant.mk bm.get (target c 1) (lo q 1) true
    (twoChecks c q D (beforeOld D n) (beforeNew D n))
  have rel : Matches m a (returnMenu b c.mask hb) (boundStop c q profile D) c.mask := by
    refine ⟨eq,rfl,rfl,by simp [m,a,leftRule,lo,md],?_⟩
    intro j price x i v _ pass
    exact (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).resolve_left short
  exact backscan cv (launch_ok rel cv yes)

theorem coupled_ok (c : WholeGate.Code) (q : Task) (md : q.mode=1)
    (bm fm : Thunk (Memo (List Motion)))
    (bk : bm.get.read = (motions true (returnMenu b c.mask hb)).read)
    (fw : fm.get.read = (motions false mm).read) (ok : coupled c q best bm fm=true) :
    dualTest c q best b f hb hf mm profile=true := by
  unfold coupled at ok
  unfold dualTest
  simp only [md,↓reduceIte]
  let m := Plant.mk fm.get (target c 1-best) 0 false (nextBoth c q bm)
  let a := Rule.mk f hf (target c 1-best) false 0
  let st := meet (rightStop c q 1 (leftRule b hb q 1 (target c 1)))
                 (boundNext c q profile (leftRule b hb q 2 (target c 1)))
  have rel : Matches m a mm st c.mask :=
    ⟨fw,rfl,rfl,rfl,fun _ _ _ _ _ cv yes => Bool.and_eq_true_iff.mpr
      ⟨returnOld c q md bk cv yes,returnNew c q md bk cv yes⟩⟩
  exact launch_ok rel (fun _ e=>e) ok

theorem fastJoint (c : WholeGate.Code) (q : Task) (md : q.mode=1)
    (ok : coupled c q best (Thunk.mk fun _ => backMenu b c.mask hb)
      (Thunk.mk fun _ => frontMenu f c.mask hf)=true) :
    dualTest c q best b f hb hf (menus f c.mask hf) profile=true :=
  coupled_ok c q md _ _
    ((congrArg Memo.read (lazy_eq _)).trans (back_eq _ _ _))
    ((congrArg Memo.read (lazy_eq _)).trans (front_eq _ _ _)) ok

theorem combo_ok (c : WholeGate.Code) (r : Lead.Record) (md : r.mode=1) (ok : combo c r=true) :
    dualAuto c r 4 profile=true := by
  simp only [combo,high_eq,Bool.and_eq_true] at ok
  simp only [dualAuto,Bool.and_eq_true]
  exact ⟨⟨ok.1.1,fastJoint _ _ md ok.1.2⟩,fast2 _ _ _ ok.2⟩

theorem fused_ok (c : WholeGate.Code) (r : Lead.Record) (ok : fused c r=true) :
    dualValid c r profile=true := by
  rw [dualValid_eq (v:=profile) rfl rfl,Bool.and_eq_true]
  unfold fused at ok
  split at ok
  next e =>
    have yes := combo_ok c r e ok
    rw [dualAuto_eq (v:=profile) rfl rfl,Bool.and_eq_true] at yes
    exact ⟨yes.1,Bool.or_eq_true_iff.mpr (.inr yes.2)⟩
  next _ =>
    rw [Bool.and_eq_true] at ok
    exact ⟨speed_sound c r ok.1,ok.2⟩
end Seven.SwiftArms
