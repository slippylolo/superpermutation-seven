import MultiTollRule
import PeakCases
import Tall23Paid
import Tall24Paid
import Tall26Paid
import Tall27Paid
import Tall29Paid
namespace Seven.SoloMulti
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense Cuts.Early.Interval

theorem reclaimAll :
    margin (SoloPeak.patterns 23) SoloTall.assign23 = true ∧
    margin (SoloPeak.patterns 24) SoloTall.assign24 = true ∧
    margin (SoloTall.patterns 26) SoloTall.assign26 = true ∧
    margin (SoloTall.patterns 27) SoloTall.assign27 = true ∧
    margin (SoloTall.patterns 29) SoloTall.assign29 = true := by native_decide

theorem part23 (lo : 23 ≤ n) (hi : n ≤ 25) (ok : SoloTall.shortAll n f = true)
    (side : margin (SoloPeak.patterns n) f = true) : Covered n := by
  refine ⟨SoloPeak.patterns n,f,ok,side,?_⟩
  intro t v rise e high
  rw [←e];exact SoloPeak.placed v rise (by omega) (by omega) high

theorem part26 (lo : 26 ≤ n) (hi : n ≤ 29) (ok : SoloTall.all n f = true)
    (side : margin (SoloTall.patterns n) f = true) : Covered n := by
  refine ⟨SoloTall.patterns n,f,ok,side,?_⟩
  intro t v rise e high
  rw [←e];exact SoloTall.placed v rise (by omega) (by omega) high

theorem covered (n : Nat) (lo : 23 ≤ n) (hi : n < 30) : Covered n := by
  obtain ⟨m23,m24,m26,m27,m29⟩ := reclaimAll
  rcases (show n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part23 (by omega) (by omega) SoloTall.paid23 m23
  · exact part23 (by omega) (by omega) SoloTall.paid24 m24
  · exact part23 (f:=SoloTall.assign23) (by omega) (by omega) rfl rfl
  · exact part26 (by omega) (by omega) SoloTall.paid26 m26
  · exact part26 (by omega) (by omega) SoloTall.paid27 m27
  · exact part26 (f:=SoloTall.assign23) (by omega) (by omega) rfl rfl
  · exact part26 (by omega) (by omega) SoloTall.paid29 m29

theorem longThirty (a : Account q w ks s ell) (pm : ks.Perm (u::vs))
    (heavy : 8 ≤ score u) (afford : s ≤ score u - 8 + 4*(vs.length:Int)) :
    ∃ original z l f b t, Valid original ∧ states original=u ∧ (z=original ∨ z=back original) ∧
      Valid z ∧ Ends.Extrema z l f b t ∧ Ends.D z = score u + 21 ∧
      30 ≤ l.length ∧ l.length ≤ t.length := shoulder a pm heavy afford covered
end Seven.SoloMulti
