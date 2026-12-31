import CrossA
import CrossB00
import CrossB01
import CrossB02
import CrossB03
import CrossB04
import CrossB05
import CrossB06
import CrossB07
import CrossB08
import CrossB09
import CrossB10
import CrossB11
import CrossB12
import CrossB13
import CrossB14
import CrossB15

namespace Seven.PositiveBridge
theorem headOK : SprintCross.header x = true := by native_decide

theorem tableCovered : x.cover = true := by
  apply batchCover headOK firstBatch
  intro i h
  have possible : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases possible with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact passed00
  · exact passed01
  · exact passed02
  · exact passed03
  · exact passed04
  · exact passed05
  · exact passed06
  · exact passed07
  · exact passed08
  · exact passed09
  · exact passed10
  · exact passed11
  · exact passed12
  · exact passed13
  · exact passed14
  · exact passed15

theorem tinyOnPayment (paid : PaidGroups x.groups) : TinyTests := by
  have h := tableCovered
  simp only [Input.cover,Bool.and_eq_true] at h
  exact tinyBySeeds h.1.1.1 h.1.1.2 h.1.2 h.2 paid
end Seven.PositiveBridge
