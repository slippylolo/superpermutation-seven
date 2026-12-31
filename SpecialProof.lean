import PageProof
import PageSpecial
import SlideList
namespace Seven.Forest.Page
theorem labelsAgree : special = Scale.proposals.map EndNames.Code.label := by native_decide
theorem smallBatch : sound special := by
  intro rs hit
  rw [labelsAgree] at hit
  exact Scale.sample (Reflection.longIfSplit EndNames.excluded) _ Scale.checks _ hit
end Seven.Forest.Page
