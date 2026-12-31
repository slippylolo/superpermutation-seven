import SevenPlus.AnchorBridge
import SevenPlus.Tagged

namespace Seven.Rename

theorem faithful : Faithful Dense.encoding := by
  refine ⟨Index.vId_zero,?_⟩
  intro x y eq
  change Index.cls (Index.vId x) = Index.cls (Index.vId y) at eq
  rw [Index.cls_eq,Index.cls_eq] at eq
  exact Index.cId_inj eq

theorem dense_certificates {seeds : Fast.Anchor.Seeds} (cover : Coverage seeds) (U : Int)
    (pay : ∀ s l a b, Dense.Split s l (a++b) → a.map Dense.liftRow ∈ seeds → certifies s U) :
    Payment.denseCertificates U := dense_of_cover cover Dense.encoding faithful U pay

end Seven.Rename
