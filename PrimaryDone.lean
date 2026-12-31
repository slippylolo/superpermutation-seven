import PrimaryProof
import PrimaryReady

namespace Seven.Forest.Primary
theorem completed : Block 0 35348 := by
  intro n _ upper
  obtain ⟨d,eq,ok⟩ := ready n upper
  rw [←eq]
  exact one_ok d ok
end Seven.Forest.Primary
