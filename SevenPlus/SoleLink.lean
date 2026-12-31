import SevenPlus.SoleData
import SevenPlus.SoleBudget

namespace Seven.Sole
set_option maxRecDepth 8000

theorem cardCoverage : tests cards := by
  have ok : ShortMotifs.prototypes.all (fun x => x.length != 16 ||
      cards.any (fun c => decide (x.map toID = c.rows))) = true := by decide +kernel
  intro x mem size
  have h := List.all_eq_true.mp ok x mem
  simpa [size,List.any_eq_true] using h

end Seven.Sole
