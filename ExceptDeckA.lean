import JointPassed
namespace Seven.Except
theorem deckA : Tables.allPaths.all testA = true :=
  List.all_eq_true.mpr fun _ h => (tests (List.all_eq_true.mp testedTogether _ h)).1.2
end Seven.Except
