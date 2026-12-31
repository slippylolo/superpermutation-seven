import JointPassed
namespace Seven.Except
theorem deckB : Tables.allPaths.all testB = true :=
  List.all_eq_true.mpr fun _ h => (tests (List.all_eq_true.mp testedTogether _ h)).2
end Seven.Except
