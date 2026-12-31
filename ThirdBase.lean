import JointPassed
namespace Seven.Except
theorem originalOK : Tables.allPaths.all (original outstanding) = true :=
  List.all_eq_true.mpr fun _ h => (tests (List.all_eq_true.mp testedTogether _ h)).1.1
end Seven.Except
