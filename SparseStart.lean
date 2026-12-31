import Narrow
namespace Seven.PositiveBridge.High

def matching (xs : Path) :=
  let n := xs.length
  let m := size xs
  decide (28 ≤ n ∧ m=5*n+7) &&
    (List.range (n+1)).all fun i => decide (i*m ≤ n*size (xs.take i))

def testStarts (cs : List WholeGate.Code) :=
  walk (Sole.stored plain) 157 30 (fun p=> !matching p || book cs p)
    30 0 true 0 0 0 [] && cs.all direct

end Seven.PositiveBridge.High
