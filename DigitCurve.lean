import FastDigit
namespace Seven.Digit

def symbols : Array UInt8 := #[0,33,54,68,78,86,93,100,107,114,122,132,146,167,200]

def expand (mask n : Nat) (x step levels : Int32) (digits : Array UInt8) : Array Nat := Id.run do
  let t := boot mask n x
  let s := project t t.seed
  let mut a : Raw := Vector.replicate 720 0
  let mut j := 0
  for i in t.pool do
    let y := digits[j]?.getD 0
    let k := if step ≤ 200 then 2*Int32.ofNat (symbols[y.toNat]?.getD 0).toNat - 200
      else 2*Int32.ofNat y.toNat - (levels-1)
    let p := point s i + k*step/2
    a := write a i (100*p)
    j := j+1
  let s := project t a
  let mut p := Array.replicate 720 0
  for i in t.pool do
    p := p.setIfInBounds i.val.toNat (point s i).toInt.toNat
  return p

end Seven.Digit
