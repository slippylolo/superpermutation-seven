import SevenPlus.PriceTree
namespace Beginnings.Scopes

private def digit (c : UInt8) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v ∧ v ≤ 57 then some (v-48)
  else if 97 ≤ v ∧ v ≤ 102 then some (v-87)
  else none

def read (data : ByteArray) (pos : Nat) : Option Nat := do
  let hi ← digit (← data[pos]?)
  let lo ← digit (← data[pos+1]?)
  return 16*hi+lo

def child (last : Word) (code : Nat) : Option Row := do
  let index := code / 6
  let d := if index < 6 then 2 else 3
  let k := if index < 6 then index else index-6
  let tokens := orders (d+1) (last.take d ++ last.drop 6)
  let tail ← tokens[k]?
  return ( (last.take 6).drop d ++ tail, code%6+1)

def decode (data : ByteArray) : Nat → Nat → Word → Option (Tree × Nat)
  | 0, _, _ => none
  | n+1, pos, last => do
    let tag ← read data pos
    if tag = 1 then return (.whole, pos+2)
    if tag = 3 then return (.both, pos+2)
    if tag = 4 then
      let i ← read data (pos+2)
      let j ← read data (pos+4)
      return (.forbid i j,pos+6)
    if tag ≠ 0 ∧ tag ≠ 2 then failure
    let num ← read data (pos+2)
    let mut atPos := pos+4
    let mut branches := []
    for _ in List.range num do
      let code ← read data atPos
      let r ← child last code
      let (tree,next) ← decode data n (atPos+2) (finalVisit r)
      branches := (r,tree)::branches
      atPos := next
    return (.split (tag == 2) branches.reverse,atPos)

def interpret (text : String) (last : Word) : Tree :=
  let bytes := text.toUTF8

  match decode bytes 120 0 last with
  | some (t,n) => if n = bytes.size then t else .forbid 1 0
  | none => .forbid 1 0

end Beginnings.Scopes
