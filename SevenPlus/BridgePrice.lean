import SevenPlus.PairSearch
namespace Seven.BridgePrice
open Pairs
open ShortHoles (Word tau)

abbrev Price := Word → Nat

def paid (p : Price) (w : List Word) : Int := (w.map p).sum
def earned (p : Price) (U : Int) (m : Seq) := paid p (hits m) - U*m.length

def rows (p : Price) (test : Nat → Word → Nat → Int → Bool) :
    Nat → Nat → Word → Nat → Int → Bool
  | 0,_,_,_,_ => false
  | n+1,j,w,s,v =>
    let i := cid w
    if s.testBit i then false else
    let u := s ||| (1 <<< i)
    let z := v + p w
    test (j+1) w u z || rows p test n (j+1) (tau w) u z

structure Request where
  price : Price
  unit : Int
  cap : Int
  need : Int
  bot : Int
  top : Int
  minSize : Int
  goal : Word

def scan (q : Request) : Nat → Word → Nat → Int → Int → Int → Int → Bool
  | 0, _,_,_,_,_,_ => false
  | fuel+1,w,s,v,d,low,n =>
    rows q.price (fun k z used val =>
      let D := d+4*(k:Int)-21
      decide (q.bot ≤ D ∧ D ≤ 0 ∧ q.need ≤ val+q.cap) &&
      (moves z).any (fun x =>
        decide (x=q.goal ∧ D ≤ q.top ∧ D ≤ low ∧ q.need ≤ val ∧ q.minSize ≤ n+1+D) ||
        scan q fuel x used val D (min D low) (n+1))) 6 0 w s (v-q.unit)

def request (p : Price) (U M total : Int) (a b : Seq) (k : Nat) : Request :=
  let rowCount := (a.length+b.length : Nat)
  let A := drift a
  let B := drift b
  { price := p, unit := U, cap := M,
    need := total + U*((rowCount:Int)-136) + ((k:Int)-1)*(U-M),
    bot := (if k=1 then 24 else 22)-A-B, top := -max A B,
    minSize := (if k=1 then 160 else 0)-rowCount-A-B, goal := first b }

def reject (p : Price) (U M total : Int) (a b : Seq) (k : Nat) : Bool :=
  let q := request p U M total a b k
  if q.top < q.bot || M < q.need then true else
  let used := mask (hits (a++b))
  !(moves (stop a)).any (fun w => scan q (136-(a.length+b.length)) w used 0 0 0 0)

def both (p : Price) (U M total : Int) (a b : Seq) :=
  reject p U M total a b 2 && reject p U M total a b 1

def check (p : Nat → Nat) (U M total : Int) (a b : Seq) (dir : Bool) : Bool :=
  if dir then both (fun w => p (cid (backward w))) U M total (mirror b) (mirror a)
  else both (fun w => p (cid w)) U M total a b

end Seven.BridgePrice
