import SevenPlus.SoleTest
namespace Seven.WholeGate

structure Code where
  pieces : Nat
  rows : Nat
  score : Nat
  mask : Nat
  mixed : Bool
  allpos : Bool
  unit : Nat
  cap : Nat
  excess : Nat
  numbers : Array Nat
  deriving Inhabited

def Code.p (c : Code) (i : Nat) : Nat := c.numbers[i]?.getD 0

def Code.total (c : Code) : Int := ((List.range 720).map c.p).sum

def Code.grade (c : Code) : Int :=
  if c.pieces = 1 then max 3 (c.score:Int) else 3

def Code.bound (c : Code) (t : Nat) (allPositive : Bool) : Int :=
  (c.score:Int) + ((t:Int)-c.pieces-(if allPositive then 0 else 1))*c.grade-3

def Code.strict (c : Code) (f : Int) (t : Nat) (s : Int) : Prop :=
  (c.unit:Int)*136 < c.unit*(c.rows + (t:Int)-1) + f -
    ((t:Int)-c.pieces)*c.cap - s*c.excess
  deriving Decidable

def Code.scoreTest (c : Code) (f : Int) (t : Nat) : Bool :=
  decide ((c.mixed → c.pieces < t → 0 ≤ c.bound t false → c.strict f t (c.bound t false)) ∧
    (c.allpos → 4 ≤ t → (t=4 → c.pieces=2 ∨ 21 ≤ c.rows) →
       0 ≤ c.bound t true → c.strict f t (c.bound t true)))

def Code.ordinary (c : Code) := Fast.table c.unit c.cap Index.cls c.p

def Code.lineTest (c : Code) (table : Fast.Table) (i : Nat) : Bool :=
  let v := table.get (6*i) 6
  !v.distinct || (List.range 6).all (fun j => decide
    (v.pay ≤ c.unit+c.excess+c.p (Index.cls (6*i+j))))

def Code.payable (c : Code) : Bool :=
  let t := Sole.stored c.ordinary
  decide (c.cap ≤ c.unit) &&
  (List.range 720).all (fun i => (c.p i == 0) == c.mask.testBit i) &&
  (List.range 840).all (c.lineTest t) &&
  (List.range 5040).all (fun v => Fast.scan t 0 720 v 0 0 0)

def Code.valid (c : Code) : Bool :=
  (List.range 138).all (c.scoreTest c.total) && c.payable

end Seven.WholeGate
