import FourSwap
import SevenPlus.PairIDs
namespace Seven.LowHigh
open LowFour.Swap WholeGate
def valid (c : Code) (b : Nat) (r : Pair) :=
  decide (pay c r.lhs + pay c r.rhs ≤ 2*c.unit + (c.unit-c.cap)+b) ||
    (contact c r.first && contact c r.second)

def screen (c : Code) (b : Nat) := decide (2*c.cap ≤ c.unit) || pairs.all (valid c b)
def allowance (i : Nat) : Nat := match i with
  | 454 => 140
  | 894 => 4504
  | 895 => 6077
  | 901 => 3887
  | 903 => 3888
  | 915 => 10501
  | 916 => 8762
  | 918 => 2192
  | 923 => 3298
  | 930 => 1792
  | 931 => 7312
  | 1256 => 5497
  | 1295 => 12357
  | 1296 => 1980
  | 1297 => 4682
  | 1506 => 4701
  | 2314 => 1472
  | 5820 => 3732
  | 6398 => 2855
  | 8706 => 3328
  | 9721 => 5222
  | 9807 => 329
  | 10168 => 10152
  | 10170 => 5423
  | 10171 => 9569
  | 10172 => 6229
  | 10174 => 12763
  | 10175 => 12743
  | 10180 => 5510
  | 11167 => 4679
  | 11415 => 20181
  | 11421 => 402
  | 13109 => 525
  | 13473 => 361
  | 13520 => 2391
  | 14530 => 3396
  | 14669 => 421
  | 14670 => 4077
  | 14671 => 6801
  | 14672 => 978
  | 14674 => 4406
  | 14766 => 227
  | 15025 => 10547
  | 15123 => 4303
  | 15185 => 8002
  | 15411 => 3866
  | 15490 => 2440
  | _ => 0

def highP (c : Code) :=
  let z := Pairs.decode c.score
  decide (Pairs.drift (Pairs.left z.a) < 28 ∨ Pairs.drift (Pairs.right z.b z.k) < 28) || screen c 0

def highA (c : Code) := screen c (allowance c.pieces)
end Seven.LowHigh
