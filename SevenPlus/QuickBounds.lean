import SevenPlus.LongScan
namespace Seven.SwiftArms
open LongScan

structure Pair where
  cash : Int
  last : Nat

def rows (t : Fast.Table) (m v : Nat) : Nat → List Pair
  | 0 => []
  | i+1 =>
    let r := t.get v (i+1)
    let a := rows t m v i
    if fresh m r then ⟨(r.pay:Int)-t.unit,r.last⟩::a else a

def payBound (g : Memo Int) (init cap : Int) : List Pair → Int
  | [] => min cap init
  | p::ps =>
    let pay := p.cash + g.read p.last
    if cap≤pay then cap else max (payBound g init cap ps) pay

def quickCap (t : Fast.Table) (rs : Memo (List Pair)) : Nat → Memo Int
  | 0 => build (fun _ => t.m)
  | k+1 =>
    let h := quickCap t rs k
    let g := build (out t h.read)
    let init := -(t.unit:Int)
    build (fun v => payBound g init (h.read v) (rs.read v))

def high (t : Fast.Table) (mask k : Nat) := quickCap t (build (fun v=>rows t mask v 6)) k
end Seven.SwiftArms
