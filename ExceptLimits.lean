import SevenPlus.LongScan
namespace Seven.LongScan
structure Bucket where
  t0 : Nat
  p0 : Int
  u0 : Bool
  t1 : Nat
  p1 : Int
  u1 : Bool
  t2 : Nat
  p2 : Int
  u2 : Bool
  t3 : Nat
  p3 : Int
  u3 : Bool
  t4 : Nat
  p4 : Int
  u4 : Bool
  t5 : Nat
  p5 : Int
  u5 : Bool

def collect (t : Fast.Table) (mask v : Nat) : Bucket :=
  let u0 := t.get v 1
  let u1 := t.get v 2
  let u2 := t.get v 3
  let u3 := t.get v 4
  let u4 := t.get v 5
  let u5 := t.get v 6
  ⟨u0.last,(u0.pay:Int)-t.unit,fresh mask u0,
   u1.last,(u1.pay:Int)-t.unit,fresh mask u1,
   u2.last,(u2.pay:Int)-t.unit,fresh mask u2,
   u3.last,(u3.pay:Int)-t.unit,fresh mask u3,
   u4.last,(u4.pay:Int)-t.unit,fresh mask u4,
   u5.last,(u5.pay:Int)-t.unit,fresh mask u5⟩

@[inline] def rate (p : @& Bucket) (h : Memo Int) (start : Int) :=
  let start := if p.u0 then max start (p.p0 + h.read p.t0) else start
  let start := if p.u1 then max start (p.p1 + h.read p.t1) else start
  let start := if p.u2 then max start (p.p2 + h.read p.t2) else start
  let start := if p.u3 then max start (p.p3 + h.read p.t3) else start
  let start := if p.u4 then max start (p.p4 + h.read p.t4) else start
  let start := if p.u5 then max start (p.p5 + h.read p.t5) else start
  start

def advanceRate (t : Fast.Table) (b : Memo Bucket) : Nat → Memo Int
  | 0 => build (fun _ => t.m)
  | n+1 =>
    let h := advanceRate t b n
    let g := build (out t h.read)
    let start := -(t.unit:Int)
    build (fun v => min (h.read v) (rate (b.read v) g start))

def limits (t : Fast.Table) (m n : Nat) := advanceRate t (build (collect t m)) n

theorem limits_eq (t : Fast.Table) (m n : Nat) : limits t m n = ceilings t m n := by
  unfold limits
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [advanceRate,ceilings,ih]
    rw [cache_eq (collect t m)]
    rfl
end Seven.LongScan
