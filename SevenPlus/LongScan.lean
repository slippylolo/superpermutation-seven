import SevenPlus.WholeGate
namespace Seven.LongScan
open Fast

structure Memo (α : Type) where
  data : Array α
  other : Nat → α

def build (f : Nat → α) : Memo α :=
  ⟨Array.ofFn (fun i : Fin 5040 => f i), f⟩

def Memo.read (m : Memo α) (i : Nat) : α :=
  if h : i < m.data.size then m.data[i] else m.other i

theorem cache_eq (f : Nat → α) : (build f).read = f := by
  funext i
  simp [build,Memo.read]

def cls (back : Bool) (v : Nat) := Index.cls (if back then Index.reverse v else v)
def info (C p : Nat → Nat) (v k : Nat) : Info :=
  {reference C (fun _ => 1) v k with pay := (reference C p v k).pay}

def table (c : WholeGate.Code) (back : Bool) : Table :=
  ⟨c.unit,c.cap,Index.next,info (cls back) c.p⟩

def payments (p : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p v + payments p (Index.turn v) n

def forwardClasses := (build (cls false)).read
def backwardClasses := (build (cls true)).read
def forwardGeometry (_defer : Unit := ()) := Sole.stored (Fast.table 0 0 forwardClasses (fun _ => 1))
def backwardGeometry (_defer : Unit := ()) := Sole.stored (Fast.table 0 0 backwardClasses (fun _ => 1))
def prepared (c : WholeGate.Code) (back : Bool) : Table :=
  let C := if back then backwardClasses else forwardClasses
  let g := if back then backwardGeometry else forwardGeometry
  let p := (build (fun v => c.p (C v))).read
  let f := fun v k => {g.get v k with pay := payments p v k}
  ⟨c.unit,c.cap,g.next,Sole.read (Sole.grid 7 f) f⟩

def max5 (f : Nat → Int) :=
  max (max (max (f 0) (f 1)) (max (f 2) (f 3))) (f 4)

def out (t : Table) (h : Nat → Int) (v : Nat) :=
  max 0 (max5 (fun j => h (t.next v j)))

def fresh (used : Nat) (r : Info) := r.distinct && (used &&& r.mask == 0)

def bound (t : Table) (mask : Nat) (g : Nat → Int) (v : Nat) : Nat → Int
  | 0 => -(t.unit:Int)
  | k+1 =>
    let r := t.get v (k+1)
    let z := bound t mask g v k
    if fresh mask r then max z (r.pay-(t.unit:Int)+g r.last) else z

def ceilings (t : Table) (mask : Nat) : Nat → Memo Int
  | 0 => build (fun _ => t.m)
  | k+1 =>
    let h := (ceilings t mask k).read
    let g := (build (out t h)).read
    build (fun v => min (h v) (bound t mask g v 6))

def ceiling (t : Table) (mask k : Nat) := (ceilings t mask k).read

structure Rule where
  t : Table
  high : Nat → Int
  need : Int
  back : Bool
  low : Int

def Rule.allow (a : Rule) (x : Int) := if a.back then decide (a.low ≤ x ∧ x ≤ 0) else decide (0 < x)
abbrev Check := Nat → Int → Int → Nat → Int → Bool

def widths (a : Rule) (continueAt : Nat → Check)
    (v used : Nat) (s x : Int) (n : Nat) (valley : Int) : Nat → Bool
  | 0 => true
  | k+1 =>
    let r := a.t.get v (k+1)
    let y := x+4*(k+1:Int)-21
    let z := s+r.pay-(a.t.unit:Int)
    if z+a.t.m < a.need then true
    else (!(a.allow y && fresh used r) ||
      continueAt r.last (used ||| r.mask) z y (n+1) (min valley y)) &&
      widths a continueAt v used s x n valley k

def scan (a : Rule) (stop : Check) : Nat → Nat → Check
  | 0 => fun _ used s x n low => decide (s<a.need) || stop used s x n low
  | k+1 => fun v used s x n low =>
    (decide (s<a.need) || stop used s x n low) &&
    all5 (fun j =>
      let w := a.t.next v j
      decide (s+a.high w < a.need) || widths a (scan a stop k) w used s x n low 6)
end Seven.LongScan
