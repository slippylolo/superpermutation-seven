import SevenPlus.LongScan
namespace Seven.LongScan
open Fast

structure Move where
  top : Int
  pay : Int
  mask : Nat
  drift : Int
  last : Nat

def move (t : Table) (h g : Nat → Int) (w i : Nat) (r : Info) : Move :=
  let pay := (r.pay:Int)-t.unit
  ⟨min (h w) (pay+g r.last),pay,r.mask,4*(i:Int)-21,r.last⟩

def listing (t : Table) (mask : Nat) (h g : Nat → Int) (w : Nat) : List Move :=
  ((List.range 6).reverse.filterMap fun j =>
    let r := t.get w (j+1)
    if fresh mask r then some (move t h g w (j+1) r) else none)

def ordered (x y : Move) := decide (y.top ≤ x.top)

def menus (t : Table) (mask : Nat) (h : Nat → Int) : Memo (List Move) :=
  let g := build (out t h)
  let rows := build (listing t mask h g.read)
  build fun v =>
    ((List.range 5).flatMap (fun j => rows.read (t.next v j))).mergeSort ordered

@[specialize] def choose (a : Rule) (go : Nat → Check)
    (u : Nat) (s x : Int) (n : Nat) (y : Int) : List Move → Bool
  | [] => true
  | r::rs =>
    if s+r.top < a.need then true
    else
      let z := x+r.drift
      (!(a.allow z) || (u &&& r.mask != 0) ||
        go r.last (u ||| r.mask) (s+r.pay) z (n+1) (min y z)) &&
        choose a go u s x n y rs

def search (a : Rule) (mm : Memo (List Move)) (stop : Check) : Nat → Nat → Check
  | 0 => fun _ used s x n low => decide (s<a.need) || stop used s x n low
  | k+1 => fun v used s x n low =>
    (decide (s<a.need) || stop used s x n low) &&
    choose a (search a mm stop k) used s x n low (mm.read v)
end Seven.LongScan
