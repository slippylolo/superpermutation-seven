import SevenPlus.Sprint
import SevenPlus.Slab
namespace Seven.PositiveBridge.SlabCross
open Fast

structure Cell where
  mask : Slab.Bits
  live : Bool
  change : Int
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def cell (t : Table) (v k : Nat) : Cell :=
  let i := t.get v k
  ⟨Slab.pack i.mask, i.distinct, (i.pay:Int)-t.unit,
    t.next i.last 0,t.next i.last 1,t.next i.last 2,t.next i.last 3,t.next i.last 4⟩

abbrev Grid := Array (Array Cell)
abbrev Offer := List Row → Bool

@[always_inline] def grab (g : Grid) (t : Table) (v k : Nat) : Cell :=
  if h : v < g.size then
    if b : k < g[v].size then g[v][k] else cell t v k
  else cell t v k

def scan (g : @& Grid) (t : @& Table) (offer : @& Offer) : Nat → Nat → Nat → Slab.Bits → Int → Int → List Row → Bool
  | 0,_,_,_,_,_,_ => false
  | _+1,0,_,_,_,_,_ => true
  | h+1,k+1,v,m,s,low,acc =>
    let i := grab g t v (k+1)
    let y := s+i.change
    if y ≤ 0 then true else
      let ok :=
        if !i.live || Slab.overlap m i.mask then true else
          let rows := (v,k+1)::acc
          if y > (t.unit:Int) then
            if !acc.isEmpty && decide (y-low > (t.unit:Int)) then true else offer rows.reverse
          else
            let used := Slab.join m i.mask
            let bottom := if acc.isEmpty then y else min y low
            scan g t offer h 6 i.a used y bottom rows &&
            scan g t offer h 6 i.b used y bottom rows &&
            scan g t offer h 6 i.c used y bottom rows &&
            scan g t offer h 6 i.d used y bottom rows &&
            scan g t offer h 6 i.e used y bottom rows
      ok && scan g t offer h k v m s low acc

def previous (t : Table) (offer : Offer) (seeds : List Nat) :=
  let g := Sole.grid 7 (cell t)
  seeds.all fun v => scan g t offer 721 6 v (Slab.pack 0) 0 0 []

end Seven.PositiveBridge.SlabCross
namespace Seven.PositiveBridge.SlabCross.Compact
open Ridge
def seq := Vector.ofFn (fun i : Fin 35280 => (i.val/7,i.val%7))
def horizon := List.replicate 721 ()
def trail (g : @& Vector Edge 35280) (p : @& Ridge.Grid) (offer : @& Offer)
    (u : UInt32) (ns : @& List Unit) (i : Ix) (m : Mask) (s lo z : UInt32)
    (acc : @& List Fast.Row) : Mask :=
  match ns with
  | [] => m.set 721 true
  | _::rest =>
    let r := read p i
    if s+r/8 ≤ u then m else
    let t := read g i
    if get m t.j0 then m else
    let w := z + r%8
    let b :=
      if w>1 then m else
      if meet m t then m else
      let y := s+r/8-u
      let rows := read seq i :: acc
      if y>u then
        if (!acc.isEmpty && y > u+lo) || offer rows.reverse then m else m.set 721 true
      else
        let bottom := if acc.isEmpty then y else min y lo
        let m := change m t true
        let m := trail g p offer u rest t.a m y bottom w rows
        let m := trail g p offer u rest t.b m y bottom w rows
        let m := trail g p offer u rest t.c m y bottom w rows
        let m := trail g p offer u rest t.d m y bottom w rows
        let m := trail g p offer u rest t.e m y bottom w rows
        change m t false
    trail g p offer u rest t.prev b s lo z acc
def starts (c : WholeGate.Code) (p : Offer) (vs : List Nat) :=
  let grid := rows c
  let ok := Ridge.checked && decide (c.unit≤100000000) && small && safe c
  vs.all (fun v=> ok && decide (v<5040) &&
    !(trail board grid p c.unit.toUInt32 horizon (ix (Sprint.key v 6))
      (Vector.replicate 722 false) 0 0 0 [])[721])
end Seven.PositiveBridge.SlabCross.Compact

namespace Seven.PositiveBridge.SlabCross
def starts := Compact.starts
end Seven.PositiveBridge.SlabCross
