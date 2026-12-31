import SevenPlus.Slab
import SevenPlus.LongTask

namespace Seven.SwiftArms
open Slab LongScan

structure Motion where
  row : Move
  bits : Bits

def cache (t : Fast.Table) := Array.ofFn fun n : Fin 35280 =>
  let v := n.val/7
  let k := n.val%7
  let start := v-v%6+(v+7-k)%6
  let x := (t.get start k).mask
  (x,pack x)

def markedF (_defer : Unit := ()) := cache forwardGeometry
def markedB (_defer : Unit := ()) := cache backwardGeometry

def lookup (tbl : Array (Nat × Bits)) (r : Move) : Bits :=
  let i := r.last*7+(r.drift+21).toNat/4
  if h : i < tbl.size then
    let p := tbl[i]
    if p.1 = r.mask then p.2 else pack r.mask
  else pack r.mask

def addMark (back : Bool) (r : Move) : Motion :=
  ⟨r,lookup (if back then markedB else markedF) r⟩

def motions (back : Bool) (mm : Memo (List Move)) := build fun v => (mm.read v).map (addMark back)

def returnMenu (t : Fast.Table) (mask : Nat) (h : Nat → Int) : Memo (List Move) :=
  let rows := build (listing t mask h (fun _ => t.m))
  build fun v =>
    ((List.range 5).flatMap (fun j => rows.read (t.next v j))).mergeSort ordered

abbrev Stop := Bits → Int → Int → Nat → Int → Bool

structure Plant where
  moves : Memo (List Motion)
  need : Int
  low : Int
  back : Bool
  stop : Stop

def march (m : @& Plant) (fuel depth : Nat) (xs : @& List Motion) (u : @& Bits)
    (gap x : Int) (n : Nat) (y : Int) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 => match xs with
    | [] => true
    | r::rs =>
      if r.row.top < gap then true else
      let dx := x + r.row.drift
      let skip := if m.back then decide (dx>0 ∨ dx<m.low) else decide (dx≤0)
      (skip || overlap u r.bits ||
        let diff := gap-r.row.pay
        let seen := join u r.bits
        let dy := min y dx
        (0<diff || m.stop seen (m.need-diff) dx (n+1) dy) &&
        (depth==1 || march m fuel (depth-1) (m.moves.read r.row.last) seen diff dx (n+1) dy)) &&
      march m fuel depth rs u gap x n y

def launch (m : Plant) (v : Nat) (u : Bits) (s x : Int) (n : Nat) :=
  (s<m.need || m.stop u s x n 0) &&
  (136≤n || march m 5000 (136-n) (m.moves.read v) u (m.need-s) x n 0)

def next (c : WholeGate.Code) (q : Task) (b : Thunk (Memo (List Motion))) (k : Nat) : Stop :=
  let g := target c k
  fun used s D n _ =>
    decide (n<21 ∨ D<minD k ∨ (k=1 ∧ D+136<160)) ||
    launch ⟨b.get,g,lo q k,true,fun _ => leftStop c q k D 0⟩ (Index.reverse 0) used s 0 n

def swift (c : WholeGate.Code) (q : Task) (best : Int)
    (b f : Thunk (Memo (List Motion))) (k : Nat) : Bool :=
  let st := next c q b k
  if q.mode=1 then
    launch ⟨f.get,target c k-best,0,false,st⟩ q.last (pack c.mask) 0 q.drift c.rows
  else st (pack c.mask) 0 q.drift c.rows 0

def valid (c : WholeGate.Code) (r : Lead.Record) :=
  let q := task r (height r.size)
  let b := prepared c true
  let hb := (ceilings b c.mask 4).read
  let best := propose c q b hb
  let back := Thunk.mk fun _ => motions true (returnMenu b c.mask hb)
  let front := Thunk.mk fun _ =>
    let f := prepared c false
    motions false (menus f c.mask (ceilings f c.mask 4).read)
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
    swift c q best back front 1 && swift c q best back front 2

end Seven.SwiftArms
