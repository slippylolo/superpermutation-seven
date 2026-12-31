import OrbitMoney
import SevenPlus.Slab

namespace Seven.PositiveBridge.High.Orbit
open Slab Fast

def packed (v k : Nat) := pack (shadow (v,k))
def cards := Sole.grid 7 packed
def bits (r : Row) := Sole.read cards packed r.1 r.2

structure Port where
  row : Row
  bits : Bits
structure Batch where
  holes : Nat
  entries : List Port

def port (r : Row) : Port := ⟨r,bits r⟩
def group (back : Bool) (v j : Nat) : List Batch :=
  let ps:=neighbors back v j
  (List.range 7).map fun i=>⟨i, (ps.filter (fun x=>6-x.2==i)).map port⟩
def width (i : Nat) := if i=0 then 1 else 6
def small (back : Bool) (v k : Nat) := group back v (width k)
def north := Sole.grid 2 (small false)
def south := Sole.grid 2 (small true)
def coalesce (back : Bool) (v j : Nat) :=
  let i:= if j=6 then 1 else 0
  let x:= if back || j==6 then v else ((Sole.stored plain).get v j).last
  if neighbors back v j == neighbors back x (width i) then
    Sole.read (if back then south else north) (small back) x i
  else group back v j
def chart (back : Bool) := Sole.grid 7 (coalesce back)
def east (_defer : Unit := ()) := chart false
def west (_defer : Unit := ()) := chart true
def groups (back : Bool) (a : Row) := Sole.read (if back then west else east) (coalesce back) a.1 a.2

abbrev Bank := Array (Array Int)
def purse (w : Walk) : Bank :=
  if w.minPay=w.fullPay then #[] else Sole.grid 7 (fun v k=>w.get (v,k))
@[inline] def ask (w : @& Walk) (cash : @& Bank) (r : Row) : Int :=
  if h : r.1<cash.size then
    if t : r.2<cash[r.1].size then cash[r.1][r.2] else w.get r
  else w.get r

def collect (w : @& Walk) (cash : @& Bank) (value floor : Int) (seen : @& Bits) (h mask : Nat) (ps : @& List Port)
    (acc : List Pick) : List Pick :=
  match ps with
  | []=>acc
  | p::ps =>
    if Slab.overlap seen p.bits then collect w cash value floor seen h mask ps acc
    else
      let z:=value+ask w cash p.row
      collect w cash value floor seen h mask ps (if z<floor then acc else ⟨p.row,h,z,mask⟩::acc)

def batches (w : @& Walk) (cash : @& Bank) (value floor : Int)
    (mine both : @& Array Nat) (my your : Nat) (seen : @& Bits) (band : Nat) (ps : @& List Batch)
    (acc : List Pick) : List Pick :=
  match ps with
  | []=>acc
  | z::ps =>
    let h:=my+z.holes
    let mask:=band &&& (mine[h]?.getD 0) &&& (both[h+your]?.getD 0)
    let pick:= if mask=0 then acc else collect w cash value floor seen h mask z.entries acc
    batches w cash value floor mine both my your seen band ps pick

def bundles (w : @& Walk) (cash : @& Bank) (back : Bool) (a b : @& Side) (seen : @& Bits) (band : Nat) (ps : @& List Batch) (acc : List Pick) :=
  let n:=a.n+1
  let first:=(if back then w.grid.rear else w.grid.front)
  batches w cash a.value (w.minPay-b.low) (first[n]?.getD #[]) (w.grid.allows[n+b.n]?.getD #[])
    a.h b.h seen band ps acc

def gather (w : @& Walk) (cash : @& Bank) (back : Bool) (a b : @& Side) (seen : @& Bits) (band : Nat) :=
  bundles w cash back a b seen band (groups back a.tip) []

def rush (w : @& Walk) (cash : @& Bank) : Nat → Side → Side → Bits → Nat → Bool
  | 0,_,_,_,_=>false
  | n+1,a,b,seen,band=>
    finish w a b band &&
    (let front:=gather w cash false a b seen band
     if front.isEmpty then true else
     let rear:=gather w cash true b a seen band
     if rear.isEmpty then true else
     if turn w a b front rear then
       rear.all fun r=>rush w cash n a (step b r) (Slab.join seen (bits r.row)) r.band
     else
       front.all fun r=>rush w cash n (step a r) b (Slab.join seen (bits r.row)) r.band)

def run (w : Walk) (p t : Path) :=
  let band:=limits w.grid p t
  band==0 || decide (0<w.minPay) || rush w (purse w) 136 (left p) (right t) (pack (reservations (p++t))) band

end Seven.PositiveBridge.High.Orbit
