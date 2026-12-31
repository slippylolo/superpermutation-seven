import SevenPlus.EndUnit
import SevenPlus.Slab

namespace Seven.FlyEnd
open EndCost EndNames

def lazy (n : Nat) (f : Nat → α) : Memo α :=
  let a := build n (fun i => Thunk.mk (fun _ => f i))
  ⟨#[],fun i => (a.read i).get⟩

def offer (rows : Memo Item) (fixed : Nat) (b : Bool) :=
  (if b then lazy else build) 10080 fun v =>
    ((geometry b).read v).filterMap fun z =>
      let r := rows.read z
      if fixed &&& r.mask = 0 then some r else none

def marks (_load : Unit := ()) := build 30240 fun z =>
  let m := occupiedBy z
  (m,Slab.pack m)

structure Jump where
  step : Step
  bits : Slab.Bits

def place (r : Step) : Jump :=
  let i := r.next/2*6+(r.drift+26*r.cost).toNat/5-1
  let pair := marks.read i
  ⟨r, if pair.1 = r.mask then pair.2 else Slab.pack r.mask⟩

def packMenu (d : Code) (g : Graph) (h : Nat → Int) (b : Bool) :=
  let keep := d.ceiling-38
  let fn := fun v =>
    (((((choices g v b).filter (fun r => decide ((r.five:Int) ≤ keep))).map
       (step g h b)).mergeSort desc).map place)
  (if b then lazy else build) 10080 fn

structure Plan where
  card : Code
  light : Memo (List Jump)
  heavy : Memo (List Jump)
  threshold : Int
  split : Int
  cap : Int
  fives : Nat
  last : Nat

def march (p : @& Plan) (fuel : Nat) (ls : @& List Jump) (u : @& Slab.Bits)
    (gap D : Int) (n f : Nat) : Bool :=
  match fuel with
  | 0 => false
  | k+1 => match ls with
    | [] => true
    | j::js =>
      let r := j.step
      if r.top ≤ gap then true else
      let y := D+r.drift
      let a := f+r.five
      let m := n+r.cost
      (p.cap<y || p.fives<a || Slab.overlap u j.bits || m+a>137 ||
        y+budget.read (137-(m+a))<38+a ||
        let l := gap-r.cash
        let seen := Slab.join u j.bits
        (m<p.last || stop p.card m (p.threshold-l) y) &&
        march p k (p.light.read r.next) seen l y m a &&
        (p.split ≤ l || march p k (p.heavy.read r.next) seen l y m a)) &&
        march p k js u gap D n f

def plan (d : Code) (g : Graph) : Plan :=
  let h := (ceilings g 4).read
  ⟨d, packMenu d g h false,packMenu d g h true,
    d.x-(d.c.excess:Int)*(d.ceiling-38),g.limit-g.unit,d.ceiling,
    (d.ceiling-38).toNat,(175-d.ceiling).toNat⟩

def launch (p : Plan) (g : Graph) :=
  let d := p.card
  let D := d.ceiling+d.offset
  let v := first d.label
  let u := Slab.pack g.fixed
  let f := count d.label
  stop d d.cost 0 D &&
    (d.heavy || march p 50000 (p.light.read v) u p.threshold D d.cost f) &&
    march p 50000 (p.heavy.read v) u p.threshold D d.cost f

def bump (b : Nat) (r : Item) : Item := {r with value:=r.value+b}

def higher (d : Code) (b : Nat) (lim : Int) : Graph :=
  let t := LongScan.prepared d.c false
  let rows := build 30240 (fun z=>bump b (item t z))
  let fixed := used rows d.label
  ⟨(d.c.unit:Int)-b,lim,fixed,rows,offer rows fixed false,offer rows fixed true⟩

def raised (d : Code) (b : Nat) : Code :=
  {d with x:=d.x+b*(137-(d.cost:Int)), c:={d.c with excess:=d.c.excess+b}}

structure Node where
  cash : Int
  next : Nat
  bits : Slab.Bits

def mark (r : Item) : Node :=
  let i := r.next/2*6+(r.score+26).toNat/5-1
  let pair := marks.read i
  ⟨r.value,r.next,if pair.1=r.mask then pair.2 else Slab.pack r.mask⟩

def pool (g : Graph) :=
  build 10080 fun v => (((choices g v false).mergeSort earns).map mark)

def positiveRun (limit : Int) (m : @& Memo (List Node)) (fuel : Nat)
    (xs : @& List Node) (u : @& Slab.Bits) (s : Int) : Bool :=
  match fuel with
  | 0 => false
  | k+1 => match xs with
    | [] => true
    | r::rs =>
      let y := s+r.cash
      if y ≤ 0 then true else
      (Slab.overlap u r.bits ||
        (y ≤ limit && positiveRun limit m k (m.read r.next) (Slab.join u r.bits) y)) &&
        positiveRun limit m k rs u s

def fastGeneric (g : Graph) :=
  let m := pool g
  let u := Slab.pack g.fixed
  decide (0 ≤ g.limit ∧ g.limit ≤ g.unit) &&
    (List.range 30240).all (fun z =>
      let a := g.rows.read z
      a.value ≤ 0 || positiveRun g.limit m 50000 [mark a] u 0)

def trial (d : Code) (b : Nat) (lim : Int) :=
  let g := higher d b lim
  fastGeneric g && launch (plan (raised d b) g) g

def priced (d : Code) :=
  gate d && (
    (d.c.excess ≤ 2200 && trial d 500 ((d.c.unit:Int)-500)) ||
    (d.c.excess ≤ 13900 && trial d 360 ((d.c.unit:Int)-360)) ||
    trial d 0 d.c.cap || EndCost.valid d)

end Seven.FlyEnd
