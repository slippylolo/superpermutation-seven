import OrbitIndex
namespace Seven.PositiveBridge.High.Orbit
open Fast

def raw (back : Bool) (v k : Nat) : Path :=
  if back then prevRows (v,k) else nextRows (v,k)
def ahead (_defer : Unit := ()) := Sole.grid 7 (raw false)
def arriving (v k : Nat) := (arrivals.getD v []).filter fun a =>
    (Sole.read ahead (raw false) a.1 a.2).contains (v,k)
def behind (_defer : Unit := ()) := Sole.grid 7 arriving

theorem behind_eq : behind = Sole.grid 7 (raw true) := by
  have eq : arriving=raw true := by
    funext v k
    simp only [arriving,ahead,Sole.read_eq]
    rfl
  rw [behind,eq]
def neighbors (back : Bool) := Sole.read (if back then behind else ahead) (raw back)
def marks (_defer : Unit := ()) := Sole.grid 7 (reserved (Sole.stored plain))
@[inline] def shadow (r : Row) := Sole.read marks (reserved (Sole.stored plain)) r.1 r.2
def endpoint (a : Row) (p : Path) := p.getLast?.getD a
def reservations (p : Path) := (p.map shadow).foldr (· ||| ·) 0

structure Side where
  tip : Row
  n : Nat
  h : Nat
  low : Int
  value : Int
  more : Path

structure Walk where
  grid : Field
  get : Row → Int
  minPay : Int
  fullPay : Int
  finish : Path → Path → Bool
  mode : Nat := 2
  factor : Int := 1250

@[inline] def window (f : Field) (back : Bool) (n h m k band : Nat) :=
  band &&& lookup (if back then f.rear else f.front) n h &&& lookup f.allows (n+m) (h+k)

structure Pick where
  row : Row
  h : Nat
  value : Int
  band : Nat

@[inline] def choose (w : Walk) (back : Bool) (a b : Side) (seen band : Nat) (r : Row) : Option Pick :=
  let h:=a.h+(6-r.2)
  let room:=window w.grid back (a.n+1) h b.n b.h band
  if room=0 then none else
  let v:=a.value+w.get r
  if v+b.low<w.minPay || seen &&& shadow r != 0 then none else some ⟨r,h,v,room⟩

def moves (w : Walk) (back : Bool) (a b : Side) (seen band : Nat) :=
  (neighbors back a.tip.1 a.tip.2).filterMap (choose w back a b seen band)

def step (a : Side) (r : Pick) : Side :=
  ⟨r.row,a.n+1,r.h,min a.low r.value,r.value,r.row::a.more⟩

def cost (w : Walk) (ps : List Pick) (b : Side) : Int :=
  ps.length*w.factor + (ps.foldl (fun v r=>max v r.value) (-1000000000)) + b.value

def turn (w : Walk) (a b : Side) (front rear : List Pick) :=
  if w.mode<2 then w.mode==1 else decide (cost w rear a<cost w front b)

def finish (w : Walk) (a b : Side) (band : Nat) : Bool :=
  decide (a.value+b.value<w.fullPay) ||
    (band &&& lookup w.grid.finish (a.n+b.n) (a.h+b.h) == 0) ||
    !((neighbors false a.tip.1 a.tip.2).contains b.tip) || w.finish a.more.reverse b.more

def walk (w : Walk) : Nat → Side → Side → Nat → Nat → Bool
  | 0,_,_,_,_=>false
  | n+1,a,b,seen,band=>
    finish w a b band &&
    (let front:=moves w false a b seen band
     if front.isEmpty then true else
     let rear:=moves w true b a seen band
     if rear.isEmpty then true else
     if turn w a b front rear then
       rear.all fun r=>walk w n a (step b r) (seen ||| shadow r.row) r.band
     else
       front.all fun r=>walk w n (step a r) b (seen ||| shadow r.row) r.band)

def limits (grid : Field) (p t : Path) : Nat :=
  let x:=lookup grid.allows (p.length+t.length) (holes p+holes t)
  let y:=(List.range (p.length+1)).foldl (fun v i=> window grid false i (holes (p.take i)) 0 0 v) x
  (List.range (t.length+1)).foldl (fun v i=>window grid true i (holes (t.drop (t.length-i))) p.length (holes p) v) y

def left (p : Path) : Side:=⟨endpoint seed p,p.length,holes p,0,0,[]⟩
def right (t : Path) : Side:=⟨t.headD seed,t.length,holes t,0,0,[]⟩

def start (w : Walk) (p t : Path) :=
  let band:=limits w.grid p t
  band==0 || decide (0<w.minPay) || walk w 136 (left p) (right t) (reservations (p++t)) band

end Seven.PositiveBridge.High.Orbit
