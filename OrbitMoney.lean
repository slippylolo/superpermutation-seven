import OrbitWalk

namespace Seven.PositiveBridge.High.Orbit
open WholeGate Fast

def classes (_defer : Unit := ()) := Array.ofFn fun i : Fin 5040=>Index.cls i

@[inline] def clsAt (v : Nat) := if ok : v < classes.size then classes[v] else Index.cls v

def units (f : Code) (v : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => f.p (clsAt v)+units f (Index.turn v) k

def takePay (f : Code) (v k : Nat) : Int := (units f v k:Int)-f.unit
def total (f : Code) (p : Path) := (p.map fun r=>takePay f r.1 r.2).sum
def due (f : Code) := f.total+f.score-f.cap-136*(f.unit:Int)

def priced (grid : Field) (p t : Path) (f : Code) (stop : Path → Bool) (mode : Nat) : Walk :=
  let target:=due f-total f (t++p)
  { grid, mode, get:=fun r=> takePay f r.1 r.2,
    minPay:=target-f.cap, fullPay:=target, finish:=fun a b=>stop (p++a++b++t) }

def free (grid : Field) (p t : Path) (stop : Path → Bool) (mode : Nat) : Walk :=
  { grid, mode, get:=fun _=>0, minPay:=0, fullPay:=0, finish:=fun a b=>stop (p++a++b++t) }

end Seven.PositiveBridge.High.Orbit
