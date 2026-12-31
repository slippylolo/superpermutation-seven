import Narrow
namespace Seven.PositiveBridge.High.Elastic
abbrev Pair := Nat × Nat
def need (p : Pair) (a : Path) : Bool :=
  a.length == p.1 && size a == 5*p.1+p.2 && possible a

def check (p : Pair) (cs : List WholeGate.Code) :=
  walk (Sole.stored plain) (5*p.1+p.2) p.1 (fun a=> !need p a || book cs a)
    p.1 0 true 0 0 0 []

def tables (ps : List Pair) (cs : List WholeGate.Code) :=
  cs.all direct && ps.all (fun p=>check p cs)
end Seven.PositiveBridge.High.Elastic
