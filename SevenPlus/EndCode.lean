import SevenPlus.WholeGate
import SevenPlus.GuardRules

namespace Seven.EndNames

abbrev Pattern := List Beginnings.Row
structure Code where
  c : WholeGate.Code
  label : Pattern
  cost : Nat
  offset : Int
  ceiling : Int
  x : Int
  heavy : Bool
deriving Inhabited

def weight : Pattern → Nat
  | [] => 0
  | [_] => 1
  | r::s::xs => 1 + (Beginnings.gap (Beginnings.finalVisit r) s.1 - 2) + weight (s::xs)

def height (rs : Pattern) : Int := 5*((rs.map Prod.snd).sum:Nat)-26*weight rs

def fits (d : Code) (heavy : Bool) (prior t : Pattern) :=
  d.heavy == heavy && d.label == prior++t && d.cost == weight (prior++t) &&
  d.ceiling == height t && d.offset == height (prior++t)-height t

private def below (a b : Nat) := (a.ble b).toNat
private def lex (a b c d e : Nat) :=
  (below b a + below c a + below d a + below e a)*24 +
  (below c b + below d b + below e b)*6 +
  (below d c + below e c)*2 + below e d

def rank : List Nat → Nat
  | [a,b,c,d,e,f,g] =>
    let m := (g == 0).toNat
    720*(6-g) + (
      bif a == m then lex b c d e f * 6 else
      bif b == m then lex c d e f a * 6 + 5 else
      bif c == m then lex d e f a b * 6 + 4 else
      bif d == m then lex e f a b c * 6 + 3 else
      bif e == m then lex f a b c d * 6 + 2 else
      lex a b c d e * 6 + 1)
  | _ => 0

end Seven.EndNames
