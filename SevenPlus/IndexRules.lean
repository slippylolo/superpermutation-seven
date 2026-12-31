import SevenPlus.IndexData
import SevenPlus.Chains
import SevenPlus.RowSpec

namespace Seven.Index
open ShortHoles (Word digits tau)

def word (i : Nat) : Word :=
  let z := packed i
  ⟨z%8, z/8%8, z/64%8, z/512%8, z/4096%8, z/32768%8, z/262144%8⟩

def backward (w : Word) : Word := ⟨w.f,w.e,w.d,w.c,w.b,w.a,w.g⟩

def centered (w : Word) : Word :=
  bif w.a == 6 then ⟨w.b,w.c,w.d,w.e,w.f,w.g,w.a⟩ else
  bif w.b == 6 then ⟨w.c,w.d,w.e,w.f,w.g,w.a,w.b⟩ else
  bif w.c == 6 then ⟨w.d,w.e,w.f,w.g,w.a,w.b,w.c⟩ else
  bif w.d == 6 then ⟨w.e,w.f,w.g,w.a,w.b,w.c,w.d⟩ else
  bif w.e == 6 then ⟨w.f,w.g,w.a,w.b,w.c,w.d,w.e⟩ else
  bif w.f == 6 then ⟨w.g,w.a,w.b,w.c,w.d,w.e,w.f⟩ else w

private def below (a b : Nat) := (a.ble b).toNat
private def lex (a b c d e : Nat) :=
  (below b a + below c a + below d a + below e a)*24 +
  (below c b + below d b + below e b)*6 +
  (below d c + below e c)*2 + below e d

def rank (w : Word) : Nat :=
  let m := (w.g == 0).toNat
  720*(6-w.g) + (
    bif w.a == m then lex w.b w.c w.d w.e w.f * 6 else
    bif w.b == m then lex w.c w.d w.e w.f w.a * 6 + 5 else
    bif w.c == m then lex w.d w.e w.f w.a w.b * 6 + 4 else
    bif w.d == m then lex w.e w.f w.a w.b w.c * 6 + 3 else
    bif w.e == m then lex w.f w.a w.b w.c w.d * 6 + 2 else
    lex w.a w.b w.c w.d w.e * 6 + 1)

def same (w z : Word) : Bool :=
  w.a == z.a && w.b == z.b && w.c == z.c && w.d == z.d &&
  w.e == z.e && w.f == z.f && w.g == z.g

def stepTest (i : Nat) (j : Fin 5) : Bool :=
  let n := next i j
  n.ble 5039 && same (word n) (ShortHoles.next (word i) j)

def test (i : Nat) : Bool :=
  let w := word i
  rank w == i &&
  (digits w).all (fun a => a.ble 6) && decide (digits w).Nodup &&
  (cls i).ble 719 && same (word (cls i)) (centered w) &&
  (turn i).ble 5039 && same (word (turn i)) (tau w) &&
  (reverse i).ble 5039 && same (word (reverse i)) (backward w) &&
  stepTest i 0 && stepTest i 1 && stepTest i 2 && stepTest i 3 && stepTest i 4

def batch (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && batch start n

end Seven.Index
