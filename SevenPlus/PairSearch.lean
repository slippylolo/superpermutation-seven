import SevenPlus.OpenSearch
import SevenPlus.IndexData
import SevenPlus.PairData

namespace Seven.Pairs
open ShortHoles
abbrev Seq := OpenSearch.Sequence
abbrev Token := Micro.Token
def word (i : Nat) : Word :=
  let z := Index.packed i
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

def cid (w : Word) := rank (centered w)
def bit (w : Word) := 1 <<< cid w
def mapping (f : Nat → Nat) (t : Token) : Token := (relabel f t.1,t.2)
def endpoint (r : Token) := iter tau (r.2-1) r.1
def mirrorRow (r : Token) : Token := (backward (endpoint r),r.2)
def mirror (rs : Seq) := rs.reverse.map mirrorRow
def first (rs : Seq) := (rs.headD (unit,0)).1
def stop (rs : Seq) := endpoint (rs.getLast?.getD (unit,0))
def normalize (rs : Seq) := rs.map (mapping (fun i => (digits (first rs)).idxOf i))
def tips (_defer : Unit := ()) := tipIDs.map (fun i => OpenSearch.short[i]?.getD [])
def tip (a : Nat) := tips[a-1]?.getD []
def left (a : Nat) := normalize (mirror (tip a))
def right (b k : Nat) := (tip b).map (mapping (labels (word k)))
def drift (rs : Seq) : Int := 4*((rs.map Prod.snd).sum : Nat)-21*rs.length
def hits (rs : Seq) := rs.flatMap (fun r => row (r.2-1) r.1)
def insert (s : Nat) (w : Word) := s ||| bit w
def mask (s : List Word) := s.foldl insert 0

structure Pair where
  a : Nat
  b : Nat
  k : Nat
deriving DecidableEq

def Pair.code (p : Pair) := 10000*(100*p.a+p.b)+p.k

def active (_defer : Unit := ()) := ((List.range tips.length).map Nat.succ).filter (fun i => 22 ≤ drift (tip i))
def lefts (_defer : Unit := ()) := active.map fun a => (a, mask (hits (left a)))
def eligible (bs : List Nat) : List Pair := bs.flatMap fun b =>
  (List.range 5040).flatMap fun k =>
    let m := mask (hits (right b k))
    lefts.filterMap fun (a,s) => if b ≤ a ∧ s &&& m = 0 then some ⟨a,b,k⟩ else none

structure Pick where
  width : Nat
  last : Word
  seen : Nat

def options : Nat → Nat → Word → Nat → List Pick
  | 0,_,_,_ => []
  | n+1,j,w,s =>
    if s.testBit (cid w) then [] else
    let u := insert s w
    ⟨j+1,w,u⟩ :: options n (j+1) (tau w) u

def moves (w : Word) : List Word := (List.finRange 5).map (next w)

def scan (goal : Word) (bot top : Int) : Nat → Word → Nat → Int → Int → Bool
  | 0,x,s,_,_ => !s.testBit (cid x)
  | n+1,x,s,d,low =>
    (options 6 0 x s).any fun r =>
      let D := d+4*(r.width : Int)-21
      decide (bot ≤ D ∧ D ≤ 0) &&
      (moves r.last).any fun w =>
        decide (w=goal ∧ D ≤ top ∧ D ≤ low) ||
        scan goal bot top n w r.seen D (min D low)

def joins (a b : Seq) :=
  let A := drift a
  let B := drift b
  let q := first b
  let used := mask (hits (a++b))
  (moves (stop a)).any (fun w => scan q (22-A-B) (-max A B) 17 w used 0 0)

def okSet := Std.HashSet.ofList approved
def hints := Std.HashSet.ofList reverseHints

def testPair (p : Pair) :=
  if p.code ∈ okSet then true else
  let a := left p.a
  let b := right p.b p.k
  if p.code ∈ hints then !joins (mirror b) (mirror a)
  else !joins a b

def testAll (bs : List Nat) := (eligible bs).all testPair

end Seven.Pairs
