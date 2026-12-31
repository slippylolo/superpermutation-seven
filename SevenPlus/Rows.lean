import Std
namespace Beginnings

abbrev Word := List Nat
abbrev Row := Word × Nat

def turn (v : Word) (i : Nat) := (v.take 6).rotateLeft i ++ v.drop 6
def key (v : Word) := v.rotateLeft (v.idxOf 0)

def orders : Nat → Word → List Word
  | 0, _ => [[]]
  | k+1, l => l.flatMap fun a => (orders k (l.erase a)).map (a :: ·)

structure State where
  last : Word
  full : Bool
  score : Nat
  heavy : Nat
  taken : Std.HashSet Word

def fixed : Row := ([0,1,2,3,4,5,6],6)

def claims (r : Row) :=
  (List.range (if r.2 = 5 then 6 else r.2)).map fun i => key (turn r.1 i)

def root : State :=
  ⟨turn fixed.1 5, true, 4, 0, Std.HashSet.ofList (claims fixed)⟩

def seams (s : State) := if s.score > 26 ∧ s.heavy < 12 then [2,3] else [2]
def keep (s : State) (d : Nat) := (s.last.take 6).drop d
def free (s : State) (d : Nat) := s.last.take d ++ s.last.drop 6

def permitted (s : State) (d : Nat) (v : Word) : Bool :=
  (!s.full || ((s.last.drop 1).take 5).contains (v.getD (6-d) 7)) &&
    !(s.taken.contains (key v))

def fits (s : State) (d : Nat) (r : Row) : Bool :=
  decide (26*(d-1) < s.score + 5*r.2) &&
  (r.2 != 6 || (r.1.take 5).contains (s.last.getD (d-1) 7)) &&
  (claims r).all (fun c => !s.taken.contains c)

def advance (s : State) (d : Nat) (r : Row) : State :=
  ⟨turn r.1 (r.2-1), r.2 == 6, s.score+5*r.2-26*(d-1),
    s.heavy+(d-2), s.taken.insertMany (claims r)⟩

abbrev Edge := Nat × Row

def children (s : State) : List Edge :=
  (seams s).flatMap fun d =>
    (orders (free s d).length (free s d)).flatMap fun t =>
      let v := keep s d ++ t
      if permitted s d v then
        ((List.range 6).map fun i => (d,v,i+1)).filter (fun e => fits s d e.2)
      else []

def tally : Nat → State → Nat × Bool
  | 0, _ => (1,true)
  | k+1,s =>
    let es := children s
    let xs := es.map fun e => tally k (advance s e.1 e.2)
    ((xs.map Prod.fst).sum, decide (es.map Prod.snd).Nodup && xs.all Prod.snd)
end Beginnings
