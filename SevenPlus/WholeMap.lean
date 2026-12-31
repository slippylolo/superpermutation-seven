import SevenPlus.RequiredData
import SevenPlus.MoveIndex
import SevenPlus.WholeGate

namespace Seven.WholeGate
open Required MovePrice

structure Witness where
  perm : Nat
  rev : Bool
  mixed : Nat
  allpos : Nat
  deriving Inhabited

def bits (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::is => Fast.bit (f i) ||| bits f is

def image (mask perm : Nat) (rev : Bool) : Nat :=
  let x := Index.word perm
  bits (fun i => index x rev (Index.word i)) ((List.range 720).filter mask.testBit)

def applies (s : Shape) (m : Nat) (c : Code) :=
  s.pieces = c.pieces ∧ s.rows = c.rows ∧ s.score = c.score ∧ m = c.mask
  deriving Decidable

def aligned (book : Array Code) (w : Witness) (s : Shape) : Bool :=
  if w.perm < 5040 then
    match book[w.mixed]?, book[w.allpos]? with
    | some a, some b =>
      let m := image s.mask w.perm w.rev
      decide (a.mixed ∧ b.allpos ∧ applies s m a ∧ applies s m b)
    | _, _ => false
  else false

def matched (book : Array Code) (pick : Nat → Witness) : Bool :=
  (singles++pairs).all (fun s => aligned book (pick s.mask) s)

end Seven.WholeGate
