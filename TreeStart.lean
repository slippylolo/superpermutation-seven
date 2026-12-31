import TurboBoard
namespace Seven.TreeStart
abbrev Lanes := Vector Nat 33
def bits (m : Nat) : Lanes :=
  .ofFn fun j => (m >>> (32*j.val)) % 4294967296

@[inline] def read (t : @& Lanes) (i : Fin 1025) :=
  i.val<1024 && (t[i.val/32]'(by omega)).testBit (i.val%32)

theorem read_ok (m : Nat) (i : Fin 1025) :
    read (bits m) i = (i.val<1024 && m.testBit i) := by
  simp only [read,bits,Vector.getElem_ofFn,show 4294967296=2^32 by decide,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [show i.val%32<32 by omega,decide_true,Bool.true_and,
    show 32*(i.val/32)+i.val%32=i.val by omega]

def start (d : EndNames.Code) : Tile.Board :=
  let t := bits (Tight.fixed d.label)
  Vector.ofFn (fun i => read t i)
theorem start_eq (d : EndNames.Code) : start d = Tile.start d := by
  unfold start Tile.start
  simp only [read_ok]
def fast (d : EndNames.Code) : Turbo.Board :=
  let t := bits (Tight.fixed d.label)
  Turbo.Board.ofFn (fun i => read t i)
theorem fast_eq (d : EndNames.Code) :
    fast d = Turbo.Board.ofFn (fun i => (Tile.start d)[i.val]) := by
  simp only [fast,Tile.start,Vector.getElem_ofFn,read_ok]
end Seven.TreeStart
