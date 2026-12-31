import SevenPlus.Reference
import SevenPlus.DFS

namespace Seven.Lead
abbrev Path := List Fast.Row
abbrev plain := Fast.table 0 0 Index.cls (fun _ => 1)
abbrev cell (r : Fast.Row) := Fast.info plain r
def change (r : Fast.Row) : Int := 4*(r.2:Int)-21
def height (rs : Path) : Int := (rs.map change).sum

structure Mark where
  size : Nat
  mask : Nat
  last : Nat
  drift : Int
deriving BEq, DecidableEq, Inhabited, Repr

structure Record extends Mark where
  label : Nat
  serial : Nat
  mode : Nat
  pos : Nat
  crest : Nat
deriving Inhabited, Repr

def add (a : Mark) (r : Fast.Row) (i : Fast.Info) : Mark :=
  ⟨a.size+1,a.mask ||| i.mask,i.last,a.drift+change r⟩

def mark (xs : Path) := xs.foldl (fun a r => add a r (cell r)) (⟨0,0,0,0⟩ : Mark)

def record (s : String) : Record :=
  let xs := (s.splitOn " ").map (fun x => x.toNat?.getD 0)
  match xs with
  | id::serial::k::pos::peak::path =>
    ⟨mark (path.map fun i => (i/6,i%6+1)),id,serial,k,pos,peak⟩
  | _ => default

def decode (s : String) := ((s.splitOn "\n").map record).toArray

def topOK (c : Record) (xs : Path) :=
  if c.pos = 0 then decide ((c.crest:Int) ≤ c.drift)
  else decide (c.pos ≤ xs.length ∧ (c.crest:Int) ≤ height (xs.take c.pos)) &&
    (List.range c.pos).all (fun i => decide (height (xs.take i) < (c.crest:Int)))

def key (m : Mark) := (m.mask % 2147483647)*5040+m.last

abbrev Book := Std.HashMap Nat (List Nat)

def build (cs : Array Record) : Book :=
  (List.range cs.size).foldl (fun b i =>
    let k := key ((cs[i]?.getD default).toMark)
    b.insert k (i::b.getD k [])) {}

def accepts (cs : Array Record) (endOnly : Bool) (m : Mark) (hist : Path) (i : Nat) :=
  match cs[i]? with
  | none => false
  | some c => decide (c.toMark = m) &&
      (c.mode == 1 || (endOnly && (c.mode == 2 || (c.mode == 3 && topOK c hist.reverse))))

def offered (cs : Array Record) (book : Book) (endOnly : Bool) (m : Mark) (hist : Path) :=
  (book.getD (key m) []).any (accepts cs endOnly m hist)

def cache := ((List.range (5040*6)).map fun i => cell (i/6,i%6+1)).toArray
def get (r : Fast.Row) := cache[r.1*6+(r.2-1)]?.getD (⟨0,0,0,false⟩ : Fast.Info)

abbrev Branch := Nat → Mark → Path → Bool

def step (cs : Array Record) (book : Book) (go : Branch)
    (v : Nat) (a : Mark) (hist : Path) (k : Nat) :=
  let r := (v,k)
  let i := get r
  if a.drift+change r ≤ 0 ∨ a.mask &&& i.mask ≠ 0 then true
  else
    let m := add a r i
    let h := r::hist
    (m.size >= 16 && offered cs book false m h) ||
    ((m.size < 21 || m.drift < 22 || offered cs book true m h) &&
      Fast.all5 (fun j => go (Index.next m.last j) m h))

def all6 (go : Nat → Bool) := go 6 && go 5 && go 4 && go 3 && go 2 && go 1

def walk (cs : Array Record) (book : Book) : Nat → Branch
  | 0 => fun _ _ _ => false
  | n+1 => fun v a hist => all6 (step cs book (walk cs book n) v a hist)

def checked (cs : Array Record) := walk cs (build cs) 140 0 (mark []) []

end Seven.Lead
