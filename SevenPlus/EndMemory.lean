import SevenPlus.Rows
namespace Beginnings.Short
abbrev Info (r : Row) :=
  { pair : List Word × Word // pair = (claims r, turn r.1 (r.2-1)) }
abbrev Memory := Std.DHashMap Row Info
def basic (r : Row) : Info r := ⟨_,rfl⟩
def make (depth : Nat) : Memory :=
  (orders (min depth 7) fixed.1).foldl (fun m v =>
    (List.range 6).foldl (fun m i => m.insert (v,i+1) (basic (v,i+1))) m) {}
def atRow (m : Memory) (r : Row) : Info r :=
  match m.get? r with
  | some h => h
  | none => basic r

def fit (m : Memory) (s : State) (d : Nat) (r : Row) : Bool :=
  decide (26*(d-1) < s.score + 5*r.2) &&
  (r.2 != 6 || (r.1.take 5).contains (s.last.getD (d-1) 7)) &&
  ((atRow m r).val.1).all (fun c => !s.taken.contains c)

def progress (m : Memory) (s : State) (d : Nat) (r : Row) : State :=
  ⟨(atRow m r).val.2, r.2 == 6, s.score+5*r.2-26*(d-1),
    s.heavy+(d-2), s.taken.insertMany ((atRow m r).val.1)⟩

theorem fit_eq (m : Memory) (s : State) (d : Nat) (r : Row) :
    fit m s d r = fits s d r := by
  simp only [fit,fits,(atRow m r).property]
theorem progress_eq (m : Memory) (s : State) (d : Nat) (r : Row) :
    progress m s d r = advance s d r := by
  simp only [progress,advance,(atRow m r).property]
end Beginnings.Short
