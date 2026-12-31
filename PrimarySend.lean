import PrimaryGroup
namespace Seven.Forest.Primary

def schedule : List String → Nat → Nat → List (Task Bool)
  | [],lo,hi => [Task.pure (lo==hi)]
  | b::bs,lo,hi =>
    let mid := min hi (lo+192)
    Task.spawn (fun _ => play b lo mid) :: schedule bs mid hi

def send (pages : List String) (lo hi : Nat) :=
  (schedule pages lo hi).all (fun t => t.get)

theorem send_eq (pages : List String) (lo hi : Nat) :
    send pages lo hi=grouped pages lo hi := by
  induction pages generalizing lo with
  | nil =>
    change ((lo == hi) && true) = (lo == hi)
    simp
  | cons b bs ih =>
    change (play b lo (min hi (lo+192)) && send bs (min hi (lo+192)) hi) = _
    rw [ih,grouped]
end Seven.Forest.Primary
