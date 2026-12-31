import DuetSeeds
import PositiveTests
namespace Seven.PositiveBridge

structure Input where
  actions : List Action
  starts : List Nat
  groups : Array Group

def Input.seeds (x : Input) := (x.actions.filter (fun a => !a.2)).map Prod.fst
def Input.cover (x : Input) :=
  safe x.actions && safeSeeds x.seeds && completeStarts x.seeds x.starts &&
    walkStarts (offered x.actions x.groups (build x.groups)) x.starts

theorem noPositiveIfGrouped (x : Input) (cover : x.cover = true)
    (paid : PaidGroups x.groups) (dense : DenseTests) (sparse : SparseTests) :
    Reflection.NoPositive := by
  simp only [Input.cover,Bool.and_eq_true] at cover
  exact noPositive (tinyBySeeds cover.1.1.1 cover.1.1.2 cover.1.2 cover.2 paid) dense sparse

private def pairs : List Nat → Option (List Action)
  | [] => some []
  | a::b::t => if b ≤ 1 then (pairs t).map (List.cons (a,b==1)) else none
  | _ => none

def Input.read? (s : String) : Option Input := do
  let lines := (s.splitOn "\n").filter (· != "")
  let (a::b::rs) := lines | none
  let fields := fun (line : String) => (line.splitOn " ").mapM String.toNat?
  let m::raw ← fields a | none
  let acts ← pairs raw
  let n::starts ← fields b | none
  if m != acts.length || n != starts.length then none else
    let mut groups := #[]
    for r in rs do
      let c::mask::k::ends ← fields r | none
      if k == 0 || k >= ends.length then none
      groups := groups.push (Group.mk c mask (ends.take k) (ends.drop k))
    return ⟨acts,starts,groups⟩

end Seven.PositiveBridge
