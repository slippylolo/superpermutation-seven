import SoloPeaks
import SevenPlus.SoleTest
namespace Seven.SoloSwift
open Lead

def jumps := Sole.grid 5 Index.next
def jump := Sole.read jumps Index.next

def step (ps : List Path) (go : Branch) (n v : Nat) (a : Mark) (hist : Path) (k : Nat) :=
  let d := a.drift + change (v,k)
  if d ≤ 0 ∨ d+3*(n:Int)<29 then true
  else
    let r := (v,k)
    let i := get r
    if a.mask &&& i.mask ≠ 0 then true
    else if n=0 then decide ((r::hist).reverse ∈ ps)
    else
      let m := add a r i
      Fast.all5 (fun j => go (jump m.last j) m (r::hist))

def walk (ps : List Path) : Nat → Branch
  | 0 => fun _ _ _ => false
  | n+1 => fun v a hist => all6 (step ps (walk ps n) n v a hist)

theorem stepEq : step = SoloPeak.step := by
  funext ps go n v a h k
  unfold step SoloPeak.step
  rw [show jump = Index.next from Sole.read_eq _ _]
  dsimp only [add]
  by_cases e : a.drift+change (v,k) ≤ 0 ∨ a.drift+change (v,k)+3*(n:Int)<29
  · simp only [←or_assoc,e,true_or,↓reduceIte]
  · simp only [←or_assoc,e,false_or,↓reduceIte]

theorem walkEq (ps : List Path) (n : Nat) : walk ps n = SoloPeak.walk ps n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,SoloPeak.walk,ih,stepEq]
end Seven.SoloSwift
