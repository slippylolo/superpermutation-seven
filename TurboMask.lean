import TurboBoard
import BriskProof

namespace Seven.Turbo

theorem rebake (i : Tile.Id) : (bake i).index = i := by
  apply Fin.ext
  have h := i.isLt
  simp only [bake,Tag16.index,Nat.toUInt16,UInt16.toNat_ofNat']
  omega

def shadow (u : Board) : Tile.Board := Vector.ofFn (fun i=>u[i.val])
theorem look (u : Board) (i : Nat) (h : i<1025) : (shadow u)[i] = u[i] := by simp [shadow]
theorem byte (u : Board) (i : Nat) (h : i<1025) : u[i] =
     (u.flags.data[i]'(by have sz : u.flags.data.size=1025:=u.size;omega) != 0) := rfl
theorem initial (u : Tile.Board) : shadow (Board.ofFn (fun i=>u[i.val])) = u := by
  ext i hi
  rw [look,byte]
  simp [Board.ofFn]
  cases u[i] <;> decide
theorem mark (u : Board) (i : Nat) (b : Bool) (h : i<1025) :
  shadow (u.set i b h) = (shadow u).set i b h := by
  ext j hj
  rw [look,Vector.getElem_set]
  have us : u.flags.data.size = 1025 := u.size
  have ih : i < u.flags.data.size := by omega
  have jh : j < (u.flags.data.set i (if b then 1 else 0) ih).size := by simpa [us] using hj
  change ((u.flags.data.set i (if b then 1 else 0) ih)[j] != 0) = _
  rw [Array.getElem_set]
  by_cases e : i=j
  · subst j; cases b <;> simp
  · simp only [e,↓reduceIte,look]
    rfl
theorem allow (u : Board) (c : Tile.Tags) : Tile.allowed (shadow u) c = allowed u c := by
  simp only [Tile.allowed,allowed,look]
theorem mutate (u : Board) (c : Tile.Tags) (b : Bool) (k : Nat) :
    shadow (change u c k b) = Tile.change (shadow u) c k b := by
  simp only [change,Tile.change,apply_ite shadow,mark]
theorem retreat (u : Board) (c : Tile.Tags) (k : Nat) :
    shadow (shrink u c k) = Tile.shrink (shadow u) c k := by
  simp only [shrink,Tile.shrink,apply_ite shadow,mark]
end Seven.Turbo
