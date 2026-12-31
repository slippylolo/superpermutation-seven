import Pace
namespace Seven.Turbo
open EndNames Tile Tight EndCost
structure Board where
  flags : ByteArray
  size : flags.size=1025

@[always_inline] def Board.flag (x : @& Board) (i : Nat) (h : i<1025) :=
  x.flags.uget (USize.ofNat32 i (by omega)) (by rw [x.size];exact h) != 0

instance : GetElem Board Nat Bool (fun _ i=>i<1025) := ⟨Board.flag⟩

@[always_inline] def Board.set (x : Board) (i : Nat) (a : Bool) (h : i<1025 := by get_elem_tactic) : Board :=
  ⟨x.flags.uset (USize.ofNat32 i (by omega)) (if a then 1 else 0) (by rw [x.size];exact h),by
    rcases x with ⟨⟨ys⟩,sz⟩
    simpa [ByteArray.uset,Array.uset,ByteArray.size] using sz⟩

def Board.ofFn (x : Id → Bool) : Board :=
 ⟨⟨Array.ofFn (fun i=> (x i).toUInt8)⟩,by simp [ByteArray.size]⟩


@[always_inline] def allowed (u : Board) (c : Tags) :=
  if u[c.a.val] then 0 else if u[c.b.val] then 1 else
  if u[c.c.val] then 2 else if u[c.d.val] then 3 else
  if u[c.e.val] || u[c.f.val] then 4 else 6

@[always_inline] def change (u : Board) (c : Tags) (k : Nat) (v : Bool) : Board :=
  if k=0 then u else
  let u := u.set c.a.val v
  if k=1 then u else
  let u := u.set c.b.val v
  if k=2 then u else
  let u := u.set c.c.val v
  if k=3 then u else
  let u := u.set c.d.val v
  if k=4 then u else (u.set c.e.val v).set c.f.val v

@[always_inline] def shrink (u : Board) (c : Tags) (k : Nat) : Board :=
  if k=6 then u else
  if k=5 then (u.set c.e.val false).set c.f.val false else
  if k=4 then u.set c.d.val false else
  if k=3 then u.set c.c.val false else
  if k=2 then u.set c.b.val false else
  u.set c.a.val false


structure Tag16 where
  t : UInt16
  low : t.toNat < 1025
def bake (i : Id) : Tag16 := ⟨i.val.toUInt16, by
  have h := i.isLt
  simp only [Nat.toUInt16,UInt16.toNat_ofNat']
  omega⟩
@[always_inline] def Tag16.index (t : Tag16) : Id := ⟨t.t.toNat,t.low⟩
end Seven.Turbo
