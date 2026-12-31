import AStageView

namespace Seven.ACells
open Turbo

def raw (u : Board) (i : Tile.Id) : UInt8 :=
  u.flags.data[i.val]'(by have h : u.flags.data.size=1025:=u.size; omega)

theorem ext {u v : Board} (h : ∀ i, raw u i=raw v i) : u=v := by
  rcases u with ⟨⟨x⟩,sx⟩;rcases v with ⟨⟨y⟩,sy⟩
  change x.size=1025 at sx
  change y.size=1025 at sy
  have e : x=y := by
    apply Array.ext (by omega)
    intro i a b
    exact h ⟨i,by omega⟩
  subst y
  rfl

theorem flag (u : Board) (i : Tile.Id) : u[i.val] = (raw u i != 0) := rfl
theorem raw_set (u : Board) (i j : Tile.Id) (b : Bool) :
    raw (u.set j.val b) i = if j=i then b.toUInt8 else raw u i := by
  have sz : u.flags.data.size=1025 := u.size
  have hj : j.val<u.flags.data.size := by omega
  change (u.flags.data.set j.val (if b then 1 else 0) hj)[i.val]'(by simp [sz]) = _
  rw [Array.getElem_set]
  by_cases e : j=i
  · subst j;cases b <;> simp <;> decide
  · have f : j.val≠i.val := by intro p;exact e (Fin.ext p)
    simp only [f,e,↓reduceIte,raw]

def ids (g : Tile.Tags) := [g.a,g.b,g.c,g.d,g.e,g.f]
def length (k : Nat) := if 5≤k then 6 else k
def slots (g : Tile.Tags) (k : Nat) := (ids g).take (length k)
def fill (u : Board) (v : Bool) (xs : List Tile.Id) :=
  xs.foldl (fun a j => a.set j.val v) u

theorem filled (u : Board) (v : Bool) (xs : List Tile.Id) (i : Tile.Id) :
    raw (fill u v xs) i = if i∈xs then v.toUInt8 else raw u i := by
  induction xs generalizing u with
  | nil => simp [fill]
  | cons j xs ih =>
    change raw (fill (u.set j.val v) v xs) i = _
    rw [ih,raw_set]
    grind

theorem enlist (k : Nat) (hi : k≤6) (v : Bool) :
    change u g k v = fill u v (slots g k) := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem release (k : Nat) (hi : k<6) :
    shrink u g (k+1) = fill u false ((slots g (k+1)).drop (length k)) := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def free (u : Board) (g : Tile.Tags) (k : Nat) := ∀ i∈slots g k,raw u i=0
theorem available (h : k≤allowed u g) : free u g k := by
  have up : k≤6 := by rw [←allow] at h;exact Nat.le_trans h (Tile.allowed_le _ _)
  intro i hi
  suffices u[i.val]=false by simpa [flag] using this
  have hq : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [slots,length,ids] at hi
  all_goals unfold allowed at h;grind

theorem clear (hi : k≤6) (h : k≤allowed u g) :
    change (change u g k true) g k false = u := by
  apply ext;intro i
  rw [enlist k hi,filled,enlist k hi,filled]
  by_cases e : i∈slots g k
  · simp [e,available h i e];decide
  · simp [e]

theorem smaller (g : Tile.Tags) (k : Nat) :
    (slots g (k+1)).take (length k)=slots g k := by
  have h : length k ≤ length (k+1) := by unfold length;grind
  simp [slots,List.take_take,h]

theorem trim (hi : k<6) (h : k+1≤allowed u g) (nd : (ids g).Nodup) :
    shrink (change u g (k+1) true) g (k+1) = change u g k true := by
  let l := slots g (k+1)
  let suffix := l.drop (length k)
  have both : slots g k ++ suffix = l := by
    rw [←smaller]
    exact List.take_append_drop _ _
  have hd : (slots g k ++ suffix).Nodup := by
    rw [both]
    exact (List.take_sublist _ _).nodup nd
  apply ext;intro i
  rw [release k hi,filled,enlist (k+1) (by omega),filled,enlist k (by omega),filled]
  change (if i∈suffix then false.toUInt8 else if i∈l then true.toUInt8 else raw u i) = _
  have fr : i∈l → raw u i=0 := available h i
  rw [←both] at fr ⊢
  simp only [List.nodup_append] at hd
  simp only [List.mem_append] at fr ⊢
  by_cases a : i∈slots g k
  · have b : i∉suffix := fun b => hd.2.2 i a i b rfl
    simp [a,b]
  · by_cases b : i∈suffix
    · simp [a,b,fr (.inr b)];decide
    · simp [a,b]
end Seven.ACells
