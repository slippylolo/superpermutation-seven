import ACells
import ALane

namespace Seven.ALane
open ARoute Turbo

abbrev Act := Nat → Board → UInt32 → Board
def descend (t : Book) (f : Act) (p : Rates) (s : UInt32) : Nat → Board → Board
 | 0,u => u
 | k+1,u =>
   let y := s+p.get (k+1)
   if y≤t.unit then change u p.cls (k+1) false else
   if y-t.unit>t.cap then u.set 1024 true else
   let z := f (k+1) u (y-t.unit)
   if z[1024] then z else descend t f p s k (shrink z p.cls (k+1))

def launch (t : Book) (f : Act) (p : Rates) (s : UInt32) (u : Board) (k : Nat) :=
  descend t f p s k (change u p.cls k true)

def agrees (u a b : Board) := ok a → a=u ∧ b=u
def Ready (t : Book) (f g : Act) (p : Rates) (u : Board) :=
  ∀ k, 1≤k → k≤6 → ∀ s, s≤t.cap →
  let v := change u p.cls k true
  agrees v (f k v s) (g k v s)
def Increases (s : UInt32) (p : Rates) := ∀ j k, j≤k → k≤6 → s+p.get j ≤ s+p.get k

theorem low (lo : s+p.get k≤t.unit) (up : k≤6) (fr : k≤allowed u p.cls) :
    launch t f p s u k = u := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [launch,descend,ite_eq_left lo,ACells.clear up fr]

theorem skipped (mono : Increases s p) (lo : s+p.get k≤t.unit) (up : k≤6)
    (fr : j≤allowed u p.cls) (le : j≤k) : launch t f p s u j=u := by
  have e := mono j k le up
  exact low (by simp only [UInt32.le_iff_toNat_le] at lo e ⊢;omega) (by omega) fr

theorem launch_ok (ready : Ready t f g p u) (nd : (ACells.ids p.cls).Nodup)
    (mono : Increases s p) (up : k≤6) (fr : k≤allowed u p.cls) (yes : ok (launch t f p s u k)) :
    launch t f p s u k=u ∧ ∀ j≤k, launch t g p s u j=u := by
  induction k with
  | zero => refine ⟨rfl,?_⟩;intro j h; have : j=0 := by omega
            subst j;rfl
  | succ k ih =>
    by_cases lo : s+p.get (k+1)≤t.unit
    · refine ⟨low lo up fr,?_⟩
      intro j h;exact skipped mono lo up (by omega) h
    let v := change u p.cls (k+1) true
    let y := s+p.get (k+1)-t.unit
    have small : ¬y>t.cap := by
      intro h
      rw [launch,descend,ite_eq_right lo,ite_eq_left h] at yes
      exact bad _ yes
    have bound : y≤t.cap := by simpa using small
    have exp (h : Act) : launch t h p s u (k+1) =
        if (h (k+1) v y)[1024] then h (k+1) v y
        else descend t h p s k (shrink (h (k+1) v y) p.cls (k+1)) := by
      rw [launch,descend,ite_eq_right lo,ite_eq_right small]
    have child : ok (f (k+1) v y) := by
      cases hh : (f (k+1) v y)[1024]
      · exact hh
      · simp [exp,hh,ok] at yes
    obtain ⟨a,b⟩ := ready (k+1) (by omega) up y bound child
    change f (k+1) v y=v at a
    change g (k+1) v y=v at b
    have v0 : v[1024]=false := by rw [←a];exact child
    have back (h : Act) (same : h (k+1) v y=v) :
        launch t h p s u (k+1) = launch t h p s u k := by
      rw [exp,same,ite_eq_right (by simp [v0])]
      unfold v
      rw [ACells.trim (by omega) fr nd]
      rfl
    rw [back f a] at yes ⊢
    obtain ⟨af,bf⟩ := ih (by omega) (by omega) yes
    refine ⟨af,?_⟩
    intro j h
    by_cases eq : j=k+1
    · rw [eq,back g b];exact bf k (by omega)
    · exact bf j (by omega)

end Seven.ALane
