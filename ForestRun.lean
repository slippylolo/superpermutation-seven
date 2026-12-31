import SevenPlus.PriceTree

namespace Seven.Forest
open Beginnings Scopes

structure Reader (α : Type) where
  tryAt : α → Nat → Nat → Bool
  hit : α → Nat → List Row → Bool
  next : α → Nat → Nat
  fallback : List Row → Bool

def feed (f : β → Nat → Option Nat) : List β → Nat → Option Nat
  | [],j => some j
  | x::xs,j => match f x j with
    | none => none
    | some k => feed f xs k

variable (d : Reader α) (p : α)

def reached (h : List Row) (size j : Nat) :=
  d.tryAt p j size && d.hit p j h.reverse

def walk : Nat → Tree → List Row → Nat → Nat → Option Nat
  | 0,_,_,_,j => some j
  | _+1,.both,_,_,j => some j
  | _+1,.forbid ..,_,_,j => some j
  | _+1,.whole,h,size,j =>
    if reached d p h size j then some (d.next p j)
    else if d.fallback h.reverse then some j else none
  | n+1,.split _ xs,h,size,j =>
    if reached d p h size j then some (d.next p j)
    else feed (fun e => walk n e.2 (e.1::h) (size+1)) xs j

theorem fed (f : β → Nat → Option Nat) (xs : List β) (j k : Nat)
    (ok : feed f xs j = some k) (m : x ∈ xs) : ∃ i z, f x i=some z := by
  induction xs generalizing j with
  | nil => contradiction
  | cons a as ih =>
    rw [feed] at ok
    cases e : f a j with
    | none => simp [e] at ok
    | some i =>
      rw [e] at ok
      rcases List.mem_cons.mp m with rfl | later
      · exact ⟨j,i,e⟩
      · exact ih i ok later

theorem initial (n : Nat) (t : Tree) (h : List Row)
    (m : a ∈ tasks n t h) : h.reverse.IsPrefix a.rows := by
  induction n generalizing t h with
  | zero => simp [tasks] at m
  | succ n ih =>
    cases t with
    | forbid => simp [tasks] at m
    | whole => simp [tasks] at m; subst a; simp
    | both => simp [tasks] at m; rcases m with rfl|rfl <;> simp
    | split stop xs =>
      rcases List.mem_append.mp m with first | later
      · cases stop <;> simp_all
      obtain ⟨e,_,ma⟩ := List.mem_flatMap.mp later
      have pref : h.reverse.IsPrefix (e.1::h).reverse := by simp
      exact pref.trans (ih _ _ ma)

theorem walked (n : Nat) (t : Tree) (h : List Row) (size j k : Nat)
    (ok : walk d p n t h size j = some k) (m : a ∈ tasks n t h) (whole : a.kind=.whole) :
    ∃ u : List Row, u.IsPrefix a.rows ∧ (d.fallback a.rows=true ∨ ∃ i, d.hit p i u=true) := by
  induction n generalizing t h size j k with
  | zero => simp [tasks] at m
  | succ n ih =>
    by_cases pass : reached d p h size j = true
    · exact ⟨h.reverse,initial _ _ _ m,.inr ⟨j,(Bool.and_eq_true_iff.mp pass).2⟩⟩
    cases t with
    | forbid => simp [tasks] at m
    | both => simp [tasks] at m; rcases m with rfl | rfl <;> contradiction
    | whole =>
      have yes : d.fallback h.reverse=true := by
        apply Classical.byContradiction; intro no
        simp [walk,pass,no] at ok
      simp [tasks] at m; subst a
      exact ⟨h.reverse,by simp,.inl yes⟩
    | split stop xs =>
      simp only [walk,pass] at ok
      rcases List.mem_append.mp m with first | later
      · cases stop <;> simp_all
      obtain ⟨e,mem,ma⟩ := List.mem_flatMap.mp later
      obtain ⟨i,z,hz⟩ := fed _ xs j k ok mem
      exact ih _ _ _ _ _ hz ma

end Seven.Forest
