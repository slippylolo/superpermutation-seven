import SevenPlus.MicroCheck

namespace Seven.Tiny
open ShortHoles
open Micro (Token tokens)

def prototype : List Token :=
  [(⟨0,1,2,3,4,5,6⟩,6),
   (⟨1,2,3,4,0,5,6⟩,6),
   (⟨2,3,4,0,1,5,6⟩,6),
   (⟨3,4,0,1,2,5,6⟩,4),
   (⟨5,3,4,0,2,1,6⟩,6),
   (⟨3,4,0,2,5,1,6⟩,6),
   (⟨4,0,2,5,3,1,6⟩,6),
   (⟨0,2,5,3,4,1,6⟩,4),
   (⟨1,0,2,5,4,3,6⟩,6),
   (⟨0,2,5,4,1,3,6⟩,6),
   (⟨2,5,4,1,0,3,6⟩,6),
   (⟨5,4,1,0,2,3,6⟩,4),
   (⟨3,5,4,1,2,0,6⟩,6),
   (⟨5,4,1,2,3,0,6⟩,6),
   (⟨4,1,2,3,5,0,6⟩,6),
   (⟨1,2,3,5,4,0,6⟩,4)]
private theorem iter_mem_row (k n : Nat) (x : Word) (hk : k ≤ n) :
    iter tau k x ∈ row n x := by
  induction n generalizing x k with
  | zero => have : k = 0 := by omega
            simp [this, row, iter]
  | succ n ih =>
    cases k with
    | zero => simp [row,iter]
    | succ k => exact List.mem_cons_of_mem _ (ih k (tau x) (by omega))

private theorem safe_limit (i : Fin 6) (x : Word) (seen : List Word) (tag : Nat)
    (hf : ∀ z ∈ seen, ∀ y ∈ row i.val x, Apart z y) : i.val < limit tag x seen := by
  unfold limit
  split
  · exact i.isLt
  dsimp only
  split
  · exact i.isLt
  · rename_i z hz
    split
    · rename_i eq
      apply Classical.byContradiction
      intro h
      have hm := iter_mem_row ((tag-1)%6) i.val x (by omega)
      exact hf z (List.mem_of_getElem? hz) _ hm ⟨_,Nat.mod_lt _ (by decide)⟩ eq
    · exact i.isLt

def viable : Nat → Nat → List Step → Prop
  | l, m, [] => 5*l+7 ≤ m
  | l, m, p::ps =>
    107*(l+1) ≤ 20*(m+(p.1.val+1)) ∧ viable (l+1) (m+(p.1.val+1)) ps

structure State where
  x : Word
  level : Nat
  size : Nat
  seen : List Word
  acc : List Token

def replay : List Step → State
  | [] => ⟨unit,0,0,[],[]⟩
  | p::hs =>
    let s := replay hs
    let k := p.1.val+1
    ⟨advance s.x p, s.level+1, s.size+k, row p.1.val s.x ++ s.seen, (s.x,k)::s.acc⟩

def Covered (fuel : Nat) (hs : List Step) : Prop :=
  let s := replay hs
  ∀ ps : List Step, ps.length ≤ fuel → viable s.level s.size ps → after s.x ps = unit →
    (trace s.x ps).Pairwise Apart →
    (∀ z ∈ s.seen, ∀ y ∈ trace s.x ps, Apart z y) →
    s.acc.reverse ++ tokens s.x ps = prototype

inductive Witness where
  | leaf (tag : Nat)
  | node (tag : Nat) (children : List Witness)
  | done (fuel : Nat) (hs : List Step) (proof : Covered fuel hs)

def Witness.code : Witness → Nat
  | .leaf t | .node t _ => t
  | .done .. => 0

def Witness.child : Witness → Nat → Witness
  | .node _ xs, i => xs[i]?.getD (.leaf 0)
  | _, _ => .leaf 0

def cached (fuel : Nat) (hs : List Step) : Witness → Bool
  | .done n ys _ => decide (n=fuel ∧ ys=hs)
  | _ => false

theorem cached_ok (h : cached fuel hs c = true) : Covered fuel hs := by
  cases c with
  | done n ys p =>
    have := of_decide_eq_true h
    obtain ⟨rfl,rfl⟩ := this
    exact p
  | leaf => simp [cached] at h
  | node => simp [cached] at h

def stop (s : State) :=
  if s.size < 5*s.level+7 ∨ s.x ≠ unit then true else decide (s.acc.reverse = prototype)

private theorem stopping (s : State) (ok : stop s = true)
    (rise : viable s.level s.size []) (close : after s.x [] = unit) :
    s.acc.reverse ++ tokens s.x [] = prototype := by
  change s.x = unit at close
  change 5*s.level+7 ≤ s.size at rise
  simpa [stop,show ¬s.size < 5*s.level+7 by omega,close,tokens] using ok

def test : Nat → List Step → Witness → Bool
  | 0, hs, _ => stop (replay hs)
  | n+1, hs, c =>
    cached (n+1) hs c ||
    let s := replay hs
    stop s &&
    let t := limit c.code s.x s.seen
    if t = 0 ∨ 20*(s.size+t) < 107*(s.level+1) then true else
    (List.finRange 6).all fun i =>
      let k := i.val+1
      if t < k ∨ 20*(s.size+k) < 107*(s.level+1) then true else
      (List.finRange 5).all fun j =>
        test n ((i,j)::hs) (c.child (((if c.code=0 then 6 else (c.code-1)%6)-k)*5+j.val))

theorem sound (n : Nat) (hs : List Step) (c : Witness) (ok : test n hs c = true) :
    Covered n hs := by
  induction n generalizing hs c with
  | zero =>
    intro ps len viable close _ _
    have : ps=[] := List.length_eq_zero_iff.mp (by omega)
    subst ps
    exact stopping _ ok viable close
  | succ n ih =>
    rw [test,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · exact cached_ok ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨done,run⟩ := ok
    intro ps len rise close valid fresh
    cases ps with
    | nil => exact stopping _ done rise close
    | cons p ps =>
      obtain ⟨i,j⟩ := p
      let s := replay hs
      simp only [trace,List.pairwise_append] at valid
      have hl := safe_limit i s.x s.seen c.code (fun z hz y hy =>
        fresh z hz y (List.mem_append_left _ hy))
      have tf : ∀ z ∈ row i.val s.x ++ s.seen, ∀ y ∈ trace (advance s.x (i,j)) ps, Apart z y := by
        intro z hz y hy
        rcases List.mem_append.mp hz with h | h
        · exact valid.2.2 z h y hy
        · exact fresh z h y (List.mem_append_right _ hy)
      have a : 107*(s.level+1) ≤ 20*(s.size+(i.val+1)) := rise.1
      have h1 : ¬ (limit c.code s.x s.seen=0 ∨ 20*(s.size+limit c.code s.x s.seen)<107*(s.level+1)) := by omega
      have h2 : ¬ (limit c.code s.x s.seen<i.val+1 ∨ 20*(s.size+(i.val+1))<107*(s.level+1)) := by omega
      unfold s at h1 h2
      simp only [ite_eq_right h1] at run
      have hi := List.all_eq_true.mp run i (List.mem_finRange i)
      simp only [ite_eq_right h2] at hi
      have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
      have := ih _ _ hj ps (by simp only [List.length_cons] at len; omega)
        rise.2 close valid.2.1 tf
      simpa [tokens,replay,List.append_assoc] using this

end Seven.Tiny
