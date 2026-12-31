import SevenPlus.LossData

namespace Seven.SmallLoss
open ShortHoles
open Micro (Token tokens)

def pivot (x : Word) : Fin 7 :=
  if x.g = 6 then 0 else if x.a = 6 then 1 else if x.b = 6 then 2
  else if x.c = 6 then 3 else if x.d = 6 then 4 else if x.e = 6 then 5 else 6

def center (x : Word) := iter rot (pivot x).val x

private theorem iterations (f : Word → Word) (i j : Nat) (x : Word) :
    iter f (i+j) x = iter f i (iter f j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (f x)

theorem center_ne (h : Apart x y) : center x ≠ center y := by
  intro eq
  let i := (pivot x).val
  let j := (pivot y).val
  have hi : i < 7 := (pivot x).isLt
  have hj : j < 7 := (pivot y).isLt
  change iter rot i x = iter rot j y at eq
  have e := congrArg (iter rot (7-j)) eq
  rw [←iterations,←iterations,show 7-j+j=7 by omega] at e
  change iter rot (7-j+i) x = y at e
  by_cases k : 7-j+i<7
  · exact h ⟨_,k⟩ e
  · rw [show 7-j+i=i-j+7 by omega,iterations] at e
    exact h ⟨i-j,by omega⟩ e

instance : Hashable Word := ⟨fun x => hash
  (x.a+8*(x.b+8*(x.c+8*(x.d+8*(x.e+8*x.f)))))⟩

abbrev Used := Std.HashSet Word
abbrev Search := Word → Nat → Nat → List Token → Used → Bool

def fits (d l m : Nat) := (5*quota d + target d)*l ≤ quota d*m
instance (d l m) : Decidable (fits d l m) := inferInstanceAs (Decidable (_ ≤ _))

def viable (d : Nat) : Nat → Nat → List Step → Prop
  | l, m, [] => m = 5*l + target d
  | l, m, p::ps =>
    fits d (l+1) (m+(p.1.val+1)) ∧ viable d (l+1) (m+(p.1.val+1)) ps

def stop (d : Nat) (x : Word) (l m : Nat) (acc : List Token) :=
  if m ≠ 5*l + target d ∨ x ≠ unit then true else decide (acc.reverse ∈ patterns d)

def grow (d : Nat) (more : Search) (start : Word) (l m : Nat) (acc : List Token) :
    Nat → Nat → Word → Used → Bool
  | 0, _, _, _ => true
  | fuel+1, k, x, used =>
    let c := center x
    if used.contains c then true else
    let u := used.insert c
    (!decide (fits d l (m+k)) || (List.finRange 5).all fun j =>
      more (next x j) l (m+k) ((start,k)::acc) u) &&
    grow d more start l m acc fuel (k+1) (tau x) u

def scan (d : Nat) : Nat → Search
  | 0 => fun x l m acc _ => stop d x l m acc
  | n+1 => fun x l m acc seen =>
    stop d x l m acc && grow d (scan d n) x (l+1) m acc 6 1 x seen

def check (d : Nat) := scan d (quota d) unit 0 0 [] {}

def Fresh (used : Used) (xs : List Word) := ∀ x ∈ xs, center x ∉ used

private theorem insertFresh (valid : (x::ys).Pairwise Apart) (h : Fresh seen (x::ys)) :
    Fresh (seen.insert (center x)) ys := by
  intro y hy mem
  rcases Std.HashSet.mem_insert.mp mem with eq|prev
  · exact center_ne ((List.pairwise_cons.mp valid).1 _ hy) (eq_of_beq eq)
  · exact h _ (List.mem_cons_of_mem _ hy) prev

private theorem reach (i : Nat) (hi : i < fuel) (x : Word) (j : Fin 5)
    (valid : (row i x ++ ys).Pairwise Apart) (fr : Fresh seen (row i x ++ ys))
    (ok : grow d more start l m acc fuel k x seen = true) (rise : fits d l (m+(k+i))) :
    ∃ u, Fresh u ys ∧ more (next (iter tau i x) j) l (m+(k+i)) ((start,k+i)::acc) u = true := by
  induction fuel generalizing i x seen k with
  | zero => omega
  | succ fuel ih =>
    have hx : x ∈ row i x := by cases i <;> simp [row]
    have h : seen.contains (center x) ≠ true := fun e =>
      fr x (List.mem_append_left _ hx) (Std.HashSet.contains_iff_mem.mp e)
    simp only [grow,ite_eq_right h,Bool.and_eq_true] at ok
    cases i with
    | zero =>
      have b := ok.1
      simp only [Nat.add_zero] at rise
      simp [rise] at b
      exact ⟨_,insertFresh valid fr, b j⟩
    | succ i =>
      have ne := insertFresh valid fr
      have nd := (List.pairwise_cons.mp valid).2
      rw [show k+(i+1)=(k+1)+i by omega] at rise ⊢
      exact ih _ (by omega) (tau x) nd ne ok.2 rise

theorem sound (d : Nat) (ps : List Step) (n : Nat) (x : Word)
    (l m : Nat) (acc : List Token) (used : Used)
    (len : ps.length ≤ n) (rise : viable d l m ps) (cl : after x ps = unit)
    (valid : (trace x ps).Pairwise Apart) (fr : Fresh used (trace x ps))
    (ok : scan d n x l m acc used = true) : acc.reverse ++ tokens x ps ∈ patterns d := by
  induction ps generalizing n x l m acc used with
  | nil =>
    have h : stop d x l m acc = true := by
      cases n with
      | zero => exact ok
      | succ n => exact (Bool.and_eq_true_iff.mp ok).1
    change m = 5*l + target d at rise
    change x = unit at cl
    simpa [stop,rise,cl,tokens] using h
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [scan,Bool.and_eq_true] at ok
      have f : fits d (l+1) (m+(1+i.val)) := by rw [Nat.add_comm 1]; exact rise.1
      obtain ⟨u,fresh,pass⟩ := reach i.val i.isLt x j valid fr ok.2 f
      rw [Nat.add_comm 1] at pass
      have tail := (List.pairwise_append.mp valid).2.1
      have ans := ih n _ _ _ _ _ (by simp at len; omega) rise.2 cl tail fresh pass
      simpa [tokens,List.append_assoc] using ans

end Seven.SmallLoss
