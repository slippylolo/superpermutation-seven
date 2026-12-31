import SevenPlus.PairSearch
namespace Seven.Pairs
open ShortHoles

@[simp] theorem bitAt (w : Word) (i : Nat) : (bit w).testBit i = decide (cid w = i) := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem foldBit (ws : List Word) (used i : Nat) :
    (ws.foldl insert used).testBit i = true ↔
      used.testBit i = true ∨ i ∈ ws.map cid := by
  induction ws generalizing used with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons,ih]
    simp only [insert,Nat.testBit_or,bitAt,Bool.or_eq_true,decide_eq_true_eq,
      List.map_cons,List.mem_cons]
    grind

theorem maskAt (ws : List Word) (i : Nat) :
    (mask ws).testBit i = true ↔ i ∈ ws.map cid := by
  simp [mask,foldBit]

def apart (a b : List Word) := ∀ i ∈ a.map cid, ∀ j ∈ b.map cid, i ≠ j
def fresh (s : Nat) (xs : List Word) := ∀ i ∈ xs.map cid, s.testBit i ≠ true

theorem apart.noMeet (h : apart a b) : mask a &&& mask b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases e : (mask a).testBit i
  · rfl
  · cases f : (mask b).testBit i
    · rfl
    · exact False.elim (h i ((maskAt _ _).mp e) i ((maskAt _ _).mp f) rfl)

theorem fresh.split (h : fresh s (u++v)) (nd : ((u++v).map cid).Nodup) :
    fresh s u ∧ fresh (u.foldl insert s) v := by
  rw [List.map_append,List.nodup_append] at nd
  constructor
  · intro i hi;apply h;rw [List.map_append];exact List.mem_append_left _ hi
  · intro i hi yes
    rcases (foldBit ..).mp yes with q|q
    · exact h i (by rw [List.map_append];exact List.mem_append_right _ hi) q
    · exact nd.2.2 _ q _ hi rfl

theorem widthPossible (n f j : Nat) (w : Word) (s : Nat) (bound : n < f)
    (h : fresh s (row n w)) (nd : ((row n w).map cid).Nodup) :
    (⟨j+n+1,iter tau n w,(row n w).foldl insert s⟩ : Pick) ∈ options f j w s := by
  induction n generalizing f j w s with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      have no := h (cid w) (by simp [row])
      simp [options,no,iter,row]
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      have no := h (cid w) (by simp [row])
      have sub := fresh.split (u:=[w]) (v:=row n (tau w)) h nd
      have ok := (List.nodup_cons.mp nd).2
      have hit := ih f (j+1) (tau w) (insert s w) (by omega) sub.2 ok
      rw [options,ite_eq_right no]
      apply List.mem_cons_of_mem
      simpa [row,iter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit

end Seven.Pairs
