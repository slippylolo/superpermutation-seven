import ZipFrame
import ReplayDepth
namespace Seven.PositiveBridge.High.Zip
open Slab
attribute [local irreducible] graph Flux.ceiling horizon node
set_option maxRecDepth 4096

def done (js : List Job) := ∀ f ∈ js, f ()=true
theorem flattenOK (ok : done (xs.flatMap f)) (hit : a ∈ (xs : List α)) : done (f a) :=
  fun _ yes => ok _ (List.mem_flatMap.mpr ⟨a,hit,yes⟩)

def follows (go : Go) (next : Frontier) :=
  ∀ v b h n m top p, done (next v b h n m top p) → go v b h n m top p=true

theorem levelOK {go : Go} {next : Frontier} (reach : follows go next)
    (ok : done (level flag (node v k) (Flux.ceiling (n+1) (m+k)) next h n m top k p)) :
    take flag go v k h n m top p=true := by
  simp only [take,level] at ok ⊢
  generalize node v k = r at ok ⊢
  generalize Flux.ceiling (n+1) (m+k) = cap at ok ⊢
  generalize (if flag then min top cap else top) = mx at ok ⊢
  by_cases ov : overlap h r.mark=true
  · simp only [ov,↓reduceIte]
  by_cases out : (flag && decide (mx≤n))=true
  · simp only [ov,out,Bool.false_eq_true,↓reduceIte]
  simp only [Bool.eq_false_iff.mpr ov,Bool.eq_false_iff.mpr out,Bool.false_or,
      Bool.false_eq_true,↓reduceIte] at ok ⊢
  apply List.all_eq_true.mpr
  intro z hit
  have yes := flattenOK ok hit
  exact reach _ _ _ _ _ _ _ yes

theorem branchOK {go : Go} {next : Frontier} (reach : follows go next)
    (ok : done (branch flag offer num den next v b h n m top p)) :
    stop offer v b n m p=true ∧ loop flag go num den v b h n m top p=true := by
  unfold branch at ok
  by_cases pass : stop offer v b n m p = true
  case neg =>
    simp only [Bool.eq_false_iff.mpr pass,Bool.not_false,↓reduceIte] at ok
    have fail := ok (fun _ => false) (List.mem_singleton.mpr rfl)
    cases fail
  simp only [pass,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
  refine ⟨pass,wholeLoop ?_⟩
  intro j lo hi ready enough
  have allowed : ¬ (j=0 ∨ (j=6 ∧ b=false) ∨ den*(m+j)<num*(n+1)) := by
    intro bad
    rcases bad with e|⟨e,no⟩|e
    · omega
    · rw [ready e] at no;cases no
    · omega
  have row := flattenOK ok (List.mem_range.mpr (show j<7 by omega))
  simp only [allowed,↓reduceIte] at row
  exact levelOK reach row

theorem frontOK (k : Nat) : follows (sprint flag bank offer num den i)
    (breadth flag bank offer num den k i) := by
  induction k generalizing i with
  | zero =>
    intro v b h n m top p ok
    rw [breadth,breeze_eq] at ok
    exact ok _ (List.mem_singleton.mpr rfl)
  | succ k ih =>
    intro v b h n m top p ok
    cases i with
    | zero =>
      rw [breadth] at ok
      exact ok _ (List.mem_singleton.mpr rfl)
    | succ i =>
      rw [breadth] at ok
      obtain ⟨pass,more⟩ := branchOK ih ok
      rw [sprint]
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨pass,Bool.or_eq_true_iff.mpr (.inr more)⟩))

theorem splitOK (ok : splitTry flag offer num den depth top = true) :
    attempt flag offer num den depth top = true := by
  apply frontOK (layers depth)
  intro f hit
  exact List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨f,hit,rfl⟩)
end Seven.PositiveBridge.High.Zip
