import SevenPlus.SprintRules
namespace Seven.Sprint
open WholeGate Quick

theorem info_eq (c : Code) : info c = c.ordinary.get := by unfold info;rw [klass_eq];rfl

theorem pay_mono (c : Code) (v i k : Nat) (le : i ≤ k) :
    (costs c v i).pay ≤ (costs c v k).pay := by
  induction i generalizing k v with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k => exact Nat.add_le_add_left (ih _ k (by omega)) _

theorem limit_high (a v n : Nat) : limit a v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [limit];split <;> omega

theorem limit_low (a v k n : Nat) (le : k ≤ n)
    (h : a &&& (raw v k).mask = 0) : k ≤ limit a v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [limit,original_eq]
    split
    · omega
    · apply ih
      by_cases e : k=n+1
      · rw [e] at h;contradiction
      · omega

theorem read_key (f : Nat → Nat → α) (v k : Nat) (small : k ≤ 6)
    (hi : key v k < (grid f).size) : (grid f)[key v k] = f v k := by
  simp only [grid,Array.getElem_ofFn]
  have e : key v k / 7 = v ∧ key v k % 7 = k := by unfold key;omega
  rw [e.1,e.2]

abbrev run (c : Code) := walk c.unit c.cap (charges c)

def children (c : Code) (n v k u z gas : Nat) :=
  ∀ w ∈ Slab.starts (raw v k).last,
    run c n (address (raw v k).mask w) (Slab.pack (u ||| (raw v k).mask))
      (z+(costs c v k).zeros) (gas+(costs c v k).pay-c.unit) = true

theorem descend (c : Code) (n v k u z gas : Nat) (lo : 1 ≤ k) (hi : k ≤ 6)
    (high : c.unit < gas+(costs c v k).pay)
    (ok : run c (n+1) (key v k) (Slab.pack u) z gas = true) :
    run c n (key v (k-1)) (Slab.pack u) z gas = true ∧
    (z+(costs c v k).zeros ≤ 1 → u &&& (raw v k).mask = 0 →
      gas+(costs c v k).pay-c.unit ≤ c.cap ∧ children c n v k u z gas) := by
  unfold run at ok
  rw [walk] at ok
  split at ok
  next valid =>
    have price : (charges c)[key v k] = costs c v k := read_key _ _ _ hi valid
    simp only [price,ite_eq_right (Nat.not_le.mpr high)] at ok
    split at ok
    next good =>
      have box : graph[key v k] = node v k := read_key _ _ _ hi good
      simp only [box,Bool.and_eq_true] at ok
      have keysub : key v k-1 = key v (k-1) := by unfold key;omega
      refine ⟨by rw [←keysub];exact ok.2,?_⟩
      intro nz fresh
      have h := ok.1
      simp only [node,original_eq,Slab.overlap_false fresh,Bool.false_eq_true,
        ite_false,ite_eq_right (Nat.not_lt.mpr nz),Slab.join_ok] at h
      split at h
      next => cases h
      next b =>
        refine ⟨by omega,?_⟩
        simp only [Bool.and_eq_true] at h
        intro w hw
        simp only [Slab.starts,List.mem_cons,List.mem_nil_iff,or_false] at hw
        rcases hw with e|e|e|e|e <;> rw [e]
        · exact h.1.1.1.1
        · exact h.1.1.1.2
        · exact h.1.1.2
        · exact h.1.2
        · exact h.2
    next => cases ok
  next => cases ok

end Seven.Sprint
