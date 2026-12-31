import PathRearPeel
namespace Seven.Rear
open Sprint WholeGate Slab LongScan SwiftArms
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Ready (f : Engine) (v u : Nat) (gap x : Int) (n : Nat) :=
  ∀ j < 5, let w := Index.next v j
    ∃ k ≤ 6, Seen f (key w k) (pack u) gap x n ∧
      (∀ i ≤ 6, u &&& (raw w i).mask = 0 → i ≤ k)

theorem listed (j : Nat) (hj : j<5) :
    address (raw v i).mask (Index.next (raw v i).last j) ∈ exits (node v i) := by
  simp only [exits,node,original_eq,Quick.targets_eq,Quick.five,List.mem_cons,List.mem_nil_iff,or_false]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))

theorem onward (cv : contains (raw v i).mask u)
    (kids : ∀ j ∈ exits (node v i), Seen f j (pack u) gap x n) :
    Ready f (raw v i).last u gap x n := by
  intro j hj
  exact ⟨_,limit_high ..,kids _ (listed j hj),fun _ le free => limit_low _ _ _ _ le (cv _ free)⟩

theorem fetch (f : Nat → Nat → Int) (le : k ≤ 6) (hi : key v k<35280) :
    value (grid f) (key v k) = f v k := by
  have eq : (grid f).size = 35280 := by simp [grid]
  unfold value
  rw [dite_eq_left (by omega),read_key f _ _ le]

theorem rawParts (c : Code) (v i : Nat) :
    ((table c true).get v i).mask = (raw v i).mask ∧
    ((table c true).get v i).last = (raw v i).last := by
  unfold raw backwardClasses
  rw [cache_eq]
  exact ⟨rfl,rfl⟩

theorem tollAt (c : Code) (k : Nat) (pos : 0<k) (le : k ≤ 6)
    (hi : key v k < 35280) (free : c.mask &&& (raw v k).mask=0) :
    value (tolls c) (key v k) = (((table c true).get v k).pay:Int)-c.unit := by
  unfold tolls
  rw [fetch _ le hi]
  simp only [(rawParts c v k).1,free,ne_eq,not_true_eq_false,or_false,
    show k≠0 by omega,↓reduceIte]

theorem select (h : Good f m) (ok : Seen f (key v k) (pack u) gap x n)
    (lo : 1 ≤ i) (ik : i ≤ k) (le : k ≤ 6) (bound : gap ≤ m)
    (rise : -2856 ≤ x+(4*(i:Int)-21)) (fall : x+(4*(i:Int)-21) ≤ 0) (dis : u &&& (raw v i).mask=0)
    (costs : -f.u ≤ value f.fees (key v i)) :
    After f (node v i) (pack (u ||| (raw v i).mask)) (gap-value f.fees (key v i))
      (x+(4*(i:Int)-21)) (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hi : key v (k+1) < graph.size := by rw [graphSize]; exact ok.1
    have rem : key v (k+1)%7=k+1 := by unfold key;omega
    obtain ⟨prev,down⟩ := peel h hi (by omega) ok bound (by rw [rem];omega)
    by_cases e : i=k+1
    · subst i
      have eq : graph[key v (k+1)] = node v (k+1) := read_key _ _ _ le hi
      rw [eq,rem] at down
      have mark : (node v (k+1)).mark = pack (raw v (k+1)).mask := by simp only [node,original_eq]
      rw [mark,Slab.join_ok] at down
      exact down fall costs (Slab.overlap_false dis)
    · have sub : key v (k+1)-1=key v k := by unfold key;omega
      rw [sub] at prev
      exact ih prev (by omega) (by omega)
end Seven.Rear
