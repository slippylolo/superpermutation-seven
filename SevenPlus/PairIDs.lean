import SevenPlus.PairSearch

namespace Seven.Pairs

def decode (i : Nat) : Pair := ⟨i/1000000, i/10000%100, i%10000⟩

theorem decode_code (x : Pair) (hb : x.b < 100) (hk : x.k < 10000) :
    decode x.code = x := by
  cases x
  simp only [Pair.code,decode,Pair.mk.injEq] at *
  omega

theorem tips_size : tips.length = 84 := by rw [tips,List.length_map];decide +kernel

theorem active_size (h : b ∈ active) : 1 ≤ b ∧ b ≤ 84 := by
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  have := List.mem_range.mp hn
  rw [tips_size] at this
  omega

private theorem inner_bounds (s t a b k : Nat) (b1 : 1 ≤ b) (a1 : a ≤ 84) (km : k < 5040)
    (h : (if b ≤ a ∧ s &&& t = 0 then some (⟨a,b,k⟩ : Pair) else none) = some x) :
    1 ≤ x.b ∧ x.b ≤ x.a ∧ x.a ≤ 84 ∧ x.k < 5040 := by
  split at h
  next yes => cases Option.some.inj h; exact ⟨b1,yes.1,a1,km⟩
  next => contradiction

theorem eligible_bounds (h : x ∈ eligible active) :
    1 ≤ x.b ∧ x.b ≤ x.a ∧ x.a ≤ 84 ∧ x.k < 5040 := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,h⟩ := List.mem_filterMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
  exact inner_bounds (mask (hits (left a))) (mask (hits (right b k))) a b k
    (active_size hb).1 (active_size ha).2 (List.mem_range.mp hk) h

theorem decode_eligible (h : x ∈ eligible active) : decode x.code = x := by
  have := eligible_bounds h
  exact decode_code x (by omega) (by omega)

end Seven.Pairs
