import SevenPlus.PairProof

namespace Seven.Pairs
open ShortHoles

structure Path (a m b : Seq) : Prop where
  nonempty : m ≠ []
  incoming : first m ∈ moves (stop a)
  steps : links (first b) m
  simple : ((hits m).map cid).Nodup
  disjoint : apart (hits (a++b)) (hits m)
  range : envelope m (22-drift a-drift b) 0
  last : drift m ≤ -max (drift a) (drift b)

theorem Path.checked (v : Path a m b) : joins a b = true := by
  unfold joins
  apply List.any_eq_true.mpr
  refine ⟨first m,v.incoming,scan_sound m _ _ _ _ _ _ _ v.nonempty v.steps v.simple ?_ v.range ?_⟩
  · exact fun i hi h => v.disjoint _ ((maskAt ..).mp h) _ hi rfl
  · have := (v.range m [] (by simp)).2.1
    have := v.last
    omega

theorem placed (a b k : Nat) (ha : a ∈ active) (hb : b ∈ active) (hk : k < 5040)
    (order : b ≤ a) (dis : apart (hits (left a)) (hits (right b k))) :
    (⟨a,b,k⟩ : Pair) ∈ eligible active := by
  unfold eligible
  refine List.mem_flatMap.mpr ⟨b,hb, List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,?_⟩⟩
  have item : (a,mask (hits (left a))) ∈ lefts := List.mem_map.mpr ⟨a,ha,rfl⟩
  exact List.mem_filterMap.mpr ⟨_,item,by simp [order,dis.noMeet]⟩

theorem placement_sound (p : Pair) (check : testAll active = true)
    (mem : p ∈ eligible active) (direct : Path (left p.a) m (right p.b p.k))
    (reverse : Path (mirror (right p.b p.k)) n (mirror (left p.a))) :
    p.code ∈ approved := by
  have h := List.all_eq_true.mp check p mem
  unfold testPair at h
  by_cases yes : p.code ∈ okSet
  · simpa [okSet] using yes
  · rw [ite_eq_right yes] at h
    split at h <;> simp [direct.checked,reverse.checked] at h

end Seven.Pairs
