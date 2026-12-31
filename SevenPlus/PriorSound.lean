import SevenPlus.Prior
import SevenPlus.TerminalGuard
namespace Seven.Reflection.Prior
open Prefix
private theorem same (u v : V) : (whole u).Perm (whole v) := by
  apply List.perm_iff_count.mpr
  intro a
  have x := whole_all u a
  have y := whole_all v a
  have z := whole_nd u
  have t := whole_nd v
  grind

private theorem head_code (f : Naming) (v : V) (i : Nat) (hi : i ≤ 6) :
    (code f v).take i = (v.val.take i).map f := by
  simp [code,whole,List.map_take,List.take_append,v.property.1,Nat.sub_eq_zero_of_le hi]

private theorem claims_apart (f : Naming) (inj : Function.Injective f) (r t : Row)
    (h : apart r t) (c : Beginnings.Word) (hc : c ∈ Beginnings.claims (token f t)) :
    c ∉ Beginnings.claims (token f r) := by
  intro hr
  rw [claims_code,List.mem_map] at hc hr
  obtain ⟨a,ha,ea⟩ := hr
  obtain ⟨b,hb,eb⟩ := hc
  exact h (cls b) (List.mem_map.mpr ⟨a,ha,key_sound f inj a b (ea.trans eb.symm)⟩)
    (List.mem_map.mpr ⟨b,hb,rfl⟩)

private theorem symbol (f : Naming) (v : V) (i : Nat) (hi : i < 6) :
    (code f v).getD i 7 = f (v.val.getD i 0) := by
  have h : i < v.val.length := by simpa [v.property.1]
  simp [code,whole,List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem leaving (f : Naming) (v : V) :
    ((code f v).drop 1).take 5 = (v.val.drop 1).map f := by
  simp [code,whole,List.drop_append,v.property.1]

private theorem undo (f : Naming) (r : Row) (sz : sized r) :
    Beginnings.turn (code f (last r)) (7-r.2) = code f r.1 := by
  rw [rotates]
  congr 1
  apply Subtype.ext
  obtain ⟨a,b,c,d,e,g,eq⟩ := sixLetters r.1
  unfold sized at sz
  have h : r.2 = 1 ∨ r.2 = 2 ∨ r.2 = 3 ∨ r.2 = 4 ∨ r.2 = 5 ∨ r.2 = 6 := by omega
  rcases h with h|h|h|h|h|h <;> simp [rotate,last,eq,h,List.rotateLeft]

theorem raw (f : Naming) (r t : Row) (sz : sized r) (lg : legal r t) :
    token f r ∈ Beginnings.Prior.raw (code f t.1) (seam r t) := by
  let x := code f (last r)
  let y := code f t.1
  let d := seam r t
  have ds : d = 2 ∨ d = 3 := lg.1
  have xl : x.length = 7 := by simp [x,code,whole_len]
  have yl : y.length = 7 := by simp [y,code,whole_len]
  let p := x.take d ++ x.drop 6
  have keep : (x.take 6).drop d = y.take (6-d) := by
    rw [head_code _ _ _ (by decide),head_code _ _ _ (by omega),←List.map_drop,
        List.take_of_length_le (by simp [(last r).property.1])]
    exact congrArg (List.map f) ((fits_iff _ _ _).mp (search_ok _ _ _))
  have recX : x.take d ++ y.take (6-d) ++ x.drop 6 = x := by
    rw [←keep,show x.take d = (x.take 6).take d by simp [List.take_take,show d ≤ 6 by omega]]
    simp
  have per : (y.take (6-d) ++ p).Perm x := by
    unfold p
    rw [←List.append_assoc]
    exact (List.Perm.append_right _ List.perm_append_comm).trans (by rw [recX])
  have pp : p.Perm (y.drop (6-d)) := by
    apply (List.perm_append_left_iff (y.take (6-d))).mp
    rw [List.take_append_drop]
    exact per.trans ((same _ _).map f)
  have h : (x.take d).length = d := by simp [xl]; omega
  have join : p.take d ++ y.take (6-d) ++ p.drop d = x := by
    unfold p
    simpa [h] using recX
  change token f r ∈ Beginnings.Prior.raw y d
  apply List.mem_flatMap.mpr
  refine ⟨p,(Beginnings.permutations _ _ _ (by simp [yl]; omega)).mpr pp,?_⟩
  apply List.mem_map.mpr
  refine ⟨r.2,by unfold sized at sz; simp; omega,?_⟩
  rw [join,undo f r sz]
  rfl

theorem ok (f : Naming) (inj : Function.Injective f) (r t : Row) (ts : List Row)
    (lg : legal r t) (ap : ∀ u ∈ t::ts, apart r u) :
    Beginnings.Prior.ok (seam r t) (token f r) (token f t) (ts.map (token f)) = true := by
  obtain ⟨ds,ext,ent⟩ := lg
  unfold Beginnings.Prior.ok
  rw [Guard.final_code]
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,List.contains_iff_mem,List.all_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h : r.2 = 6
    · right
      unfold token
      rw [leaving,symbol _ _ _ (by omega)]
      exact List.mem_map.mpr ⟨_,ext h,rfl⟩
    · exact .inl h
  · by_cases h : t.2 = 6
    · right
      unfold token
      rw [head_code _ _ _ (by decide),symbol _ _ _ (by omega)]
      exact List.mem_map.mpr ⟨_,ent h,rfl⟩
    · exact .inl h
  · intro c hc
    have free : c ∉ ((t::ts).map (token f)).flatMap Beginnings.claims := by
      intro hm
      obtain ⟨v,hv,hit⟩ := List.mem_flatMap.mp hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact claims_apart f inj r u (ap u hu) c hit hc
    simpa using free
end Seven.Reflection.Prior
