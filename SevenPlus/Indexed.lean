import SevenPlus.IndexBridge
import SevenPlus.IndexChecks
namespace Seven.Index

theorem spec (i : Nat) (hi : i < 5040) : Spec i := ofTest i (checked i hi)

theorem vId_lt (v : V) : vId v < 5040 := by
  obtain ⟨i,hi,e⟩ := everyIndexed spec v
  rw [vId,←e,(spec i hi).id]
  exact hi

theorem word_eq (v : V) : word (vId v) = asWord v := by
  obtain ⟨i,hi,e⟩ := everyIndexed spec v
  rw [vId,←e,(spec i hi).id]

theorem vId_inj {u v : V} (eq : vId u = vId v) : u = v := by
  apply asWordInj
  rw [←word_eq,←word_eq,eq]

theorem vId_surj (i : Nat) (hi : i < 5040) : ∃ v, vId v = i := by
  obtain ⟨v,h⟩ := indexedValid i (spec i hi)
  exact ⟨v,by rw [vId,h,(spec i hi).id]⟩

theorem cId_inj {a b : K} (eq : cId a = cId b) : a = b := by
  have h : representative a = representative b := vId_inj eq
  rw [←representative_cls a,←representative_cls b,h]

private theorem toId (v : V) (j : Nat) (hj : j < 5040) (e : word j = asWord v) :
    j = vId v := by
  rw [vId,←e,(spec j hj).id]

theorem cls_eq (v : V) : cls (vId v) = cId (Seven.cls v) := by
  have t := spec _ (vId_lt v)
  apply toId
  · have := t.cb; omega
  · rw [t.co,word_eq,center_word]

theorem cId_lt (a : K) : cId a < 720 := by
  rw [←representative_cls a,←cls_eq]
  exact (spec _ (vId_lt _)).cb

theorem cId_surj (i : Nat) (hi : i < 720) : ∃ k, cId k = i := by
  let xs := catalogue.univ.map cId
  have nd : xs.Nodup := by
    unfold xs
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (cId_inj eq)) catalogue.nodup
  have h : i ∈ xs := by
    apply Classical.byContradiction
    intro hn
    have t : i :: xs ⊆ List.range 720 := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact List.mem_range.mpr hi
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
        exact List.mem_range.mpr (cId_lt k)
    have z := (List.nodup_cons.mpr ⟨hn,nd⟩).length_le_of_subset t
    simp only [xs,List.length_cons,List.length_map,List.length_range,catalogue.size] at z
    omega
  obtain ⟨k,_,e⟩ := List.mem_map.mp h
  exact ⟨k,e⟩

theorem turn_eq (v : V) : turn (vId v) = vId (Prefix.rotate v 1) := by
  have t := spec _ (vId_lt v)
  exact toId _ _ t.tb (by rw [t.toW,word_eq,turn_word])

theorem reverse_eq (v w : V) (h : w.val = v.val.reverse) : reverse (vId v) = vId w := by
  have t := spec _ (vId_lt v)
  exact toId _ _ t.rb (by rw [t.ro,word_eq,reverse_word v w h])

theorem next_word (v w : V) (j : Fin 5) (h : asWord w = ShortHoles.next (asWord v) j) :
    next (vId v) j = vId w := by
  obtain ⟨b,e⟩ := (spec _ (vId_lt v)).steps j
  exact toId _ _ b (by rw [e,word_eq,h])

theorem next_eq (v w : V) (ne : Seven.cls v ≠ Seven.cls w) (d : delta v w = 2) :
    ∃ j < 5, next (vId v) j = vId w := by
  have m := asWord_move v w ne
  rw [d] at m
  obtain ⟨j,h⟩ := (ShortHoles.distance_two _ _ (asWord_nd v)).mp m
  exact ⟨j.val,j.isLt,next_word v w j h⟩
end Seven.Index
