import SevenPlus.RowInfo
namespace Seven.Dense
open Prefix ClassTree

private theorem first_in (r : Row) (h : sized r) : r.1 ∈ visits r :=
  List.mem_map.mpr ⟨0,List.mem_range.mpr h.1,rotate_zero _⟩
private theorem last_in (r : Row) (h : sized r) : last r ∈ visits r :=
  List.mem_map.mpr ⟨r.2-1,List.mem_range.mpr (by have := h.1; omega),rfl⟩

namespace Encoding
variable (e : Encoding) (c p : Nat → Nat) (u m : Nat)

theorem valid (rs : List Row) (h : Valid rs)
    (nd : ((states rs).map (e.tag c p)).Nodup) :
    Fast.valid (Fast.table u m c p) (rs.map e.lift) := by
  rw [states,List.map_flatMap] at nd
  obtain ⟨localND,apart⟩ := List.pairwise_flatMap.mp nd
  refine ⟨?_, List.pairwise_map.mpr ?_, ?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    have size := h.sizes r hr
    refine ⟨e.small _,size.1,size.2,?_,fun k hk _ => monotone c p _ _ _ hk⟩
    exact (e.accurate c p r.1 r.2 size.2).2.2.2 (localND r hr)
  · apply List.Pairwise.imp_of_mem _ apart
    intro r t hr ht dis
    apply Fast.noMeet
    intro i hi hj
    exact dis i (((e.accurate c p _ _ (h.sizes r hr).2).1 i).mp hi)
      i (((e.accurate c p _ _ (h.sizes t ht).2).1 i).mp hj) rfl
  · intro l a b z eq
    obtain ⟨l',rest,split,_,he⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨r,tail,rfl,rfl,he'⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨t,z',rfl,rfl,_⟩ := List.map_eq_cons_iff.mp he'
    have hr := h.sizes r (by simp [split])
    have ht := h.sizes t (by simp [split])
    have simple := h.simple
    simp only [split,ClassTree.simple,states,List.flatMap_append,List.flatMap_cons,
      List.map_append,List.nodup_append] at simple
    have ne := simple.2.1.2.2 _ (List.mem_map.mpr ⟨_,last_in r hr,rfl⟩)
      _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,first_in t ht,rfl⟩))
    change ∃ i, i < 5 ∧ Index.next (Fast.reference c p (e.vid r.1) r.2).last i = e.vid t.1
    rw [(e.accurate c p _ _ hr.2).2.2.1 hr.1]
    exact e.edges _ _ ne (h.edges _ _ _ _ split)

theorem fresh (rs : List Row) (h : Sizes rs)
    (avoid : 720 ∉ (states rs).map (e.tag c p)) :
    ∀ a ∈ rs.map e.lift, Fast.bit 720 &&& (Fast.info (Fast.table u m c p) a).mask = 0 := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  apply Fast.freshBit
  intro eq
  apply avoid
  rw [states,List.map_flatMap]
  exact List.mem_flatMap.mpr ⟨r,hr,((e.accurate c p r.1 _ (h _ hr).2).1 _).mp eq⟩

theorem payments (rs : List Row) (h : Sizes rs) :
    Fast.payments (Fast.table u m c p) (rs.map e.lift) = ((states rs).map (e.pay c p)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have a := (e.accurate c p r.1 _ (h r (.head _)).2).2.1
    have b := ih (fun t ht => h t (.tail _ ht))
    simpa [Fast.payments,states,List.sum_append,Fast.info,Fast.table,lift] using (congr (congrArg Nat.add a) b)
end Encoding
end Seven.Dense
