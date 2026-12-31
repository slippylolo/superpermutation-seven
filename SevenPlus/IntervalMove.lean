import SevenPlus.IntervalTests
namespace Seven.Cuts.Early.Interval
open Prefix ClassTree

abbrev permute (P : Rename.Perm) (rs : List Row) := rs.map (Rename.row P)

theorem Prices.rename (P : Rename.Perm) (h : Prices p (a.map (Rename.state P)) U M) :
    Prices (Rename.pull P p) a U M := by
  obtain ⟨scale,limit,h⟩ := h
  refine ⟨scale,limit,?_,?_,?_⟩
  · intro c hc
    apply h.1
    unfold hits
    rw [Rename.classes_map]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · intro s good one
    have := h.2.1 _ ((Rename.good_map P s).mpr good) (Rename.one_map P one)
    simpa [Rename.value_map] using this
  · intro s sm size cost one
    have := h.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size])
      (by simp [cost]) (Rename.one_map P one)
    simpa [Rename.newValue_map] using this

theorem armsRename (P : Rename.Perm)
    (h : armsPass k (permute P b) (permute P a) (permute P e)) : armsPass k b a e := by
  obtain ⟨p,U,M,ok,s⟩ := h
  rw [Rename.states_map] at ok
  refine ⟨Rename.pull P p,U,M,ok.rename P,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

theorem bridgeRename (P : Rename.Perm)
    (h : bridgePass k (permute P l) (permute P m) (permute P r)) : bridgePass k l m r := by
  obtain ⟨p,U,M,ok,s⟩ := h
  rw [Rename.states_map,Rename.states_map,←List.map_append] at ok
  refine ⟨Rename.pull P p,U,M,ok.rename P,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

theorem bridgeFlip (vl : Dense.Sizes l) (vm : Dense.Sizes m) (vr : Dense.Sizes r)
    (h : bridgePass k (Dense.back r) (Dense.back m) (Dense.back l)) : bridgePass k l m r := by
  obtain ⟨p,U,M,ok,s⟩ := h
  rw [Dense.states_back vl,Dense.states_back vr] at ok
  have fixed : MovePrice.Test p (Reflection.flip (states l ++ states r)) U M 0 := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact ok.test
  refine ⟨MovePrice.reflected p,U,M,⟨ok.scale,ok.limit,MovePrice.transport_flip fixed⟩,?_⟩
  rw [surplus,MovePrice.value_flip,target,MovePrice.full_flip]
  rw [surplus,Dense.states_back vm,Dense.back_length,Dense.back_length,Dense.back_length,
      Nat.add_comm r.length] at s
  exact s
end Seven.Cuts.Early.Interval
