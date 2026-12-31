import SoloEnds
import SevenPlus.MovePrice
namespace Seven.SoloPeak
open ClassTree Dense Prefix Reflection Cuts.Early.Whole Cuts.Early.Interval

open Cuts
private theorem closing (sp : simple cls w) (sz : 2 ≤ w.length) (np : cycleCost w ≠ 1)
    (ok : MovePrice.Test p a U M eps) (scale : 0 ≤ U) (cap : M ≤ U)
    (one : atMostOne cls a w) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+M := by
  obtain ⟨ss,h⟩ := cyclePartition w sp sz np
  have b := Payment.pieces p a w ss U M cap ok.2.1 one h.nonempty h.perm h.allGood
  have c := h.cost
  change cycleCost w = Payment.sum charge ss + _ + _ at c
  have : 0 ≤ surcharge w := by unfold surcharge; split <;> omega
  have := Int.mul_le_mul_of_nonneg_left (show Payment.sum charge ss ≤ cycleCost w by omega) scale
  simp only [Int.mul_sub,Int.mul_one,Payment.newValue]
  omega

def Reserve (t : List Row) :=
  ∀ (p : K → Nat) (a : List V) (U M e : Int), 0 ≤ U → M ≤ U → 0 ≤ e →
    MovePrice.Test p a U M e → within a (states t) →
      Payment.full p ≤ Payment.value p (states t)+U*(136-t.length)+M+3*e

theorem reserve (ctx : Cuts.Early.LossTest.Account q w ks s ell) (cost : q.cost=137)
    (few : s ≤ 3) (v : Valid t) (eq : states t=q.p) : Reserve t := by
  have nz : t ≠ [] := by intro h;have := q.nonempty; simp [←eq,h,states] at this
  have n := v.cost nz
  rw [eq] at n
  obtain ⟨rest,perm,toll,_⟩ := ctx.other
  change Payment.sum cycleCost rest = s at toll
  rw [Config.cost,Payment.treeCost,n,Payment.permSum _ perm,Payment.cons,toll] at cost
  have size : cycleCost w-1+s = 136-t.length := by omega
  intro p a U M e nn cap err test sub
  rw [eq] at sub ⊢
  obtain ⟨full,one⟩ := Payment.rerootBound p _ _ q.tree _ _ (perm.cons q.p)
  have only (x : List V) (m : x ∈ w::rest) : atMostOne cls a x :=
    fun i j ai vi aj vj => one x m i j (sub i ai) vi (sub j aj) vj
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree _ ctx.mem
  have tip := closing sp sz (by have := ctx.cost;omega) test nn cap (only w (.head _))
  have other := Payment.paySum (Payment.newValue p) cycleCost (U+e) rest (by
    intro w m
    obtain ⟨nd,len⟩ := Payment.cycleInfo _ _ q.tree w (perm.mem_iff.mpr (.tail _ m))
    exact Payment.attachedTest p a w U M e nn cap err test.2.1 test.2.2
      (only w (.tail _ m)) nd len)
  rw [Payment.cons] at full
  rw [toll,Int.add_mul] at other
  rw [←size,Int.mul_add]
  have := Int.mul_le_mul_of_nonneg_left few err
  omega

theorem Reserve.mirror (h : Reserve t) (sz : Dense.Sizes t) : Reserve (Dense.back t) := by
  intro p a U M e nn cap err test sub
  rw [Dense.states_back sz,Dense.back_length]
  rw [Dense.states_back sz] at sub
  change within a (flip (states t)) at sub
  have other : within (flip a) (states t) := by
    intro i hi
    have v := sub _ ((hit_flip _ _).mp hi)
    simpa [hit_flip] using v
  have ex : MovePrice.Test (MovePrice.reflected p) (flip a) U M e :=
    MovePrice.transport_flip (test.replace (by simp [hit_flip]))
  have res := h _ _ _ _ _ nn cap err ex other
  rw [MovePrice.full_flip,MovePrice.value_flip] at res
  exact res

theorem Reserve.move (h : Reserve t) (P : Rename.Perm) : Reserve (permute P t) := by
  intro p a U M e nn cap err test sub
  simp only [permute,Rename.states_map,List.length_map] at sub ⊢
  let z := a.map (Rename.state P.symm)
  have id : z.map (Rename.state P) = a := by simp [z,List.map_map,Function.comp_def]
  have other : within z (states t) := by
    intro i hi
    have back := Rename.hits_map P.symm a _ hi
    have out := sub _ back
    have c := Rename.hits_map P _ _ out
    simpa using c
  have ex : MovePrice.Test (Rename.pull P p) z U M e := by
    refine ⟨?_,?_,?_⟩
    · intro c hc
      apply test.1
      rw [←id,hits,Rename.classes_map]
      exact List.mem_map.mpr ⟨c,hc,rfl⟩
    · intro s good one
      have ten := Rename.one_map P one
      rw [id] at ten
      have := test.2.1 _ ((Rename.good_map P s).mpr good) ten
      simpa [Rename.value_map] using this
    · intro s sm size cost one
      have ten := Rename.one_map P one
      rw [id] at ten
      have := test.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size]) (by simp [cost]) ten
      simpa [Rename.newValue_map] using this
  have res := h _ _ _ _ _ nn cap err ex other
  simpa [Rename.full_map,Rename.value_map] using res
end Seven.SoloPeak
