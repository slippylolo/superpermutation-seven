import SoloEnds
import SevenPlus.MovePrice
namespace Seven.SoloMulti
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

def Reserve (R : Int) (t : List Row) :=
  ∀ (p : K → Nat) (a : List V) (U M e : Int), 0 ≤ U → M ≤ U → 0 ≤ e → 4*e ≤ U-M →
    MovePrice.Test p a U M e → within a (states t) →
      Payment.full p ≤ Payment.value p (states t)+U*(136-t.length)+M+R*e

private theorem small (ok : Payment.cheapTest p a U M) (vs : Strings)
    (good : ∀ x ∈ vs, Cuts.good x) (one : ∀ x ∈ vs, atMostOne cls a x) :
    Payment.sum (Payment.value p) vs ≤ U*Payment.sum charge vs - (U-M)*(vs.length:Int) := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have := ok x (good x (.head _)) (one x (.head _))
    have := ih (fun y m => good y (.tail _ m)) (fun y m => one y (.tail _ m))
    simp only [Payment.cons,show ((x::xs).length:Int) = (xs.length:Int)+1 by simp,charge,Int.mul_add,Int.mul_one]
    omega

theorem reserve (ctx : Cuts.Early.LossTest.Account q w ks s ell) (pm : ks.Perm (u::vs))
    (few : s ≤ R+4*(vs.length:Int)) (v : Valid t) (eq : states t=u) (nz : t ≠ []) : Reserve R t := by
  have n := v.cost nz
  rw [eq] at n
  have counts := ctx.charges
  change Payment.sum charge ks = _ at counts
  rw [Payment.permSum _ pm,Payment.cons,charge,n] at counts
  have flat : (u::vs).flatten.Perm q.p := by rw [←ctx.cut.flatten]; exact pm.symm.flatten
  obtain ⟨inside,once⟩ := Payment.otherPieces u vs q.p q.distinct flat
  obtain ⟨rest,perm,toll,_⟩ := ctx.other
  change Payment.sum cycleCost rest = s at toll
  have size : cycleCost w-1+s+Payment.sum charge vs = 136-t.length := by omega
  intro p a U M e nn cap err anti test sub
  rw [eq] at sub ⊢
  obtain ⟨full,one⟩ := Payment.rerootBound p _ _ q.tree _ _ (perm.cons q.p)
  have only (x : List V) (m : x ∈ w::rest) : atMostOne cls a x :=
    fun i j ai vi aj vj => one x m i j (inside i (sub i ai)) vi (inside j (sub j aj)) vj
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree _ ctx.mem
  have tip := closing sp sz (by have := ctx.cost;omega) test nn cap (only w (.head _))
  have other := Payment.paySum (Payment.newValue p) cycleCost (U+e) rest (by
    intro w m
    obtain ⟨nd,len⟩ := Payment.cycleInfo _ _ q.tree w (perm.mem_iff.mpr (.tail _ m))
    exact Payment.attachedTest p a w U M e nn cap err test.2.1 test.2.2
      (only w (.tail _ m)) nd len)
  rw [Payment.cons] at full
  rw [toll,Int.add_mul] at other
  have price : Payment.value p q.p = Payment.value p (u::vs).flatten := Payment.permSum _ (flat.symm.map cls)
  rw [price,Payment.valueFlat,Payment.cons] at full
  have sides := small test.2.1 vs (fun x m => ctx.cut.allGood x (pm.mem_iff.mpr (.tail _ m)))
    (fun x m => Payment.restrictOne sub (once x m))
  rw [←size,Int.mul_add,Int.mul_add]
  have fee := Int.mul_le_mul_of_nonneg_left few err
  have reclaim := Int.mul_le_mul_of_nonneg_right anti (show 0 ≤ (vs.length:Int) by omega)
  rw [Int.mul_add,←Int.mul_assoc,Int.mul_comm e 4] at fee
  rw [Int.mul_comm R e]
  omega

theorem Reserve.mirror (h : Reserve R t) (sz : Dense.Sizes t) : Reserve R (Dense.back t) := by
  intro p a U M e nn cap err anti test sub
  rw [Dense.states_back sz,Dense.back_length]
  rw [Dense.states_back sz] at sub
  change within a (flip (states t)) at sub
  have other : within (flip a) (states t) := by
    intro i hi
    have v := sub _ ((hit_flip _ _).mp hi)
    simpa [hit_flip] using v
  have ex : MovePrice.Test (MovePrice.reflected p) (flip a) U M e :=
    MovePrice.transport_flip (test.replace (by simp [hit_flip]))
  have res := h _ _ _ _ _ nn cap err anti ex other
  rw [MovePrice.full_flip,MovePrice.value_flip] at res
  exact res

theorem Reserve.move (h : Reserve R t) (P : Rename.Perm) : Reserve R (permute P t) := by
  intro p a U M e nn cap err anti test sub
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
  have res := h _ _ _ _ _ nn cap err anti ex other
  simpa [Rename.full_map,Rename.value_map] using res
end Seven.SoloMulti
