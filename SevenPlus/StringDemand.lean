import SevenPlus.WholePrice
import SevenPlus.MovePrice
import SevenPlus.BridgeParts
import SevenPlus.Stopping
namespace Seven.Cuts.Early.Interval
open Whole ClassTree

structure Prices (p : K → Nat) (a : List V) (U M : Int) : Prop where
  scale : 0 ≤ U
  limit : M ≤ U
  test : MovePrice.Test p a U M 0

def target (p : K → Nat) (U M : Int) (k R : Nat) :=
  Payment.full p + U*((R:Int)-136) + ((k:Int)-1)*(U-M)

private theorem totalCharge (ss : Strings) :
    total charge ss = total openCost ss + ss.length := by
  induction ss with
  | nil => rfl
  | cons x xs ih => simp only [total_cons,List.length_cons,charge]; omega

private theorem payStrings (ss : Strings) (p : K → Nat) (U M : Int)
    (ok : ∀ u ∈ ss, Payment.value p u ≤ U*openCost u + M) :
    total (Payment.value p) ss ≤ U * total openCost ss + (ss.length:Int)*M := by
  induction ss with
  | nil => simp [total]
  | cons x xs ih =>
    have a := ok x (.head _)
    have b := ih (fun v m => ok v (.tail _ m))
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.mul_add,Int.add_mul]
    omega

theorem demand (q : Config) (h : Ledger q.p q.ws ks ss ps ac)
    (low : discounted q.p q.ws ≤ 136) (mem : u ∈ ks++ss)
    (count : k ≤ (ks++ss).length) (sub : within a u) (ok : Prices p a U M) :
    target p U M k 0 ≤ Payment.value p u - U*openCost u := by
  obtain ⟨rest,re,one⟩ := singleSelect q h mem
  have each : ∀ s ∈ rest++ps, atMostOne cls a s := by
    intro s m i j hi si hj sj
    have only := one s m
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
    exact only i j (sub _ hi) si (sub _ hj) sj
  have easy := payStrings rest p U M (fun v m => ok.test.2.1 v
    (h.allGood _ (re.mem_iff.mpr (List.mem_append_right _ m)))
    (each _ (List.mem_append_left _ m)))
  have passive := Payment.paySum (Payment.newValue p) cycleCost U ps (by
    intro w m
    have mw := h.cycles.perm.1.mem_iff.mp (List.mem_append_left _ m)
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w mw
    simpa using Payment.attachedTest p a w U M 0 ok.scale ok.limit (by decide)
      ok.test.2.1 ok.test.2.2 (each _ (List.mem_append_right _ m)) sp sz)
  change total (Payment.newValue p) ps ≤ U * total cycleCost ps at passive
  have full := totalValue q h p
  have e := Payment.permSum (Payment.value p) re
  change total (Payment.value p) (ks++ss) = total (Payment.value p) (u::rest) at e
  rw [e,total_cons] at full
  have len := re.length_eq
  change (ks++ss).length = rest.length+1 at len
  have charges := h.charges
  have costs := Payment.permSum openCost re
  change total openCost (ks++ss) = total openCost (u::rest) at costs
  rw [totalCharge,costs,total_cons] at charges
  have cap := Int.mul_le_mul_of_nonneg_left
    (show openCost u + total openCost rest + (rest.length:Int) + total cycleCost ps ≤ 136 by omega)
    ok.scale
  have limit := ok.limit
  have n := Int.mul_le_mul_of_nonneg_right
    (show (k:Int)-1 ≤ rest.length by omega) (show 0 ≤ U-M by omega)
  rw [Int.mul_sub (rest.length:Int),Int.mul_comm (rest.length:Int) U] at n
  simp only [Int.mul_add] at cap
  unfold target
  omega

open Prefix Dense Reflection
def surplus (p : K → Nat) (U : Int) (rows : List Row) :=
  Payment.value p (states rows) - U*(rows.length:Int)

theorem surplusAdd (p : K → Nat) (U : Int) (l r : List Row) :
    surplus p U (l++r) = surplus p U l + surplus p U r := by
  simp only [surplus,states,List.flatMap_append,List.length_append,
    Int.natCast_add,Int.mul_add,Payment.valueAppend]
  omega

def Required (k : Nat) (z : List Row) :=
  ∀ p a U M, within a (states z) → Prices p a U M → target p U M k 0 ≤ surplus p U z

theorem required (q : Config) (h : Ledger q.p q.ws ks ss ps ac)
    (low : discounted q.p q.ws ≤ 136) (mem : u ∈ ks++ss)
    (count : k ≤ (ks++ss).length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) : Required k z := by
  intro p a U M sub ok
  rcases dir with E|E
  · rw [E,repr] at sub
    simpa [E,surplus,repr,cost] using demand q h low mem count sub ok
  · rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := demand q h low mem count backSub backTest
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
end Seven.Cuts.Early.Interval
