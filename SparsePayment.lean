import RootPair
import SevenPlus.MovePrice
import SevenPlus.DiscountPay
namespace Seven.PositiveBridge
open ClassTree Cuts Early.Whole

def pressure (p : K → Nat) (U : Int) (j : List V) :=
  Payment.newValue p j - U*(cycleCost j - 1)

private theorem charges (ss : Strings) :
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

theorem payReserve (ok : MovePrice.Test p a U M eps)
    (scale : 0 ≤ U) (cap : M ≤ U) (fee : 0 ≤ eps)
    (sp : simple cls v) (sz : 2 ≤ v.length) (one : atMostOne cls a v) :
    Payment.newValue p v ≤ U*cycleCost v + eps*Early.reserve v := by
  by_cases lo : gain v ≤ 0
  · simpa [Early.reserve,lo,Int.add_mul] using
      Payment.attachedTest p a v U M eps scale cap fee ok.2.1 ok.2.2 one sp sz
  · have np : cycleCost v ≠ 1 := by
      intro e
      have six := (pureSize v sp sz).2 e
      unfold gain mass at lo
      omega
    obtain ⟨ss,h⟩ := cyclePartition v sp sz np
    have b := Payment.pieces p a v ss U M cap ok.2.1 one h.nonempty h.perm h.allGood
    have c := h.cost
    change cycleCost v = Payment.sum charge ss + _ + _ at c
    have : 0 ≤ surcharge v := by unfold surcharge;split <;> omega
    have := Int.mul_le_mul_of_nonneg_left (show Payment.sum charge ss ≤ cycleCost v by omega) scale
    simp only [Early.reserve,lo,↓reduceIte,Int.mul_zero,Int.add_zero,Payment.newValue]
    omega

theorem sparsePay (q : Config) (part : Partition q.p ks)
    (re : ks.Perm (fix++rest)) (sub : within a fix.flatten)
    (ok : MovePrice.Test p a U M eps) (scale : 0 ≤ U) (cap : M ≤ U) (fee : 0 ≤ eps)
    (strict : U*136 + pressure p U j + Payment.value p fix.flatten <
      lhs p fix U M eps ks.length (total Early.reserve q.ws)) : RootTests q j := by
  have f : Focus q ks [] q.p ks [] :=
    ⟨.head _,by simp,by rw [part.flatten],q.distinct,by simp⟩
  obtain ⟨rs,ord,apart⟩ := f.select re
  have anchor : within a q.p := by
    intro x m
    rw [←part.flatten]
    apply (ord.flatten.map cls).mem_iff.mpr
    simpa [hits] using Or.inl (b := hits cls rs.flatten x) (sub x m)
  have b := payStrings rs p U M (fun u m => ok.2.1 u
    (part.allGood u (ord.mem_iff.mpr (List.mem_append_right _ m)))
    (fun x y h i k l => apart u (List.mem_append_left _ m) x y (sub x h) i (sub y k) l))
  have prices := Payment.permSum (Payment.value p) ord
  rw [Payment.append,←Payment.valueFlat,part.flatten,←Payment.valueFlat] at prices
  change Payment.value p q.p = Payment.value p fix.flatten + total (Payment.value p) rs at prices
  have costs := Payment.permSum openCost ord
  change total openCost ks = total openCost (fix++rs) at costs
  have pc := part.cost
  rw [charges,costs,total_append] at pc
  have mul := Int.mul_le_mul_of_nonneg_left (show total openCost fix + (ks.length:Int) - 1 +
    total openCost rs ≤ openCost q.p by omega) scale
  have count := ord.length_eq
  rw [List.length_append] at count
  refine ⟨p,U,eps,Payment.value p q.p + Payment.newValue p j - U*openCost q.p,scale,
    fun _ => .inr (by omega), ?_,?_⟩
  · intro other perm v m one _
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree v (perm.mem_iff.mpr (.tail _ m))
    exact payReserve ok scale cap fee sp sz
      (fun x y h i k l => one x y (anchor x h) i (anchor y k) l)
  · rw [lhs,show (ks.length:Int) - fix.length = rs.length by omega,
        Int.mul_comm (total Early.reserve q.ws),pressure,Int.mul_sub U (cycleCost j)] at strict
    rw [Int.mul_add] at mul
    rw [Int.mul_sub]
    omega

end Seven.PositiveBridge
