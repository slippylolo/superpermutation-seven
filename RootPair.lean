import SevenPlus.SparseCases
namespace Seven.PositiveBridge
open ClassTree Cuts

structure RootPass (q : Config) (j : List V) (p : K → Nat) (U eps B : Int) : Prop where
  scale : 0 ≤ U
  pair : atMostOne cls j q.p →
    Payment.value p j + Payment.newValue p q.p ≤ U*openCost q.p + B ∨
    Payment.value p q.p + Payment.newValue p j ≤ U*openCost q.p + B
  others : ∀ rest, q.ws.Perm (j::rest) → ∀ v ∈ rest,
    atMostOne cls q.p v → atMostOne cls j v →
      Payment.newValue p v ≤ U*cycleCost v + eps*Early.reserve v
  strict : U*(137-cycleCost j) + B + eps*total Early.reserve q.ws < Payment.full p

def RootTests (q : Config) (j : List V) := ∃ p U eps B, RootPass q j p U eps B

private theorem otherSum (xs : Strings) (ok : ∀ v ∈ xs,
    Payment.newValue p v ≤ U*cycleCost v + eps*Early.reserve v) :
    Payment.sum (Payment.newValue p) xs ≤ U*total cycleCost xs + eps*total Early.reserve xs := by
  induction xs with
  | nil => simp [total]
  | cons v vs ih =>
    have := ok v (.head _)
    have := ih (fun z m => ok z (.tail _ m))
    simp only [Payment.cons,total_cons,Int.mul_add]; omega

theorem noRootTest (q : Config) (hi : q.cost ≤ 137) (mem : j ∈ q.ws) (pos : 0 < gain j) :
    ¬ RootTests q j := by
  rintro ⟨p,U,eps,B,h⟩
  obtain ⟨l,r,k⟩ := List.append_of_mem mem
  let rest := l++r
  have perm : q.ws.Perm (j::rest) := by rw [k];exact List.perm_middle
  obtain ⟨path,one⟩ := Payment.rerootBound p q.p q.ws q.tree q.p (j::rest) (perm.cons _)
  obtain ⟨cycle,two⟩ := Payment.rerootBound p q.p q.ws q.tree j (q.p::rest)
    ((perm.cons _).trans (List.Perm.swap ..))
  have pay := otherSum rest (fun v m => h.others rest perm v m (one v (.tail _ m)) (two v (.tail _ m)))
  have re : total Early.reserve q.ws = total Early.reserve rest := by
    have := Payment.permSum Early.reserve perm
    change total _ _ = total _ (j::rest) at this
    rw [total_cons,show Early.reserve j = 0 by unfold Early.reserve;split <;> omega] at this
    omega
  have costs := Payment.treeCost q.p q.ws
  rw [Payment.permSum _ perm,Payment.cons] at costs
  change q.cost = openCost q.p + (cycleCost j + total cycleCost rest) at costs
  have le := Int.mul_le_mul_of_nonneg_left
    (show openCost q.p + total cycleCost rest ≤ 137-cycleCost j by omega) h.scale
  rw [Int.mul_add] at le
  have both := h.pair (two _ (.head _))
  have strict := h.strict
  rw [re] at strict
  rw [Payment.cons] at path cycle
  omega
end Seven.PositiveBridge
