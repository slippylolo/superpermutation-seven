import SevenPlus.LossTypes
namespace Seven.Cuts.Early.LossTest
open ClassTree

structure Pass (q : Config) (ks : Strings) (w : List V) (s : Int)
    (p : K → Nat) (fixed other : Strings) (U M eps R A : Int) : Prop where
  split : ks.Perm (fixed++other)
  anchor : total (Payment.value p) fixed ≤ U*(total openCost fixed-R)+A
  strings : ∀ v ∈ other, Payment.value p v ≤ U*openCost v+M
  cycles : ∀ rest, q.ws.Perm (w::rest) → ∀ v ∈ rest,
    atMostOne cls q.p v → atMostOne cls w v →
      Payment.newValue p v ≤ (U+eps)*cycleCost v
  strict : U*(R+(ks.length:Int)-1+cycleCost w-137) + Payment.full p >
    Payment.newValue p w + (other.length:Int)*M + s*eps + A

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

theorem Account.reject {other : Strings} (a : Account q w ks s ell) :
    ¬ Pass q ks w s p fixed other U M eps R A := by
  intro test
  obtain ⟨rest,perm,eq,_⟩ := a.other
  have pathRoot : (q.p::q.ws).Perm (q.p::w::rest) := perm.cons _
  obtain ⟨cover,one⟩ := Payment.rerootBound p q.p q.ws q.tree q.p (w::rest) pathRoot
  have two := (Payment.rerootBound p q.p q.ws q.tree w (q.p::rest)
    (pathRoot.trans (List.Perm.swap ..))).2
  have cycles := Payment.paySum (Payment.newValue p) cycleCost (U+eps) rest (by
    intro v m
    exact test.cycles rest perm v m (one v (.tail _ m)) (two v (.tail _ m)))
  change Payment.sum (Payment.newValue p) rest ≤ (U+eps)*total cycleCost rest at cycles
  rw [eq,Int.add_mul,Int.mul_comm eps] at cycles
  rw [Payment.cons,←a.cut.flatten,Payment.valueFlat,Payment.permSum _ test.split,Payment.append] at cover
  change Payment.full p ≤ total (Payment.value p) fixed + total (Payment.value p) other +
    (Payment.newValue p w + Payment.sum (Payment.newValue p) rest) at cover
  have otherPay := payStrings _ _ _ _ test.strings
  have fixedPay := test.anchor
  have sum := a.charges
  have cost := Payment.permSum openCost test.split
  change total openCost ks = total openCost (fixed++other) at cost
  rw [totalCharge,cost,total_append] at sum
  have balance : R+(ks.length:Int)-1+cycleCost w-137 =
      -(total openCost fixed-R)-total openCost other-s := by omega
  have strict := test.strict
  rw [balance,Int.mul_sub,Int.mul_sub,Int.mul_neg] at strict
  omega

def Priced (q : Config) (ks : Strings) (w : List V) (s : Int) :=
  ∃ p fixed other U M eps R A, Pass q ks w s p fixed other U M eps R A

theorem Account.unpriced (a : Account q w ks s ell) : ¬ Priced q ks w s := by
  rintro ⟨_,_,_,_,_,_,_,_,p⟩
  exact a.reject p

def PricedLosses (q : Config) :=
  (∀ w ks s ell, Account q w ks s ell → Micro.loss w ≤ 4 →
    14 ≤ cycleCost w → 25 ≤ cycleCost w + 4*Micro.loss w →
    total charge ks ≤ 124 → 7+s+4*ell ≤ total score ks →
    sparse124 ks (s+4*ell) → Priced q ks w s) ∧
  (∀ w ks s ell, Account q w ks s ell → 5 ≤ Micro.loss w → cycleCost w ≤ 62 →
    35 ≤ total earning ks → 3+(cycleCost w-1)+s ≤ total score ks →
    highObstruction ks (s+cycleCost w-1) → Priced q ks w s)

theorem pricedProfiles (h : Reflection.Eligible q rs b) (tests : PricedLosses q) :
    ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w := by
  apply eligibleProfiles h
  · intro w ks s ell a lo c d cap hi hit
    exact a.unpriced (tests.1 _ _ _ _ a lo c d cap hi hit)
  · intro w ks s ell a hi cap g x hit
    exact a.unpriced (tests.2 _ _ _ _ a hi cap g x hit)
end Seven.Cuts.Early.LossTest
