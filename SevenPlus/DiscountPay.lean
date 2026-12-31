import SevenPlus.Focus
namespace Seven.Cuts.Early.Whole
open ClassTree

structure test (p : K → Nat) (fix : Strings) (U M eps : Int) : Prop where
  scale : 0 ≤ U
  cap : M ≤ U
  fee : 0 ≤ eps
  zero : ∀ i, hits cls fix.flatten i → p i = 0
  cheap : Payment.cheapTest p fix.flatten U M
  pure : Payment.pureTest p fix.flatten U eps

def lhs (p : K → Nat) (fix : Strings) (U M eps : Int) (t : Nat) (s : Int) :=
  U * (total openCost fix + (t:Int) - 1) + Payment.full p -
    ((t:Int) - fix.length)*M - s*eps

private theorem dropLeast (p : K → Nat) (xs : Strings) :
    Payment.sum (Payment.newValue p) xs ≤ Payment.sum (Payment.value p) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [Payment.cons,Payment.newValue]; omega

theorem totalValue (q : Config) (h : Ledger q.p q.ws ks ss ps as) (p : K → Nat) :
    Payment.full p ≤ total (Payment.value p) (ks++ss) + total (Payment.newValue p) ps := by
  have hb := (Payment.rerootBound p q.p q.ws q.tree q.p q.ws (.refl _)).1
  rw [←Payment.permSum _ h.cycles.perm.1,Payment.append] at hb
  have dl := dropLeast p as
  have eqA : Payment.value p ss.flatten = Payment.value p as.flatten :=
    Payment.permSum (Payment.weight p) (h.cycles.perm.2.map cls)
  rw [Payment.valueFlat,Payment.valueFlat] at eqA
  have eqP := Payment.valueFlat p ks
  rw [h.kernel.flatten] at eqP
  change Payment.full p ≤ Payment.sum _ (ks++ss) + Payment.sum _ ps
  rw [Payment.append]
  omega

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

theorem bound (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (sel : selection (ks++ss) ps fix) (ok : test p fix U M eps) :
    lhs p fix U M eps (ks++ss).length (total cycleCost ps) ≤ U*discounted q.p q.ws := by
  obtain ⟨rest,re,one⟩ := sel
  have easy := payStrings rest p U M (fun u m => ok.cheap u
    (h.allGood _ (re.mem_iff.mpr (List.mem_append_right _ m)))
    (one _ (List.mem_append_left _ m)))
  have passive := Payment.paySum (Payment.newValue p) cycleCost (U+eps) ps (by
    intro w m
    have mw := h.cycles.perm.1.mem_iff.mp (List.mem_append_left _ m)
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w mw
    exact Payment.attachedTest p fix.flatten w U M eps ok.scale ok.cap ok.fee
      ok.cheap ok.pure (one _ (List.mem_append_right _ m)) sp sz)
  change total (Payment.newValue p) ps ≤ (U+eps)*total cycleCost ps at passive
  have full := totalValue q h p
  have e := Payment.permSum (Payment.value p) re
  rw [Payment.append _ fix rest,←Payment.valueFlat p fix,Payment.zeroValue p _ ok.zero,Int.zero_add] at e
  change total (Payment.value p) (ks++ss) = total (Payment.value p) rest at e
  rw [e] at full
  have count := re.length_eq
  rw [List.length_append (as := fix)] at count
  have charges := h.charges
  have costs := Payment.permSum openCost re
  change total openCost (ks++ss) = total openCost (fix++rest) at costs
  rw [totalCharge,costs,total_append] at charges
  have deltaF : discounted q.p q.ws = (total openCost fix + ((ks++ss).length:Int) - 1) +
      total openCost rest + total cycleCost ps := by omega
  have n : ((ks++ss).length:Int) - fix.length = rest.length := by omega
  unfold lhs
  rw [deltaF,n,Int.mul_add,Int.mul_add]
  rw [Int.add_mul,Int.mul_comm eps] at passive
  omega

theorem singleBound (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (m : u ∈ ks++ss) (ok : test p [u] U M eps) :
    lhs p [u] U M eps (ks++ss).length (total cycleCost ps) ≤ U*discounted q.p q.ws :=
  bound q h (singleSelect q h m) ok

theorem pairBound (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (pair : samePart ks ss q.ws u v) (ok : test p [u,v] U M eps) :
    lhs p [u,v] U M eps (ks++ss).length (total cycleCost ps) ≤ U*discounted q.p q.ws :=
  bound q h (pairSelect q h pair) ok

end Seven.Cuts.Early.Whole
