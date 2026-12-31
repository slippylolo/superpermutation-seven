import SevenPlus.Obligations

namespace Seven.Prices135.Cert

def checkAll (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && checkAll f n

theorem checkedAll (h : checkAll f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [checkAll,Bool.and_eq_true] at h
    intro i hi
    by_cases eq : i = n
    · simpa [eq] using h.1
    · exact ih h.2 i (by omega)

def seedMask : List Fast.Row → Nat
  | [] => 0
  | r::rs => (Fast.reference Index.cls (fun _ => 1) r.1 r.2).mask ||| seedMask rs

theorem seedMask_spec (rs : List Fast.Row) (i : Nat) :
    (seedMask rs).testBit i = true ↔
      ∃ r ∈ rs, (Fast.reference Index.cls (fun _ => 1) r.1 r.2).mask.testBit i = true := by
  induction rs <;> simp_all [seedMask,Nat.testBit_or]

def zeroTest (c : Cert) (i : Nat) :=
  (c.price i == 0) == (seedMask c.seed).testBit i

def lineTest (c : Cert) (i : Nat) :=
  let v := Fast.info c.fw (6*i,6)
  checkAll (fun j => decide (v.pay ≤ 100000 + c.price (Index.cls (6*i+j)))) 6 ||
    !v.distinct

def small (c : Cert) :=
  decide (0 < c.seed.length ∧ c.m ≤ 100000 ∧ c.backGas ≤ c.m ∧
    (16 ≤ c.height → c.frontGas ≤ c.m) ∧
    13400000 + 2*c.m < ((List.range 720).map c.price).sum +
      100000*c.seed.length + c.backGas + c.frontGas) &&
  checkAll c.zeroTest 720 && checkAll c.lineTest 840

theorem ofSmall (c : Cert) (pass : c.small = true)
    (generic : ∀ i < 5040, Fast.scan c.fw 0 720 i 0 0 0 = true)
    (left : ∀ j < 5, Fast.scan c.bw 1 720 (Index.next c.rear j) (Fast.bit 720) c.backGas 0 = true)
    (right : ∀ j < 5, Fast.scan c.fw 2 720 (Index.next c.front j) (Fast.bit 720)
      c.frontGas c.height = true) : c.OK := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨ne,cap,back,stop,strict⟩,zeros⟩,line⟩ := pass
  refine ⟨List.length_pos_iff.mp ne,cap,back,stop,?_,strict,?_,generic,left,right⟩
  · intro i hi
    have h := checkedAll zeros i hi
    simp only [zeroTest,beq_iff_eq] at h
    rw [inSeed,←seedMask_spec,←h]
    simp
  · intro i hi hd j hj
    have h := checkedAll line i hi
    simp only [lineTest,hd,Bool.not_true,Bool.or_false] at h
    exact of_decide_eq_true (checkedAll h j hj)

end Seven.Prices135.Cert
