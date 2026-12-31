import SevenPlus.Sprint
import SevenPlus.GraphRules

namespace Seven.Sprint
open WholeGate Quick

def info (c : Code) := Fast.reference klass c.p

def covered (c : Code) (a b : Nat) :=
  ∀ i, a.testBit i = true → b.testBit (Fast.tag c.p i) = true

theorem covered.union (ha : covered c a x) (hb : covered c b y) :
    covered c (a ||| b) (x ||| y) := by
  intro i h
  simp only [Nat.testBit_or,Bool.or_eq_true] at h ⊢
  exact h.imp (ha i) (hb i)

theorem covered.apart (ha : covered c a x) (hb : covered c b y)
    (h : x &&& y = 0) : a &&& b = 0 := by
  apply Fast.noMeet
  intro i hi hj
  have := congrArg (fun n : Nat => n.testBit (Fast.tag c.p i)) h
  simp [Nat.testBit_and,ha i hi,hb i hj] at this

theorem original_eq : original = raw := Sole.read_eq ..

private def localCosts (cl : Nat → Nat) (c : Code) (v : Nat) : Nat → Charge
  | 0 => ⟨0,0⟩
  | k+1 =>
    let r := localCosts cl c (Index.turn v) k
    let y := c.p (cl v)
    ⟨y+r.pay,(y==0).toNat + r.zeros⟩

private theorem localCosts_eq (c : Code) (v k : Nat) :
    costs c v k = localCosts klass c v k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp only [costs,localCosts,ih]

private theorem priceGeneral (cl : Nat → Nat) (c : Code) (v k : Nat) :
    let a := Fast.reference cl (fun _ => 1) v k
    let b := Fast.reference cl c.p v k
    let r := localCosts cl c v k
    a.last = b.last ∧ r.pay = b.pay ∧ covered c a.mask b.mask ∧
    (0 < r.zeros → b.mask.testBit 720 = true) ∧ (b.distinct = true → r.zeros ≤ 1) := by
  induction k generalizing v with
  | zero => simp [Fast.reference,localCosts,covered]
  | succ k ih =>
    let x := cl v
    let y := Fast.tag c.p x
    let a := Fast.reference cl (fun _ => 1) (Index.turn v) k
    let b := Fast.reference cl c.p (Index.turn v) k
    let r := localCosts cl c (Index.turn v) k
    have h : a.last=b.last ∧ r.pay=b.pay ∧ covered c a.mask b.mask ∧
        (0 < r.zeros → b.mask.testBit 720 = true) ∧ (b.distinct = true → r.zeros ≤ 1) := ih _
    have single : covered c (Fast.bit x) (Fast.bit y) := by
      intro i hi; simp only [Fast.bit_at,decide_eq_true_eq] at *
      rw [←hi]
    simp only [Fast.reference,localCosts,show ∀ i, Fast.tag (fun _=>1) i=i from fun _=> rfl]
    change (bif k==0 then v else a.last) = (bif k==0 then v else b.last) ∧
      c.p x + r.pay = c.p x+b.pay ∧ covered c (Fast.bit x ||| a.mask) (Fast.bit y ||| b.mask) ∧
      (0 < (c.p x==0).toNat+r.zeros → (Fast.bit y ||| b.mask).testBit 720 = true) ∧
      ((Fast.bit y &&& b.mask == 0 && b.distinct) = true → (c.p x==0).toNat+r.zeros ≤ 1)
    refine ⟨by rw [h.1],by rw [h.2.1],single.union h.2.2.1,?_,?_⟩
    · intro z
      by_cases zero : c.p x = 0
      · simp [Nat.testBit_or,y,Fast.tag,zero]
      · have pos : 0 < r.zeros := by simpa [show (c.p x==0)=false by simp [zero]] using z
        simp [Nat.testBit_or,h.2.2.2.1 pos]
    · simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨dis,nd⟩
      have bound := h.2.2.2.2 nd
      by_cases zero : c.p x = 0
      · have eq : y = 720 := by simp [y,Fast.tag,zero]
        have z := congrArg (fun n : Nat => n.testBit 720) dis
        simp [Nat.testBit_and,eq] at z
        have none : r.zeros = 0 := by
          by_cases pos : 0 < r.zeros
          · simp [h.2.2.2.1 pos] at z
          · omega
        simp [zero,none]
      · simpa [show (c.p x==0)=false by simp [zero]] using bound

theorem priceInfo (c : Code) (v k : Nat) :
    let a := raw v k
    let b := info c v k
    let r := costs c v k
    a.last = b.last ∧ r.pay = b.pay ∧ covered c a.mask b.mask ∧
    (0 < r.zeros → b.mask.testBit 720 = true) ∧ (b.distinct = true → r.zeros ≤ 1) := by
  rw [localCosts_eq]
  exact priceGeneral klass c v k

end Seven.Sprint
