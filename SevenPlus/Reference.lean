import SevenPlus.Scan
import SevenPlus.IndexData
namespace Fast

def tag (price : Nat → Nat) (c : Nat) : Nat :=
  bif price c == 0 then 720 else c

def bit (n : Nat) := 1 <<< n

@[simp] theorem bit_at (i j : Nat) : (bit i).testBit j = decide (i = j) := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem noMeet (a b : Nat) (h : ∀ i, a.testBit i = true → b.testBit i ≠ true) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases e : a.testBit i
  · simp
  · simpa using h _ e

theorem freshBit (mask i : Nat) (h : mask.testBit i ≠ true) : bit i &&& mask = 0 := by
  apply noMeet
  intro j eq
  simp only [bit_at, decide_eq_true_eq] at eq
  subst j
  exact h

def reference (cls price : Nat → Nat) (v : Nat) : Nat → Info
  | 0 => ⟨0,0,v,true⟩
  | k+1 =>
    let c := cls v
    let b := bit (tag price c)
    let rest := reference cls price (Seven.Index.turn v) k
    ⟨b ||| rest.mask,price c + rest.pay,
      bif k == 0 then v else rest.last,
      (b &&& rest.mask == 0) && rest.distinct⟩

def table (unit m : Nat) (cls price : Nat → Nat) : Table :=
  ⟨unit,m,Seven.Index.next,reference cls price⟩
end Fast
