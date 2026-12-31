import OrbitRush
namespace Seven.PositiveBridge.High.Orbit
open WholeGate

@[inline] def seqFees (money step : Nat → Nat) (u v : Nat) : Array Int :=
  let x₀ := v
  let s₀ := -(u : Int)
  let s₁ := s₀+money x₀
  let x₁ := step x₀
  let s₂ := s₁+money x₁
  let x₂ := step x₁
  let s₃ := s₂+money x₂
  let x₃ := step x₂
  let s₄ := s₃+money x₃
  let x₄ := step x₃
  let s₅ := s₄+money x₄
  let x₅ := step x₄
  let s₆ := s₅+money x₅
  #[s₀, s₁, s₂, s₃, s₄, s₅, s₆]

def lineFees (c : Code) := seqFees (fun v=> c.p (clsAt v)) Index.turn c.unit

def accounts (c : Code) := Array.ofFn fun i : Fin 5040=>lineFees c i

def sumFees (money step : Nat → Nat) (v : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => money v + sumFees money step (step v) k

theorem sumFees_ok (c : Code) (v k : Nat) :
    sumFees (fun a=>c.p (clsAt a)) Index.turn v k=units c v k := by
  induction k generalizing v with
  | zero=>rfl
  | succ k ih=>simp only [sumFees, units, ih]

theorem seqFees_eq (money step : Nat → Nat) (u v : Nat) :
    seqFees money step u v=Array.ofFn (fun j : Fin 7 => (sumFees money step v j : Int)-u) := by
  apply Array.ext
  · simp [seqFees]
  intro j h g
  have js : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by
    simp only [Array.size_ofFn] at g
    omega
  rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [seqFees,sumFees] <;> omega

theorem accounts_eq (c : Code) : accounts c=Sole.grid 7 (takePay c) := by
  simp only [accounts, Sole.grid,lineFees,seqFees_eq,sumFees_ok,takePay]

def charged (w : Walk) (p t : Path) (c : Code) :=
  let band:=limits w.grid p t
  band==0 || decide (0<w.minPay) ||
    rush w (if w.minPay=w.fullPay then #[] else accounts c)
      136 (left p) (right t) (Slab.pack (reservations (p++t))) band

theorem charged_eq (eq : w.get=fun r=>takePay c r.1 r.2) : charged w p t c=run w p t := by
  simp only [charged,run,purse,accounts_eq,eq]

end Seven.PositiveBridge.High.Orbit
