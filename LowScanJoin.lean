import BoundScan
namespace Seven.LongScan

def meet (s t : Check) : Check := fun u p x n y => s u p x n y && t u p x n y

theorem chooseMeet (a : Rule) (f g : Nat → Check) (u p x n y) (xs : List Move) :
    choose a (fun v => meet (f v) (g v)) u p x n y xs =
      (choose a f u p x n y xs && choose a g u p x n y xs) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    simp only [choose,meet,ih]
    split
    · rfl
    · generalize (!a.allow (x+r.drift) || (u &&& r.mask != 0)) = stay
      cases stay
      · simp [Bool.and_assoc,Bool.and_left_comm]
      · simp

theorem searchMeet (a : Rule) (mm : Memo (List Move)) (s t : Check) (k : Nat) :
    search a mm (meet s t) k = fun v => meet (search a mm s k v) (search a mm t k v) := by
  induction k with
  | zero =>
    funext v u p x n y
    simp only [search,meet]
    cases decide (p<a.need) <;> simp
  | succ k ih =>
    funext v u p x n y
    simp only [search,meet,ih,chooseMeet]
    cases decide (p<a.need) <;> simp [Bool.and_assoc,Bool.and_left_comm]
end Seven.LongScan
