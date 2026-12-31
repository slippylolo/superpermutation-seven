import Discount
import ScaleBackTest
namespace Seven.DTable
open EndNames Scale

def debt (n : Nat) (S : Int) := min 72 (min (137-(n:Int)) (S-38))
def target (d : Code) (rate : Rate) (n : Nat) (S : Int) :=
  d.x + due rate n S - (d.c.excess:Int)*debt n S

structure Plan (d : Code) where
  rate : Rate
  minimum : Int
  bill : Int → Int → Int → Int
  target : Nat → Int → Int
  same : ∀ n y l, bill n y l = ScaleBack.bill rate n y l
  amount : ∀ n y, target n y = DTable.target d rate n y
  floor : ∀ (n : Nat) (y : Int), minimum ≤ target n y

theorem enough (d : Code) (r : Rate) (n : Nat) (y : Int) :
    d.x-72*(d.c.excess:Int) ≤ target d r n y := by
  have z : 0 ≤ due r n y := r.floor ..
  have h := Int.mul_le_mul_of_nonneg_left (Int.min_le_left 72 (min (137-(n:Int)) (y-38)))
    (show 0 ≤ (d.c.excess:Int) by omega)
  unfold target debt
  omega

def general (d : Code) (r : Rate) : Plan d where
  rate := r
  minimum := d.x-72*(d.c.excess:Int)
  bill := ScaleBack.bill r
  target := DTable.target d r
  same := by intros;rfl
  amount := by intros;rfl
  floor := enough d r

def small (a : Nat) : Rate where
  maximum := a
  discount g _ _ := if 2 ≤ g then (a:Int) else 0
  monotone _ _ _ _ _ _ g _ _ := by split <;> split <;> omega
  floor _ _ _ := by split <;> omega
  cap _ _ _ := by split <;> omega

def smallClaim (d : Code) (a n : Nat) (s : Int) :=
  (if s + (n:Int) < 170 then d.x+a else d.x) -
    (if d.c.excess=0 then 0 else (d.c.excess:Int)*debt n s)

private theorem sameClaim (d : Code) (a n : Nat) (s : Int) :
    smallClaim d a n s = target d (small a) n s := by
  have fee : (if d.c.excess=0 then 0 else (d.c.excess:Int)*debt n s) =
       (d.c.excess:Int)*debt n s := by split <;> simp_all
  unfold smallClaim
  rw [fee]
  simp only [target,due,small]
  split <;> split <;> omega

def simple (d : Code) (a : Nat) : Plan d where
  rate := small a
  minimum := d.x-72*(d.c.excess:Int)
  bill n y _ := if 10 ≤ n+y then -(a:Int) else 0
  target := smallClaim d a
  same n y l := by simp only [ScaleBack.bill,small];split <;> split <;> omega
  amount := sameClaim d a
  floor n y := by rw [sameClaim]; exact enough d (small a) n y

end Seven.DTable
