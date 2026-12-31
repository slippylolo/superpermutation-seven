import ScaleBackTest
import SevenPlus.EndTrace
import SevenPlus.SummitArms
namespace Seven.ScaleBack
open Prefix Reflection EndCost

def level : List Int → Int → Int → Int
  | [],_,low => low
  | x::xs,D,low => level xs (D+x) (min low (D+x))

theorem level_append (xs ys : List Int) (D low : Int) :
    level (xs++ys) D low = level ys (D+xs.sum) (level xs D low) := by
  induction xs generalizing D low <;> simp_all [level,Int.add_assoc]

theorem level_le (xs : List Int) (D low : Int) : level xs D low ≤ low := by
  induction xs generalizing D low with
  | nil => simp [level]
  | cons x xs ih =>
    rw [level]; exact Int.le_trans (ih _ _) (Int.min_le_left ..)

theorem level_finish (xs : List Int) (D low : Int) (start : low ≤ D) :
    level xs D low ≤ D+xs.sum := by
  induction xs generalizing D low with
  | nil => simpa [level]
  | cons x xs ih =>
    rw [level,List.sum_cons,←Int.add_assoc]
    exact ih _ _ (Int.min_le_right ..)

theorem rise (b a : List Row) :
    (actual b a:Int) ≤ if 38 ≤ (charged b a).reverse.sum - level (charged b a).reverse 0 0
       then 1 else 0 := by
  by_cases h : hasRise b a
  · have a' : actual b a = 1 := by simp [actual,h]
    obtain ⟨u,⟨v,e⟩,high⟩ := h
    have low : level (charged b a).reverse 0 0 ≤ u.sum := by
      rw [←e,level_append]
      have := level_le v (0+u.sum) (level u 0 0)
      have := level_finish u 0 0 (by omega)
      omega
    rw [a',ite_eq_left (by omega)]; omega
  · simp [actual,h]; split <;> omega

theorem concat (b a t : List Row) :
    charged (b++a) t = charged b (a++t) ++ charged a t := by
  apply List.append_cancel_right (bs:=ticks t)
  rw [List.append_assoc,←ticks_append,←ticks_append,←ticks_append,List.append_assoc]

theorem scoreGap (b t : List Row) :
    score (b++t)-score t = (charged b t).reverse.sum := by
  rw [List.sum_reverse,←ticks_score,ticks_append,List.sum_append,ticks_score]
  omega

theorem descend_ok (d : EndNames.Code) (b : List Row) (r y : Row) (ys : List Row)
    (sz : sized r) (h : legal r y) (H low : Int) :
    level (charged (b++[r]) (y::ys)).reverse (score (y::ys)-H) low =
      level (charged b (r::y::ys)).reverse (score (r::y::ys)-H)
        (descend low (score (y::ys)-H) (hseam r y) (drift (hseam r y) (cell d r))) := by
  rw [concat,List.reverse_append,level_append,←scoreGap]
  simp only [List.singleton_append]
  rw [show score (y::ys)-H+(score (r::y::ys)-score (y::ys)) = score (r::y::ys)-H by omega]
  have e := (stepCell d sz).2.2.2.1
  apply congrArg (level (charged b (r::y::ys)).reverse (score (r::y::ys)-H))
  rcases h.1 with a|a <;>
    simp [charged,Reflection.bridge,ticks,Reflection.toll,hseam,a,level,descend,drift,e,entryPoints] <;> omega
end Seven.ScaleBack
