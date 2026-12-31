import SevenPlus.EndCode
import SevenPlus.EndParts
import SevenPlus.WholeSound

namespace Seven.EndNames
open Prefix Reflection

def Heavy (r a : List Row) :=
  ∃ u s t ts, r = u ++ [s] ∧ a=t::ts ∧ seam s t=3

structure Context (d : Code) (r a : List Row) (attached loss : Int) : Prop where
  named : a.map (token Fin.val) = d.label
  cost : units a = d.cost
  drift : score a = d.ceiling + d.offset
  heavy : d.heavy = true → Heavy r a
  law : lawful (r++a)
  apart : (r++a).Pairwise Prefix.apart
  total : (units (r++a):Int)+attached=137
  suffix : ∀ u, u.IsSuffix (r++a) → score u ≤ d.ceiling
  height : score (r++a)=38+attached+5*loss
  fives : (fives (r++a):Int) ≤ attached
  nonneg : 0 ≤ loss
  anchor : a ≠ []
  small : attached < 6 → loss = 0
  simple : ClassTree.simple cls (states (r++a))

def Back (d : Code) := ∀ r a A L, Context d r a A L →
    Payment.value (Dense.price d.c.p) (states r) - (d.c.unit:Int)*backCost r a ≤
      d.x - (d.c.excess:Int)*A
end Seven.EndNames
