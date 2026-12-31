import SevenPlus.StringDemand
namespace Seven.Cuts.Early.Interval
open Prefix

structure Case (k : Nat) (z l f b t : List Row) : Prop where
  valid : Dense.Valid z
  cuts : Ends.Extrema z l f b t
  longer : l.length ≤ t.length
  lo : 29 ≤ z.length
  hi : z.length ≤ 136
  mode : (k = 1 ∧ 24 ≤ Ends.D z ∧ 40 ≤ ((states z).length:Int)-5*(z.length:Int)) ∨
    (k = 2 ∧ 22 ≤ Ends.D z)

def armsPass (k : Nat) (b a e : List Row) :=
  ∃ p U M, Prices p (states a) U M ∧
    surplus p U b + surplus p U e < target p U M k a.length

def bridgePass (k : Nat) (l m r : List Row) :=
  ∃ p U M, Prices p (states l ++ states r) U M ∧
    surplus p U m < target p U M k (l.length + r.length)

def LongTests := ∀ k z l f b t, Case k z l f b t → Ends.Long t →
  ∃ a e, t = a++e ∧ armsPass k b a e

def BridgeTests := ∀ k z l f b r m, Case k z l f b r → r.length ≤ 20 →
  Ends.Bridge z l f b r m → bridgePass k l m r

def NormalLongTests := ∀ k z l f b t, Case k z l f b t → 21 ≤ t.length →
  (∀ x xs, t = x::xs → Index.vId x.1 = 0) → ∃ a e, t = a++e ∧ armsPass k b a e

end Seven.Cuts.Early.Interval
