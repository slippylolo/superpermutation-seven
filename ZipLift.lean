import ZipReady
import SevenPlus.SprintSound
namespace Seven.PositiveBridge.High.Zip
open Slab
structure Fare where
  clear : Bool
  mark : Bits
  pay : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def fare (t : Fast.Table) (v k : Nat) :=
  let r:=t.get v k
  let p:=t.next r.last
  Fare.mk r.distinct (pack r.mask) r.pay (p 0) (p 1) (p 2) (p 3) (p 4)

abbrev Fares:=Array (Array Fare)
def fees (t : Fast.Table) := Sole.grid 7 (fare t)
@[inline] def readFare (t : @& Fast.Table) (s : @& Fares) (v k : Nat) :=
  if hv:v<s.size then
    if hk:k<s[v].size then s[v][k] else fare t v k
  else fare t v k
theorem readFare_eq (t : Fast.Table) : readFare t (fees t)=fare t := Sole.read_eq 7 (fare t)

abbrev Climb:=Nat → Bits → Nat → Bool
@[always_inline] def bill (t : @& Fast.Table) (f : Climb) (seen : @& Bits) (gas : Nat) (r : @& Fare) :=
  if !r.clear || overlap seen r.mark then true
  else
    let z:=gas+r.pay-t.unit
    if decide (z>t.m) then false else
    let u:=join seen r.mark
    f r.a u z && f r.b u z && f r.c u z && f r.d u z && f r.e u z

@[specialize] def chargeAt (t : @& Fast.Table) (s : @& Fares) (f : Climb)
    (v : Nat) (seen : @& Bits) (gas : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let r:=readFare t s v (k+1)
    if gas+r.pay≤t.unit then true else
    bill t f seen gas r && chargeAt t s f v seen gas k

def climb (t : @& Fast.Table) (s : @& Fares) : Nat → Climb
  | 0,_,_,_=>false
  | i+1,v,u,z=>chargeAt t s (climb t s i) v u z 6

def enough (t : Fast.Table) :=
  let s:=fees t
  (List.range 5040).all fun v => climb t s 720 v (pack 0) 0

theorem bills (t : Fast.Table) (q : Fast.Search) (f : Climb)
    (down : ∀ v u z, f v (pack u) z=true → q v u z 0=true)
    (pass : bill t f (pack u) z (fare t v k)=true) :
    Fast.step t 0 q v u z 0 k (t.get v k)=true := by
  simp only [Fast.step,Fast.allow,Fast.finish,Fast.height,ite_true,Bool.not_true,Bool.or_false]
  split
  · rfl
  rename_i good
  simp at good
  simp only [bill,fare,good.1,overlap_false good.2,join_ok,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte] at pass
  change (if decide (z+(t.get v k).pay-t.unit>t.m) then false else _)=true
  split
  · rename_i bad
    rw [ite_eq_left bad] at pass;cases pass
  rename_i ok
  rw [ite_eq_right ok] at pass
  simp only [Fast.all5,Bool.and_eq_true] at pass ⊢
  exact ⟨⟨⟨⟨down _ _ _ pass.1.1.1.1,down _ _ _ pass.1.1.1.2⟩,down _ _ _ pass.1.1.2⟩,down _ _ _ pass.1.2⟩,down _ _ _ pass.2⟩

theorem chargesAt (t : Fast.Table) (q : Fast.Search) (f : Climb)
    (down : ∀ v u z, f v (pack u) z=true → q v u z 0=true)
    (pass : chargeAt t (fees t) f v (pack u) z k=true) :
    Fast.sizes t 0 q v u z 0 k=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fast.sizes];split
    · rfl
    rename_i live
    rw [chargeAt,readFare_eq] at pass
    change (if z+(t.get v (k+1)).pay≤t.unit then true else _)=true at pass
    rw [ite_eq_right live] at pass
    obtain ⟨one,rest⟩:=Bool.and_eq_true_iff.mp pass
    exact Bool.and_eq_true_iff.mpr ⟨bills t q f down one,ih rest⟩

theorem climbed (t : Fast.Table) (i v u z : Nat) (pass : climb t (fees t) i v (pack u) z=true) :
    Fast.scan t 0 i v u z 0=true := by
  induction i generalizing v u z with
  | zero => cases pass
  | succ i ih => exact chargesAt t _ _ ih pass

theorem enough_ok (t : Fast.Table) (ok : enough t=true) :
    ((List.range 5040).all fun v=>Fast.scan t 0 720 v 0 0 0)=true := by
  exact List.all_eq_true.mpr (fun v h=>climbed t 720 v 0 0 (List.all_eq_true.mp ok v h))
end Seven.PositiveBridge.High.Zip
