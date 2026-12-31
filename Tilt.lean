import Guard
import SevenPlus.Sprint
namespace Seven.PositiveBridge.Tilt
open Prefix ClassTree Payment

def rate (p : K → Nat) (f d : Nat) (x : K) := max (p x) f - 4*d

theorem discount (p : K → Nat) (f d : Nat) (v : List V) :
    value (Toll.raise p f) v ≤ value (rate p f d) v + (4*(d:Int))*(v.length:Int) := by
  induction v with
  | nil => simp [value]
  | cons x xs ih =>
    have one : (Toll.raise p f (cls x):Int) ≤ rate p f d (cls x)+4*(d:Int) := by
      unfold Toll.raise rate;omega
    simp only [value,List.map_cons,Payment.cons,Payment.weight,List.length_cons,
      Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one] at *
    omega

theorem discounted {v : List V} {n : Nat} {w U : Int} (pf : profile ((n:Int)+1) v.length) (p : K → Nat) (f d : Nat)
    (h : w+f ≤ value (Toll.raise p f) v - U*n) :
    w+f ≤ value (rate p f d) v - (U-21*(d:Int))*n := by
  have bound : 4*(v.length:Int) ≤ 21*n := by unfold profile at pf;omega
  have b := Int.mul_le_mul_of_nonneg_left bound (show (0:Int) ≤ d by omega)
  rw [←Int.mul_assoc,←Int.mul_assoc,Int.mul_comm (d:Int) 4,Int.mul_comm (d:Int) 21] at b
  rw [Int.sub_mul]
  have := discount p f d v
  omega

theorem rotate (p : K → Nat) (unit fee : Int) (rs : List Row)
    (route : Micro.Route y rs y)
    (top : fee ≤ value p (states rs)-unit*rs.length) :
    ∃ ts z, (states ts).Perm (states rs) ∧ ts.length = rs.length ∧ Micro.Route z ts z ∧
    ∀ a b, ts = a++b → (a.length:Int)*fee ≤ (ts.length:Int)*(value p (states a)-unit*a.length) := by
  let B := unit*(rs.length:Int)+fee
  have ineq : 0 ≤ Toll.deviation p (rs.length:Int) B rs := by
    rw [Toll.deviation,Int.mul_comm B]
    have := Int.mul_le_mul_of_nonneg_left (show B ≤ value p (states rs) by unfold B;omega)
      (show 0 ≤ (rs.length:Int) by omega)
    omega
  obtain ⟨l,t,e,mean⟩ := Toll.rotate_mean ineq
  rw [e] at route
  obtain ⟨z,u,v⟩ := (Micro.route_append _ _ _ _).mp route
  have shift : (states (t++l)).Perm (states rs) := by
    simp only [e,states,List.flatMap_append]
    exact List.perm_append_comm
  have size : rs.length = (t++l).length := by simp [e,Nat.add_comm]
  refine ⟨t++l,z,shift,size.symm,(Micro.route_append _ _ _ _).mpr ⟨y,v,u⟩,?_⟩
  intro a b cut
  have high := mean a b cut
  unfold Toll.deviation B at high
  rw [←size,Int.mul_sub,←Int.mul_assoc,Int.mul_comm (rs.length:Int) unit,Int.mul_comm (a.length:Int)]
  simp only [Int.add_mul] at *
  omega

def searchOK (a : List V) (p : K → Nat) (U w : Int) (f d : Nat) :=
  ∀ ts z, Micro.Route z ts z → simple cls (states ts) → atMostOne cls a (states ts) →
    profile ((ts.length:Int)+1) (states ts).length →
    (∀ b t, ts = b++t → (b.length:Int)*(w+f) ≤
      (ts.length:Int)*(value (rate p f d) (states b)-(U-21*d)*b.length)) →
    w ≤ newValue p (states ts) - U*ts.length →
    ownPass (states ts) ((ts.length:Int)+1)

private theorem leastPerm (p : K → Nat) (h : xs.Perm ys) :
    Payment.least p xs = Payment.least p ys := by
  induction h with
  | nil => rfl
  | @cons x xs ys perm ih =>
    have := perm.length_eq
    cases xs <;> cases ys <;> simp_all [Payment.least]
  | swap x y xs => cases xs <;> simp [Payment.least,Nat.min_comm,Nat.min_left_comm]
  | trans h k ih ik => exact ih.trans ik

theorem protect (ok : searchOK a p U w f d) : guards a p U w := by
  apply catches.guards (f:=f)
  intro ts z route sp one pf mean high
  have b := mean ts [] (by simp)
  have lo : 0 < (ts.length:Int) := by have := pf.1;omega
  have tot : w+f ≤ value (Toll.raise p f) (states ts)-U*ts.length := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_lt_mul_of_pos_left h lo
    omega
  obtain ⟨ys,y,re,len,rt,up⟩ := rotate _ _ _ _ route (discounted pf p f d tot)
  have hit (i : K) : hits cls (states ys) i ↔ hits cls (states ts) i := (re.map cls).mem_iff
  have eq : newValue p (states ys) = newValue p (states ts) := by
    unfold newValue value
    rw [leastPerm p (re.map cls),permSum _ (re.map cls)]
  obtain ⟨q,A,M,u,m,test,strict⟩ := ok ys y rt ((re.map cls).nodup_iff.mpr sp)
    (fun i j hi hj ki kj => one i j hi ((hit _).mp hj) ki ((hit _).mp kj))
    (by rw [len,re.length_eq];exact pf) up (by rw [eq,len];exact high)
  exact ⟨q,A,M,u,m,test.replace (fun i => (hit i).symm),by rw [len] at strict;exact strict⟩
end Seven.PositiveBridge.Tilt
