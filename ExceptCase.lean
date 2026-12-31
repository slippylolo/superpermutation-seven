import ExceptSweep
import NearSound
import FourGate
import NearNeed
import FourSwapMove
import BoundSound

section

namespace Seven.Except
open ClassTree Prefix Dense Slab LowLoss.Near WholeGate

def fits (m : Nat) (w : List V) :=
  ∀ i, m.testBit (Index.cId i) = true ↔ hits cls w i

private theorem leastPrices (xs : List K) (p : K → Nat) :
    minimum (xs.map p) = Payment.least p xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => exact congrArg (min (p a)) ih

private theorem minPerm (h : xs.Perm ys) : minimum xs = minimum ys := by
  induction h with
  | nil => rfl
  | @cons x xs ys perm ih =>
    have := perm.length_eq
    cases xs <;> cases ys <;> simp_all [minimum]
  | swap x y xs => cases xs <;> simp [minimum,Nat.min_comm,Nat.min_left_comm]
  | trans h k ih ik => exact ih.trans ik

theorem sortedClasses (known : fits m w) (sp : simple cls w) :
    ((List.range 720).filter (contains (pack m))).Perm (w.map (Index.cId ∘ cls)) := by
  have nd := List.nodup_range (n:=720)
  have a : ((List.range 720).filter (contains (pack m))).Nodup := nd.filter (contains (pack m))
  have b : (w.map (Index.cId ∘ cls)).Nodup := by
    rw [←List.map_map]
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (Index.cId_inj e)) sp)
  apply List.perm_iff_count.mpr
  intro i
  have eq : i ∈ (List.range 720).filter (contains (pack m)) ↔ i ∈ w.map (Index.cId ∘ cls) := by
    rw [List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨le,yes⟩
      obtain ⟨j,rfl⟩ := Index.cId_surj i le
      rw [bit _ _ le] at yes
      rw [←List.map_map]
      exact List.mem_map.mpr ⟨j,(known j).mp yes,rfl⟩
    · intro hit
      obtain ⟨v,hw,e⟩ := List.mem_map.mp hit
      change Index.cId (cls v) = i at e
      have le := e ▸ Index.cId_lt (cls v)
      refine ⟨le,?_⟩
      rw [bit _ _ le,←e]
      exact (known (cls v)).mpr (List.mem_map.mpr ⟨v,hw,rfl⟩)
  grind

private theorem sameSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all <;> omega

theorem amount_ok (p : Nat → Nat) (known : fits m w) (sp : simple cls w) :
    amount (pack m) p = Payment.newValue (price p) w := by
  let ids := (List.range 720).filter (contains (pack m))
  have perm := sortedClasses known sp
  have list : (ids.map p).Perm (w.map (price p ∘ cls)) := by
    simpa [ids,List.map_map,price,Function.comp_def] using perm.map p
  have minp : minimum (ids.map p) = Payment.least (price p) (w.map cls) := by
    rw [minPerm list,←List.map_map,leastPrices]
  have total : ((ids.map p).sum:Int) = Payment.value (price p) w := by
    rw [sameSum list];exact sumValue p _
  change ((ids.map p).sum:Int) - minimum (ids.map p) = _
  rw [minp,total];rfl
end Seven.Except

end

section

namespace Seven.Except
open Slab ClassTree WholeGate LowLoss Dense
set_option maxHeartbeats 1200000

theorem screened (c : Code) (h : Nat) (fixed : c.fixed a) (pay : c.payable=true)
    (ok : close c h rest = true) (sp : simple cls w) (sz : 2 ≤ w.length)
    (light : Cuts.light w 2) (scope : ordinary (cycleCost w) (Micro.loss w))
    (one : atMostOne cls a w) :
    Payment.newValue (price c.p) w ≤ (c.unit:Int)*(cycleCost w-1) ∨
      ∃ m, fits m w ∧ rest (pack m) (cycleCost w).toNat w.length=true := by
  by_cases hot : Payment.newValue (price c.p) w ≤ (c.unit:Int)*(cycleCost w-1)
  · exact .inl hot
  right
  obtain ⟨small,test⟩ := Bool.and_eq_true_iff.mp ok
  have := of_decide_eq_true small
  let v := adjust c h
  have unit : (v.unit:Int) = c.unit-26*(h:Int) := by
    change ((c.unit-26*h : Nat):Int) = _
    omega
  have atPrice (i) : price v.p i = LowFour.trim (5*h) (price c.p i) :=
    LowFour.shiftedPrice c (5*h) 0 (Index.cId i)
  have zero : ∀ i, price v.p i = 0 → hits cls a i := by
    intro i e
    apply Near.zeroHits c pay fixed i
    rw [atPrice,LowFour.trim] at e
    split at e <;> omega
  have inc (i) : (price c.p i:Int) ≤ price v.p i + 5*(h:Int) := by
    rw [atPrice,LowFour.trim];split <;> omega
  have omitted : Payment.newValue (price c.p) w ≤ Payment.value (price v.p) w
       + (5*(h:Int))*((w.length:Int)-1) := by
    cases w with
    | nil => simp at sz
    | cons x xs => simpa using LowFour.omitBound _ _ (5*(h:Int)) inc x xs
  have info := scope
  unfold ordinary Micro.loss at info
  have cap := Int.mul_le_mul_of_nonneg_left
    (show 5*((w.length:Int)-1) ≤ 26*(cycleCost w-1) by omega) (show 0 ≤ (h:Int) by omega)
  rw [←Int.mul_assoc,←Int.mul_assoc,Int.mul_comm (h:Int) 5,Int.mul_comm (h:Int) 26] at cap
  have positive : 0 ≤ Payment.value (price v.p) w-(v.unit:Int)*(cycleCost w-1) := by
    rw [unit,Int.sub_mul];omega
  obtain ⟨m,seen,hit⟩ := Near.checkUpTo_core v zero test sp sz light one (by omega) (by omega) positive
  refine ⟨m,seen,?_⟩
  simp only [predicate,Bool.or_eq_true,decide_eq_true_eq] at hit
  have lo : ((cycleCost w).toNat:Int)=cycleCost w := by omega
  rcases hit with ((early|bad)|bound)|yes
  · have eq : (((cycleCost w).toNat-1:Nat):Int)=cycleCost w-1 := by omega
    have wide : ((5*h*w.length : Nat):Int) = (5*(h:Int))*(w.length:Int) := by
      simp only [Int.natCast_mul];rfl
    have tall : ((26*h*((cycleCost w).toNat-1) : Nat):Int) = (26*(h:Int))*(cycleCost w-1) := by
      simp only [Int.natCast_mul,eq];rfl
    rw [unit,Int.sub_mul] at early
    rw [Int.mul_sub,Int.mul_one] at omitted
    omega
  · rw [lo] at bad
    exact (bad scope).elim
  · rw [lo,amount_ok c.p seen sp] at bound
    contradiction
  · exact yes
end Seven.Except

end

section

namespace Seven.Except
open ClassTree Prefix Dense LowFour.Swap Reflection
open Cuts.Early.Interval Cuts.Early.Whole

def swap (w a : List V) :=
  cycleCost w=3 ∧ ∃ v y, mates v y ∧
    (visits (v,5) ++ visits (y,5)).Perm w ∧ ¬(touch a v ∧ touch a y)

theorem swap.sub (h : swap w a) (sub : within b a) : swap w b := by
  obtain ⟨cost,v,y,m,pm,no⟩ := h
  have lift (r) (t : touch b r) : touch a r := by
    obtain ⟨i,g,f⟩ := t
    exact ⟨i,sub i g,f⟩
  exact ⟨cost,v,y,m,pm,fun ⟨x,z⟩=>no ⟨lift _ x,lift _ z⟩⟩

theorem swap.move (h : swap w a) (P : Rename.Perm) :
    swap (w.map (Rename.state P)) (a.map (Rename.state P)) := by
  obtain ⟨cost,v,y,mate,perm,no⟩ := h
  have named : mates (Rename.state P v) (Rename.state P y) := by
    unfold mates at mate ⊢
    simp [Rename.state,mate,List.map_take,List.map_drop]
  have prior (z) (hh : touch (a.map (Rename.state P)) (Rename.state P z)) : touch a z := by
    obtain ⟨i,m,n⟩ := hh
    rw [mapLine] at n
    exact ⟨_,Rename.hits_map P _ _ m,Rename.hits_map P _ _ n⟩
  exact ⟨by simpa using cost,_,_,named,by simpa [mapLine] using perm.map (Rename.state P),
    fun ⟨x,y⟩=>no ⟨prior _ x,prior _ y⟩⟩

theorem swap.rev (h : swap w a) : swap (flip w) (flip a) := by
  obtain ⟨cost,v,y,mate,perm,no⟩ := h
  have prior (z) (hh : touch (flip a) (ref z)) : touch a z := by
    obtain ⟨i,m,n⟩ := hh
    exact ⟨_,(hit_flip _ _).mp m,(hit_flip _ _).mp (((turnSix _).map cls).mem_iff.mp n)⟩
  refine ⟨by simpa using cost,_,_,reflectMates mate,?_,fun ⟨x,y⟩=>no ⟨prior _ x,prior _ y⟩⟩
  rw [turnFive,turnFive]
  unfold Reflection.flip
  rw [←List.map_append]
  apply List.Perm.map
  exact ((List.reverse_perm _).append (List.reverse_perm _)).trans (perm.trans (List.reverse_perm _).symm)

structure Scope (w a : List V) : Prop where
  sp : simple cls w
  size : 2 ≤ w.length
  light : Cuts.light w 2
  one : atMostOne cls a w
  profile : ordinary (cycleCost w) (Micro.loss w) ∨ swap w a

theorem Scope.sub (v : Scope w a) (sub : within b a) : Scope w b :=
  ⟨v.sp,v.size,v.light,fun i j x y z t=>v.one i j (sub _ x) y (sub _ z) t,
    v.profile.imp_right fun h=>h.sub sub⟩

theorem Scope.move (v : Scope w a) (P : Rename.Perm) :
    Scope (w.map (Rename.state P)) (a.map (Rename.state P)) := by
  refine ⟨(Rename.simple_map P w).mpr v.sp,by simpa using v.size,Micro.lightMove P v.light,
    Rename.one_map P v.one,?_⟩
  rcases v.profile with h|h
  · left; simpa [Micro.loss] using h
  · exact .inr (h.move P)

theorem Scope.rev (v : Scope w a) : Scope (flip w) (flip a) := by
  have sym : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,Reflection.rev_delta]
  refine ⟨Reflection.rev_simple w v.sp,by simpa using v.size,?_,MovePrice.one_flip v.one,?_⟩
  · rw [Cuts.light_iff,tour_flip _ sym,←Cuts.light_iff]
    exact v.light
  rcases v.profile with h|h
  · left; simpa [Micro.loss] using h
  · exact .inr h.rev

theorem Scope.limits (v : Scope w a) : 3 ≤ cycleCost w ∧ cycleCost w ≤ 58 ∧
    0 ≤ Micro.loss w ∧ 26 ≤ cycleCost w + 4*Micro.loss w := by
  rcases v.profile with h|⟨h,x,y,_,pm,_⟩
  · unfold ordinary at h;omega
  have eq := pm.length_eq
  simp [visits] at eq
  unfold Micro.loss;omega

def owing (p : K → Nat) (U : Int) (w : List V) :=
  Payment.newValue p w - U*(cycleCost w - 1)

def hand (k : Nat) (w : List V) (b a e : List Row) :=
  ∃ p U M, Prices p (states a) U M ∧
    surplus p U b + surplus p U e + owing p U w < target p U M k a.length

theorem hand.rename (P : Rename.Perm)
    (h : hand k (w.map (Rename.state P)) (permute P b) (permute P a) (permute P e)) :
    hand k w b a e := by
  obtain ⟨p,U,M,ok,s⟩ := h
  rw [Rename.states_map] at ok
  refine ⟨Rename.pull P p,U,M,ok.rename P,?_⟩
  simpa [owing,surplus,target,permute,Rename.full_map,Rename.value_map,Rename.newValue_map] using s
end Seven.Except

end
