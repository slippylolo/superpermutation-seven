import Ferris
import EscapePrice

namespace Seven.PositiveBridge.Ferris
open ClassTree Prefix Dense Slab WholeGate

private theorem limb_eq (x j : Nat) (hi : j<12) :
    limb (pack x) j = UInt64.ofNat (x >>> (64*j)) := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> rfl

theorem bit (x j : Nat) (hi : j < 720) : contains (pack x) j = x.testBit j := by
  rw [contains,limb_eq _ _ (by omega),UInt64.toNat_ofNat',Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [show j%64<64 by omega,decide_true,Bool.true_and,show 64*(j/64)+j%64=j by omega]

def marked (mask : Nat) (ts : List Row) :=
  ∀ j, mask.testBit j = true ↔ j ∈ (states ts).map (Index.cId ∘ cls)

theorem fixed (seen : marked mask ts) :
    ∀ i, mask.testBit (Index.cId i) = true ↔ hits cls (states ts) i := by
  intro i
  rw [seen,hits,List.mem_map,List.mem_map]
  constructor
  · rintro ⟨v,k,e⟩
    exact ⟨v,k,Index.cId_inj e⟩
  · rintro ⟨v,k,rfl⟩
    exact ⟨v,k,rfl⟩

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

theorem sortedClasses (h : marked m ts) (sp : simple cls (states ts)) :
    ((List.range 720).filter (contains (pack m))).Perm ((states ts).map (Index.cId ∘ cls)) := by
  have nd := List.nodup_range (n:=720)
  have a : ((List.range 720).filter (contains (pack m))).Nodup := nd.filter (contains (pack m))
  have b : ((states ts).map (Index.cId ∘ cls)).Nodup := by
    rw [←List.map_map]
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (Index.cId_inj e)) sp)
  apply List.perm_iff_count.mpr
  intro i
  have eq : i ∈ (List.range 720).filter (contains (pack m)) ↔ i ∈ (states ts).map (Index.cId ∘ cls) := by
    rw [List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨le,yes⟩;rw [bit _ _ le] at yes;exact (h i).mp yes
    · intro hit
      obtain ⟨v,_,e⟩ := List.mem_map.mp hit
      change Index.cId (cls v) = i at e
      have le := e ▸ Index.cId_lt (cls v)
      exact ⟨le,by rw [bit _ _ le];exact (h i).mpr hit⟩
  grind

private theorem sameSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all <;> omega

theorem resolve (c : Code) (ok : ∀ k ∈ own, Escape.ownOK k) (h : marked m ts)
    (sp : simple cls (states ts)) (pf : profile ((ts.length:Int)+1) (states ts).length)
    (hot : w ≤ Payment.newValue (price c.p) (states ts) - (c.unit:Int)*ts.length)
    (hit : close c w own (pack m) ts.length = true) : ownPass (states ts) ((ts.length:Int)+1) := by
  let ids := (List.range 720).filter (contains (pack m))
  have perm := sortedClasses h sp
  have len : ids.length = (states ts).length := by simpa [ids] using perm.length_eq
  have list : (ids.map c.p).Perm ((states ts).map (price c.p ∘ cls)) := by
    simpa [ids,List.map_map,price,Function.comp_def] using perm.map c.p
  have valid : scope ts.length ids.length = true := by rw [len];exact decide_eq_true pf
  have minp : minimum (ids.map c.p) = Payment.least (price c.p) ((states ts).map cls) := by
    rw [minPerm list,←List.map_map,leastPrices]
  have total : ((ids.map c.p).sum:Int) = Payment.value (price c.p) (states ts) := by
    rw [sameSum list];exact sumValue c.p _
  have found : matched own (pack m) ts.length = true := by
    unfold close at hit
    change (!scope _ ids.length || decide (((ids.map c.p).sum:Int)-minimum (ids.map c.p)-(c.unit:Int)*ts.length<w) ||
        matched own (pack m) ts.length) = true at hit
    rw [valid,minp,total] at hit
    unfold Payment.newValue at hot
    simpa only [Bool.not_true,Bool.false_or,show ¬Payment.value (price c.p) (states ts) -
      Payment.least (price c.p) ((states ts).map cls) - (c.unit:Int)*ts.length < w by omega,decide_false] using hit
  obtain ⟨k,hk,cover⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at cover
  have key : k.fixed (states ts) := by
    intro i
    rw [cover.2 _ (Index.cId_lt i),bit _ _ (Index.cId_lt i)]
    exact fixed h i
  have use := ok k hk
  obtain ⟨cap,test⟩ := k.paid use.1 key
  refine ⟨price k.p,k.unit,k.cap,by omega,by omega,by simpa [use.2.1] using test,?_⟩
  rw [k.full,show (ts.length:Int)+1=k.rows by have := cover.1;omega]
  exact use.2.2.2
end Seven.PositiveBridge.Ferris
