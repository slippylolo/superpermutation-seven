import PackedNear
import QuickNearOK

namespace Seven.LowLoss.Near
open Slab Sprint
attribute [local irreducible] graph quickGrid
private theorem skip (a : Search) (tbl : Array Nat) (xs : List Unit) (i f d b u gas zeros : Nat) (s : Bits) :
    (hollow xs tbl u gas i || burn a tbl u f xs d b i s zeros gas) =
    burn a tbl u f xs d b i s zeros gas := by
  cases xs with
  | nil => simp [hollow]
  | cons t xs =>
    by_cases h : i<tbl.size
    · by_cases yes : (decide (gas+(tbl[i] >>> 3) ≤ u) || ((tbl[i] &&& 7)==7))=true
      · simp only [burn,h,↓reduceDIte,yes,↓reduceIte,Bool.or_true]
      · simp only [hollow,h,↓reduceDIte,Bool.eq_false_iff.mpr yes,Bool.and_false,Bool.false_or]
    · simp [hollow,h]

private theorem decode1 (r : Charge) (lo : r.zeros < 8) :
    encoded r >>> 3 = r.pay := by
  rw [Nat.shiftRight_eq_div_pow]
  change (8*r.pay+r.zeros)/8 = r.pay
  omega

private theorem decode2 (r : Charge) (lo : r.zeros < 8) :
    encoded r &&& 7 = r.zeros := by
  rw [show 7=2^3-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  change (8*r.pay+r.zeros)%8 = r.zeros
  omega

theorem burn_eq (a : Search) (xs : List Unit) (first d b i : Nat) (s : Bits) (zeros gas : Nat)
    (lo : ∀ (i : Nat) (h : i<a.pay.size), (a.pay[i]).zeros<8) :
    burn {a with pay := #[]} (a.pay.map encoded) a.unit first xs d b i s zeros gas =
    walk a first xs.length d b i s zeros gas := by
  induction xs generalizing d b i s zeros gas with
  | nil => rfl
  | cons t xs ih =>
    by_cases h : i<a.pay.size
    · simp only [List.length_cons,burn,walk,Array.size_map,h,↓reduceDIte,Array.getElem_map,
        decode1 _ (lo i h),decode2 _ (lo i h),skip]
      simp only [ih]
    · simp only [List.length_cons,burn,walk,Array.size_map,h,↓reduceDIte]
private theorem zbound (c : WholeGate.Code) (v k : Nat) :
    (costs c v k).zeros ≤ k := by
  induction k generalizing v with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have := ih (Index.turn v)
    have h : ∀ b : Bool, b.toNat ≤ 1 := by intro b;cases b <;> decide
    have := h (c.p (Quick.klass v) == 0)
    simp only [costs]
    omega

private theorem smallGrid (c : WholeGate.Code) (i : Nat) (h : i<(quickGrid c 7).size) :
    ((quickGrid c 7)[i]).zeros < 8 := by
  simp only [quickGrid_eq,Sprint.grid,Array.getElem_ofFn,rate]
  split
  · decide
  · have := zbound c (i/7) (i%7)
    omega

private theorem codeFill_eq (c : WholeGate.Code) (b i : Nat) (x : Array Charge) :
    fillCode c b i (x.map encoded)=(fill c b i x).map encoded := by
  simp only [fillCode,fill,Array.map_push,show encoded ⟨0,b⟩=b by simp [encoded]]

private theorem gatherCode_eq (c : WholeGate.Code) (b i n : Nat) (x : Array Charge) :
    gatherCode c b (x.map encoded) i n=(gather c b x i n).map encoded := by
  induction n generalizing x i with
  | zero => rfl
  | succ n ih => rw [gatherCode,codeFill_eq,gather,ih]
private theorem coded_eq (c : WholeGate.Code) (b : Nat) :
    codedGrid c b = (quickGrid c b).map encoded := by
  unfold codedGrid quickGrid
  rw [←gatherCode_eq]
  have e : ((Array.emptyWithCapacity 35280 : Array Charge).map encoded)=(Array.emptyWithCapacity 35280 : Array Nat) := by simp
  rw [e]

attribute [local irreducible] burn walk
theorem testPacked_eq (c : WholeGate.Code) (stop : Nat) (accept) :
    testPacked c stop accept=checkUpTo c stop accept := by
  rw [←flash_eq]
  let stage := Search.mk (quickGrid c 7) c.unit accept stop
  have enough : ∀ (i : Nat) (h : i<stage.pay.size), (stage.pay[i]).zeros<8 := smallGrid c
  have eq (v : Nat) := burn_eq stage (List.replicate 720 ()) (key v 0)
    0 0 (key v 6) (pack 0) 0 1 enough
  simp only [List.length_replicate] at eq
  unfold testPacked flash
  rw [coded_eq]
  exact congrArg (List.all (List.range 5040)) (funext eq)
end Seven.LowLoss.Near
