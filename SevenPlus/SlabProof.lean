import SevenPlus.Slab
import SevenPlus.QuickProof
namespace Seven.Slab
open WholeGate Quick

theorem join_ok (x y : Nat) : join (pack x) (pack y) = pack (x ||| y) := by
  simp only [join,pack,Nat.shiftRight_or_distrib,UInt64.ofNat_or]

theorem overlap_false (h : x &&& y = 0) : overlap (pack x) (pack y) = false := by
  simp only [overlap,pack,←UInt64.ofNat_and,←Nat.shiftRight_and_distrib,h]
  decide +kernel

def Ordered (rs : Agenda) := rs.Pairwise (fun r s => s.info.pay ≤ r.info.pay)

theorem order_sorted (rs : Agenda) : Ordered (sorted rs) := by
  have h := List.pairwise_mergeSort (le:=ahead)
    (by intro x y z; simp [ahead];omega) (by intro x y;simp [ahead];omega) rs
  simpa [Ordered,sorted,ahead] using h

theorem lookup_eq (f : Nat → α) : lookup (memo f) f = f := by
  funext i; simp [lookup,memo]

def mk (c : Code) (v k : Nat) :=
  let h := c.ordinary.get v k
  Node.mk v k h (pack h.mask)

def live (c : Code) (used gas : Nat) (r : Node) :=
  r.info.distinct = true ∧ used &&& r.info.mask = 0 ∧ c.unit < gas+r.info.pay

theorem inRoot (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 6)
    (h : live c u z (mk c v k)) (small : z ≤ c.cap) :
    mk c v k ∈ root c (populate c) v := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    refine ⟨k-1,by simp;omega,?_⟩
    simp [show k-1+1=k by omega,rows_eq,mk]
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h.1,by have := h.2.2;omega⟩

theorem grid_fetch (f : Nat → Nat → Agenda) (h : fetch (Sole.grid 7 f) v k = some xs) :
    xs = f v k := by
  unfold fetch at h
  split at h
  · split at h
    · simpa only [Sole.grid,Array.getElem_ofFn] using (Option.some.inj h).symm
    · cases h
  · cases h

theorem fetch_eq (h : fetch (links c g) v k = some xs) :
    xs = adjacent c g (memo (successors c g)) v k := by
  unfold links at h
  simp only [lookup_eq] at h
  exact grid_fetch _ h

theorem conflict {u a b : Nat} (h : (u ||| a) &&& b = 0) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun x : Nat => x.testBit i) h
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at *
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

end Seven.Slab
