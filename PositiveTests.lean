import SevenPlus.Residual
import TinyTests
import CycleOpening
import RootPair
namespace Seven.PositiveBridge
open ClassTree Cuts

def Candidate (q : Config) :=
  q.minimal ∧ Reflection.tertiary q ∧ q.cost = 137 ∧ discounted q.p q.ws = 137

def DenseTests := ∀ q, Candidate q → ∀ j ∈ q.ws, 0 < gain j →
  22 ≤ cycleCost j → cycleCost j ≤ 136 → Early.deficit j ≤ 24 →
  Early.slack j ≤ 72 → 35 ≤ 137-cycleCost j+gain j →
  ∀ rs y, Opening j rs y → RootTests q j

def SparseTests := ∀ q, Candidate q → Early.sparse q → ∀ j ∈ q.ws, 0 < gain j →
  29 ≤ cycleCost j → cycleCost j ≤ 119 → Early.slack j ≤ 72 →
  35 ≤ 137-cycleCost j+gain j → ∀ rs y, Opening j rs y →
  ∀ ks, Partition q.p ks → total charge ks ≤ 109 →
    Early.sparseObstruction ks (total Early.reserve q.ws) → RootTests q j

private theorem cap (q : Config) (hi : q.cost ≤ 137) (mem : j ∈ q.ws) :
    cycleCost j ≤ 136 := by
  have e := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + Payment.sum cycleCost q.ws at e
  obtain ⟨l,r,k⟩ := List.append_of_mem mem
  have re : q.ws.Perm (j::(l++r)) := by rw [k]; exact List.perm_middle
  rw [Payment.permSum _ re,Payment.cons] at e
  have a := Payment.sumNonneg cycleCost (l++r) (fun v m => by
    obtain ⟨sp,n⟩ := Payment.cycleInfo _ _ q.tree v (re.mem_iff.mpr (.tail _ m))
    have := (pureSize v sp n).1
    omega)
  have : (q.p.length:Int) ≤ 6 * openCost q.p := openBound q.p q.distinct
  have := List.length_pos_iff.mpr q.nonempty
  omega

theorem noPositive (tiny : TinyTests) (dense : DenseTests) (sparse : SparseTests) :
    Reflection.NoPositive := by
  intro q mn third c f
  have h : Candidate q := ⟨mn,third,c,f⟩
  have hi : q.cost ≤ 137 := by omega
  have lb : 137 ≤ discounted q.p q.ws := by omega
  have low : Early.sparse q := by
    intro j m pos
    by_cases small : cycleCost j ≤ 21
    · exact (noTiny tiny q hi lb m small pos).elim
    by_cases enough : 25 ≤ Early.deficit j
    · exact enough
    obtain ⟨s,g⟩ := Early.range q hi m
    obtain ⟨rs,y,op⟩ := opening q hi lb m pos
    exact (noRootTest q hi m pos
      (dense q h j m pos (by omega) (cap q hi m) (by omega) s g rs y op)).elim
  intro j m
  by_cases ok : gain j ≤ 0
  · exact ok
  have pos : 0 < gain j := by omega
  obtain ⟨s,g⟩ := Early.range q hi m
  obtain ⟨rs,y,op⟩ := opening q hi lb m pos
  obtain ⟨ks,k⟩ := openPartition q.p q.nonempty q.distinct
  obtain ⟨lo,top,ch,nn,sc⟩ := Early.residual q hi k low m pos
  have hit := Early.sparseCases ks k.allGood ch nn sc
  exact (noRootTest q hi m pos (sparse q h low j m pos lo top s g rs y op ks k ch hit)).elim
end Seven.PositiveBridge
