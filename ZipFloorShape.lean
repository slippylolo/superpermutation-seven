import ZipFloor
namespace Seven.PositiveBridge.High.Floor
open WholeGate Quick

attribute [local irreducible] Quick.klass
def info (c : Code) := Fast.reference (Fast.tag c.p ∘ klass) (floorPrice c)
theorem info_eq (c : Code) : info c = (raised c).get := by simp [info,raised,masked,Fast.table,klass_eq]

theorem sameTag (c : Code) (j : Nat) :
    Fast.tag (floorPrice c) (Fast.tag c.p j) = Fast.tag c.p j := by
  by_cases z : c.p j = 0
  · simp [Fast.tag,z]
  by_cases e : j = 720
  · subst j;simp [Fast.tag]
  have high : floorPrice c j ≠ 0 := by unfold floorPrice;rw [ite_eq_right e];omega
  simp [Fast.tag,z,high]

private theorem geometry (c : Code) (cl : Nat → Nat) (v k : Nat) :
    let r := Fast.reference (Fast.tag c.p ∘ cl) (floorPrice c) v k
    let t := Fast.reference cl c.p v k
    r.mask=t.mask ∧ r.last=t.last ∧ r.distinct=t.distinct := by
  induction k generalizing v with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have h := ih (Index.turn v)
    dsimp only at h
    simp only [Fast.reference,Function.comp_apply,sameTag,h.1,h.2.1,h.2.2,true_and]

private theorem cashRule (c : Code) (v k : Nat) :
    (cash c v k).pay=(info c v k).pay ∧
    (cash c v k).zeros=(Sprint.costs c v k).zeros := by
  unfold cash info
  exact ⟨LongScan.payments_eq _ _ v k,rfl⟩

theorem shape (c : Code) (v k : Nat) :
    (info c v k).mask=(Sprint.info c v k).mask ∧
    (info c v k).last=(Sprint.info c v k).last ∧
    (info c v k).distinct=(Sprint.info c v k).distinct ∧
    (cash c v k).pay=(info c v k).pay ∧
    (cash c v k).zeros=(Sprint.costs c v k).zeros := by
  have g := geometry c klass v k
  exact ⟨g.1,g.2.1,g.2.2,cashRule c v k⟩

theorem priceInfo (c : Code) (v k : Nat) :
    let a := Sprint.raw v k
    let b := info c v k
    let r := cash c v k
    a.last = b.last ∧ r.pay = b.pay ∧ Sprint.covered c a.mask b.mask ∧
    (0 < r.zeros → b.mask.testBit 720 = true) ∧ (b.distinct = true → r.zeros ≤ 1) := by
  obtain ⟨m,l,d,p,z⟩ := shape c v k
  have h := Sprint.priceInfo c v k
  dsimp only
  rw [m,l,d,z]
  exact ⟨h.1,p,h.2.2⟩

theorem newZeros (c : Code) (z used : Nat)
    (before : z ≤ 1) (marked : 0 < z → used.testBit 720 = true)
    (v i : Nat) (nd : (info c v i).distinct = true) (dis : used &&& (info c v i).mask = 0) :
    z+(cash c v i).zeros ≤ 1 ∧
      (0 < z+(cash c v i).zeros → (used ||| (info c v i).mask).testBit 720 = true) := by
  obtain ⟨m,_,d,_,e⟩ := shape c v i
  rw [d] at nd
  rw [m] at dis
  rw [m,e]
  exact Sprint.newZeros c z used before marked v i nd dis

theorem pay_mono (c : Code) (v i k : Nat) (le : i ≤ k) :
    (cash c v i).pay ≤ (cash c v k).pay := by
  rw [(cashRule c v i).1, (cashRule c v k).1]
  exact Dense.Encoding.monotone _ _ _ _ _ le
end Seven.PositiveBridge.High.Floor
