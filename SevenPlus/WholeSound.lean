import SevenPlus.WholeGate
import SevenPlus.PureBlock
import SevenPlus.Support
import SevenPlus.Tagged
import SevenPlus.MovePrice

namespace Seven.WholeGate
open ClassTree Prefix Dense

def Code.fixed (c : Code) (a : List V) :=
  ∀ i, c.mask.testBit (Index.cId i) = true ↔ hits cls a i

theorem Code.full (c : Code) : Payment.full (price c.p) = c.total := by
  exact Prices135.total _ c.p (Prices135.universePerm _ (fun _ _ h => Index.cId_inj h)
    Index.cId_lt Index.cId_surj)

private theorem leastFound (p : K → Nat) (xs : List K) (ne : xs ≠ []) :
    ∃ a ∈ xs, p a = Payment.least p xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,.head _,rfl⟩
    | cons y ys =>
      obtain ⟨a,ha,eq⟩ := ih (by simp)
      by_cases small : p x ≤ p a
      · exact ⟨x,.head _,by simp [Payment.least,← eq,small]⟩
      · exact ⟨a,.tail _ ha,by simp [Payment.least,← eq,Nat.le_of_not_ge small]⟩

private theorem pureLines (c : Code) (a : List V)
    (lines : ∀ i < 840, c.lineTest c.ordinary i = true)
    (zero : ∀ i, price c.p i = 0 → hits cls a i) :
    Payment.pureTest (price c.p) a c.unit c.excess := by
  intro w sp len cost one
  obtain ⟨i,hi,block⟩ := pureBlock encoding w sp len cost
  obtain ⟨x,hx⟩ := Index.vId_surj (6*i) (by omega)
  have perm := blockPerm encoding Index.vId_inj w sp len i block x hx
  have nd := (perm.map (mark c.p)).nodup (markND c.p a w sp one zero)
  have info := rowInfoF c.unit c.cap c.p (x,6) (by simp [sized])
  have row : liftRow (x,6) = (6*i,6) := by simp [liftRow,Encoding.lift,encoding,hx]
  rw [row] at info
  obtain ⟨b,hb,eq⟩ := leastFound (price c.p) (w.map cls) (by
    intro emp
    have := congrArg List.length emp
    simp [len] at this)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have loc : Index.vId y / 6 = i := block y hy
  have pass := lines i hi
  have hd : (c.ordinary.get (6*i) 6).distinct = true := info.2.2.2 nd
  simp only [Code.lineTest,hd,Bool.not_true,Bool.false_or,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at pass
  have le := pass (Index.vId y % 6) (by omega)
  rw [show 6*i+Index.vId y%6 = Index.vId y by omega,Index.cls_eq] at le
  change (Fast.info (fwd c.unit c.cap c.p) (6*i,6)).pay ≤
    c.unit + c.excess + price c.p (cls y) at le
  rw [info.2.1,eq] at le
  have val := sumValue c.p (visits (x,6))
  have same : Payment.value (price c.p) w = Payment.value (price c.p) (visits (x,6)) :=
    Payment.permSum _ (perm.map cls)
  unfold Payment.newValue
  omega

theorem Code.paid (c : Code) (h : c.payable) (fixed : c.fixed a) :
    c.cap ≤ c.unit ∧ MovePrice.Test (price c.p) a c.unit c.cap c.excess := by
  simp only [Code.payable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Sole.stored_eq] at h
  obtain ⟨⟨⟨cap,zeros⟩,lines⟩,scan⟩ := h
  have z (i : K) : price c.p i = 0 ↔ hits cls a i := by
    change c.p (Index.cId i) = 0 ↔ _
    have h := zeros _ (Index.cId_lt i)
    rw [←fixed i,← of_decide_eq_true h]
    simp
  refine ⟨cap,(fun i => (z i).mpr),?_,pureLines c a lines (fun i => (z i).mp)⟩
  intro x g one
  obtain ⟨xs,eq,v,n⟩ := packGood g
  rw [←eq] at one
  have r := Fast.generic _ 720 scan _ (liftValidF c.unit c.cap c.p a xs v one
    (fun i => (z i).mp))
  have pay := paymentsF c.unit c.cap c.p xs v.sizes
  rw [List.length_map] at r
  change Fast.payments (fwd c.unit c.cap c.p) (xs.map liftRow)
    ≤ xs.length*c.unit+c.cap at r
  rw [eq] at pay
  rw [←pay,n,Int.mul_comm,←Int.natCast_mul,←Int.natCast_add]
  omega

end Seven.WholeGate
