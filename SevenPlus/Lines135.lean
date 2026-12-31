import SevenPlus.Tagged
import SevenPlus.PureBlock
import SevenPlus.Obligations
namespace Seven.Dense
open Prefix ClassTree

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

theorem pureLines (cert : Prices135.Cert) (q : List V) (lines : cert.lines)
    (zero : ∀ a, price cert.price a = 0 → hits cls q a) :
    Payment.pureTest (price cert.price) q 100000 0 := by
  intro w sp len cost one
  obtain ⟨i,hi,block⟩ := pureBlock encoding w sp len cost
  obtain ⟨x,hx⟩ := Index.vId_surj (6*i) (by omega)
  have perm := blockPerm encoding Index.vId_inj w sp len i block x hx
  have nd := (perm.map (mark cert.price)).nodup (markND cert.price q w sp one zero)
  have info := rowInfoF 100000 cert.m cert.price (x,6) (by simp [sized])
  have row : liftRow (x,6) = (6*i,6) := by simp [liftRow,Encoding.lift,encoding,hx]
  rw [row] at info
  obtain ⟨a,ha,eq⟩ := leastFound (price cert.price) (w.map cls) (by
    intro emp
    have := congrArg List.length emp
    simp [len] at this)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  have loc : Index.vId y / 6 = i := block y hy
  have le := lines i hi (info.2.2.2 nd) (Index.vId y % 6) (by omega)
  rw [show 6*i+Index.vId y%6 = Index.vId y by omega,Index.cls_eq] at le
  change (Fast.info (fwd 100000 cert.m cert.price) (6*i,6)).pay ≤
    100000 + price cert.price (cls y) at le
  rw [info.2.1,eq] at le
  have val := sumValue cert.price (visits (x,6))
  have same : Payment.value (price cert.price) w = Payment.value (price cert.price) (visits (x,6)) :=
    Payment.permSum _ (perm.map cls)
  unfold Payment.newValue
  omega
end Seven.Dense
