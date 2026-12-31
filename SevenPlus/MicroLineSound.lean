import SevenPlus.MicroLine
import SevenPlus.WholeSound
import SevenPlus.CyclePrices
namespace Seven.MicroGate
open ClassTree Prefix Dense WholeGate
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

theorem pureLines (c : Code) (a : List V)
    (lines : lineCheck c = true) (fixed : c.fixed a) :
    Payment.pureTest (price c.p) a c.unit c.excess := by
  intro w sp len cost one
  obtain ⟨i,hi,block⟩ := pureBlock encoding w sp len cost
  obtain ⟨x,hx⟩ := Index.vId_surj (6*i) (by omega)
  have perm := blockPerm encoding Index.vId_inj w sp len i block x hx
  have zero : ∀ i, price (flag c) i = 0 → hits cls a i := by
    intro i h; apply (fixed i).mp
    simpa [price,flag] using h
  have nd := (perm.map (mark (flag c))).nodup (markND (flag c) a w sp one zero)
  have info := rowInfoF c.unit c.cap c.p (x,6) (by simp [sized])
  have row : liftRow (x,6) = (6*i,6) := by simp [liftRow,Encoding.lift,encoding,hx]
  rw [row] at info
  obtain ⟨b,hb,eq⟩ := leastFound (price c.p) (w.map cls) (by
    intro emp
    have := congrArg List.length emp
    simp [len] at this)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have loc : Index.vId y / 6 = i := block y hy
  have pass := List.all_eq_true.mp lines i (List.mem_range.mpr hi)
  have geom := rowInfoF c.unit c.cap (flag c) (x,6) (by simp [sized])
  rw [row] at geom
  have hd : (Fast.reference Index.cls (flag c) (6*i) 6).distinct = true := geom.2.2.2 nd
  simp only [lineAt,hd,Bool.not_true,Bool.false_or,List.all_eq_true,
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

theorem lineCost (v : V) : cycleCost (visits (v,6)) = 1 := by
  have h (i : Nat) (lo : i < 6) := rotateNext v i lo
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  have e := h 4 (by decide)
  have f := h 5 (by decide)
  simp only [Nat.reduceAdd,rotate_six,rotate_zero] at a b c d e f
  simp [cycleCost,tour,visits,List.range_succ,rotate_zero,via,a,b,c,d,e,f]

theorem pureRename (P : Rename.Perm)
    (h : Payment.pureTest p (a.map (Rename.state P)) U eps) :
    Payment.pureTest (Rename.pull P p) a U eps := by
  intro w sp len cost one
  have := h _ ((Rename.simple_map P w).mpr sp) (by simp [len])
    (by simp [cost]) (Rename.one_map P one)
  simpa [Rename.newValue_map] using this
end Seven.MicroGate
