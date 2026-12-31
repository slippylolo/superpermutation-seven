import Raised
import SevenPlus.WholeSound
namespace Seven.PositiveBridge.High
open ClassTree Prefix Dense WholeGate

def boost (p : K → Nat) (A : Nat) (i : K) := max A (p i)

private theorem tag_up (f : Code) : encoding.tag (masked f) (floorPrice f) = mark f.p := by
  funext v
  have lt := Index.cId_lt (cls v)
  have ne : Index.cId (cls v) ≠ 720 := by omega
  simp only [Encoding.tag,encoding,masked,Function.comp_apply,Index.cls_eq,mark]
  by_cases e : f.p (Index.cId (cls v)) = 0 <;> simp [Fast.tag,floorPrice,ne,e]

private theorem paid_up (f : Code) :
    encoding.pay (masked f) (floorPrice f) = boost (price f.p) f.score ∘ cls := by
  funext v
  have lt := Index.cId_lt (cls v)
  have ne : Index.cId (cls v) ≠ 720 := by omega
  simp only [Encoding.pay,encoding,masked,Function.comp_apply,Index.cls_eq,boost,price]
  by_cases e : f.p (Index.cId (cls v)) = 0 <;> simp [Fast.tag,floorPrice,ne,e]

private theorem passRaise (f : Code) (paid : f.payable) (extra : saves f) (fixed : f.fixed a) :
    Payment.cheapTest (boost (price f.p) f.score) a f.unit f.cap := by
  by_cases z : f.score = 0
  · have e : boost (price f.p) f.score = price f.p := by funext i;simp [boost,z]
    rw [e];exact (f.paid paid fixed).2.2.1
  simp only [saves,z,↓reduceIte,Sole.stored_eq,List.all_eq_true,List.mem_range] at extra
  have zero : ∀ i, price f.p i = 0 → hits cls a i := by
    simp only [Code.payable,Bool.and_eq_true,List.all_eq_true,List.mem_range] at paid
    intro i h
    have e := paid.1.1.2 _ (Index.cId_lt i)
    rw [←fixed,←of_decide_eq_true e]
    exact beq_iff_eq.mpr h
  intro w gd one
  obtain ⟨rs,eq,v,n⟩ := packGood gd
  rw [←eq] at one
  have nd := markND f.p a _ v.simple one zero
  rw [←tag_up] at nd
  have valid := encoding.valid (masked f) (floorPrice f) f.unit f.cap rs v nd
  have le := Fast.generic _ 720 extra _ valid
  have pay := encoding.payments (masked f) (floorPrice f) f.unit f.cap rs v.sizes
  rw [paid_up,eq] at pay
  have t := sumValue (fun i => max f.score (f.p i)) w
  change (((w.map (boost (price f.p) f.score ∘ cls)).sum:Nat):Int) =
    Payment.value (boost (price f.p) f.score) w at t
  unfold raised at le
  rw [List.length_map,pay] at le
  change _ ≤ rs.length*f.unit+f.cap at le
  rw [n,←t,Int.mul_comm,←Int.natCast_mul]
  omega

private theorem raisedValue (p : K → Nat) (A : Nat) (xs : List K) :
    let low := Payment.sum (Payment.weight p) xs
    let high := Payment.sum (Payment.weight (boost p A)) xs
    low ≤ high ∧ (xs ≠ [] → low - Payment.least p xs + A ≤ high) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [Payment.least,Payment.weight,boost];omega
    | cons y ys =>
      obtain ⟨a,b⟩ := ih
      have t := b (by simp)
      simp only [Payment.least,Payment.cons,Payment.weight,boost] at *
      omega

structure Paid (p : K → Nat) (s : List V) (U M : Int) (A : Nat) : Prop where
  scale : 0 ≤ U
  cap : M ≤ U
  normal : MovePrice.Test p s U M 0
  saves : ∀ w, w ≠ [] → simple cls w → atMostOne cls s w →
    Payment.newValue p w + A ≤ U*openCost w+M

theorem paid (f : Code) (ok : payable f) (fixed : f.fixed a) :
    Paid (price f.p) a f.unit f.cap f.score := by
  simp only [payable,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨m,t⟩ := f.paid ok.1.1 fixed
  rw [ok.1.2] at t
  refine ⟨by omega,by omega,t,?_⟩
  intro w ne sp only
  have hi := (raisedValue (price f.p) f.score (w.map cls)).2 (by simpa using ne)
  change Payment.newValue (price f.p) w+f.score ≤ Payment.value (boost (price f.p) f.score) w at hi
  have bound := Payment.openTest _ a w f.unit f.cap (by omega) (by omega)
    (passRaise f ok.1.1 ok.2 fixed) only ne sp
  omega

theorem Paid.pull (P : Rename.Perm) (h : Paid p (a.map (Rename.state P)) U M A) :
    Paid (Rename.pull P p) a U M A := by
  refine ⟨h.scale,h.cap,⟨?_,?_,?_⟩,?_⟩
  · intro c hc
    apply h.normal.1
    unfold hits
    rw [Rename.classes_map]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · intro s good one
    have := h.normal.2.1 _ ((Rename.good_map P s).mpr good) (Rename.one_map P one)
    simpa [Rename.value_map] using this
  · intro s sm size cost one
    have := h.normal.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size])
      (by simp [cost]) (Rename.one_map P one)
    simpa [Rename.newValue_map] using this
  · intro s ne sp one
    have t := h.saves _ (by simpa using ne) ((Rename.simple_map P s).mpr sp) (Rename.one_map P one)
    simpa [Rename.newValue_map] using t

theorem Paid.pressure (q : Config) (lim : q.cost ≤ 137) (perm : q.ws.Perm (j::rest))
    (cert : Paid p u U M A) (sub : ∀ k, hits cls u k → hits cls j k) :
    U*cycleCost j + Payment.full p - M + A ≤ 137*U + Payment.value p j := by
  have only (w : List V) (h : atMostOne cls j w) : atMostOne cls u w :=
    fun x y hx wx hy wy => h _ _ (sub x hx) wx (sub y hy) wy
  have bill := Payment.cycleRoot p q.p j q.ws rest q.tree perm U 0 (M-A) (by
    intro one
    have k := cert.saves q.p q.nonempty q.distinct (only _ one)
    omega) (by
    intro w m one
    obtain ⟨s,t⟩ := Payment.cycleInfo _ _ q.tree w (perm.mem_iff.mpr (.tail _ m))
    exact Payment.attachedTest _ _ _ _ _ _ cert.scale cert.cap (by decide)
      cert.normal.2.1 cert.normal.2.2 (only _ one) s t)
  have top := Int.mul_le_mul_of_nonneg_left lim cert.scale
  unfold Config.cost at top
  omega

end Seven.PositiveBridge.High
