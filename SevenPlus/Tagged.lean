import SevenPlus.Lifted
import SevenPlus.Indexed
import SevenPlus.Payment

namespace Seven.Dense
open Prefix ClassTree
def encoding : Encoding := ⟨Index.vId,Index.vId_lt,Index.turn_eq,Index.next_eq⟩
def liftRow := encoding.lift
def price (p : Nat → Nat) := p ∘ Index.cId
def mark (p : Nat → Nat) (v : V) := Fast.tag p (Index.cId (cls v))
def fwd (u m : Nat) (p : Nat → Nat) := Fast.table u m Index.cls p
def bwd (u m : Nat) (p : Nat → Nat) := Fast.table u m (Index.cls ∘ Index.reverse) p

variable (u m : Nat) (p : Nat → Nat)

theorem tagF : encoding.tag Index.cls p = mark p := by
  funext v
  simp [Encoding.tag,encoding,Index.cls_eq,mark]

theorem payF : encoding.pay Index.cls p = price p ∘ cls := by
  funext v
  simp [Encoding.pay,encoding,Index.cls_eq,price]

theorem tagB : encoding.tag (Index.cls ∘ Index.reverse) p ∘ rev = mark p := by
  funext v
  simp [Encoding.tag,encoding,Index.reverse_eq (rev v) (rev (rev v)) rfl,Index.cls_eq,mark]

theorem payB : encoding.pay (Index.cls ∘ Index.reverse) p ∘ rev = price p ∘ cls := by
  funext v
  simp [Encoding.pay,encoding,Index.reverse_eq (rev v) (rev (rev v)) rfl,Index.cls_eq,price]

theorem rowInfoF (r : Row) (h : sized r) :
    let f := Fast.info (fwd u m p) (liftRow r)
    (∀ i, f.mask.testBit i = true ↔ i ∈ (visits r).map (mark p)) ∧
    f.pay = ((visits r).map (price p ∘ cls)).sum ∧
    f.last = Index.vId (last r) ∧
    (((visits r).map (mark p)).Nodup → f.distinct = true) := by
  have a := encoding.accurate Index.cls p r.1 r.2 h.2
  rw [tagF,payF] at a
  exact ⟨a.1,a.2.1,a.2.2.1 h.1,a.2.2.2⟩

theorem markND (q w : List V) (sp : simple cls w) (one : atMostOne cls q w)
    (zero : ∀ a, price p a = 0 → hits cls q a) : (w.map (mark p)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp sp)
  intro x y hx hy ne eq
  have sx := Index.cId_lt (cls x)
  have sy := Index.cId_lt (cls y)
  by_cases zx : p (Index.cId (cls x)) = 0 <;>
    by_cases zy : p (Index.cId (cls y)) = 0
  · exact ne (one _ _ (zero _ zx) (List.mem_map.mpr ⟨x,hx,rfl⟩)
      (zero _ zy) (List.mem_map.mpr ⟨y,hy,rfl⟩))
  · simp [mark,Fast.tag,zx,zy] at eq; omega
  · simp [mark,Fast.tag,zx,zy] at eq; omega
  · exact ne (Index.cId_inj (by simpa [mark,Fast.tag,zx,zy] using eq))

theorem markFresh (w : List V) (nz : ∀ a, hits cls w a → price p a ≠ 0) :
    720 ∉ w.map (mark p) := by
  intro h
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
  have z : p (Index.cId (cls v)) ≠ 0 := nz _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  have := Index.cId_lt (cls v)
  simp [mark,Fast.tag,z] at eq
  omega

theorem liftValidF (q : List V) (rs : List Row) (h : Valid rs)
    (one : atMostOne cls q (states rs)) (zero : ∀ a, price p a = 0 → hits cls q a) :
    Fast.valid (fwd u m p) (rs.map liftRow) := by
  apply encoding.valid Index.cls p u m rs h
  rw [tagF]
  exact markND p q _ h.simple one zero

theorem liftValidB (q : List V) (rs : List Row) (h : Valid rs)
    (one : atMostOne cls q (states rs)) (zero : ∀ a, price p a = 0 → hits cls q a) :
    Fast.valid (bwd u m p) ((back rs).map liftRow) := by
  apply encoding.valid _ p u m _ h.mirror
  rw [states_back h.sizes,List.map_map,tagB,List.map_reverse]
  exact (List.reverse_perm _).nodup_iff.mpr (markND p q _ h.simple one zero)

theorem armFreshF (rs : List Row) (h : Sizes rs) (nz : ∀ a, hits cls (states rs) a → price p a ≠ 0) :
    ∀ a ∈ rs.map liftRow, Fast.bit 720 &&& (Fast.info (fwd u m p) a).mask = 0 := by
  apply encoding.fresh Index.cls p u m rs h
  rw [tagF]
  exact markFresh p _ nz

theorem armFreshB (rs : List Row) (h : Sizes rs) (nz : ∀ a, hits cls (states rs) a → price p a ≠ 0) :
    ∀ a ∈ (back rs).map liftRow, Fast.bit 720 &&& (Fast.info (bwd u m p) a).mask = 0 := by
  apply encoding.fresh _ p u m _ (back_sizes h)
  rw [states_back h,List.map_map,tagB,List.map_reverse,List.mem_reverse]
  exact markFresh p _ nz

theorem sumValue (w : List V) :
    (((w.map (price p ∘ cls)).sum : Nat) : Int) = Payment.value (price p) w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih,Payment.value,Payment.weight]

theorem paymentsF (rs : List Row) (h : Sizes rs) :
    (Fast.payments (fwd u m p) (rs.map liftRow) : Int) = Payment.value (price p) (states rs) := by
  unfold fwd liftRow
  rw [encoding.payments _ _ _ _ _ h,payF,sumValue]

theorem paymentsB (rs : List Row) (h : Sizes rs) :
    (Fast.payments (bwd u m p) ((back rs).map liftRow) : Int) = Payment.value (price p) (states rs) := by
  unfold bwd liftRow
  rw [encoding.payments _ _ _ _ _ (back_sizes h),states_back h,List.map_map,payB,
    List.map_reverse,List.sum_reverse,sumValue]
end Seven.Dense
