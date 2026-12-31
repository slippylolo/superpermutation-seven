import TinyTests
namespace Seven.PositiveBridge
open ClassTree Prefix Cuts.Early.Interval Reflection

private theorem turn (sz : Dense.Sizes a) : states (Dense.back a) = flip (states a) :=
  Dense.states_back sz

private theorem payment (sz : Dense.Sizes a) :
    surplus p U (Dense.back a) = surplus (MovePrice.reflected p) U a := by
  rw [surplus,turn sz,surplus,MovePrice.value_flip,Dense.back_length]

theorem Duet.flipBack (sz : Dense.Sizes m) (h : Duet (flip j) (Dense.back m) p U A) :
    Duet j m (MovePrice.reflected p) U A := by
  refine ⟨h.scale,?_,?_,?_,?_,?_⟩
  · intro c hit
    apply h.zero
    simpa [turn sz,hit_flip] using hit
  · intro v sp len cost one two
    have := h.lines (flip v) (rev_simple v sp) (by simp [len]) (by simp [cost])
      (MovePrice.one_flip one) (by rw [turn sz]; exact MovePrice.one_flip two)
    simpa [MovePrice.newValue_flip] using this
  · intro v gd one two
    have := h.strings (flip v) (MovePrice.good_flip v gd) (MovePrice.one_flip one)
      (by rw [turn sz]; exact MovePrice.one_flip two)
    simpa [MovePrice.value_flip,Cuts.charge,MovePrice.cost_flip] using this
  · intro l r v only
    have eq : Dense.back r ++ Dense.back m ++ Dense.back l = Dense.back (l++m++r) := by simp
    have := h.arms (Dense.back r) (Dense.back l) (by rw [eq];exact v.mirror)
      (by rw [eq,turn v.sizes]; exact MovePrice.one_flip only)
    rw [payment v.parts.2.sizes,payment v.parts.1.parts.1.sizes] at this
    omega
  · simpa [MovePrice.full_flip] using h.strict
end Seven.PositiveBridge
