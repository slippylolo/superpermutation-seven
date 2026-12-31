import ScaleForecast
import SevenPlus.PriceTree
import SevenPlus.DirectGate

namespace Seven.Scale
open Direct Prefix Reflection ClassTree EndNames


def assign (P : Rename.Perm) (d : Code) (r : Rate) : Prices :=
  { p := Rename.pull P (Dense.price d.c.p)
    scale := d.c.unit
    epsilon := 0
    allowance := d.x
    maximum := r.maximum
    D := r.discount
    penalty := by omega
    monotone := r.monotone }

theorem pay (d : Code) (r : Rate) (P : Rename.Perm) (h : Eligible q s b)
    (profs : ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w)
    (eq : terminal s = a++f) (here : names (move P a)=d.label)
    (eco : Extend.economic d = true)
    (front : Payment.value (Dense.price d.c.p) (states (move P f)) -
      (d.c.unit:Int)*((units (terminal s):Int)-units a) ≤
      d.x + due r (units (terminal s)) (score (terminal s)))
    (back : Payment.value (Dense.price d.c.p) (states (move P b)) -
      (d.c.unit:Int)*backCost b (terminal s) ≤
      max (-(r.maximum:Int)) (-(r.discount (((states b).length:Int)-5*backCost b (terminal s)) (actual b (terminal s)) (backCost b (terminal s))))) :
    Reflection.Pass (assign P d r) q b (terminal s) a f := by
  have H := h.2.2.2.2.2
  simp only [Extend.economic,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at eco
  obtain ⟨⟨⟨⟨⟨cost,_,fee⟩,msk⟩,zero⟩,strict⟩,cycle⟩ := eco
  have law := lawful_move P a (firstLaw a f (eq ▸ suffix_law H.allowed ⟨b,H.split.symm⟩))
  have fix := fixed d law here msk
  rw [move_states] at fix
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k mem
    have hit : hits cls ((states a).map (Rename.state P)) (Rename.cell P k) := by
      unfold hits
      rw [Rename.classes_map]
      exact List.mem_map.mpr ⟨k,mem,rfl⟩
    have bit := (fix _).mpr hit
    have test := zero _ (List.mem_range.mpr (Index.cId_lt (Rename.cell P k)))
    change d.c.p (Index.cId (Rename.cell P k)) = 0
    simpa [bit] using test
  · have cy := MicroGate.cycleRename q (by simp [h.2.2.1]) h.2.2.2.1 profs P fix cycle
    simpa only [assign,fee,Int.ofNat_zero] using cy
  · exact r.cap _ _ _
  · rw [cost,←here,weight_named _ law,units_move] at strict
    simp only [assign,Rename.full_map,d.c.full]
    omega
  · rw [move_states,← Rename.value_map] at front
    simpa only [planned,assign,Int.zero_mul,Int.sub_zero,due_ok] using front
  · rw [move_states,← Rename.value_map] at back
    exact back
end Seven.Scale
