import TinyTests
import CrossWalk
import SevenPlus.LeadRows
namespace Seven.PositiveBridge
set_option maxRecDepth 8192
open Prefix ClassTree Cuts.Early.Interval

private theorem sumRows (sz : Dense.Sizes a) :
    Walk.sum trial.ordinary (Lead.ids a) = surplus (Dense.price trial.p) 100000 a := by
  have k := Dense.paymentsF trial.unit trial.cap trial.p a sz
  unfold Walk.sum surplus Lead.ids
  rw [List.length_map]
  change (Fast.payments _ _ : Int) = _ at k
  exact congrArg (fun n : Int => n-100000*(a.length:Int)) k

private theorem split (e : Lead.ids mid = a++b) :
    ∃ l r, mid = l++r ∧ Lead.ids l = a ∧ Lead.ids r = b := by
  refine ⟨mid.take a.length,mid.drop a.length,(List.take_append_drop ..).symm,?_,?_⟩
  · unfold Lead.ids at *;rw [List.map_take,e]; simp
  · unfold Lead.ids at *;rw [List.map_drop,e]; simp

theorem wanted (v : Dense.Valid mid)
    (hit : Crossing (Dense.price trial.p) 100000 mid) :
    Walk.Wanted trial.ordinary (Lead.ids mid) := by
  have unit : (trial.ordinary.unit:Int) = 100000 := rfl
  refine ⟨by rw [unit,sumRows v.sizes];exact hit.over,?_,?_,?_⟩
  · intro a b eq non
    obtain ⟨l,r,e,rfl,rfl⟩ := split eq
    rw [sumRows (e ▸ v).parts.1.sizes]
    exact hit.up e (by intro h; simp [Lead.ids,h] at non)
  · intro a b eq non
    obtain ⟨l,r,e,rfl,rfl⟩ := split eq
    rw [unit,sumRows (e ▸ v).parts.1.sizes]
    have n : r ≠ [] := by intro h;simp [Lead.ids,h] at non
    exact hit.proper [] l r e (by rw [e,List.length_append];have := List.length_pos_iff.mpr n;omega)
  · intro a b eq non
    obtain ⟨l,r,e,rfl,rfl⟩ := split eq
    rw [unit,sumRows (e ▸ v).parts.2.sizes]
    have n : l ≠ [] := by intro h;simp [Lead.ids,h] at non
    exact hit.proper l r [] (by simpa using e)
      (by rw [e,List.length_append];have := List.length_pos_iff.mpr n;omega)

def walkStarts (offer : Walk.Path → Bool) (starts : List Nat) :=
  starts.all (Walk.checkAt (Sole.stored trial.ordinary) offer 721)

theorem coveredStart (fixed : trial.fixed j) (v : Dense.Valid (r::rs))
    (one : atMostOne cls j (states (r::rs)))
    (hit : Crossing (Dense.price trial.p) 100000 (r::rs))
    (covered : walkStarts offer starts = true) (here : Index.vId r.1 ∈ starts) :
    offer (Lead.ids (r::rs)) = true := by
  have zero (a : K) (e : Dense.price trial.p a = 0) : hits cls j a := by
    apply (fixed _).mp
    have ok := trialChecked
    simp only [trialOK,Bool.and_eq_true,List.all_eq_true] at ok
    have z := ok.2 _ (List.mem_range.mpr (Index.cId_lt a))
    change trial.p (Index.cId a) = 0 at e
    simpa [e] using z
  have valid := Dense.liftValidF trial.unit trial.cap trial.p j (r::rs) v one zero
  have has := List.all_eq_true.mp covered _ here
  rw [Sole.stored_eq] at has
  exact Walk.at_ok (r:=Dense.liftRow r) (rs:=Lead.ids rs) has valid (wanted v hit)
end Seven.PositiveBridge
