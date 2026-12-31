import SevenPlus.SoleTest
import SevenPlus.Small
import SevenPlus.Support
import SevenPlus.Tagged
import SevenPlus.Effective
import SevenPlus.MotifRows

namespace Seven.Sole
open ClassTree Prefix Prices135

def excludes (u : List V) : Prop :=
  ∃ p : K → Nat, ∃ m : Int, m ≤ 100000 ∧
    Payment.value p u = 0 ∧
    Payment.cheapTest p u 100000 m ∧
    13600000 + m < Payment.full p + 100000 * (openCost u + 1)

theorem pull (a : Rename.Perm) (u : List V) (h : excludes (u.map (Rename.state a))) :
    excludes u := by
  obtain ⟨p,m,cap,z,h,t⟩ := h
  refine ⟨Rename.pull a p,m,cap,by simpa [Rename.value_map] using z,?_,
    by simpa [Rename.full_map] using t⟩
  intro v good one
  have hh := h _ ((Rename.good_map a _).mpr good) (Rename.one_map a one)
  simpa [Rename.value_map] using hh

def Card.cert (c : Card) : Cert := ⟨c.rows,c.p,c.maximum,0,0⟩

private theorem mask_eq (rs : List Fast.Row) : mask rs = Cert.seedMask rs := by
  induction rs <;> simp_all [mask,Cert.seedMask]

theorem covered (rs : List Row) (hv : Dense.Valid rs)
    (r : openCost (states rs) = rs.length) (c : Card)
    (same : rs.map Dense.liftRow = c.rows) (ok : valid c) :
    excludes (states rs) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, stored_eq] at ok
  obtain ⟨⟨⟨cap,ineq⟩,zeros⟩,scan⟩ := ok
  have inj : Function.Injective Index.cId := fun _ _ h => Index.cId_inj h
  have matchZero (i : K) : Dense.price c.p i = 0 ↔ hits cls (states rs) i := by
    have t := zeros _ (Index.cId_lt i)
    rw [mask_eq] at t
    have h := seedSpec Dense.encoding Index.cId Index.cls_eq inj c.cert rs hv.sizes same i
    rw [← h,Cert.inSeed,← Cert.seedMask_spec]
    change c.p (Index.cId i) = 0 ↔ (Cert.seedMask c.rows).testBit (Index.cId i) = true
    rw [← of_decide_eq_true t]
    simp
  refine ⟨Dense.price c.p,c.maximum,by omega,Payment.zeroValue _ _ (fun i => (matchZero i).mpr),?_,?_⟩
  · intro x good one
    obtain ⟨xs,eq,v,n⟩ := Dense.packGood good
    rw [←eq] at one
    have h := Fast.generic _ 720 scan _ (Dense.liftValidF 100000 c.maximum c.p _ xs v one
      (fun i => (matchZero i).mp))
    have pay := Dense.paymentsF 100000 c.maximum c.p xs v.sizes
    rw [List.length_map] at h
    change Fast.payments (Dense.fwd 100000 c.maximum c.p) (xs.map Dense.liftRow)
        ≤ xs.length * 100000 + c.maximum at h
    rw [eq] at pay
    omega
  · have t := total Index.cId c.p (universePerm _ inj Index.cId_lt Index.cId_surj)
    change Payment.full (Dense.price c.p) = _ at t
    have len := congrArg List.length same
    simp only [List.length_map] at len
    omega

def toID (t : Micro.Token) : Fast.Row := (Index.rank t.1,t.2)

def tests (cs : List Card) :=
  ∀ motif ∈ ShortMotifs.prototypes, motif.length = 16 →
    ∃ c ∈ cs, motif.map toID = c.rows

theorem sixteen (cs : List Card) (cov : tests cs) (decision : cs.all valid)
    (u : List V) (good : Cuts.good u) (length16 : openCost u = 16)
    (positive : 0 < Cuts.score u) : excludes u := by
  obtain ⟨rs,e,hv,n⟩ := Dense.packGood good
  subst u
  cases rs with
  | nil => simp at n; omega
  | cons x xs =>
    let p := Rename.normalize x.1
    let y := Rename.row p x
    let ys := xs.map (Rename.row p)
    have hva : Dense.Valid (y::ys) := Rename.valid_map p _ hv
    have first : asWord y.1 = ShortHoles.unit := Rename.normalized_word x.1
    have stateEq : states (y::ys) = (states (x::xs)).map (Rename.state p) :=
      Rename.states_map p (x::xs)
    have a := congrArg List.length stateEq
    have b : (y::ys).length=(x::xs).length := by simp [ys]
    have cost : openCost (states (y::ys)) = (y::ys).length := by rw [stateEq,Rename.openCost_map,n,b]
    obtain ⟨steps,l,tr,tk⟩ :=
      ShortMotifs.encodeRows y ys hva.sizes hva.edges hva.simple
    have simpleTrace := asWord_simple _ hva.simple
    have pos : 21*(steps.length+1) < 4*(ShortHoles.trace (asWord y.1) steps).length := by
      rw [tr,List.length_map]
      simp only [List.length_map] at a
      unfold Cuts.score Cuts.earning Cuts.charge at positive
      omega
    have mem := ShortMotifs.steps steps (asWord y.1) (by omega) (tr.symm ▸ simpleTrace) pos
    rw [←first,tk] at mem
    obtain ⟨c,m,same⟩ := cov _ mem (by simp only [List.length_map];omega)
    simp only [List.map_map] at same
    have hit := covered _ hva cost c same (List.all_eq_true.mp decision c m)
    rw [stateEq] at hit
    exact pull p _ hit

end Seven.Sole
