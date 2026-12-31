import SevenPlus.EndSound
import SevenPlus.Active
import SevenPlus.Fives
namespace Seven.Reflection
open ClassTree Prefix

theorem Profile.shortListed (h : Profile q rs b) (mn : q.minimal)
    (short : units (terminal rs) ≤ 30) :
    ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
      (terminal rs).map (token f) ∈ (Beginnings.Short.candidates 30) := by
  obtain ⟨f,inj,small,t,z,e,tr,w,c⟩ := h.traceTerminal
  refine ⟨f,inj,small,?_⟩
  have all := h.fivesCost mn
  have limit := h.budget
  unfold slack at limit
  have eq := congrArg (fun ys : List Beginnings.Row =>
    (ys.filter (fun r => r.2 == 5)).length) e
  simp [List.filter_map,token,Function.comp_def,Beginnings.fixed] at eq
  have counts : fives rs = fives b + fives (terminal rs) := by
    have k := congrArg fives h.split
    simpa [fives,List.filter_append] using k
  unfold fives at counts all
  rw [e]
  exact Beginnings.Short.complete tr [Beginnings.fixed] 0 30
    (by omega) (by unfold Beginnings.Short.five; omega) (by simp;omega)

structure EndPass (q : Config) (r a : List Row) (p : K → Nat) (U eps x : Int) : Prop where
  nonneg : 0 ≤ eps
  zero : ∀ i, hits cls (states a) i → p i = 0
  cycles : ∀ w ∈ q.ws, atMostOne cls (states a) w →
    Payment.newValue p w ≤ (U+eps)*cycleCost w
  strict : U*(units a : Int) + Payment.full p > U*137 + x
  back : Payment.value p (states r) - U*backCost r a ≤ x - eps*attached q

theorem Profile.endReject (h : Profile q rs b) (fix : rs = r ++ a) :
    ¬ EndPass q r a p U eps x := by
  intro ok
  have kernel : states r ++ states a = q.p := by
    rw [←h.represents,fix]
    simp [states]
  have pathUnits : openCost q.p = units rs := by
    have eq := h.represents
    have law := h.allowed
    cases rs with
    | nil => exact False.elim (q.nonempty eq.symm)
    | cons r ts => rw [←eq]; exact (rowAccounts _ _ law).2
  have parts := Payment.treeCost q.p q.ws
  have same : Payment.sum cycleCost q.ws = attached q := by
    unfold ClassTree.cost openCost attached at *
    omega
  have cost137 : ClassTree.cost delta q.p q.ws = 137 := by
    have := h.total
    omega
  have sz := unitsAdd r a
  rw [←fix] at sz
  have charges : backCost r a + (units a : Int) = openCost (states r ++ states a) := by
    rw [kernel,pathUnits]; unfold backCost; omega
  have one : ∀ w ∈ q.ws, atMostOne cls (states r ++ states a) w →
      Payment.newValue p w ≤ (U+eps)*cycleCost w := by
    intro w m ht
    apply ok.cycles w m
    have sub : ∀ i, hits cls (states a) i → hits cls (states r ++ states a) i := by
      simp only [hits,List.map_append,List.mem_append]
      exact fun _ here => .inr here
    exact fun i j ia iw ja jw => ht i j (sub i ia) iw (sub j ja) jw
  exact Payment.singleArm p (states a) (states r) q.ws (by rw [kernel]; exact q.tree)
    U eps (units a) (backCost r a) x (attached q) charges (by rw [kernel]; exact cost137)
    ok.nonneg (by omega) ok.zero one ok.strict ok.back

def EndPaid (label : List Beginnings.Row) : Prop :=
  ∀ q rs b, Eligible q rs b → units (terminal rs) ≤ 30 → ∀ f : Naming,
    Function.Injective f → (∀ i, f i < 7) → (terminal rs).map (token f) = label →
    ∃ r a p U eps x, rs = r ++ a ∧ (terminal rs).IsSuffix a ∧ EndPass q r a p U eps x

theorem longIfPaid (paid : ∀ label ∈ (Beginnings.Short.candidates 30), EndPaid label) :
    LongEnds := by
  intro q rs b h
  by_cases yes : 31 ≤ units (terminal rs)
  · exact yes
  have short : units (terminal rs) ≤ 30 := by omega
  have profile := h.2.2.2.2.2
  obtain ⟨f,inj,small,mem⟩ := profile.shortListed h.1 short
  obtain ⟨r,a,p,U,eps,x,fix,_,price⟩ := paid _ mem q rs b h short f inj small rfl
  exact False.elim (profile.endReject fix price)

end Seven.Reflection
