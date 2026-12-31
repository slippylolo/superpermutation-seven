import SevenPlus.OrientedWord
import SevenPlus.Payment

namespace Seven.Reflection
open ClassTree Prefix

structure Prices where
  p : K → Nat
  scale : Int
  epsilon : Int
  allowance : Int
  maximum : Int
  D : Int → Int → Int → Int
  penalty : 0 ≤ epsilon
  monotone : ∀ g y c g' y' c', g ≤ g' → y ≤ y' → c ≤ c' → D g y c ≤ D g' y' c'

def endGain (t : List Row) : Int := (states t).length - 5*(units t : Int)
def backCost (b t : List Row) : Int := (charged b t).length

noncomputable def planned (z : Prices) (t : List Row) :=
  z.D (35-endGain t) (prediction t) (beforeLower t)

noncomputable def observed (z : Prices) (b t : List Row) :=
  z.D ((states b).length - 5*backCost b t) (actual b t) (backCost b t)

structure Pass (z : Prices) (q : Config) (b t a f : List Row) : Prop where
  zero : ∀ i, hits cls (states a) i → z.p i = 0
  cycles : ∀ w ∈ q.ws, atMostOne cls (states a) w →
    Payment.newValue z.p w ≤ (z.scale + z.epsilon)*cycleCost w
  cap : planned z t ≤ z.maximum
  strict : z.scale*(units a : Int) + Payment.full z.p > z.scale*137 + z.allowance
  front : Payment.value z.p (states f) - z.scale*((units t : Int) - units a) ≤
    z.allowance + planned z t - z.epsilon*slack t
  back : Payment.value z.p (states b) - z.scale*backCost b t ≤
    max (-z.maximum) (-(observed z b t))

theorem Profile.reject (h : Profile q rs b) (a f : List Row)
    (fixed : terminal rs = a ++ f) (z : Prices) : ¬ Pass z q b (terminal rs) a f := by
  intro ok
  let t := terminal rs
  have kernel : states b ++ states a ++ states f = q.p := by
    have split : rs = b ++ a ++ f := by rw [List.append_assoc,←fixed,←h.split]
    rw [←h.represents,split]
    simp only [states,List.flatMap_append]
  have pathUnits : openCost q.p = units rs := by
    have eq := h.represents
    have law := h.allowed
    cases rs with
    | nil => exact False.elim (q.nonempty eq.symm)
    | cons r ts => rw [←eq]; exact (rowAccounts _ _ law).2
  have total := h.total
  have parts := Payment.treeCost q.p q.ws
  have same : Payment.sum cycleCost q.ws = attached q := by
    unfold ClassTree.cost openCost attached at *
    omega
  have cost137 : ClassTree.cost delta q.p q.ws = 137 := by omega
  have budget : Payment.sum cycleCost q.ws ≤ slack t := by rw [same]; exact h.budget
  have sizes := unitsAdd b t
  rw [←h.split] at sizes
  have charges : backCost b t + (units a : Int) + ((units t : Int)-units a) =
      openCost (states b ++ states a ++ states f) := by
    rw [kernel,pathUnits]; unfold backCost; omega
  have dom : planned z t ≤ observed z b t := by
    apply z.monotone
    · exact h.beforeGain
    · have := h.forecast; unfold t; omega
    · exact h.beforeCost
  have one : ∀ w ∈ q.ws, atMostOne cls (states b ++ states a ++ states f) w →
      Payment.newValue z.p w ≤ (z.scale+z.epsilon)*cycleCost w := by
    intro w mem all
    apply ok.cycles w mem
    have sub : ∀ i, hits cls (states a) i → hits cls (states b ++ states a ++ states f) i := by
      simp only [hits,List.map_append,List.mem_append]
      exact fun _ x => .inl (.inr x)
    exact fun i j ia iw ja jw => all i j (sub i ia) iw (sub j ja) jw
  exact Payment.arms z.p (states a) (states b) (states f) q.ws (by rw [kernel]; exact q.tree)
    z.scale z.epsilon (units a) (backCost b t) ((units t : Int)-units a)
    z.allowance (slack t) (planned z t) z.maximum (observed z b t) charges
    (by rw [kernel]; exact cost137) z.penalty budget ok.zero one ⟨ok.cap,dom⟩
    ok.strict ok.front ok.back

theorem uncovered (w : W) (perm : Almanac.IsSuperpermutation 7 w) (short : w.length < 5902)
    (preliminary : ∀ q : Config, q.minimal → tertiary q → q.cost ≤ 137 →
      137 ≤ Cuts.discounted q.p q.ws ∧ (∀ v ∈ q.ws, Cuts.gain v ≤ 0)) :
    ∃ q rs b, q.minimal ∧ tertiary q ∧ q.cost = 137 ∧
      137 ≤ Cuts.discounted q.p q.ws ∧ (∀ v ∈ q.ws, Cuts.gain v ≤ 0) ∧
      Profile q rs b ∧ ∀ a f, terminal rs = a ++ f → ∀ z, ¬ Pass z q b (terminal rs) a f := by
  obtain ⟨q,mn,third,hi,orient⟩ := orientedWord w perm short
  obtain ⟨lo,np⟩ := preliminary q mn third hi
  obtain ⟨q',rs,b,_,m,t,c,d,g,h⟩ := orient lo np
  exact ⟨q',rs,b,m,t,c,d,g,h,h.reject⟩

end Seven.Reflection
