import SevenPlus.Increments
import SevenPlus.ScoreCap

namespace Seven.Reflection
open Prefix ClassTree

private theorem existsCost (w : Int) : ∃ m, w ≤ Q m ∧ ∀ i, w ≤ Q i → m ≤ i := by
  have hi := (Q_linear w.toNat).1
  exact least (fun i => w ≤ Q i) id ⟨w.toNat,by omega⟩

noncomputable def minCost (w : Int) : Nat := Classical.choose (existsCost w)

theorem minCost_spec (w : Int) :
    w ≤ Q (minCost w) ∧ ∀ i, w ≤ Q i → minCost w ≤ i :=
  Classical.choose_spec (existsCost w)

def slack (t : List Row) := min 72 (min (137 - (units t : Int)) (score t - 38))
def beforeLower (t : List Row) := 137 - (units t : Int) - slack t

noncomputable def prediction (t : List Row) : Nat :=
  if beforeLower t + (minCost (score t) : Int) > (units t : Int) then 1 else 0

def hasRise (b t : List Row) := ∃ u : List Int,
  u.IsPrefix (charged b t).reverse ∧ u.sum + 38 ≤ (charged b t).reverse.sum

noncomputable def actual (b t : List Row) : Nat := by
  classical exact if hasRise b t then 1 else 0

theorem sumRev (xs : List Int) : xs.reverse.sum = xs.sum := by
  induction xs <;> simp_all [Int.add_comm]

private theorem scoreAdd (b t : List Row) :
    score (b++t) = (charged b t).sum + score t := by
  rw [←ticks_score,ticks_append,List.sum_append,ticks_score]

theorem unitsAdd (b t : List Row) :
    units (b++t) = (charged b t).length + units t := by
  rw [←ticks_size,ticks_append,List.length_append,ticks_size]

theorem maximumBefore (rs b t : List Row) (eq : rs = b ++ t)
    (sz : Sizes rs) (law : lawful rs) (sp : simple cls (states rs))
    (dir : units (initial rs) ≤ units t)
    (lb : beforeLower t ≤ (charged b t).length)
    (pred : (units t : Int) < beforeLower t + minCost (score t)) :
    (initial rs).IsPrefix b := by
  obtain ⟨ip,_,top⟩ := initialSpec rs sz
  have bp : b.IsPrefix rs := ⟨t,eq.symm⟩
  rcases List.prefix_or_prefix_of_prefix ip bp with left | ⟨c,overlap⟩
  · exact left
  by_cases empty : c = []
  · simp [empty] at overlap; simp [←overlap]
  obtain ⟨z,endp⟩ := ip
  have whole : rs = b ++ c ++ z := by rw [overlap,endp]
  have same : t = c ++ z := List.append_cancel_left (by rw [←List.append_assoc,←whole,←eq])
  have tollEq : charged b t = charged b c := by
    unfold charged; rw [same,bridge_first _ _ _ empty]
  have peak := scoreAdd b c
  have full := scoreAdd b t
  rw [overlap] at peak
  rw [←eq,tollEq] at full
  have enough : score t ≤ score c := by omega
  have cap := intervalScoreBudget b c z (whole ▸ law) (whole ▸ sp) (Nat.le_refl (units c))
  have low := (minCost_spec (score t)).2 (units c) (Int.le_trans enough cap)
  have budget := unitsAdd b c
  rw [overlap,←tollEq] at budget
  omega

theorem comparison (rs b t : List Row) (eq : rs = b ++ t)
    (sz : Sizes rs) (law : lawful rs) (sp : simple cls (states rs))
    (dir : units (initial rs) ≤ units t) (high : 38 ≤ score rs)
    (lb : beforeLower t ≤ (charged b t).length) :
    prediction t ≤ actual b t := by
  classical
  unfold prediction
  split
  · rename_i pred
    have peak := maximumBefore rs b t eq sz law sp dir lb pred
    obtain ⟨tail,h⟩ := ticks_prefix peak
    have pos := (initialSpec rs sz).2.2
    have rise : hasRise b t := by
      let u := tail ++ bridge b t
      have values : charged b t = ticks (initial rs) ++ u := by
        unfold u charged; rw [←h,List.append_assoc]
      refine ⟨u.reverse,⟨(ticks (initial rs)).reverse,by simp only [values,List.reverse_append]⟩,?_⟩
      simp only [sumRev,values,List.sum_append,ticks_score]
      omega
    simp [actual,rise]
  · exact Nat.zero_le _

def attached (q : Config) := (tours delta q.ws : Int) - added q.ws
def loss (q : Config) := -Cuts.total Cuts.gain q.ws

private theorem gainTotal (ws : List (List V)) :
    Cuts.total Cuts.gain ws = added ws - 5*((tours delta ws : Int) - added ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [Cuts.total,tours,List.map_cons,List.sum_cons,Cuts.gain,Cuts.mass,added,
      cycleCost] at ih ⊢
    omega

private theorem lossNonneg (q : Config) (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0) :
    0 ≤ loss q := by
  have h : ∀ ws : List (List V), (∀ w ∈ ws, Cuts.gain w ≤ 0) →
      Cuts.total Cuts.gain ws ≤ 0 := by
    intro ws ok
    induction ws with
    | nil => simp [Cuts.total]
    | cons w ws ih =>
      have a := ok w (.head _)
      have b := ih (fun t m => ok t (.tail _ m))
      simp only [Cuts.total,List.map_cons,List.sum_cons] at *
      omega
  unfold loss
  have := h q.ws np
  omega

theorem profile (q : Config) (cost : q.cost = 137) (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0)
    (rs : List Row) (eq : states rs = q.p) (law : lawful rs) :
    (units rs : Int) + attached q = 137 ∧
      score rs = 38 + attached q + 5*loss q ∧
      0 ≤ loss q ∧ 0 ≤ attached q ∧ attached q ≤ 72 := by
  have rows : openCost q.p = units rs := by
    cases rs with
    | nil => exact False.elim (q.nonempty eq.symm)
    | cons r ts => rw [←eq]; exact (rowAccounts _ _ law).2
  have n := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [catalogue.size,List.length_map] at n
  have size := openDensity q.p q.distinct
  have gains := gainTotal q.ws
  have losses := lossNonneg q np
  have pos := omissionCost q [] (by simp) (by simp)
  simp only [List.length_nil,Int.natCast_zero] at pos
  simp only [Config.cost,ClassTree.cost,openCost,attached,loss,score,eq] at *
  omega

theorem profileBounds (q : Config) (cost : q.cost = 137)
    (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0)
    (rs b : List Row) (eq : states rs = q.p) (law : lawful rs)
    (split : rs = b ++ terminal rs) :
    attached q ≤ slack (terminal rs) ∧
      beforeLower (terminal rs) ≤ (charged b (terminal rs)).length ∧
      35 - ((states (terminal rs)).length - 5*(units (terminal rs) : Int)) ≤
        (states b).length - 5*((charged b (terminal rs)).length : Int) := by
  obtain ⟨total,sc,nonneg,_,cap⟩ := profile q cost np rs eq law
  have high := bestScore rs
  have unitsEq := unitsAdd b (terminal rs)
  rw [←split] at unitsEq
  have count : (states rs).length = (states b).length + (states (terminal rs)).length := by
    have e := congrArg (fun x => (states x).length) split
    simpa only [states,List.flatMap_append,List.length_append] using e
  simp only [beforeLower,slack,score] at *
  omega

end Seven.Reflection
