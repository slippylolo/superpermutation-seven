import SevenPlus.Score
import SevenPlus.Extremal
namespace Seven.Prefix
open ClassTree

def terminal : List Row → List Row
  | [] => []
  | r :: rs =>
    let ts := terminal rs
    if score ts < score (r :: rs) then r :: rs else ts

def below (s : Int) : List Row → Prop
  | [] => 0 < s
  | r :: rs => score (r :: rs) < s ∧ below s rs

theorem bestScore (rs : List Row) : score rs ≤ score (terminal rs) := by
  cases rs with
  | nil => exact Int.le_refl _
  | cons r rs => simp only [terminal]; split <;> omega

theorem boundedTail (rs : List Row) (s : Int) (h : score (terminal rs) < s) : below s rs := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    have := bestScore (r :: rs)
    refine ⟨by omega,ih ?_⟩
    simp only [terminal] at h
    split at h <;> omega

theorem terminalSpec (rs : List Row) (law : lawful rs) (apartRows : rs.Pairwise apart) :
    (terminal rs).IsSuffix rs ∧ lawful (terminal rs) ∧ (terminal rs).Pairwise apart ∧
    heavies (terminal rs) ≤ heavies rs ∧
    ∀ r ts, terminal rs = r :: ts → below (score (r :: ts)) ts := by
  induction rs with
  | nil => simp [terminal,lawful]
  | cons r rs ih =>
    simp only [terminal]
    split
    · rename_i lt
      refine ⟨⟨[],rfl⟩,law,apartRows,by omega,?_⟩
      intro x tail eq; cases eq
      exact boundedTail rs _ lt
    · have tail : lawful rs := by cases rs with
        | nil => trivial
        | cons t ts => exact law.2.2
      have lower : heavies rs ≤ heavies (r :: rs) := by cases rs <;> simp [heavies]
      obtain ⟨⟨xs,eq⟩,ok,pa,n,b⟩ := ih tail (List.pairwise_cons.mp apartRows).2
      exact ⟨⟨r :: xs,by simp [eq]⟩,ok,pa,by omega,b⟩

theorem riseFrom (r : Row) (rs : List Row) (S : Int) (w q : Nat)
    (law : lawful (r :: rs)) (bd : below S rs)
    (atRow : S = (w : Int) + score (r :: rs) - (5*(r.2 : Int)-26))
    (cap : q + heavies (r :: rs) ≤ 12) : rises r w q rs := by
  induction rs generalizing r w q with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨_,leg,ok⟩ := law
    obtain ⟨lt,tail⟩ := bd
    obtain ⟨lo,hi⟩ := lawfulHead _ _ ok
    have d := leg.1
    rw [scoreStep] at atRow
    rw [heavies] at cap
    have pos : score (t :: ts) - (5*(t.2 : Int)-26) < S := by
      cases ts with
      | nil => rw [scoreSingle]; change 0 < S at tail; omega
      | cons a as => rw [scoreStep]; have := tail.1; omega
    refine ⟨leg,lo,hi,by omega,by omega,ih _ _ _ ok tail (by omega) (by omega)⟩

theorem strictTerminal (r : Row) (rs : List Row) (law : lawful (r :: rs))
    (bd : below (score (r :: rs)) rs) (cap : heavies (r :: rs) ≤ 12) :
    r.2 = 6 ∧ rises r 4 0 rs := by
  have hi := (lawfulHead r rs law).2
  have six : r.2 = 6 := by
    cases rs with
    | nil => change 0 < score [r] at bd; rw [scoreSingle] at bd; omega
    | cons t ts => have := bd.1; rw [scoreStep] at this; omega
  exact ⟨six,riseFrom r rs _ _ _ law bd (by omega) (by omega)⟩

theorem risesTake (r : Row) (w q : Nat) (rs : List Row) (h : rises r w q rs) (n : Nat) :
    rises r w q (rs.take n) := by
  induction n generalizing r w q rs with
  | zero => simp [rises]
  | succ n ih =>
    cases rs with
    | nil => trivial
    | cons t ts =>
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1, ih _ _ _ _ h.2.2.2.2.2⟩

theorem stateCount (rs : List Row) (law : lawful rs) :
    (states rs).length ≤ 6*rs.length := by
  induction rs with
  | nil => simp [states]
  | cons r rs ih =>
    have t := (lawfulHead r rs law).2
    have tail : lawful rs := by cases rs with
      | nil => trivial
      | cons x xs => exact law.2.2
    have h := ih tail
    simp only [states_cons,visits,List.length_map,List.length_range,
      List.length_append,List.length_cons]
    omega

theorem terminalBeginning (rs : List Row) (law : lawful rs) (pa : rs.Pairwise apart)
    (cap : heavies rs ≤ 12) (high : 38 ≤ score rs) (long : 31 ≤ units (terminal rs)) :
    29 ≤ (terminal rs).length ∧ beginning ((terminal rs).take 20) := by
  obtain ⟨_,ok,pair,fewer,b⟩ := terminalSpec rs law pa
  have large := bestScore rs
  have bound := stateCount _ ok
  have n : 29 ≤ (terminal rs).length := by
    unfold score at large high
    omega
  refine ⟨n,pair.take,?_⟩
  cases eq : terminal rs with
  | nil => simp [eq] at n
  | cons r ts =>
    rw [eq] at ok fewer n
    obtain ⟨full,up⟩ := strictTerminal _ _ ok (b _ _ eq) (by omega)
    exact ⟨r,ts.take 19,rfl,full,by simp at n ⊢; omega,risesTake _ _ _ _ up _⟩

theorem kernelBeginning (q : Config) (mn : q.minimal)
    (lo : 137 ≤ Cuts.discounted q.p q.ws) (hi : q.cost ≤ 137)
    (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0) :
    ∃ rs, packed rs ∧ states rs = q.p ∧ lawful rs ∧ rs.Pairwise apart ∧
      38 ≤ score rs ∧ heavies rs ≤ 12 ∧
      (31 ≤ units (terminal rs) → 29 ≤ (terminal rs).length ∧ beginning ((terminal rs).take 20)) := by
  obtain ⟨cap,hv,sc⟩ := Cuts.extremal q.nonempty q.distinct q.tree lo hi np
  obtain ⟨rs,pk,eq⟩ := packing q cap
  cases rs with
  | nil => exact False.elim (q.nonempty eq.symm)
  | cons r ts =>
    obtain ⟨law,pa,_⟩ := restrictions q mn [] _ _ pk eq.symm (by simp [entrySeam])
    obtain ⟨a,b⟩ := rowAccounts _ _ law
    rw [eq] at a b
    have h : heavies (r :: ts) ≤ 12 := by rw [← a]; exact hv
    have s : 38 ≤ score (r :: ts) := by unfold score; rw [eq,← b]; exact sc
    exact ⟨_,pk,eq,law,pa,s,h,terminalBeginning _ law pa h s⟩

end Seven.Prefix
