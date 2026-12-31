import SevenPlus.MicroCycle
import SevenPlus.Accounts

namespace Seven.Micro
open Prefix ClassTree

private theorem surcharges (ws : List (List V)) :
    0 ≤ Cuts.total Cuts.surcharge ws ∧
    (Cuts.total Cuts.surcharge ws = 0 → ∀ w ∈ ws, Cuts.light w 2) := by
  induction ws with
  | nil => simp [Cuts.total]
  | cons w ws ih =>
    rw [Cuts.total_cons]
    by_cases low : Cuts.light w 2
    · have eq : Cuts.surcharge w = 0 := by simp [Cuts.surcharge,low]
      rw [eq,Int.zero_add]
      exact ⟨ih.1,by simp only [List.forall_mem_cons]; exact fun e => ⟨low, ih.2 e⟩⟩
    · have eq : Cuts.surcharge w = 1 := by simp [Cuts.surcharge,low]
      rw [eq]
      omega

theorem noHeavy (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws) :
    path Cuts.extra q.p = 0 ∧ ∀ w ∈ q.ws, Cuts.light w 2 := by
  obtain ⟨nonneg,all⟩ := surcharges q.ws
  unfold Cuts.discounted Cuts.surplus at lb
  unfold Config.cost at lim
  exact ⟨by omega,all (by omega)⟩

theorem treeCycles (t : attaches cls R ws) : ∀ w ∈ ws, simple cls w ∧ 2 ≤ w.length := by
  induction ws generalizing R with
  | nil => simp
  | cons w ws ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact ⟨t.1,Cuts.attachedSize t⟩
    · exact ih t.2.2.2 _ mem

private theorem cheapCap (s : List V) (h : cheap s) (k : Nat) (hk : 2 ≤ k) :
    path (excess k) s = 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have := h.1
      rw [path,ih h.2,excess]
      omega

private theorem finishJoin (x y : V) (l z : List V) : finish x (l++y::z) = finish y z := by
  induction l generalizing x <;> simp_all [finish]

private theorem packedSeams (dst r : Row) (rs : List Row) (xs : List V)
    (pk : packed (r::rs)) (eq : states (r::rs) = r.1::xs)
    (cap : path (excess 2) (r.1::xs) = 0) (close : delta (finish r.1 xs) dst.1 = 2) :
    Seams dst r rs := by
  induction rs generalizing r xs with
  | nil =>
    obtain ⟨ts,e,h⟩ := endpoints r pk.1
    have same : ts = xs := by simpa [states,e] using eq
    exact ⟨pk,by simpa [seam,←same,h] using close⟩
  | cons t ts ih =>
    obtain ⟨size,d,pk⟩ := pk
    obtain ⟨l,e,h⟩ := endpoints r size.1
    obtain ⟨ys,f,_⟩ := endpoints t (headSize _ _ pk).1
    let z := ys++states ts
    have tail : states (t::ts) = t.1::z := by simp [f,z]
    have same : xs = l ++ t.1::z := by simpa only [states_cons r,e,tail,List.cons_append,
      List.cons.injEq,true_and] using eq.symm
    rw [same,finishJoin] at close
    rw [same,←List.cons_append,Cuts.pathJoin,h] at cap
    have edge : seam r t = 2 := by
      unfold excess at cap
      unfold seam at d ⊢
      omega
    exact ⟨size,edge,ih t z pk tail (by omega) close⟩

theorem packLight (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (low : Cuts.light w 2) (np : cycleCost w ≠ 1) :
    ∃ r rs, Cuts.Rot w (states (r::rs)) ∧ Seams r r rs := by
  obtain ⟨ss,cut⟩ := Cuts.cyclePartition w sp len np
  cases cut with
  | heavy rot hi _ => have := low _ _ rot; omega
  | @light x xs rot _ close good =>
    have e : visits (x,1) ++ xs = x::xs := by simp [visits,rotate_zero]
    obtain ⟨k,rs,pk,same⟩ := packTail xs x 1 (by decide) (by decide)
      (e.symm ▸ good.2.1) (e.symm ▸ cheapCap _ good.2.2 3 (by decide))
    have eq := same.trans e
    exact ⟨(x,k),rs,by rw [eq]; exact rot,
      packedSeams _ _ _ _ pk eq (cheapCap _ good.2.2 2 (by decide)) close⟩

theorem packConfig (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) :
    ∃ r rs, Cuts.Rot w (states (r::rs)) ∧ Seams r r rs := by
  have t := treeCycles q.tree w mem
  exact packLight _ t.1 t.2 ((noHeavy q lim lb).2 _ mem) np

end Seven.Micro
