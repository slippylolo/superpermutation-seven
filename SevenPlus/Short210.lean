import SevenPlus.PriorSound
import SevenPlus.TipCheck
namespace Seven.Reflection.Short210
open Prefix Beginnings.Tip210

private theorem tailLaw (l rs : List Row) (h : lawful (l++rs)) : lawful rs := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    apply ih
    change lawful (a::(l++rs)) at h
    cases e : l++rs with
    | nil => trivial
    | cons t ts => rw [e] at h; exact h.2.2

private theorem enough (h : Profile x rs b) (e : (terminal rs).map (token f) = tip) :
    2 ≤ b.length := by
  have len : (terminal rs).length = 20 := by
    have := congrArg List.length e
    simpa [tip,rest] using this
  have whole := congrArg List.length h.split
  rw [List.length_append,len] at whole
  have low := h.total
  have cap := h.budget
  have small := h.heaviest
  unfold units at low
  unfold slack at cap
  omega

private theorem two (b : List Row) (h : 2 ≤ b.length) : ∃ l r s, b = l ++ [r,s] := by
  have sz : 2 ≤ b.reverse.length := by simpa
  cases e : b.reverse with
  | nil => simp [e] at sz
  | cons s t =>
    cases t with
    | nil => simp [e] at sz
    | cons r l =>
      exact ⟨l.reverse,r,s,by simpa using congrArg List.reverse e⟩

theorem split (h : Profile x rs b) (mn : x.minimal) (f : Naming) (inj : Function.Injective f)
    (e : (terminal rs).map (token f) = tip) :
    ∃ l r s t ts, b = l ++ [r,s] ∧ terminal rs = t::ts ∧
      (seam s t = 3 ∨ (seam s t = 2 ∧
        ((token f s = single ∧ listed 21 (-21) [token f s] = true) ∨
         (token f s = fork ∧ listed (20+seam r s)
           (-16+5*(r.2:Int)-26*((seam r s:Int)-1)) [token f r,token f s] = true)))) := by
  obtain ⟨l,r,s,eh⟩ := two b (enough h e)
  cases et : terminal rs with
  | nil => simp [et,tip] at e
  | cons t ts =>
    rw [et] at e
    obtain ⟨first,body⟩ := List.cons.inj e
    have path : rs = l ++ r::s::t::ts := by
      calc rs = b ++ terminal rs := h.split
           _ = _ := by simp [eh,et]
    have law := tailLaw l _ (path ▸ h.allowed)
    have pair := (List.pairwise_append.mp (path ▸ h.distinctClaims)).2.1
    obtain ⟨sr,lr,ss,ls,_⟩ := law
    obtain ⟨ar,ap⟩ := List.pairwise_cons.mp pair
    have ass := (List.pairwise_cons.mp ap).1
    refine ⟨l,r,s,t,ts,eh,rfl,?_⟩
    rcases ls.1 with d | d
    · right
      refine ⟨d,?_⟩
      have m := Prior.raw f s t ss ls
      have good := Prior.ok f inj s t ts ls ass
      change token f s ∈ Beginnings.Prior.raw (token f t).1 (seam s t) at m
      rw [first,d] at m
      rw [first,d,body] at good
      have g := List.all_eq_true.mp firstCheck _ m
      simp only [good,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at g
      rcases g with u|u
      · left; exact ⟨u,by rw [u]; exact direct⟩
      · right
        refine ⟨u,?_⟩
        have m2 := Prior.raw f r s sr lr
        change token f r ∈ Beginnings.Prior.raw (token f s).1 (seam r s) at m2
        rw [u] at m2
        have good2 := Prior.ok f inj r s (t::ts) lr ar
        rw [u,e] at good2
        have guard := Guard.startsOK x mn rs h.packedRows h.represents f inj l [] (r::s::t::ts) [] (by simpa using path)
        change Beginnings.guard (token f r::token f s::(t::ts).map (token f)) = true at guard
        rw [u,e] at guard
        have at6 := Beginnings.guard_at guard 1 6
        have both : secondCheck (seam r s) = true := by
          rcases lr.1 with h|h
          · rw [h]; exact light
          · rw [h]; exact heavy
        have g2 := List.all_eq_true.mp both _ m2
        simp only [at6,good2,Bool.not_true,Bool.false_or] at g2
        rw [u]
        exact g2
    · exact .inl d
end Seven.Reflection.Short210
