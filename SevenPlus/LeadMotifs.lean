import SevenPlus.OpenMotifs

namespace Seven.OpenSearch
open ShortHoles Prefix ClassTree

def widths (ps : List Step) : List Nat := ps.map (fun p => p.1.val+1)

def rises (d : Int) (ws : List Nat) :=
  ∀ p t, ws = p++t → p ≠ [] → 21*(p.length : Int) < d+4*(p.sum : Nat)

theorem widths_tokens (x : Word) (ps : List Step) :
    (Micro.tokens x ps).map Prod.snd = widths ps := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp [Micro.tokens,ih,widths]

theorem widths_sum (x : Word) (ps : List Step) :
    (widths ps).sum = (trace x ps).length := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have := count_holes (p::ps) x
    have := count_holes ps (advance x p)
    have := ih (advance x p)
    have := p.1.isLt
    simp only [List.length_cons,holes] at *
    change p.1.val+1+(widths ps).sum = _
    omega

theorem risingSteps (ps : List Step) (d : Int) (h : rises d (widths ps)) :
    scoreRise d ps := by
  induction ps generalizing d with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    let k := i.val+1
    change rises d (k::widths ps) at h
    have one := h [k] (widths ps) rfl (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at one
    change 0 < d+4*(k : Int)-21 ∧ _
    refine ⟨by omega,ih _ ?_⟩
    intro l t e _
    have h' := h (k::l) t (by simp [e]) (by simp)
    simp only [List.sum_cons,List.length_cons] at h'
    dsimp [k] at h'
    omega

theorem leadsSteps (ps : List Step) (x : Word) (valid : (trace x ps).Pairwise Apart)
    (len : ps.length = 20) (rise : rises 0 (widths ps)) :
    Micro.tokens unit ps ∈ leads := by
  have n : (widths ps).length = 20 := by simp [widths,len]
  have full := rise (widths ps) [] (by simp) (by intro h; simp [h] at n)
  rw [widths_sum x,n] at full
  rw [leads,← len]
  exact exact_sound ps x 1 true (by omega) valid (by omega) (fun _ => risingSteps ps 0 rise)

theorem leadsRows (r : Row) (rs : List Row)
    (sizes : ∀ t ∈ r::rs, sized t) (links : ShortMotifs.edges (r::rs))
    (sp : simple cls (states (r::rs))) (len : (r::rs).length = 20)
    (rise : rises 0 ((r::rs).map Prod.snd)) :
    Micro.normalized r.1 (r::rs) ∈ leads := by
  obtain ⟨ps,l,tr,tk⟩ := ShortMotifs.encodeRows r rs sizes links sp
  rw [Micro.normalized,← tk,← Micro.tokens_name,Micro.name_unit]
  refine leadsSteps ps (asWord r.1) ?_ (by omega) ?_
  · rw [tr]; exact asWord_simple _ sp
  · rw [← widths_tokens (asWord r.1),tk,List.map_map]
    exact rise

end Seven.OpenSearch
