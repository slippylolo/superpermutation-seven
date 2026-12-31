import SevenPlus.EndMatch
import SevenPlus.Fives
import SevenPlus.Active
import SevenPlus.DirectCycle

namespace Seven.Direct
open Prefix ClassTree Reflection EndNames

@[simp] theorem terminal_move (P : Rename.Perm) (rs : List Row) :
    terminal (move P rs) = move P (terminal rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (if score (terminal (move P rs)) < score (move P (r::rs)) then
      move P (r::rs) else terminal (move P rs)) =
        move P (if score (terminal rs) < score (r::rs) then r::rs else terminal rs)
    simp only [ih,score_move]
    split <;> rfl

@[simp] theorem ticks_move (P : Rename.Perm) (rs : List Row) :
    ticks (move P rs) = ticks rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons s ss =>
      change entryPoints r :: (toll (Rename.row P r) (Rename.row P s) ++ ticks (move P (s::ss))) = _
      simp [toll,ticks,ih]

@[simp] theorem bridge_move (P : Rename.Perm) (b t : List Row) :
    bridge (move P b) (move P t) = bridge b t := by
  induction b with
  | nil => rfl
  | cons r bs ih =>
    cases bs with
    | nil => cases t <;> simp [move,Reflection.bridge,toll]
    | cons s ss => exact ih

@[simp] theorem charged_move (P : Rename.Perm) (b t : List Row) :
    charged (move P b) (move P t) = charged b t := by simp [charged]

theorem firstLaw (a f : List Row) (h : lawful (a++f)) : lawful a := by
  induction a with
  | nil => trivial
  | cons r a ih =>
    cases a with
    | nil =>
      cases f with
      | nil => exact h
      | cons => exact h.1
    | cons => exact ⟨h.1,h.2.1,ih h.2.2⟩

structure Window (d : Code) (s b t a f : List Row) : Prop where
  law : lawful s
  apart : s.Pairwise Prefix.apart
  split : s = b++t
  window : t = a++f
  endAt : t = terminal s
  full : units s + fives s ≤ 137
  top : 38 + (fives s:Int) ≤ score t
  long : 31 ≤ units t
  rear : ∀ u : List Int, u.IsPrefix (charged b t).reverse → u.sum ≤ 0
  anchor : a ≠ []
  named : names a = d.label
  size : units a = d.cost
  startAt : score a = d.ceiling + d.offset

theorem window (d : EndNames.Code) (P : Rename.Perm) (h : Eligible q s b) (long : 31 ≤ units (terminal s))
    (eq : terminal s = a++f) (non : a ≠ []) (here : names (move P a) = d.label)
    (cost : d.cost=weight d.label) (sc : d.ceiling+d.offset=height d.label) :
    Window d (move P s) (move P b) (move P (terminal s)) (move P a) (move P f) := by
  have H := h.2.2.2.2.2
  have five := H.fivesCost h.1
  have total := H.total
  have high := H.exactScore
  have loss := (profile q h.2.2.1 h.2.2.2.2.1 s H.represents H.allowed).2.2.1
  have best := bestScore s
  have law := lawful_move P a (firstLaw a f (eq ▸ suffix_law H.allowed ⟨b,H.split.symm⟩))
  refine ⟨lawful_move P s H.allowed,apart_move P s H.distinctClaims,?_,?_,by simp,?_,?_,by simpa,?_,?_,here,?_,?_⟩
  · rw [←move_append,←H.split]
  · rw [←move_append,←eq]
  · rw [units_move,fives_move]; omega
  · rw [score_move,fives_move]; omega
  · rw [charged_move];exact H.nonpositive
  · simpa [move]
  · rw [cost,←here,weight_named _ law]
  · rw [sc,←here,height_named _ law]

end Seven.Direct
