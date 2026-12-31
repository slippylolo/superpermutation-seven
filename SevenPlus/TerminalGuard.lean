import SevenPlus.TerminalTrace
import SevenPlus.GuardRules
import SevenPlus.GuardInterval
namespace Beginnings

private theorem firstShort (l t : List Row) (p : Row → Bool)
    (h : ((l++t).take 1).all p = true) : (l.take 1).all p = true := by
  cases l with
  | nil => rfl
  | cons r rs => exact h

theorem boundaryShort (pre post l r : List Row) (a z : Word)
    (all : boundary (pre++l) a z (post++r) = true) : boundary pre a z post = true := by
  simp only [boundary,Bool.and_eq_true] at all ⊢
  constructor
  · by_cases eq : a = turn z 1
    · simp only [ite_eq_left eq,Bool.and_eq_true] at all ⊢
      exact ⟨firstShort _ _ _ all.1.1,firstShort _ _ _ all.1.2⟩
    · simp only [ite_eq_right eq]
  · by_cases eq : a = turn z 2
    · simp only [ite_eq_left eq,avoids,List.all_append,Bool.and_eq_true] at all ⊢
      exact ⟨all.2.1.1,all.2.2.1⟩
    · simp only [ite_eq_right eq]
end Beginnings

namespace Seven.Reflection.Guard
open Prefix

private theorem endsOK (x : Config) (mn : x.minimal) (rs : List Row)
    (pk : packed rs) (repr : states rs = x.p) (f : Naming) (inj : Function.Injective f)
    (l pre mid rem r : List Row) (a : Row)
    (eq : rs = l ++ pre.reverse ++ mid ++ rem ++ r)
    (head : ∃ xs, mid ++ rem = a::xs) :
    Beginnings.ends (pre.map (token f)) (code f a.1) (rem.map (token f)) = true := by
  induction rem generalizing mid with
  | nil => rfl
  | cons z zs ih =>
    have first : ∃ us, mid ++ [z] = a::us := by
      obtain ⟨xs,h⟩ := head
      cases mid with
      | nil => simp at h; simp [h.1]
      | cons p ps => simp at h; exact ⟨ps++[z],by simp [h.1]⟩
    obtain ⟨us,hu⟩ := first
    have h := interval x mn rs pk repr (pre++l.reverse) (mid++[z]) (zs++r)
      (by simpa [List.append_assoc] using eq) a z us mid hu rfl f inj
    rw [List.map_append,List.map_append] at h
    have short := Beginnings.boundaryShort _ _ _ _ _ _ h
    simp only [List.map_cons,Beginnings.ends,Bool.and_eq_true,final_code]
    exact ⟨short,ih (mid++[z]) (by simpa [List.append_assoc] using eq)
      (by simpa [List.append_assoc] using head)⟩

theorem startsOK (x : Config) (mn : x.minimal) (rs : List Row)
    (pk : packed rs) (repr : states rs = x.p) (f : Naming) (inj : Function.Injective f)
    (l pre rem r : List Row) (eq : rs = l ++ pre.reverse ++ rem ++ r) :
    Beginnings.starts (pre.map (token f)) (rem.map (token f)) = true := by
  induction rem generalizing pre with
  | nil => rfl
  | cons a ts ih =>
    have e := endsOK x mn rs pk repr f inj l pre [] (a::ts) r a (by simpa using eq) ⟨ts,rfl⟩
    have t := ih (a::pre) (by simpa [List.append_assoc] using eq)
    simp only [List.map_cons,Beginnings.starts,Bool.and_eq_true]
    exact ⟨e,t⟩
end Seven.Reflection.Guard

namespace Seven.Reflection
open Prefix
theorem Profile.prefixGuard (h : Profile x rs b) (hm : x.minimal)
    (f : Naming) (inj : Function.Injective f) (u : List Beginnings.Row)
    (pre : u.IsPrefix ((terminal rs).map (token f))) : Beginnings.guard u = true := by
  obtain ⟨v,eq⟩ := pre
  obtain ⟨rem,tail,split,e,_⟩ := List.map_eq_append_iff.mp eq.symm
  rw [←e]
  apply Guard.startsOK x hm rs h.packedRows h.represents f inj b [] rem tail
  simpa [split,List.append_assoc] using h.split

end Seven.Reflection
