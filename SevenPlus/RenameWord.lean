import SevenPlus.Rename
namespace Seven.Rename

def symbol (p : Perm) (a : Nat) :=
  if h : a < 7 then (p.toFun ⟨a,h⟩).val else a

@[simp] theorem symbol_fin (p : Perm) (a : Fin 7) :
    symbol p a.val = (p.toFun a).val := by simp [symbol,a.isLt]

theorem symbol_left (p : Perm) (n : Nat) : symbol p.symm (symbol p n) = n := by
  by_cases h : n < 7
  · have e := symbol_fin p ⟨n,h⟩
    change symbol p n = _ at e
    rw [e,symbol_fin]
    simp [Perm.symm,p.left]
  · simp [symbol,h]

theorem symbol_inj (p : Perm) : Function.Injective (symbol p) := by
  intro a b h
  rw [← symbol_left p a,← symbol_left p b,h]

private theorem digits_inj : Function.Injective ShortHoles.digits := by
  intro a b h
  cases a; cases b
  simp [ShortHoles.digits] at h
  grind

theorem asWord_map (p : Perm) (v : V) :
    asWord (state p v) = ShortHoles.relabel (symbol p) (asWord v) := by
  apply digits_inj
  change ShortHoles.digits (asWord (state p v)) = (ShortHoles.digits (asWord v)).map (symbol p)
  rw [asWord_digits,asWord_digits,completed_map]
  simp [List.map_map,Function.comp_def]

theorem normalized_word (v : V) : asWord (state (normalize v) v) = ShortHoles.unit := by
  apply digits_inj
  rw [asWord_digits,normalized]
  rfl

theorem tau_map (p : Perm) (x y : V) (h : asWord y = ShortHoles.tau (asWord x)) :
    asWord (state p y) = ShortHoles.tau (asWord (state p x)) := by
  rw [asWord_map,asWord_map,h]
  rfl

theorem tau_iff (p : Perm) (x y : V) :
    asWord (state p y) = ShortHoles.tau (asWord (state p x)) ↔
    asWord y = ShortHoles.tau (asWord x) := by
  refine ⟨?_,tau_map p x y⟩
  intro h
  simpa using tau_map p.symm _ _ h

end Seven.Rename
