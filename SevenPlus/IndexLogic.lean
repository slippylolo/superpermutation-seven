import SevenPlus.IndexRules
namespace Seven.Index
open ShortHoles (Word digits tau)

private theorem sameTrue (w z : Word) : same w z = true ↔ w = z := by
  cases w; cases z; simp [same]; grind

structure Spec (i : Nat) : Prop where
  id : rank (word i) = i
  small : ∀ a ∈ digits (word i), a < 7
  nd : (digits (word i)).Nodup
  cb : cls i < 720
  co : word (cls i) = centered (word i)
  tb : turn i < 5040
  toW : word (turn i) = tau (word i)
  rb : reverse i < 5040
  ro : word (reverse i) = backward (word i)
  steps : ∀ j : Fin 5, next i j < 5040 ∧ word (next i j) = ShortHoles.next (word i) j

theorem ofTest (i : Nat) (h : test i = true) : Spec i := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,sameTrue,
    Nat.ble_eq, and_assoc] at h
  obtain ⟨id,sm,nd,cb,co,tb,toW,rb,ro,s0,s1,s2,s3,s4⟩ := h
  refine ⟨id,?_,nd,by omega,co,by omega,toW,by omega,ro,?_⟩
  · intro a ha; have := sm a ha; omega
  · intro j
    have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    have a : stepTest i j = true := by rcases e with rfl|rfl|rfl|rfl|rfl <;> assumption
    simp only [stepTest, Bool.and_eq_true, Nat.ble_eq,sameTrue] at a
    exact ⟨by omega, a.2⟩

theorem digitsInj {w z : Word} (h : digits w = digits z) : w = z := by
  cases w; cases z
  simp [digits] at h
  grind

private theorem mapInj {u v : W} (h : u.map Fin.val = v.map Fin.val) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a xs ih =>
    cases v with
    | nil => simp at h
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Fin.ext h.1, ih h.2]

theorem asWordInj {u v : V} (eq : asWord u = asWord v) : u = v := by
  apply Subtype.ext
  apply mapInj
  rw [←asWord_window,←asWord_window,eq]

private theorem digitsValid (z : Word) (sm : ∀ a ∈ digits z, a < 7) (nd : (digits z).Nodup) :
    ∃ v : V, asWord v = z := by
  let f (i : Nat) : Fin 7 := ⟨i%7, by omega⟩
  have back : ((digits z).map f).map Fin.val = digits z := by
    rw [List.map_map]
    conv => rhs; rw [←List.map_id (digits z)]
    apply List.map_congr_left
    intro a ha
    exact Nat.mod_eq_of_lt (sm a ha)
  have nd' : ((digits z).map f).Nodup := by
    rw [←back, List.nodup_iff_pairwise_ne, List.pairwise_map] at nd
    exact List.Pairwise.imp (fun h eq => h (congrArg _ eq)) nd
  let l := [f z.a, f z.b, f z.c, f z.d, f z.e, f z.f]
  change (l ++ [f z.g]).Nodup at nd'
  have h := List.nodup_append.mp nd'
  let v : V := ⟨l,rfl,h.1⟩
  have m := missing_unique v (f z.g) (by change f z.g ∉ l; grind)
  refine ⟨v,digitsInj ?_⟩
  rw [asWord_digits,completed,m]
  exact back

theorem indexedValid (i : Nat) (h : Spec i) : ∃ v : V, asWord v = word i :=
  digitsValid _ h.small h.nd
end Seven.Index
