import SevenPlus.Cycle
import SevenPlus.Kernel

namespace Seven
open ClassTree

def completed (x : V) : W := x.val ++ [missing x]

def asWord (x : V) : ShortHoles.Word :=
  ⟨x.val[0]!.val,x.val[1]!.val,x.val[2]!.val,x.val[3]!.val,
    x.val[4]!.val,x.val[5]!.val,(missing x).val⟩

private theorem sixList (xs : W) (len : xs.length = 6) :
    ∃ a b c d e f, xs = [a,b,c,d,e,f] := by
  match xs with
  | [a,b,c,d,e,f] => exact ⟨a,b,c,d,e,f,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
      _::_::_::_::_::_::_::_ => simp at len <;> omega

theorem asWord_digits (x : V) :
    ShortHoles.digits (asWord x) = (completed x).map Fin.val := by
  obtain ⟨a,b,c,d,e,f,h⟩ := sixList x.val x.property.1
  simp [ShortHoles.digits, asWord, completed, h]

theorem asWord_window (x : V) :
    ShortHoles.window (asWord x) = x.val.map Fin.val := by
  rw [ShortHoles.window, asWord_digits, ← List.map_take]
  simp [completed,x.property.1]

private theorem map_inj (xs ys : W) (h : xs.map Fin.val = ys.map Fin.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Fin.ext h.1, ih _ h.2]

theorem asWord_nd (x : V) : (ShortHoles.digits (asWord x)).Nodup := by
  rw [asWord_digits]
  have nd : (completed x).Nodup := by
    simp [completed, List.nodup_append, x.property.2]
    grind [missing_spec]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp (fun h eq => h (Fin.ext eq)) nd

theorem asWord_overlap (x y : V) (k : Nat) :
    ShortHoles.overlap k (asWord x) (asWord y) ↔ Fits x.val y.val k := by
  rw [fits_iff, ShortHoles.overlap, asWord_window, asWord_window,
    ← List.map_take, ← List.map_drop]
  exact ⟨fun h => map_inj _ _ h, fun h => congrArg _ h⟩

private theorem rotate_digits (x : ShortHoles.Word) (k : Fin 7) :
    ShortHoles.digits (ShortHoles.iter ShortHoles.rot k.val x) =
      (ShortHoles.digits x).drop k.val ++ (ShortHoles.digits x).take k.val := by
  have : k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 ∨ k.val=6 := by omega
  rcases this with h|h|h|h|h|h|h <;> rw [h] <;> rfl

theorem asWord_apart (x y : V) (h : cls x ≠ cls y) :
    ShortHoles.Apart (asWord x) (asWord y) := by
  intro k eq
  apply h
  apply (cls_eq_iff_turn x y).mpr
  refine ⟨(completed x).take k.val, (completed x).drop k.val,
    (List.take_append_drop _ _).symm, ?_⟩
  apply map_inj
  change (completed y).map Fin.val = _
  rw [List.map_append,List.map_drop,List.map_take,← asWord_digits,← asWord_digits,
    ← rotate_digits,eq]

theorem asWord_move (x y : V) (h : cls x ≠ cls y) :
    ShortHoles.move (delta x y) (asWord x) (asWord y) := by
  refine ⟨asWord_nd y, ?_, (asWord_overlap ..).mpr (search_ok _ _ 6),
    ?_, asWord_apart _ _ h⟩
  · rw [asWord_digits, asWord_digits]
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    apply List.mem_map.mpr
    refine ⟨b,?_,rfl⟩
    by_cases hb : b ∈ x.val
    · exact List.mem_append_left _ hb
    · simp [completed,missing_unique x b hb]
  · intro k hk hover
    have hd : delta x y ≤ k := dist_le _ _ k ((asWord_overlap ..).mp hover)
    omega

def cheap : List V → Prop
  | [] | [_] => True
  | x :: y :: ys => delta x y ≤ 2 ∧ cheap (y::ys)

theorem asWord_walk (x : V) (xs : List V) (h : simple cls (x::xs))
    (hc : cheap (x::xs)) :
    ∃ n : Nat, openCost (x::xs) = n ∧ ShortHoles.Walk (asWord x) (xs.map asWord) n := by
  induction xs generalizing x with
  | nil => exact ⟨1,by simp [openCost,path],.single (asWord_nd x)⟩
  | cons y ys ih =>
    obtain ⟨n,hn,walk⟩ := ih y (List.nodup_cons.mp h).2 hc.2
    have ne : cls x ≠ cls y := by
      intro eq
      exact (List.nodup_cons.mp h).1 (by simp [eq])
    have pos := positive x y (fun eq => ne (congrArg cls eq))
    have top := hc.1
    have m := asWord_move x y ne
    have : delta x y = 1 ∨ delta x y = 2 := by omega
    rcases this with h1|h2
    · rw [h1] at m
      refine ⟨n,?_,.one (asWord_nd x) m walk⟩
      simp only [openCost,path,List.length_cons,h1] at hn ⊢
      omega
    · rw [h2] at m
      refine ⟨n+1,?_,.two (asWord_nd x) m walk⟩
      simp only [openCost,path,List.length_cons,h2] at hn ⊢
      omega

theorem asWord_simple (p : List V) (h : simple cls p) :
    (p.map asWord).Pairwise ShortHoles.Apart := by
  change (p.map cls).Pairwise (· ≠ ·) at h
  rw [List.pairwise_map] at h ⊢
  exact List.Pairwise.imp (fun ne => asWord_apart _ _ ne) h

theorem cheapBounds (p : List V) (ne : p ≠ []) (h : simple cls p) (hc : cheap p) :
    ∃ n : Nat, openCost p = n ∧ p.length ≤ 6*n ∧
      (n ≤ 28 → ShortHoles.bound n ≤ 6*n-p.length) ∧ n ≤ 2*(6*n-p.length)+5 ∧
      (∀ b, ShortHoles.Capacity n b → b ≤ 6*n-p.length) := by
  cases p with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨n,hn,w⟩ := asWord_walk x xs h hc
    refine ⟨n,hn,?_⟩
    simpa using ShortHoles.walk_bounds w (asWord_simple (x::xs) h)

private theorem heavySplit (x : V) (xs : List V) (h : ¬cheap (x::xs)) :
    ∃ ys zs, xs = ys ++ zs ∧ zs ≠ [] ∧
      path delta (x::ys) + path delta zs + 3 ≤ path delta (x::xs) := by
  induction xs generalizing x with
  | nil => exact False.elim (h trivial)
  | cons y xs ih =>
    by_cases hc : delta x y ≤ 2
    · obtain ⟨ys,zs,eq,nz,hb⟩ := ih y (fun hh => h ⟨hc,hh⟩)
      refine ⟨y::ys,zs,by simp [eq],nz,?_⟩
      simp only [path]
      omega
    · refine ⟨[],y::xs,rfl,by simp,?_⟩
      simp only [path]
      omega

private theorem bounds (n : Nat) (p : List V) (len : p.length = n) (h : simple cls p) :
    (p.length : Int) ≤ 6 * openCost p ∧ 2 * (p.length : Int) ≤ 11 * openCost p + 5 := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | nil => simp [openCost,path]
    | cons x xs =>
      by_cases hc : cheap (x::xs)
      · obtain ⟨m,hm,cap,_,lin,_⟩ := cheapBounds _ (by simp) h hc
        omega
      · obtain ⟨ys,zs,rfl,nz,hb⟩ := heavySplit x xs hc
        have ln : zs.length > 0 := List.length_pos_iff.mpr nz
        change simple cls ((x::ys) ++ zs) at h
        rw [simple,List.map_append,List.nodup_append] at h
        have ll : (x::(ys++zs)).length = (x::ys).length + zs.length := by simp; omega
        have lp : (x::ys).length > 0 := by simp
        have ha := ih (x::ys).length (by omega) _ rfl h.1
        have hz := ih zs.length (by omega) _ rfl h.2.1
        unfold openCost at *
        omega

theorem openBound (p : List V) (h : simple cls p) :
    (p.length : Int) ≤ 6 * ((path delta p : Int) - p.length + 2) :=
  (bounds p.length p rfl h).1

theorem openDensity (p : List V) (h : simple cls p) :
    2 * (p.length : Int) ≤ 11 * ((path delta p : Int) - p.length + 2) + 5 :=
  (bounds p.length p rfl h).2

end Seven
