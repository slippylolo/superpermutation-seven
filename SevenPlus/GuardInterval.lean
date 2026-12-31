import SevenPlus.GuardFacts
namespace Seven.Reflection.Guard
open Prefix ClassTree

theorem seamAt (l : List Row) (r t : Row) (z : List Row)
    (pk : packed (l++r::t::z)) : seam r t = 2 ∨ seam r t = 3 := by
  induction l with
  | nil => exact pk.2.1
  | cons x xs ih =>
    cases xs with
    | nil => exact ih pk.2.2
    | cons y ys => exact ih pk.2.2

theorem beginAt (r : Row) (rs : List Row) (h : sized r) :
    ∃ u, states (r::rs) = r.1 :: u := by
  obtain ⟨v,ev,_⟩ := endpoints r h.1
  exact ⟨v ++ states rs,by simp [ev]⟩

theorem endAt (rs : List Row) (r : Row) (h : sized r) :
    ∃ u, states (rs++[r]) = u ++ [last r] := by
  obtain ⟨v,ev⟩ := rear r h.1
  exact ⟨states rs ++ v,by simp [states,ev,List.append_assoc]⟩

theorem finishOf (a z : V) (m u : List V) (e : a::m = u++[z]) : finish a m = z := by
  cases u with
  | nil => simp at e; simp [finish,e.1,e.2]
  | cons x xs =>
    have : m = xs++[z] := by grind
    rw [this,finish_last]

theorem final_code (f : Naming) (r : Row) :
    Beginnings.finalVisit (token f r) = code f (last r) := rotates _ _ _

theorem avoids_of (f : Naming) (inj : Function.Injective f) (v : V) (rs : List Row)
    (h : ¬ hits cls (states rs) (cls v)) :
    Beginnings.avoids (code f v) (rs.map (token f)) = true := by
  unfold Beginnings.avoids
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  apply List.all_eq_true.mpr
  intro i hi
  simp only [token,rotates,bne_iff_ne]
  intro e
  apply h
  apply hitStates rs r hr
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,key_sound f inj _ _ e⟩

private theorem noOutside (x : Config) (mn : x.minimal) (l : List V) (a : V) (m r : List V)
    (split : x.p = l ++ (a::(m++r))) (en : entrySeam l a) (ex : exitSeam (finish a m) r)
    (v : V) (one : delta (finish a m) v = 1) (two : delta v a = 1) :
    ¬hits cls l (cls v) ∧ ¬hits cls r (cls v) := by
  by_cases present : hits cls (a::m) (cls v)
  · have h : simple cls ((l ++ (a::m)) ++ r) := by
      simpa [split,List.append_assoc] using x.distinct
    simp only [simple,List.map_append,List.nodup_append] at h
    exact ⟨fun a => h.1.2.2 _ a _ present rfl,
      fun b => h.2.2 _ (List.mem_append_right _ present) _ b rfl⟩
  · have t := (missingBranch x mn l a m r split en ex v one two present).1
    simp only [hits,split,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at *
    grind

theorem interval (x : Config) (mn : x.minimal) (rs : List Row)
    (pk : packed rs) (repr : states rs = x.p)
    (pre mid post : List Row) (split : rs = pre.reverse ++ mid ++ post)
    (a z : Row) (us vs : List Row) (first : mid = a::us) (endR : mid = vs++[z])
    (f : Naming) (inj : Function.Injective f) :
    Beginnings.boundary (pre.map (token f)) (code f a.1) (code f (last z))
      (post.map (token f)) = true := by
  let l := states pre.reverse
  let r := states post
  have sz := packedSizes _ pk
  obtain ⟨m,middle⟩ := beginAt a us (sz a (by simp [split,first]))
  obtain ⟨u,ending⟩ := endAt vs z (sz z (by simp [split,endR]))
  rw [←first] at middle
  rw [←endR] at ending
  have lastZ := finishOf a.1 (last z) m u (middle.symm.trans ending)
  have eq : x.p = l ++ (a.1::(m++r)) := by
    rw [←repr,split]
    change states (pre.reverse ++ mid ++ post) = _
    simp only [states,List.flatMap_append]
    change l ++ states mid ++ r = _
    rw [middle,List.append_assoc]; rfl
  have before : ∀ y ys, pre = y::ys → ∃ front, l = front ++ [last y] ∧
      (delta (last y) a.1 = 2 ∨ delta (last y) a.1 = 3) := by
    intro y ys hy
    obtain ⟨front,he⟩ := endAt ys.reverse y (sz y (by simp [split,hy]))
    refine ⟨front,by simpa [l,hy] using he,?_⟩
    apply seamAt ys.reverse y a (us++post)
    simpa [split,hy,first,List.append_assoc] using pk
  have after : ∀ y ys, post = y::ys → ∃ tail, r = y.1::tail ∧
      (delta (last z) y.1 = 2 ∨ delta (last z) y.1 = 3) := by
    intro y ys hy
    obtain ⟨tail,he⟩ := beginAt y ys (sz y (by simp [split,hy]))
    refine ⟨tail,by simpa [r,hy] using he,?_⟩
    apply seamAt (pre.reverse++vs) z y ys
    simpa [split,hy,endR,List.append_assoc] using pk
  have en : entrySeam l a.1 := by
    intro front y hy
    cases ep : pre with
    | nil => simp [l,states,ep] at hy
    | cons p ps =>
      obtain ⟨v,hh,d⟩ := before p ps ep
      have ee := congrArg List.reverse (hy.symm.trans hh)
      simp at ee
      grind
  have ex : exitSeam (finish a.1 m) r := by
    intro y tail hy
    cases ep : post with
    | nil => simp [r,states,ep] at hy
    | cons p ps =>
      obtain ⟨v,hh,d⟩ := after p ps ep
      grind
  simp only [Beginnings.boundary,Bool.and_eq_true]
  constructor
  · split
    · rename_i turn
      have same := namedEq f inj a.1 (last z) 1 turn
      have cl : delta (last z) a.1 = 1 := by
        rw [same]; simpa [rotate_zero] using rotateNext (last z) 0 (by decide)
      have len : 1 ≤ m.length := by
        cases m with
        | nil =>
          have e : a.1 = last z := lastZ
          have n : rotate (last z) 0 = rotate (last z) 1 := by rw [rotate_zero,←same,e]
          have := rotateInj (last z) 0 1 (by decide) (by decide) (congrArg cls n)
          omega
        | cons y ys => simp
      simp only [Bool.and_eq_true]
      constructor
      · cases ep : pre with
        | nil => rfl
        | cons p ps =>
          obtain ⟨front,he,d⟩ := before p ps ep
          have h := entering x mn front (last p) a.1 m r (by rw [←he]; exact eq)
            (by rw [lastZ]; exact cl) len d f inj
          simpa [final_code] using h
      · cases ep : post with
        | nil => rfl
        | cons p ps =>
          obtain ⟨tail,he,d⟩ := after p ps ep
          have h := departing x mn l a.1 m p.1 tail (by rw [←he]; exact eq)
            _ lastZ.symm cl len d f inj
          simpa [token] using h
    · rfl
  · split
    · rename_i turn
      have same := namedEq f inj a.1 (last z) 2 turn
      let v := rotate (last z) 1
      have one : delta (finish a.1 m) v = 1 := by
        rw [lastZ]; simpa [v,rotate_zero] using rotateNext (last z) 0 (by decide)
      have two : delta v a.1 = 1 := by
        rw [same]; exact rotateNext (last z) 1 (by decide)
      obtain ⟨nl,nr⟩ := noOutside x mn _ _ _ _ eq en ex v one two
      rw [rotates,Bool.and_eq_true]
      have old := avoids_of f inj v pre.reverse nl
      exact ⟨by simpa [Beginnings.avoids,List.all_eq_true,v] using old,avoids_of f inj v post nr⟩
    · rfl
end Seven.Reflection.Guard
