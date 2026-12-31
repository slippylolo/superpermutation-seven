import CycleExchange
namespace Seven.PositiveBridge
open Prefix ClassTree

private theorem as_inj (u v : V) (h : asWord u = asWord v) : u = v := by
  apply Subtype.ext
  have eq := congrArg ShortHoles.window h
  rw [asWord_window, asWord_window] at eq
  have t := congrArg (List.map (Fin.ofNat 7)) eq
  simpa [Function.comp_def] using t

private theorem tau_inj (a b : ShortHoles.Word) (h : ShortHoles.tau a = ShortHoles.tau b) :
    a = b := by
  cases a; cases b; simp [ShortHoles.tau] at h; grind

private theorem cheapTurn (u v : V) (h : cls u ≠ cls v) (d : delta u v = 1) :
    asWord v = ShortHoles.tau (asWord u) := by
  have m := asWord_move u v h
  rw [d] at m
  exact (ShortHoles.distance_one _ _ (asWord_nd u)).mp m

private theorem suffixLink (z v a y : V) (hz : delta z a = 1) (hv : delta v a = 1)
    (h : 0 < delta z y) : delta v y ≤ delta z y := by
  have fz : Fits z.val a.val (delta z a) := search_ok _ _ _
  have fv : Fits v.val a.val (delta v a) := search_ok _ _ _
  have fy : Fits z.val y.val (delta z y) := search_ok _ _ _
  rw [hz] at fz
  rw [hv] at fv
  apply dist_le
  intro i lt
  let j : Fin 6 := ⟨delta z y + i.val - 1, by omega⟩
  have val : 1 + j.val = delta z y + i.val := by dsimp [j]; omega
  have t := (fv j (by omega)).trans (fz j (by omega)).symm
  rw [val] at t
  exact t.trans (fy i lt)

private theorem prefixLink (z v a y : V) (hz : delta z a = 1) (hv : delta z v = 1)
    (h : 0 < delta y a) : delta y v ≤ delta y a := by
  have fa : Fits z.val a.val (delta z a) := search_ok _ _ _
  have fv : Fits z.val v.val (delta z v) := search_ok _ _ _
  have fy : Fits y.val a.val (delta y a) := search_ok _ _ _
  rw [hz] at fa
  rw [hv] at fv
  apply dist_le
  intro i lt
  exact (fy i lt).trans ((fa i (by omega)).symm.trans (fv i (by omega)))

private theorem bypass (x a z v y : V) (entry : 2 ≤ delta x a)
    (exit : 2 ≤ delta z y) (first : delta z v = 1) (second : delta v a = 1) :
    delta x y + 2 ≤ delta x a + delta z y := by
  let i := delta x a
  let j := delta z y
  have xa : Fits x.val a.val i := search_ok _ _ _
  have zy : Fits z.val y.val j := search_ok _ _ _
  have zv : Fits z.val v.val (delta z v) := search_ok _ _ _
  have va : Fits v.val a.val (delta v a) := search_ok _ _ _
  rw [first] at zv
  rw [second] at va
  have fit : Fits x.val y.val (i+j-2) := by
    intro u h
    let t : Fin 6 := ⟨j+u.val-2,by omega⟩
    let s : Fin 6 := ⟨j+u.val-1,by omega⟩
    have eq₁ : i+t.val = i+j-2+u.val := by dsimp [t]; omega
    have eq₂ : 1+t.val = s.val := by dsimp [t,s]; omega
    have eq₃ : 1+s.val = j+u.val := by dsimp [s]; omega
    have h₁ := xa t (by omega)
    have h₂ := va t (by omega)
    have h₃ := zv s (by omega)
    rw [eq₁] at h₁
    rw [eq₂] at h₂
    rw [eq₃] at h₃
    exact h₁.trans (h₂.symm.trans (h₃.symm.trans (zy u (by omega))))
  have t : delta x y ≤ i+j-2 := dist_le _ _ _ fit
  omega

private theorem spelling (x y : V) (h : delta x y = 2 ∨ delta x y = 3) :
    ∃ s, window s 0 = x.val ∧ window s (delta x y) = y.val ∧
      window s 1 = x.val.drop 1 ++ [y.val.getD (6-delta x y) 0] ∧
      window s (delta x y-1) = x.val.getD (delta x y-1) 0 :: y.val.take 5 := by
  let n := delta x y
  refine ⟨x.val.take n ++ y.val,?_⟩
  have e := (fits_iff x y n).mp (search_ok _ _ _)
  obtain ⟨a,b,c,d,j,f,u⟩ := sixLetters x
  obtain ⟨g,i,k,l,m,o,v⟩ := sixLetters y
  rcases h with h|h <;> simp [window,n,h,u,v] at e ⊢ <;> grind

private theorem via_block (a b c : V) (m t : List V) :
    via delta a (m++b::t) c = via delta a m b + via delta b t c := by
  induction m generalizing a <;> simp_all [via,Nat.add_assoc]

structure Place (j : List V) (r : Row) (y : V) (ys : List V) : Prop where
  size : sized r
  rotation : Cuts.Rot j (visits r ++ y::ys)
  entry : delta (finish y ys) r.1 = 2
  exit : delta (last r) y = 2

theorem Place.weight (h : Place j r y ys) :
    tour delta j = r.2 - 1 + 4 + path delta (y::ys) := by
  obtain ⟨m,eq,fin⟩ := endpoints r h.size.1
  have k := rowWeight delta 1 (fun _ _ h=>h) r h.size
  rw [eq] at k
  rw [←h.rotation.weight,eq,List.cons_append,tour,via_block,
      via_cost,links_cost,via_cost,links_cost,fin,h.exit,h.entry,k]
  omega

private theorem pureWeight (h : r.2 = 6) : tour delta (visits r) = 6 := by
  obtain ⟨m,eq,fin⟩ := endpoints r (by omega)
  have k := rowWeight delta 1 (fun _ _ h=>h) r (by simp [sized,h])
  rw [eq] at k
  rw [eq,tour,via_cost,links_cost,fin,fullClose r h,k,h]

theorem Place.cover (h : Place j r y ys) (a : K) :
    hits cls j a ↔ hits cls (visits r) a ∨ hits cls (y::ys) a := by
  unfold hits
  rw [←(h.rotation.perm.map cls).mem_iff,List.map_append,List.mem_append]

structure Chosen (q : Config) (j : List V) (rest : List (List V)) : Prop where
  mn : q.minimal
  third : Reflection.tertiary q
  perm : q.ws.Perm (j::rest)
  np : cycleCost j ≠ 1
  long : 7 ≤ j.length

theorem Chosen.cut (c : Chosen q j rest) (h : Place j r y ys)
    (u : List V) (len : u.length + 5 = j.length)
    (pay : tour delta u + 6 ≤ tour delta j) (includes : ∀ a, hits cls (y::ys) a → hits cls u a)
    (ha : hits cls (visits (r.1,6)) a) : separated (q.p::rest) u a := by
  let line := visits (r.1,6)
  have six : line.length = 6 := by simp [line,visits]
  have weight : tour delta line = 6 := pureWeight (r:=(r.1,6)) rfl
  have pure : cycleCost line = 1 := by simp [cycleCost,six,weight]
  have big := c.long
  have no := noExchange q c.mn c.third c.perm c.np len (by omega) six pure (by omega)
  apply cutExchange q c.perm _ no ha
  intro i hi
  rcases (h.cover i).mp hi with hit|hit
  · right
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
    have mx := h.size.2
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨n,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hn) mx),rfl⟩,eq⟩
  · exact .inl (includes _ hit)

theorem Chosen.five (c : Chosen q j rest) (h : Place j r y ys) (five : r.2=5) :
    separated (q.p::rest) (y::ys) (cls (omitted r)) := by
  have f : delta (last r) (omitted r) = 1 := by
    simpa [last,omitted,five] using rotateNext r.1 4 (by decide)
  have g : delta (omitted r) r.1 = 1 := by
    simpa [omitted,rotate_six] using rotateNext r.1 5 (by decide)
  have i := h.entry
  have k := h.exit
  have jump := bypass (finish y ys) r.1 (last r) (omitted r) y (by omega) (by omega) f g
  have n := h.rotation.perm.length_eq
  simp only [List.length_append,visits,List.length_map,List.length_range] at n
  apply c.cut h (y::ys) (by omega) _ (fun _ a=>a) _
  · rw [h.weight,tour,via_cost,links_cost];omega
  · exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨5,by simp,rfl⟩,rfl⟩

theorem Chosen.six (c : Chosen q j rest) (h : Place j r y ys) (full : r.2 = 6)
    (v : V) (hit : hits cls (visits r) (cls v)) :
    4 ≤ delta (finish y ys) v + delta v y := by
  apply Nat.le_of_not_gt
  intro cheap
  have n := h.rotation.perm.length_eq
  simp only [List.length_append,visits,List.length_map,List.length_range] at n
  have eq : (r.1,6) = r := by rw [←full]
  have pay : tour delta (v::y::ys) + 6 ≤ tour delta j := by
    rw [h.weight,tour,via,via_cost,links_cost];omega
  obtain ⟨D,inc,notD,_⟩ := c.cut h (v::y::ys) (by simp only [List.length_cons] at n ⊢;omega)
    pay (fun _ a=>.tail _ a) (eq.symm ▸ hit)
  exact notD (inc (cls v) (.head _))

private theorem edges (full : r.2=6) :
    hits cls (visits r) (cls r.1) ∧ hits cls (visits r) (cls (last r)) ∧
      cls (last r) ≠ cls r.1 := by
  obtain ⟨m,eq,f⟩ := endpoints r (by omega)
  refine ⟨by simp [hits,eq],List.mem_map.mpr ⟨_,by rw [eq,←f];exact finish_mem _ _,rfl⟩,?_⟩
  intro e
  have k := rotateInj r.1 5 0 (by decide) (by decide) (by simpa [last,full,rotate_zero] using e)
  omega

theorem Chosen.enter (c : Chosen q j rest) (h : Place j r y ys) (full : r.2=6) :
    (finish y ys).val.getD 1 0 ∈ r.1.val.take 5 := by
  obtain ⟨s,start,stop,_,inn⟩ := spelling (finish y ys) r.1 (.inl h.entry)
  have e := h.entry
  rw [e] at inn
  have bad : ¬ (window s 1).Nodup := by
    intro nd
    obtain ⟨v,_,one,two⟩ := intermediate _ _ s start stop 1 (by omega) nd
    have hv : delta v r.1 = 1 := by omega
    obtain ⟨a,b,diff⟩ := edges full
    have close := fullClose r full
    have hit : hits cls (visits r) (cls v) := by
      by_cases eq : cls v = cls r.1
      · rw [eq];exact a
      · have same : v = last r := as_inj _ _ (tau_inj _ _
          ((cheapTurn v r.1 eq hv).symm.trans (cheapTurn _ _ diff close)))
        rw [same];exact b
    have t := c.six h full v hit
    have g := h.exit
    have b := suffixLink _ v _ y close hv (by omega)
    omega
  change window s 1 = _ at inn
  rw [inn] at bad
  have nd := (List.take_sublist 5 r.1.val).nodup r.1.property.2
  grind

theorem Chosen.leave (c : Chosen q j rest) (h : Place j r y ys) (full : r.2=6) :
    y.val.getD 4 0 ∈ (last r).val.drop 1 := by
  obtain ⟨s,start,stop,out,_⟩ := spelling (last r) y (.inl h.exit)
  have e := h.exit
  rw [e] at out
  have bad : ¬ (window s 1).Nodup := by
    intro nd
    obtain ⟨v,_,one,two⟩ := intermediate _ _ s start stop 1 (by omega) nd
    obtain ⟨a,b,diff⟩ := edges full
    have close := fullClose r full
    have hit : hits cls (visits r) (cls v) := by
      by_cases eq : cls (last r) = cls v
      · rw [←eq];exact b
      · have same : v = r.1 := as_inj _ _
          ((cheapTurn _ _ eq one).trans (cheapTurn _ _ diff close).symm)
        rw [same];exact a
    have t := c.six h full v hit
    have g := h.entry
    have b := prefixLink _ v _ (finish y ys) close one (by omega)
    omega
  rw [out] at bad
  have nd := (List.drop_sublist 1 (last r).val).nodup (last r).property.2
  simp only [List.nodup_append] at bad
  grind

end Seven.PositiveBridge
