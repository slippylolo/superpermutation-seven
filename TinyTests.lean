import TinyProposal
namespace Seven.PositiveBridge
open ClassTree Prefix Cuts.Early.Interval

private abbrev rows (P : Rename.Perm) (a : List Row) := a.map (Rename.row P)

@[simp] theorem surplusRename (P : Rename.Perm) (a : List Row) :
    surplus p U (rows P a) = surplus (Rename.pull P p) U a := by
  simp [rows,surplus,Rename.value_map]

theorem Crossing.rename (P : Rename.Perm) (c : Crossing (Rename.pull P p) U a) :
    Crossing p U (rows P a) := by
  refine ⟨by simpa using c.over,?_⟩
  intro l m r eq len
  have back : a = rows P.symm l ++ rows P.symm m ++ rows P.symm r := by
    simpa only [rows,Rename.rows_left,List.map_append] using congrArg (rows P.symm) eq
  have low := c.proper _ _ _ back (by simpa [rows] using len)
  rw [←surplusRename P] at low
  simpa [rows,List.map_map,Function.comp_def] using low

theorem Duet.pull (P : Rename.Perm)
    (h : Duet (j.map (Rename.state P)) (rows P mid) p U A) :
    Duet j mid (Rename.pull P p) U A := by
  have go (xs : List V) (i : K) (hit : hits cls xs i) :
      hits cls (xs.map (Rename.state P)) (Rename.cell P i) := by
    unfold hits
    rw [Rename.classes_map]
    exact List.mem_map.mpr ⟨i,hit,rfl⟩
  refine ⟨h.scale,?_,?_,?_,?_,?_⟩
  · intro i hi
    apply h.zero
    rw [Rename.states_map]
    exact hi.imp (go j i) (go _ i)
  · intro v sp len cost one two
    have := h.lines _ ((Rename.simple_map P v).mpr sp) (by simp [len]) (by simp [cost])
      (Rename.one_map P one) (by rw [Rename.states_map];exact Rename.one_map P two)
    simpa [Rename.newValue_map] using this
  · intro v gd one two
    have := h.strings _ ((Rename.good_map P v).mpr gd) (Rename.one_map P one)
      (by rw [Rename.states_map];exact Rename.one_map P two)
    simpa [Rename.value_map,Cuts.charge] using this
  · intro l r v only
    have eq : rows P l ++ rows P mid ++ rows P r = rows P (l++mid++r) := by simp [rows]
    have := h.arms (rows P l) (rows P r) (by rw [eq];exact Rename.valid_map P _ v)
      (by rw [eq,Rename.states_map];exact Rename.one_map P only)
    simpa using this
  · simpa [Rename.full_map,rows] using h.strict

def TinyTests := ∀ j : List V, simple cls j → cycleCost j = 17 → trial.fixed j →
  CrossTests j (Dense.price trial.p) 100000

theorem noTiny (pass : TinyTests) (q : Config) (lim : q.cost ≤ 137)
    (lb : 137 ≤ Cuts.discounted q.p q.ws) (mem : j ∈ q.ws)
    (small : cycleCost j ≤ 21) (pos : 0 < Cuts.gain j) : False := by
  obtain ⟨rs,y,h⟩ := Tiny.configPositive q lim lb mem small pos
  let P := Rename.normalize y
  have sp := (Payment.cycleInfo _ _ q.tree j mem).1
  have tests := pass (j.map (Rename.state P)) ((Rename.simple_map P _).mpr sp)
    (by simp [h.cost]) (fixedTiny h)
  apply reject q lim mem (trialPass h)
  intro mid valid one cross
  obtain ⟨p,U,A,paid⟩ := tests (rows P mid) (Rename.valid_map _ _ valid)
    (by rw [Rename.states_map];exact Rename.one_map P one) (cross.rename P)
  exact ⟨_,_,_,paid.pull P⟩
end Seven.PositiveBridge
