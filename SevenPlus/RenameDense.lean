import SevenPlus.RenameWord
import SevenPlus.Drift
import SevenPlus.PaymentString

namespace Seven.Rename
open Prefix ClassTree Dense

def certifies (s : List V) (U : Int) :=
  ∃ p, Payment.cheapTest p s U U ∧ Payment.pureTest p s U 0 ∧
    U*134 < U*openCost s + Payment.full p - Payment.value p s

theorem good_map (p : Perm) (xs : List V) :
    Cuts.good (xs.map (state p)) ↔ Cuts.good xs := by simp [Cuts.good]

theorem hits_map (p : Perm) (xs : List V) (c : K)
    (h : hits cls (xs.map (state p)) c) : hits cls xs (cell p.symm c) := by
  unfold hits at h
  rw [classes_map] at h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  simpa [hits] using ha

theorem one_map (p : Perm) {s t : List V} (h : atMostOne cls s t) :
    atMostOne cls (s.map (state p)) (t.map (state p)) := by
  intro a b sa ta sb tb
  apply cell_inj p.symm
  exact h _ _ (hits_map _ _ _ sa) (hits_map _ _ _ ta)
    (hits_map _ _ _ sb) (hits_map _ _ _ tb)

theorem certificate_pull (p : Perm) {s : List V} {U : Int}
    (h : certifies (s.map (state p)) U) : certifies s U := by
  obtain ⟨c,hc,hp,ineq⟩ := h
  refine ⟨pull p c,?_,?_,by simpa [full_map,value_map] using ineq⟩
  · intro t good one
    have := hc _ ((good_map p t).mpr good) (one_map p one)
    simpa [value_map] using this
  · intro t simple size cost one
    have := hp _ ((simple_map p t).mpr simple) (by simp [size]) (by simp [cost]) (one_map p one)
    simpa [newValue_map] using this

def row (p : Perm) (r : Row) : Row := (state p r.1,r.2)

@[simp] theorem row_left (p : Perm) (r : Row) : row p.symm (row p r) = r := by simp [row]
@[simp] theorem row_right (p : Perm) (r : Row) : row p (row p.symm r) = r := row_left p.symm r
@[simp] theorem rows_left (p : Perm) (rs : List Row) :
    (rs.map (row p)).map (row p.symm) = rs := by simp [List.map_map,Function.comp_def]

@[simp] theorem seam_map (p : Perm) (r t : Row) : seam (row p r) (row p t) = seam r t := by
  simp [seam,last,row,← rotate_map]

theorem visits_map (p : Perm) (r : Row) :
    visits (row p r) = (visits r).map (state p) := by
  simp [visits,row,List.map_map,Function.comp_def,rotate_map]

@[simp] theorem states_map (p : Perm) (rs : List Row) :
    states (rs.map (row p)) = (states rs).map (state p) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp_all [states,visits_map]

theorem valid_map (p : Perm) (rs : List Row) (h : Valid rs) : Valid (rs.map (row p)) := by
  refine ⟨?_,?_,by simpa using h.simple⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact h.sizes r hr
  · intro l r t z e
    have e' := congrArg (List.map (row p.symm)) e
    simp only [rows_left,List.map_append,List.map_cons] at e'
    simpa using h.edges _ _ _ _ e'

@[simp] theorem D_map (p : Perm) (rs : List Row) : D (rs.map (row p)) = D rs := by simp [D]

theorem split_map (p : Perm) {s : List V} {l r : List Row} (h : Split s l r) :
    Split (s.map (state p)) (l.map (row p)) (r.map (row p)) := by
  have v := valid_map p _ h.valid
  rw [List.map_append] at v
  have low : LowSuffix (l.map (row p)) := by
    intro a b e
    have e' := congrArg (List.map (row p.symm)) e
    simp only [rows_left,List.map_append] at e'
    simpa using h.earlier _ _ e'
  refine ⟨?_, by simpa using h.exactCost,v,low,backward_falls low v.parts.1.sizes,?_,by simpa using h.reaches⟩
  · rw [← List.map_append,states_map,h.exactStates]
  · intro a b e ne
    have e' := congrArg (List.map (row p.symm)) e
    simp only [rows_left,List.map_append] at e'
    simpa using h.rising _ _ e' (by simpa using ne)

end Seven.Rename
