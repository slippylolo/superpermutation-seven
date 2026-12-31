import SevenPlus.Reduction

namespace ClassTree
variable {V K : Type} [DecidableEq V] (d : V → V → Nat)

abbrev Edge (V : Type) := V × V

def unitAt (x v : V) : Int := if x = v then 1 else 0

def flow (es : List (Edge V)) (v : V) :=
  (es.map (fun e => unitAt e.1 v - unitAt e.2 v)).sum

def balanced (es : List (Edge V)) := ∀ v, flow es v = 0

def weight (es : List (Edge V)) := (es.map (fun e => d e.1 e.2)).sum

def links (x : V) : List V → List (Edge V)
  | [] => []
  | y :: ys => (x,y) :: links y ys

def finish (x : V) : List V → V
  | [] => x
  | y :: ys => finish y ys

theorem links_flow (x v : V) (xs : List V) :
    flow (links x xs) v = unitAt x v - unitAt (finish x xs) v := by
  induction xs generalizing x with
  | nil => simp [flow, links, finish]
  | cons y ys ih =>
    have := ih y
    simp only [links, finish, flow, List.map_cons, List.sum_cons] at *
    omega

theorem outgoing (es : List (Edge V)) (v : V) (pos : 0 < flow es v) :
    ∃ y, (v,y) ∈ es := by
  induction es with
  | nil => simp [flow] at pos
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : a = v
    · exact ⟨b, by simp [h]⟩
    · have rest : 0 < flow es v := by
        change 0 < unitAt a v - unitAt b v + flow es v at pos
        unfold unitAt at pos
        grind
      obtain ⟨y, hy⟩ := ih rest
      exact ⟨y, List.mem_cons_of_mem _ hy⟩

theorem flow_perm {es fs : List (Edge V)} (h : es.Perm fs) (v : V) :
    flow es v = flow fs v := by
  induction h <;> simp_all [flow] <;> omega

omit [DecidableEq V] in
theorem weight_perm {es fs : List (Edge V)} (h : es.Perm fs) :
    weight d es = weight d fs := by
  induction h <;> simp_all [weight] <;> omega

theorem extract (es : List (Edge V)) (start stop : V)
    (h : ∀ v, flow es v = unitAt start v - unitAt stop v) :
    ∃ xs rest, finish start xs = stop ∧ balanced rest ∧
      es.Perm (links start xs ++ rest) := by
  by_cases same : start = stop
  · exact ⟨[], es, same, fun v => by simp [h v, same], .refl _⟩
  have pos : 0 < flow es start := by simp [h, unitAt, Ne.symm same]
  obtain ⟨y, mem⟩ := outgoing es start pos
  obtain ⟨left, right, eq⟩ := List.append_of_mem mem
  have perm : es.Perm ((start, y) :: (left ++ right)) := by
    rw [eq]; exact List.perm_middle
  have next : ∀ v, flow (left ++ right) v = unitAt y v - unitAt stop v := by
    intro v
    have e := flow_perm perm v
    change flow es v = unitAt start v - unitAt y v + flow (left ++ right) v at e
    rw [h] at e
    omega
  obtain ⟨xs, rest, dest, bal, hp⟩ := extract (left ++ right) y stop next
  exact ⟨y :: xs, rest, dest, bal, perm.trans (.cons _ hp)⟩
termination_by es.length
decreasing_by simp [eq]

omit [DecidableEq V] in
theorem links_cost (x : V) (xs : List V) :
    weight d (links x xs) = path d (x :: xs) := by
  induction xs generalizing x with
  | nil => simp [weight, links, path]
  | cons y ys ih => simp_all [links, weight, path]

omit [DecidableEq V] in
theorem via_cost (x b : V) (xs : List V) :
    via d x xs b = weight d (links x xs) + d (finish x xs) b := by
  induction xs generalizing x with
  | nil => simp [via, weight, links, finish]
  | cons y ys ih => simp [via, ih, weight, links, finish, Nat.add_assoc]

omit [DecidableEq V] in
theorem finish_mem (x : V) (xs : List V) : finish x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [finish]
  | cons y ys ih => exact List.mem_cons_of_mem x (ih y)

omit [DecidableEq V] in
theorem links_mem (x : V) (xs : List V) (e : Edge V) (he : e ∈ links x xs) :
    e.1 ∈ x :: xs ∧ e.2 ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [links] at he
  | cons y ys ih =>
    rcases List.mem_cons.mp he with eq | mem
    · simp [eq]
    · obtain ⟨a,b⟩ := ih y mem
      exact ⟨.tail _ a, .tail _ b⟩

def circuit : List V → List (Edge V)
  | [] => []
  | y :: ys => (finish y ys, y) :: links y ys

def circuits (ws : List (List V)) := ws.flatMap circuit

theorem closeAll (es : List (Edge V)) (bal : balanced es) :
    ∃ ws, es.Perm (circuits ws) := by
  cases es with
  | nil => exact ⟨[], .nil⟩
  | cons e es =>
    obtain ⟨x,y⟩ := e
    have next : ∀ v, flow es v = unitAt y v - unitAt x v := by
      intro v
      have t := bal v
      change unitAt x v - unitAt y v + flow es v = 0 at t
      omega
    obtain ⟨ys, rest, dest, hb, hp⟩ := extract es y x next
    obtain ⟨ws, hc⟩ := closeAll rest hb
    refine ⟨(y :: ys) :: ws, ?_⟩
    simp only [circuits, List.flatMap_cons, circuit, dest, List.cons_append]
    exact .cons _ (hp.trans (hc.append_left _))
termination_by es.length
decreasing_by have := hp.length_eq; simp_all; omega

omit [DecidableEq V] in
theorem circuits_cost (ws : List (List V)) :
    weight d (circuits ws) = tours d ws := by
  induction ws with
  | nil => simp [circuits, weight, tours]
  | cons w ws ih =>
    cases w <;> simp_all [circuits, circuit, tours, tour, weight, via_cost] <;> omega

omit [DecidableEq V] in
theorem circuits_mem (ws : List (List V)) (e : Edge V) (he : e ∈ circuits ws) :
    ∃ w ∈ ws, e.1 ∈ w ∧ e.2 ∈ w := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp he
  refine ⟨w, hw, ?_⟩
  cases w with
  | nil => simp [circuit] at h
  | cons y ys =>
    rcases List.mem_cons.mp h with eq | mem
    · rw [eq]; exact ⟨finish_mem y ys, .head _⟩
    · exact links_mem y ys e mem

variable (cls : V → K)

omit [DecidableEq V] in
theorem propagate (D : K → Prop) (x : V) (xs : List V) (hx : D (cls x))
    (h : ∀ e ∈ links x xs, D (cls e.1) → D (cls e.2)) :
    ∀ v ∈ x :: xs, D (cls v) := by
  induction xs generalizing x with
  | nil => simp [hx]
  | cons y ys ih =>
    have hy := h (x,y) (.head _) hx
    have tail := ih y hy (fun e m => h e (.tail _ m))
    intro v hv
    rcases List.mem_cons.mp hv with eq | mem
    · exact eq ▸ hx
    · exact tail v mem

omit [DecidableEq V] in
theorem connectedAfter (x : V) (xs ys : List V) (ws : List (List V))
    (marked : List (Edge V))
    (cover : ∀ a, hits cls (x :: xs) a)
    (internal : ∀ e ∈ marked, cls e.1 = cls e.2)
    (partition : (links x xs).Perm (marked ++ (links x ys ++ circuits ws))) :
    connectedFrom cls (hits cls (x :: ys)) ws := by
  classical
  intro D includes missing
  apply Classical.byContradiction; intro no
  have lift : ∀ w : List V, ∀ v ∈ w, hits cls w (cls v) := by
    intro w v m; exact List.mem_map.mpr ⟨v, m, rfl⟩
  have step : ∀ e ∈ links x xs, D (cls e.1) → D (cls e.2) := by
    intro e mem h
    have whereIn := partition.mem_iff.mp mem
    simp only [List.mem_append] at whereIn
    rcases whereIn with a | b | c
    · rwa [internal e a] at h
    · exact includes _ (lift _ _ (links_mem x ys e b).2)
    · obtain ⟨w, mw, u, v⟩ := circuits_mem ws e c
      apply Classical.byContradiction; intro miss
      exact no ⟨w, mw, _, _, lift w _ u, lift w _ v, h, miss⟩
  have all := propagate cls D x xs (includes _ (lift (x :: ys) x (.head _))) step
  obtain ⟨a, na⟩ := missing
  obtain ⟨v, m, eq⟩ := List.mem_map.mp (cover a)
  exact na (eq ▸ all v m)

theorem markedWalk (tri : Triangle d) (x : V) (xs : List V)
    (marked spare : List (Edge V)) (partition : (links x xs).Perm (marked ++ spare))
    (bal : balanced marked) (internal : ∀ e ∈ marked, cls e.1 = cls e.2)
    (cover : ∀ a, hits cls (x :: xs) a) :
    ∃ p ws, p ≠ [] ∧ simple cls p ∧ attaches cls (hits cls p) ws ∧
      weight d marked + path d p + tours d ws ≤ path d (x :: xs) := by
  have net : ∀ v, flow spare v = unitAt x v - unitAt (finish x xs) v := by
    intro v
    have e := flow_perm partition v
    rw [links_flow] at e
    have b := bal v
    simp only [flow, List.map_append, List.sum_append] at *
    omega
  obtain ⟨ys, rest, _, hb, hp⟩ := extract spare x (finish x xs) net
  obtain ⟨ws, hc⟩ := closeAll rest hb
  have split := partition.trans ((hp.trans (hc.append_left _)).append_left _)
  have conn := connectedAfter cls x xs ys ws marked cover internal split
  obtain ⟨q, zs, nq, nd, tree, cost⟩ :=
    spanningTree cls d tri (x :: ys) ws (by simp) conn
  refine ⟨q, zs, nq, nd, tree, ?_⟩
  have e := weight_perm d split
  rw [links_cost] at e
  rw [← links_cost d x ys, ← circuits_cost d ws] at cost
  simp only [weight, List.map_append, List.sum_append] at *
  omega
end ClassTree
