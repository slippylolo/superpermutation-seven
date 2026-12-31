import Std

namespace ClassTree

variable {V K : Type} (cls : V → K) (d : V → V → Nat)

def via (a : V) : List V → V → Nat
  | [], b => d a b
  | x :: xs, b => d a x + via x xs b

def tour : List V → Nat
  | [] => 0
  | x :: xs => via d x xs x

def path : List V → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: ys => d x y + path (y :: ys)

def Triangle := ∀ a b c, d a c ≤ d a b + d b c

theorem via_skip (tri : Triangle d) (a x b : V) (xs : List V) :
    via d a xs b ≤ d a x + via d x xs b := by
  cases xs with
  | nil => exact tri a x b
  | cons y ys => simp only [via]; have := tri a x y; omega

theorem via_end (tri : Triangle d) (a x b : V) (xs : List V) :
    via d a xs b ≤ via d a xs x + d x b := by
  induction xs generalizing a with
  | nil => exact tri a x b
  | cons y ys ih => simp only [via]; have := ih y; omega

theorem via_mono (tri : Triangle d) {xs ys : List V} (h : xs.Sublist ys) (a b : V) :
    via d a xs b ≤ via d a ys b := by
  induction h generalizing a with
  | slnil => exact Nat.le_refl _
  | cons x h ih => exact Nat.le_trans (ih a) (via_skip d tri a x b _)
  | cons_cons x h ih => exact Nat.add_le_add_left (ih x) _

theorem tour_mono (tri : Triangle d) {xs ys : List V} (h : xs.Sublist ys) :
    tour d xs ≤ tour d ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons xs ys x h ih =>
    apply Nat.le_trans ih
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y zs =>
      simp only [tour, via]
      have := via_end d tri y x y zs
      omega
  | cons_cons x h ih => exact via_mono d tri h x x

theorem path_skip (tri : Triangle d) (a x : V) (xs : List V) :
    path d (a :: xs) ≤ path d (a :: x :: xs) := by
  cases xs with
  | nil => simp [path]
  | cons y ys => simp only [path]; have := tri a x y; omega

theorem path_from (tri : Triangle d) {xs ys : List V} (h : xs.Sublist ys) (a : V) :
    path d (a :: xs) ≤ path d (a :: ys) := by
  induction h generalizing a with
  | slnil => exact Nat.le_refl _
  | cons x h ih => exact Nat.le_trans (ih a) (path_skip d tri a x _)
  | cons_cons x h ih => simp only [path]; exact Nat.add_le_add_left (ih x) _

theorem path_mono (tri : Triangle d) {xs ys : List V} (h : xs.Sublist ys) :
    path d xs ≤ path d ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons xs ys x h ih =>
    apply Nat.le_trans ih
    cases ys <;> simp [path]
  | cons_cons x h ih => exact path_from d tri h x

def hits (xs : List V) (a : K) := a ∈ xs.map cls
def simple (xs : List V) := (xs.map cls).Nodup

theorem selectVisits (allow : K → Prop) (xs : List V) :
    ∃ ys, ys.Sublist xs ∧ simple cls ys ∧
      ∀ a, hits cls ys a ↔ hits cls xs a ∧ allow a := by
  classical
  induction xs with
  | nil => exact ⟨[], .slnil, by simp [simple], by simp [hits]⟩
  | cons x xs ih =>
    obtain ⟨ys, sub, nd, spec⟩ := ih
    by_cases take : allow (cls x) ∧ ¬ hits cls ys (cls x)
    · refine ⟨x :: ys, .cons_cons x sub, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨take.2, nd⟩
      · intro a
        simp only [hits, List.map_cons, List.mem_cons] at *
        grind
    · refine ⟨ys, .cons x sub, nd, ?_⟩
      intro a
      simp only [hits, List.map_cons, List.mem_cons] at *
      grind

def crosses (R : K → Prop) (w : List V) :=
  ∃ a b, hits cls w a ∧ hits cls w b ∧ R a ∧ ¬ R b

def connectedFrom (R : K → Prop) (ws : List (List V)) :=
  ∀ D : K → Prop, (∀ a, R a → D a) → (∃ a, ¬ D a) →
    ∃ w ∈ ws, crosses cls D w

def grow (R : K → Prop) (w : List V) (a : K) := R a ∨ hits cls w a

def attaches (R : K → Prop) : List (List V) → Prop
  | [] => ∀ a, R a
  | w :: ws =>
      simple cls w ∧ (∃ a, ∀ b, (R b ∧ hits cls w b) ↔ b = a) ∧
      (∃ b, hits cls w b ∧ ¬ R b) ∧ attaches (grow cls R w) ws

def tours (ws : List (List V)) := (ws.map (tour d)).sum

theorem prune (tri : Triangle d) (R : K → Prop) (ws : List (List V))
    (conn : connectedFrom cls R ws) :
    ∃ zs, attaches cls R zs ∧ tours d zs ≤ tours d ws := by
  classical
  by_cases done : ∀ a, R a
  · exact ⟨[], done, Nat.zero_le _⟩
  have gap : ∃ a, ¬ R a := by grind
  obtain ⟨w, mem, a, b, ha, hb, ra, nb⟩ := conn R (fun _ h => h) gap
  obtain ⟨left, right, eq⟩ := List.append_of_mem mem
  obtain ⟨v, sub, nd, spec⟩ := selectVisits cls (fun c => c = a ∨ ¬ R c) w
  have one : ∀ c, (R c ∧ hits cls v c) ↔ c = a := by grind
  have fresh : hits cls v b := (spec b).mpr ⟨hb, Or.inr nb⟩
  have all : ∀ c, hits cls w c → grow cls R v c := by unfold grow; grind
  have next : connectedFrom cls (grow cls R v) (left ++ right) := by
    intro D includes missing
    obtain ⟨u, hu, crossing⟩ := conn D (fun c h => includes c (.inl h)) missing
    have ne : u ≠ w := by
      intro same
      obtain ⟨_, c, _, hc, _, nc⟩ := crossing
      exact nc (includes c (all c (same ▸ hc)))
    refine ⟨u, ?_, crossing⟩
    simpa [eq, ne] using hu
  obtain ⟨tail, tree, bound⟩ := prune tri (grow cls R v) (left ++ right) next
  refine ⟨v :: tail, ⟨nd, ⟨a, one⟩, ⟨b, fresh, nb⟩, tree⟩, ?_⟩
  have := tour_mono d tri sub
  simp [tours, eq] at bound ⊢
  omega
termination_by ws.length
decreasing_by simp [eq]

theorem spanningTree (tri : Triangle d) (p : List V) (ws : List (List V))
    (nonempty : p ≠ []) (conn : connectedFrom cls (hits cls p) ws) :
    ∃ q zs, q ≠ [] ∧ simple cls q ∧ attaches cls (hits cls q) zs ∧
      path d q + tours d zs ≤ path d p + tours d ws := by
  obtain ⟨q, sub, nd, spec⟩ := selectVisits cls (fun _ => True) p
  have same : hits cls p = hits cls q := by
    funext a
    exact propext (by simpa using (spec a).symm)
  have nq : q ≠ [] := by
    cases p with
    | nil => contradiction
    | cons x xs =>
      intro h
      have hx : hits cls (x :: xs) (cls x) := by simp [hits]
      rw [same, h] at hx
      simp [hits] at hx
  obtain ⟨zs, tree, bound⟩ := prune cls d tri _ ws (same ▸ conn)
  exact ⟨q, zs, nq, nd, tree, Nat.add_le_add (path_mono d tri sub) bound⟩

end ClassTree
