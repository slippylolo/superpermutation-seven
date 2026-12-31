import SevenPlus.Reduction
namespace ClassTree
variable {V K : Type} (cls : V → K)

def reached (ws : List (List V)) (a : K) := ∃ w ∈ ws, hits cls w a

def oneHit (ws : List (List V)) (w : List V) :=
  ∃ a, ∀ b, reached cls ws b ∧ hits cls w b ↔ b = a

inductive Order : List (List V) → Prop where
  | root (w) : Order [w]
  | add {ws} (h : Order ws) (w) (one : oneHit cls ws w) : Order (ws ++ [w])

theorem reached_perm {ws zs : List (List V)} (h : ws.Perm zs) :
    reached cls ws = reached cls zs := by
  funext a
  simp only [reached, h.mem_iff]

theorem reached_add (ws : List (List V)) (w : List V) :
    reached cls (ws ++ [w]) = grow cls (reached cls ws) w := by
  funext a
  simp only [reached, grow, List.mem_append, List.mem_singleton]
  grind

theorem toOrder (ws xs : List (List V)) (seed : Order cls ws)
    (tree : attaches cls (reached cls ws) xs) :
    Order cls (ws ++ xs) ∧ ∀ a, reached cls (ws ++ xs) a := by
  induction xs generalizing ws with
  | nil => simpa using And.intro seed (show ∀ a, reached cls ws a from tree)
  | cons x xs ih =>
    obtain ⟨_,one,_,rest⟩ := tree
    rw [← reached_add] at rest
    simpa [List.append_assoc] using ih _ (.add seed x one) rest

theorem prependRoot (ws : List (List V)) (order : Order cls ws)
    (p : List V) (a : K) (h : ∀ b, reached cls ws b ∧ hits cls p b ↔ b = a)
    (first : ∃ r rs, ws = r :: rs ∧ hits cls r a) :
    Order cls (p :: ws) := by
  induction order with
  | root w =>
    apply Order.add (.root p) w
    refine ⟨a, ?_⟩
    simpa [reached, and_comm] using h
  | @add ws prior w one ih =>
    have ne : ws ≠ [] := by
      obtain ⟨c,hc⟩ := one
      obtain ⟨r,hr,_⟩ := ((hc c).mpr rfl).1
      grind
    obtain ⟨r,rs,eq,ha⟩ := first
    have first' : ∃ t ts, ws = t :: ts ∧ hits cls t a := by
      cases ws with
      | nil => contradiction
      | cons y ys => refine ⟨y,ys,rfl,?_⟩; grind
    have seen : reached cls ws a := by
      obtain ⟨t,ts,eq',ht⟩ := first'
      exact ⟨t,by simp [eq'],ht⟩
    rw [reached_add] at h
    unfold grow at h
    have old : ∀ b, reached cls ws b ∧ hits cls p b ↔ b = a := by grind
    have next : oneHit cls (p :: ws) w := by
      obtain ⟨c,hc⟩ := one
      refine ⟨c, fun b => ?_⟩
      have he : reached cls (p :: ws) b ↔ hits cls p b ∨ reached cls ws b := by
        simp [reached]
      rw [he]
      grind
    exact Order.add (ih old first') w next

theorem rerootOrder (ws : List (List V)) (ord : Order cls ws)
    (p : List V) (mem : p ∈ ws) :
    ∃ tail, ws.Perm (p :: tail) ∧ Order cls (p :: tail) := by
  induction ord generalizing p with
  | root w =>
    have : p = w := by simpa using mem
    subst p
    exact ⟨[], .refl _, .root w⟩
  | @add ws prior w one ih =>
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨tail, perm, ord⟩ := ih p old
      unfold oneHit at one
      rw [reached_perm cls perm] at one
      exact ⟨tail ++ [w], perm.append_right _, .add ord w one⟩
    · have : p = w := by simpa using new
      subst p
      obtain ⟨a,h⟩ := one
      obtain ⟨r,hr,ha⟩ := ((h a).mpr rfl).1
      obtain ⟨tail,perm,ord⟩ := ih r hr
      rw [reached_perm cls perm] at h
      have step : (ws ++ [w]).Perm (w :: ws) := by
        simp
      exact ⟨r :: tail, step.trans (.cons w perm),
        prependRoot cls _ ord w a h ⟨r,tail,rfl,ha⟩⟩

def atMostOne (u v : List V) :=
  ∀ a b, hits cls u a → hits cls v a → hits cls u b → hits cls v b → a = b

theorem intersections (ws : List (List V)) (ord : Order cls ws) :
    ws.Pairwise (atMostOne cls) := by
  induction ord with
  | root w => simp
  | @add ws prior w one ih =>
    refine List.pairwise_append.mpr ⟨ih, by simp, ?_⟩
    intro u hu v hv
    have : v = w := by simpa using hv
    subst v
    obtain ⟨c,h⟩ := one
    intro a b ha hwa hb hwb
    exact ((h a).mp ⟨⟨u,hu,ha⟩,hwa⟩).trans ((h b).mp ⟨⟨u,hu,hb⟩,hwb⟩).symm

theorem reroot (p : List V) (ws : List (List V))
    (tree : attaches cls (hits cls p) ws) (q : List V) (mem : q ∈ p :: ws) :
    ∃ tail, (p :: ws).Perm (q :: tail) ∧ Order cls (q :: tail) ∧
      (∀ a, reached cls (q :: tail) a) ∧ (∀ w ∈ tail, atMostOne cls q w) := by
  have eq : reached cls [p] = hits cls p := by funext a; simp [reached]
  rw [← eq] at tree
  obtain ⟨ord,all⟩ := toOrder cls _ _ (.root p) tree
  obtain ⟨tail,perm,next⟩ := rerootOrder cls _ ord q mem
  rw [reached_perm cls perm] at all
  exact ⟨tail,perm,next,all,(List.pairwise_cons.mp (intersections cls _ next)).1⟩

end ClassTree
