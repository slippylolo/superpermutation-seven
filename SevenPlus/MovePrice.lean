import SevenPlus.MoveIndex
import SevenPlus.RenameDense

namespace Seven.MovePrice
open ClassTree Reflection

def Test (p : K → Nat) (a : List V) (U M eps : Int) :=
  (∀ c, hits cls a c → p c = 0) ∧
  Payment.cheapTest p a U M ∧ Payment.pureTest p a U eps

variable {a a' : List V} {p : K → Nat} {U M eps : Int}

theorem Test.replace (test : Test p a' U M eps)
    (eq : ∀ c, hits cls a c ↔ hits cls a' c) : Test p a U M eps := by
  have one {w : List V} (h : atMostOne cls a w) : atMostOne cls a' w :=
    fun x y hx wx hy wy => h _ _ ((eq _).mpr hx) wx ((eq _).mpr hy) wy
  exact ⟨fun c hc => test.1 c ((eq c).mp hc),
    fun s good only => test.2.1 s good (one only),
    fun s h n cost only => test.2.2 s h n cost (one only)⟩

theorem transport_perm (P : Rename.Perm) (h : Test p (a.map (Rename.state P)) U M eps) :
    ∃ q, Payment.full q = Payment.full p ∧ Test q a U M eps := by
  refine ⟨Rename.pull P p,Rename.full_map ..,?_,?_,?_⟩
  · intro c hc
    apply h.1
    unfold hits
    rw [Rename.classes_map]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · intro s good one
    have := h.2.1 _ ((Rename.good_map P s).mpr good) (Rename.one_map P one)
    simpa [Rename.value_map] using this
  · intro s sm size cost one
    have := h.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size])
      (by simp [cost]) (Rename.one_map P one)
    simpa [Rename.newValue_map] using this

private theorem cheap_end (xs : List V) (x y : V)
    (c : cheap (xs++[x])) (d : delta x y ≤ 2) : cheap (xs++[x,y]) := by
  induction xs with
  | nil => simpa [cheap]
  | cons z xs ih =>
    cases xs with
    | nil => exact ⟨c.1,d,True.intro⟩
    | cons => exact ⟨c.1,ih c.2⟩

theorem cheap_flip (s : List V) (h : cheap s) : cheap (flip s) := by
  induction s with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      have c := ih h.2
      rw [flip_cons] at c
      rw [flip_cons,flip_cons,List.append_assoc]
      exact cheap_end _ _ _ c (by rw [rev_delta]; exact h.1)

theorem good_flip (s : List V) (h : Cuts.good s) : Cuts.good (flip s) :=
  ⟨by simpa [Reflection.flip] using h.1,rev_simple s h.2.1,cheap_flip s h.2.2⟩

theorem cost_flip (s : List V) : openCost (flip s) = openCost s := by
  simp [openCost,path_flip delta rev_delta]

theorem one_flip {a s : List V} (h : atMostOne cls a s) : atMostOne cls (flip a) (flip s) := by
  intro x y ax sx ay sy
  rw [hit_flip] at ax sx ay sy
  have eq := h _ _ ax sx ay sy
  simpa using congrArg mirror eq

def reflected (p : K → Nat) (c : K) := p (mirror c)

theorem full_flip (p : K → Nat) : Payment.full (reflected p) = Payment.full p := by
  have perm : (catalogue.univ.map mirror).Perm catalogue.univ := by
    apply List.perm_iff_count.mpr
    intro c
    have nd := catalogue.nodup
    have n : (catalogue.univ.map mirror).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ nd
      intro x y ne eq
      exact ne (by simpa using congrArg mirror eq)
    have y := catalogue.full c
    have x : c ∈ catalogue.univ.map mirror :=
      List.mem_map.mpr ⟨mirror c,catalogue.full _,twice _⟩
    grind
  have h := Payment.permSum (Payment.weight p) perm
  simp only [Payment.sum,List.map_map,Function.comp_def] at h
  exact h

theorem value_flip (p : K → Nat) (s : List V) :
    Payment.value (reflected p) s = Payment.value p (flip s) := by
  simp [Payment.value,Payment.sum,Payment.weight,reflected,Reflection.flip,List.map_map,Function.comp_def,
    mirror_cls]

private theorem min_spec (p : K → Nat) (xs : List K) (h : xs ≠ []) (n : Nat) :
    n ≤ Payment.least p xs ↔ ∀ x ∈ xs, n ≤ p x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [Payment.least]
    | cons y ys =>
      rw [Payment.least,Nat.le_min,ih (by simp)]
      simp

theorem least_flip (p : K → Nat) (s : List V) :
    Payment.least (reflected p) (s.map cls) = Payment.least p ((flip s).map cls) := by
  by_cases h : s = []
  · subst s;rfl
  have same (n : Nat) : n ≤ Payment.least (reflected p) (s.map cls) ↔
      n ≤ Payment.least p ((flip s).map cls) := by
    rw [min_spec _ _ (by simp [h]),min_spec _ _ (by simp [Reflection.flip,h])]
    change (∀ x, hits cls s x → n ≤ p (mirror x)) ↔ (∀ x, hits cls (flip s) x → n ≤ p x)
    simp only [hit_flip]
    constructor
    · intro ok x hx
      simpa using ok (mirror x) hx
    · intro ok x hx
      exact ok (mirror x) (by simpa using hx)
  exact Nat.le_antisymm ((same _).mp (Nat.le_refl _)) ((same _).mpr (Nat.le_refl _))

theorem newValue_flip (p : K → Nat) (s : List V) :
    Payment.newValue (reflected p) s = Payment.newValue p (flip s) := by
  rw [Payment.newValue,Payment.newValue,value_flip,least_flip]

theorem transport_flip (h : Test p (flip a) U M eps) : Test (reflected p) a U M eps := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    apply h.1
    simpa [hit_flip] using hc
  · intro s good one
    have := h.2.1 _ (good_flip s good) (one_flip one)
    simpa [value_flip,cost_flip] using this
  · intro s sm size cost one
    have := h.2.2 (flip s) (rev_simple s sm) (by simp [size])
      (by simp [cost]) (one_flip one)
    simpa [newValue_flip] using this

theorem transport_mapped (x : V) (r : Bool) (h : Test p (a.map (trans x r)) U M eps) :
    ∃ q, Payment.full q = Payment.full p ∧ Test q a U M eps := by
  let P := (Rename.normalize x).symm
  cases r with
  | false => exact transport_perm P h
  | true =>
    have he : Test p (flip (a.map (Rename.state P))) U M eps := by
      apply h.replace
      intro c
      simp [hits,Reflection.flip,List.map_map,Function.comp_def,trans,P]
    obtain ⟨q,eq,ok⟩ := transport_perm P (transport_flip he)
    exact ⟨q,eq.trans (full_flip p),ok⟩

private theorem hit_id (a : List V) (c : K) :
    hits cls a c ↔ Index.cId c ∈ a.map (fun v => Index.cId (cls v)) := by
  simp only [hits,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩;exact ⟨v,hv,rfl⟩
  · rintro ⟨v,hv,eq⟩;exact ⟨v,hv,Index.cId_inj eq⟩

theorem transport (x : V) (r : Bool)
    (support : ∀ i, i ∈ a.map (fun v => index (asWord x) r (asWord v)) ↔
      i ∈ a'.map (fun v => Index.cId (cls v))) (test : Test p a' U M eps) :
    ∃ q, Payment.full q = Payment.full p ∧ Test q a U M eps := by
  apply transport_mapped x r
  apply test.replace
  intro c
  rw [hit_id,hit_id]
  simpa [List.map_map,Function.comp_def,literal_index] using support (Index.cId c)

end Seven.MovePrice
