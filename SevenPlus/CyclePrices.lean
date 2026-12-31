import SevenPlus.MicroSupports
import SevenPlus.PaymentLines

namespace Seven.Micro
open ClassTree Prefix

private theorem pathBound (x : V) (xs : List V) (h : simple cls (x::xs)) :
    xs.length ≤ path delta (x::xs) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have ne : cls x ≠ cls y := fun eq => (List.nodup_cons.mp h).1 (by simp [eq])
    have pos := positive x y (fun eq => ne (congrArg cls eq))
    have := ih y (List.nodup_cons.mp h).2
    simp only [path,List.length_cons]; omega

private theorem straight (x : V) (xs : List V) (n : Nat)
    (lo : 1 ≤ n) (len : n + xs.length = 6) (h : simple cls (last (x,n)::xs))
    (cost : path delta (last (x,n)::xs) = xs.length) :
    visits (x,n) ++ xs = visits (x,6) := by
  induction xs generalizing n with
  | nil => simp_all
  | cons y ys ih =>
    have ne : cls (last (x,n)) ≠ cls y := fun eq => (List.nodup_cons.mp h).1 (by simp [eq])
    have pos := positive _ _ (fun eq => ne (congrArg cls eq))
    have tail := (List.nodup_cons.mp h).2
    have b := pathBound y ys tail
    simp only [path,List.length_cons] at cost len
    have e := uniqueNext x n lo (by omega) y (by omega) ne
    have same : last (x,n+1) = y := by simpa [last] using e.symm
    have rest := ih (n+1) (by omega) (by omega) (same.symm ▸ tail) (by rw [same]; omega)
    simpa [visits,List.range_succ,e] using rest

theorem pureLine (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (cost : cycleCost w = 1) : ∃ v : V, w = visits (v,6) := by
  have size := (pureSize w sp len).2 cost
  cases w with
  | nil => simp at len
  | cons x xs =>
    have ne : cls (finish x xs) ≠ cls x := by
      cases xs with
      | nil => simp at len
      | cons y ys =>
        intro eq
        exact (List.nodup_cons.mp sp).1 (List.mem_map.mpr ⟨_,finish_mem y ys,eq⟩)
    have pos := positive _ _ (fun eq => ne (congrArg cls eq))
    have p := pathBound x xs sp
    simp only [cycleCost,tour,via_cost,links_cost,List.length_cons] at cost size
    have a : last (x,1) = x := by simp [last,rotate_zero]
    have e := straight x xs 1 (by decide) (by omega) (a.symm ▸ sp) (by rw [a];omega)
    exact ⟨x,by simpa [visits,rotate_zero] using e⟩

private theorem fullWidths (r : List Row) (h : Realization w r y proto) (d : loss w = 1) :
    r.length = 5 ∧ ∀ t ∈ r, t.2 = 6 := by
  have eq : proto = five := by
    rcases h.byLoss with a|b
    · exact a.2
    · omega
  have matchWidths := congrArg (List.map Prod.snd) h.original
  have same : r.map Prod.snd = [6,6,6,6,6] := by
    simpa [List.map_map,Function.comp_def,token,eq,five,rename] using matchWidths
  constructor
  · simpa using congrArg List.length same
  · intro t ht
    have mem : t.2 ∈ r.map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
    simpa [same] using mem

def lineEntry (x : V) : Entry := (1, (cycleEntry (visits (x,6))).2)
def lines (_defer : Unit := ()) : List Entry := (Std.HashSet.ofList (starts.map lineEntry)).toList
theorem lines_full (v : V) : lineEntry v ∈ lines := by
  simp [lines, Std.HashSet.mem_toList, Std.HashSet.mem_ofList,
    List.mem_map.mpr ⟨v,starts_full v,rfl⟩]

private theorem priceWitness (p : K → Nat) (s : List K) (h : s ≠ []) :
    ∃ a ∈ s, Payment.least p s = p a := by
  induction s with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a,by simp,rfl⟩
    | cons b xs =>
      rw [Payment.least]
      by_cases q : p a ≤ Payment.least p (b::xs)
      · exact ⟨a,by simp,by omega⟩
      obtain ⟨t,mem,eq⟩ := ih (by simp)
      exact ⟨t,.tail _ mem,by omega⟩

def code (i : K) := key i.val
def fromKeys (p : Nat → Nat) (i : K) := p (code i)

private theorem code_inj : Function.Injective code :=
  fun _ _ h => Subtype.ext (key_injective h)

private theorem keepDistinct (s : List Nat) (sp : s.Nodup) : unique s = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      have ne : x ≠ y := fun e => (List.nodup_cons.mp sp).1 (by simp [e])
      rw [unique,ite_eq_right ne,ih (List.nodup_cons.mp sp).2]

theorem stored (w : List V) (sp : simple cls w) :
    (cycleEntry w).2.Perm ((w.map cls).map code) := by
  have nd : ((w.map cls).map code).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (by intro a b h e; exact h (code_inj e)) sp)
  have perm := List.mergeSort_perm ((w.map cls).map code) Nat.ble
  have eq : (cycleEntry w).2 = unique (((w.map cls).map code).mergeSort Nat.ble) := by
    simp [cycleEntry,ordered,code,Function.comp_def]
  rw [eq,keepDistinct _ (perm.nodup_iff.mpr nd)]
  exact perm

def blocked (a : List V) := (a.map cls).map code

private theorem blockMem (i : K) (a : List V) : code i ∈ blocked a ↔ hits cls a i := by
  constructor
  · intro h
    obtain ⟨j,m,e⟩ := List.mem_map.mp h
    rwa [code_inj e] at m
  · intro h
    exact List.mem_map.mpr ⟨i,h,rfl⟩

private theorem singleMatch (xs : List Nat) (sp : xs.Nodup)
    (single : ∀ i ∈ xs, ∀ j ∈ xs, i = j) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have e := single a (by simp) b (by simp)
      exact False.elim ((List.nodup_cons.mp sp).1 (by simp [e]))

theorem applicable (a w : List V) (one : atMostOne cls a w) (sp : simple cls w) :
    ((cycleEntry w).2.filter (fun i => decide (i ∈ blocked a))).length ≤ 1 := by
  have nd : (cycleEntry w).2.Nodup := by
    apply (stored w sp).nodup_iff.mpr
    exact List.pairwise_map.mpr (List.Pairwise.imp (by intro i j h e; exact h (code_inj e)) sp)
  apply singleMatch _ (nd.filter _)
  intro i hi j hj
  have belongs (i : Nat)
      (h : i ∈ (cycleEntry w).2.filter (fun i => decide (i ∈ blocked a))) :
      ∃ c : K, hits cls a c ∧ hits cls w c ∧ code c = i := by
    obtain ⟨iw,ia⟩ := List.mem_filter.mp h
    obtain ⟨c,cw,eq⟩ := List.mem_map.mp ((stored w sp).mem_iff.mp iw)
    exact ⟨c, (blockMem c a).mp (eq.symm ▸ (of_decide_eq_true ia)), cw, eq⟩
  obtain ⟨c,ca,cw,rfl⟩ := belongs i hi
  obtain ⟨d,da,dw,rfl⟩ := belongs j hj
  rw [one c d ca cw da dw]

def withinBudget (p : Nat → Nat) (t : Int) (avoid : List Nat) (e : Entry) : Bool :=
  if (e.2.filter (fun i => decide (i ∈ avoid))).length ≤ 1 then
    let z := Payment.sum (fun i => (p i:Int)) e.2 - t*e.1
    e.2.all (fun i => decide (z ≤ p i))
  else true

def affordable (p : Nat → Nat) (t : Int) (avoid : List Nat) : Bool :=
  (lines ++ entries).all (withinBudget p t avoid)

theorem pricedSupport (p : Nat → Nat) (t : Int) (a w : List V) (cost : Nat)
    (check : affordable p t (blocked a)) (one : atMostOne cls a w)
    (sp : simple cls w) (ne : w ≠ []) (mem : (cost, (cycleEntry w).2) ∈ lines ++ entries) :
    Payment.newValue (fromKeys p) w ≤ t*cost := by
  have ok := List.all_eq_true.mp check _ mem
  have guard := applicable a w one sp
  simp only [withinBudget,guard,ite_true,List.all_eq_true,decide_eq_true_eq] at ok
  have eqv := Payment.permSum (fun i => (p i:Int)) (stored w sp)
  have eq : Payment.sum (fun i => (p i:Int)) (cycleEntry w).2 = Payment.value (fromKeys p) w := by
    rw [eqv]
    simp only [Payment.sum,Payment.value,List.map_map,Function.comp_def,Payment.weight,fromKeys]
  obtain ⟨i,here,same⟩ := priceWitness (fromKeys p) (w.map cls) (by simpa using ne)
  have h := ok (code i) ((cycleEntry_hits w i).mpr here)
  rw [eq] at h
  rw [Payment.newValue,same]
  change _ - (p (code i) : Int) ≤ t*cost
  omega

private theorem pricedLine (p : Nat → Nat) (t : Int) (a : List V) (v : V)
    (check : affordable p t (blocked a)) (one : atMostOne cls a (visits (v,6)))
    (sp : simple cls (visits (v,6))) :
    Payment.newValue (fromKeys p) (visits (v,6)) ≤ t := by
  have h := pricedSupport p t a (visits (v,6)) 1 check one sp
    (by simp [visits]) (List.mem_append_left _ (lines_full v))
  simpa using h

theorem pricedCycle (q : Config) (lim : q.cost ≤ 137)
    (lb : 137 ≤ Cuts.discounted q.p q.ws) (w : List V) (mem : w ∈ q.ws)
    (profile : cycleCost w = 1 ∨ smallProfile w)
    (p : Nat → Nat) (t : Int) (a : List V)
    (check : affordable p t (blocked a)) (one : atMostOne cls a w) :
    Payment.newValue (fromKeys p) w ≤ t*cycleCost w := by
  obtain ⟨sp,len⟩ := treeCycles q.tree w mem
  rcases profile with pure|⟨cost,d⟩|⟨cost,d⟩
  · obtain ⟨v,e⟩ := pureLine w sp len pure
    rw [pure,Int.mul_one,e]
    exact pricedLine p t a v check (e ▸ one) (e ▸ sp)
  · obtain ⟨rs,y,proto,h⟩ := configSmallCycle q lim lb w mem (.inl ⟨cost,d⟩)
    obtain ⟨n,sizes⟩ := fullWidths rs h d
    have perm : (rs.map visits).flatten.Perm w := h.rotation.perm
    apply Payment.fiveRows (fromKeys p) w (rs.map visits) t (by simpa using n) perm cost
    intro z hz
    have overlap := Payment.pieceOne a w _ perm one z hz
    have simpleRow : simple cls z := by
      obtain ⟨l,r,eq⟩ := List.append_of_mem hz
      have nd := (perm.map cls).nodup_iff.mpr sp
      rw [eq] at nd
      simp only [List.flatten_append,List.flatten_cons,List.map_append,List.nodup_append] at nd
      exact nd.2.1.1
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have row : r = (r.1,6) := Prod.ext rfl (sizes r hr)
    rw [row] at overlap simpleRow ⊢
    exact ⟨by simp [visits], pricedLine p t a r.1 check overlap simpleRow⟩
  · have hit := configEntry q lim lb mem cost d
    have nonempty : w ≠ [] := by intro e; simp [e] at len
    have test := pricedSupport p t a w (cycleCost w).toNat check one sp nonempty
      (List.mem_append_right lines hit)
    have pos : ((cycleCost w).toNat:Int) = cycleCost w := by omega
    rwa [pos] at test

end Seven.Micro
