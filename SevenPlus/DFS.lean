import SevenPlus.Scan
namespace Fast

def info (t : Table) (r : Row) := t.get r.1 r.2

def valid (t : Table) (rs : List Row) :=
  (∀ r ∈ rs, r.1 < 5040 ∧ 1 ≤ r.2 ∧ r.2 ≤ 6 ∧ (info t r).distinct = true ∧
    ∀ k, r.2 ≤ k → k ≤ 6 → (info t r).pay ≤ (t.get r.1 k).pay) ∧
  rs.Pairwise (fun a b => (info t a).mask &&& (info t b).mask = 0) ∧
  (∀ l a b z, rs = l ++ a::b::z → ∃ i, i < 5 ∧ t.next (info t a).last i = b.1)

def drift (mode d : Nat) : List Row → Prop
  | [] => finish mode d = true
  | r::rs => allow mode d r.2 = true ∧ drift mode (height mode d r.2) rs

def payments (t : Table) (rs : List Row) := (rs.map (fun r => (info t r).pay)).sum

theorem tailValid {t : Table} {r : Row} {rs : List Row} (h : valid t (r::rs)) :
    valid t rs :=
  ⟨fun a ha => h.1 a (.tail _ ha), (List.pairwise_cons.mp h.2.1).2,
   fun l a b z e => h.2.2 (r::l) a b z (by simp [e])⟩

theorem all5_ok {go : Nat → Bool} (h : all5 go = true) (i : Nat) (hi : i < 5) :
    go i = true := by
  simp only [all5,Bool.and_eq_true] at h
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  grind

theorem sizes_ok (t : Table) (mode : Nat) (f : Search) (v used gas d k n : Nat)
    (pos : 0 < k) (le : k ≤ n)
    (mono : ∀ j, k ≤ j → j ≤ n → (t.get v k).pay ≤ (t.get v j).pay)
    (live : t.unit < gas + (t.get v k).pay)
    (h : sizes t mode f v used gas d n = true) :
    step t mode f v used gas d k (t.get v k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := mono (n+1) le (by omega)
    have large : ¬gas + (t.get v (n+1)).pay ≤ t.unit := by omega
    simp only [sizes,ite_eq_right large,Bool.and_eq_true] at h
    by_cases eq : k = n+1
    · subst k; exact h.1
    · exact ih (by omega) (fun j hj hn => mono j hj (by omega)) h.2

theorem step_ok (t : Table) (mode : Nat) (f : Search) (v used gas d k : Nat) (r : Info)
    (distinct : r.distinct = true) (disjoint : used &&& r.mask = 0)
    (allowed : allow mode d k = true)
    (h : step t mode f v used gas d k r = true) :
    let z := gas + r.pay - t.unit
    let d' := height mode d k
    (finish mode d' = true → z ≤ t.m) ∧
      ∀ i, i < 5 → f (t.next r.last i) (used ||| r.mask) z d' = true := by
  simp [step,distinct,disjoint,allowed] at h
  dsimp
  exact ⟨by grind, all5_ok h.2⟩

def bounded (t : Table) (rs : List Row) := payments t rs ≤ rs.length*t.unit+t.m

def suffixes (t : Table) (rs : List Row) :=
  ∀ l z, rs = l++z → bounded t z

@[simp] theorem payments_cons (t : Table) (r : Row) (rs : List Row) :
    payments t (r::rs) = (info t r).pay + payments t rs := by simp [payments]

theorem arm (t : Table) (mode fuel used gas d : Nat) (r : Row) (rs : List Row)
    (h : scan t mode fuel r.1 used gas d = true)
    (hv : valid t (r::rs)) (hd : drift mode d (r::rs))
    (clearMask : ∀ a ∈ r::rs, used &&& (info t a).mask = 0)
    (later : suffixes t rs) :
    gas + payments t (r::rs) ≤ (r::rs).length*t.unit+t.m := by
  induction fuel generalizing r rs used gas d with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [payments_cons,List.length_cons,Nat.succ_mul]
    by_cases small : gas + (info t r).pay ≤ t.unit
    · have tail := later [] rs rfl
      unfold bounded at tail
      omega
    · obtain ⟨_,pos,le,nd,mono⟩ := hv.1 r (by simp)
      have pass := sizes_ok t mode (scan t mode fuel) r.1 used gas d r.2 6
        pos le mono (Nat.lt_of_not_ge small) h
      obtain ⟨done,child⟩ := step_ok t mode (scan t mode fuel) r.1 used gas d r.2
        (info t r) nd (clearMask r (by simp)) hd.1 pass
      cases rs with
      | nil =>
        have := done hd.2
        simp only [payments,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul]
        omega
      | cons a xs =>
        obtain ⟨i,hi,e⟩ := hv.2.2 [] r a xs rfl
        have node := child i hi
        rw [e] at node
        have clean : ∀ b ∈ a::xs, (used ||| (info t r).mask) &&& (info t b).mask = 0 := by
          intro b hb
          rw [Nat.and_or_distrib_right,clearMask b (.tail _ hb),
            (List.pairwise_cons.mp hv.2.1).1 b hb]
          rfl
        have next := ih _ _ _ a xs node (tailValid hv) hd.2 clean
          (fun l z eq => later (a::l) z (by simp [eq]))
        omega

theorem driftZero (rs : List Row) : drift 0 0 rs := by
  induction rs <;> simp_all [drift,allow,finish,height]

theorem genericSuffixes (t : Table) (fuel : Nat)
    (ok : ∀ v, v < 5040 → scan t 0 fuel v 0 0 0 = true)
    (rs : List Row) (hv : valid t rs) : suffixes t rs := by
  induction rs with
  | nil =>
    intro l z eq
    have : z = [] := by
      cases l with
      | nil => exact eq.symm
      | cons a xs => cases eq
    simp [this,bounded,payments]
  | cons r rs ih =>
    have later := ih (tailValid hv)
    intro l z eq
    cases l with
    | nil =>
      simp only [List.nil_append] at eq
      subst z
      have := arm t 0 fuel 0 0 0 r rs (ok _ (hv.1 r (by simp)).1)
        hv (driftZero _) (by simp) later
      simpa only [bounded,Nat.zero_add] using this
    | cons a l =>
      exact later l z (List.cons.inj eq).2

theorem generic (t : Table) (fuel : Nat)
    (ok : ∀ v, v < 5040 → scan t 0 fuel v 0 0 0 = true)
    (rs : List Row) (hv : valid t rs) : payments t rs ≤ rs.length*t.unit+t.m :=
  genericSuffixes t fuel ok rs hv [] rs rfl
end Fast
