import DuetCode

namespace Seven.PositiveBridge.LinePay
open ClassTree Prefix Dense WholeGate

def line (i : Nat) := (List.range 6).map (fun j => Index.cls (6*i+j))
def lines := (List.range 840).map line

def many (mask : Nat) (xs : List Nat) :=
  decide (1 < (xs.filter (mask.testBit ·)).length)

def fits (d : Triple) (xs : List Nat) :=
  let t := Payment.sum (fun i => (d.c.p i:Int)) xs - d.unit
  decide (t ≤ 0) || xs.all (fun i => decide (t ≤ d.c.p i)) ||
    many trial.mask xs || many d.g.mask xs

def check (d : Triple) := lines.all (fits d)

theorem pure (w : List V) (sp : simple cls w) (six : w.length = 6)
    (cost : cycleCost w = 1) :
    ∃ l ∈ lines, ((w.map cls).map Index.cId).Perm l := by
  obtain ⟨i,hi,block⟩ := pureBlock encoding w sp six cost
  obtain ⟨x,hx⟩ := Index.vId_surj (6*i) (by omega)
  have perm := blockPerm encoding Index.vId_inj w sp six i block x hx
  have eq : (((visits (x,6)).map cls).map Index.cId) = line i := by
    unfold visits line
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j m
    have h := rotateId encoding x i j hx (List.mem_range.mp m)
    change Index.vId (rotate x j) = _ at h
    rw [← Index.cls_eq,h]
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩,eq ▸ (perm.map cls).map Index.cId⟩

theorem few {xs : List Nat} (nd : xs.Nodup) (uniq : ∀ a ∈ xs, ∀ b ∈ xs, a=b) :
    xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have e := uniq a (by simp) b (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [e]))

theorem only (sp : simple cls w) (perm : ((w.map cls).map Index.cId).Perm xs)
    (fixed : ∀ i, mask.testBit (Index.cId i) = true ↔ hits cls a i)
    (one : atMostOne cls a w) : many mask xs = false := by
  have nd : xs.Nodup := perm.nodup (List.pairwise_map.mpr
    (sp.imp (fun ne eq => ne (Index.cId_inj eq))))
  have ok : (xs.filter (mask.testBit ·)).length ≤ 1 := by
    apply few (List.Pairwise.filter _ nd)
    intro i hi k hk
    obtain ⟨hi,ti⟩ := List.mem_filter.mp hi
    obtain ⟨hk,tk⟩ := List.mem_filter.mp hk
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hi)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hk)
    exact congrArg Index.cId (one _ _ ((fixed _).mp ti) hc ((fixed _).mp tk) he)
  simp [many,ok]

private theorem least (p : K → Nat) (xs : List K) (ne : xs ≠ [])
    (bound : ∀ k ∈ xs, t ≤ (p k : Int)) : t ≤ (Payment.least p xs : Int) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    have h := bound y (List.mem_cons_self ..)
    cases ys with
    | nil => exact h
    | cons z zs =>
      have l := ih (by simp) (fun b hb => bound b (.tail _ hb))
      change t ≤ (min (p y) (Payment.least p (z::zs)) : Nat)
      omega

theorem lineOK (d : Triple) (test : check d = true) (fixed : trial.fixed j)
    (desc : Describes d.g mid) (w : List V) (sp : simple cls w) (six : w.length=6)
    (cost : cycleCost w=1) (one : atMostOne cls j w)
    (two : atMostOne cls (states mid) w) : Payment.newValue d.price w ≤ d.unit := by
  obtain ⟨ls,mem,perm⟩ := pure w sp six cost
  have ok := List.all_eq_true.mp test _ mem
  have v : Payment.sum (fun i => (d.c.p i:Int)) ls = Payment.value d.price w := by
    rw [← Payment.permSum _ perm]
    simp only [Payment.sum,List.map_map,Function.comp_def,Payment.value,Payment.weight,
      Triple.price,Dense.price]
  simp only [fits,v,only sp perm fixed one,only sp perm desc.mask two,
    Bool.or_false,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  unfold Payment.newValue
  rcases ok with low|upper
  · omega
  have hi := least d.price (w.map cls) (by intro e;have q:=congrArg List.length e;simp [six] at q)
    (fun k hm => upper _ (perm.mem_iff.mp (List.mem_map.mpr ⟨k,hm,rfl⟩)))
  omega
end Seven.PositiveBridge.LinePay
