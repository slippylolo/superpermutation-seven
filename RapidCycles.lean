import SevenPlus.MicroCycleGate

namespace Seven.RapidCycles
open MicroGate WholeGate Micro

abbrev Digits := Vector Nat 23
def digits (m : Nat) : Digits :=
  .ofFn fun j => (m >>> (32*j.val)) % 4294967296

@[inline] def digit (d : @& Digits) (i : Fin 720) :=
  (d[i.val / 32]'(by have := i.isLt; omega)).testBit (i.val % 32)

theorem digit_eq (m : Nat) (i : Fin 720) : digit (digits m) i = m.testBit i := by
  simp only [digit,digits,Vector.getElem_ofFn]
  rw [show 4294967296 = 2^32 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [show i.val%32<32 by omega,decide_true,Bool.true_and,show 32*(i.val/32)+i.val%32=i.val by omega]

def flags (m : Nat) : Array Bool :=
  let d := digits m
  Array.ofFn fun i : Fin 720 => digit d i
@[inline] def flag (a : Array Bool) (i : Nat) : Bool := a[i]?.getD false

theorem lookup (m i : Nat) : flag (flags m) i = (decide (i<720) && m.testBit i) := by
  by_cases h : i<720 <;> simp [flags, flag, h, digit_eq]

def twice (a : Array Bool) : List Nat → Bool → Bool
  | [],_ => false
  | i::xs,seen => if flag a i then seen || twice a xs true else twice a xs seen

theorem twice_ok (c : Code) (a : Array Bool) (h : ∀ i, flag a i=true → masked c i=true)
    (xs : List Nat) (b : Bool) (e : twice a xs b = true) :
    (xs.filter (masked c)).length + (if b then 1 else 0) ≥ 2 := by
  induction xs generalizing b with
  | nil => simp [twice] at e
  | cons i xs ih =>
    by_cases t : flag a i = true
    · have u := h i t
      simp only [twice,t,ite_true,Bool.or_eq_true] at e
      rcases e with b|s
      · simp [u,b]
      · have v := ih true s
        simp [u] at *
        omega
    · simp [twice,t] at e
      have v := ih b e
      cases u : masked c i <;> simp [u] <;> omega

def priced (p : Array Nat) (lim : Nat) : List Nat → Nat → Nat → Bool
  | [],total,low => decide (total ≤ lim + low)
  | i::xs,total,low =>
    let v := p[i]?.getD 0
    priced p lim xs (total+v) (min low v)

theorem priced_ok (c : Code) (lim : Nat) (xs : List Nat) (total low : Nat)
    (e : priced c.numbers lim xs total low = true) :
    let s := (total:Int) + Payment.sum (fun i => (c.p i:Int)) xs
    s ≤ (lim:Int)+low ∧ ∀ j ∈ xs, s ≤ (lim:Int)+c.p j := by
  induction xs generalizing total low with
  | nil => simp [priced,Payment.sum] at *; omega
  | cons i xs ih =>
    change priced c.numbers lim xs (total+c.p i) (min low (c.p i)) = true at e
    obtain ⟨bound,rest⟩ := ih _ _ e
    simp only [Payment.sum,List.map_cons,List.sum_cons,Int.natCast_add] at *
    constructor
    · omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · omega
      · have a := rest j m
        omega

@[inline] def pay (c : Code) (e : Entry) : Bool :=
  priced c.numbers ((c.unit+c.excess)*e.1) e.2 0 c.unit

theorem pay_ok (c : Code) (e : Entry) (h : pay c e = true) : supportOK c e = true := by
  have t := (priced_ok c _ _ _ _ h).2
  unfold supportOK
  split
  · apply List.all_eq_true.mpr
    intro i hi
    have a := t i hi
    simp only [Int.natCast_mul,Int.natCast_add] at a
    simp only [decide_eq_true_eq]
    omega
  · rfl

def inspect (c : Code) (es : List Entry) : Bool :=
  let a := flags c.mask
  es.all (fun e => twice a e.2 false || pay c e)

theorem inspect_ok (c : Code) (es : List Entry) (h : inspect c es = true)
    (hit : e ∈ es) : supportOK c e = true := by
  have t := List.all_eq_true.mp h e hit
  simp only [Bool.or_eq_true] at t
  rcases t with b|v
  · have m := twice_ok c _ (by simp [lookup,masked]) _ _ b
    simp at m
    simp [supportOK,show ¬(e.2.filter (masked c)).length ≤ 1 by omega]
  · exact pay_ok c e v

structure Id where
  data : UInt16
  lt : data.toNat < 720

@[inline] def Id.val (i : Id) := i.data.toNat
instance : Coe Id Nat := ⟨Id.val⟩
theorem Id.isLt (i : Id) : i.val < 720 := i.lt
def Id.make (i : Nat) (h : i < 720) : Id :=
  ⟨i.toUInt16,by simp; omega⟩
theorem Id.make_eq (i : Nat) (h : i < 720) : (make i h).val = i := by
  simp [make,val]; omega

inductive Route
  | done
  | bad (xs : List Nat)
  | one (i : Id) (tail : Route)
  | nine (p q r i j k l m n : Id) (tail : Route)
  | six (i j k l m n : Id) (tail : Route)

def Route.ids : Route → List Nat
  | .done => []
  | .bad xs => xs
  | .one i t => i.val::t.ids
  | .nine p q r i j k l m n t => p.val::q.val::r.val::i.val::j.val::k.val::l.val::m.val::n.val::t.ids
  | .six i j k l m n t => i.val::j.val::k.val::l.val::m.val::n.val::t.ids

def Route.pre (i : Nat) (t : Route) :=
  if h : i < 720 then
    match t with
    | .one q (.one r (.six a b c d e f tail)) =>
      Route.nine (Id.make i h) q r a b c d e f tail
    | .one j (.one k (.one l (.one m (.one n tail)))) =>
      Route.six (Id.make i h) j k l m n tail
    | _ => .one (Id.make i h) t
  else .bad (i::t.ids)

theorem Route.pre_eq (i : Nat) (t : Route) : (t.pre i).ids = i::t.ids := by
  unfold pre
  split
  · split <;> simp [ids,Id.make_eq]
  · rfl

def route : List Nat → Route
  | [] => .done
  | i::xs => (route xs).pre i

theorem route_eq (xs : List Nat) : (route xs).ids = xs := by
  induction xs <;> simp_all [route,Route.pre_eq,Route.ids]

abbrev Grid := Vector UInt32 720
def table (c : Code) (a : Array Bool) : Grid := .ofFn fun i =>
  let x := (c.p i).toUInt32
  if flag a i then x+268435456 else x

def grid (c : Code) := table c (flags c.mask)

def small (c : Code) := c.numbers.all (fun v => decide (v ≤ 1048576))
theorem small_p (s : small c = true) (i : Nat) : c.p i ≤ 1048576 := by
  by_cases h : i<c.numbers.size
  · simpa [Code.p,h] using Array.all_eq_true.mp s i h
  · simp [Code.p,h]

theorem grid_eq (s : small c = true) (i : Id) :
    ((grid c)[i.val]'i.isLt).toNat = c.p i + if masked c i then 268435456 else 0 := by
  have a := small_p s i.val
  have matchFlag : flag (flags c.mask) i = masked c i := lookup c.mask i
  by_cases h : masked c i=true <;> simp [grid,table,matchFlag,h,UInt32.toNat_add] <;> omega

@[inline] def least (x y : UInt32) := if x ≤ y then x else y
theorem least_eq (x y : UInt32) : (least x y).toNat = min x.toNat y.toNat := by
  simp [least,UInt32.le_iff_toNat_le]; split <;> omega

@[inline] def step (v : @& Grid) (i : Id) (z w : UInt32) (f : UInt32 → UInt32 → Bool) :=
  let x := v[i.val]'i.isLt
  f (z+x) (least w (x % 268435456))

def scan (allow : Bool) (v : @& Grid) (lim : UInt32) (r : @& Route) (z w : UInt32) : Bool :=
  if 536870912 ≤ z then true else
  match r with
  | .bad _ => false
  | .done => allow && decide (z % 268435456 ≤ lim+w)
  | .one i t => step v i z w (fun a b => scan allow v lim t a b)
  | .nine p q r i j k l m n t =>
    step v p z w fun a b =>
    step v q a b fun a b =>
    step v r a b fun a b =>
    step v i a b fun a b =>
    step v j a b fun a b =>
    step v k a b fun a b =>
    step v l a b fun a b =>
    step v m a b fun a b =>
    step v n a b fun a b => scan allow v lim t a b
  | .six i j k l m n t =>
    step v i z w fun a b =>
    step v j a b fun a b =>
    step v k a b fun a b =>
    step v l a b fun a b =>
    step v m a b fun a b =>
    step v n a b fun a b => scan allow v lim t a b

def Sound (allow : Bool) (c : Code) (lim : Nat) (xs : List Nat) (f : UInt32 → UInt32 → Bool) :=
  ∀ z w, z.toNat % 268435456 + xs.length * 1048576 < 268435456 →
    f z w = true →
    2 ≤ z.toNat / 268435456 + (xs.filter (masked c)).length ∨
      allow=true ∧ priced c.numbers lim xs (z.toNat % 268435456) w.toNat = true

theorem step_sound (s : small c = true) (i : Id) (h : Sound allow c lim xs f) :
    Sound allow c lim (i.val::xs) (fun z w => step (grid c) i z w f) := by
  intro z w room ok
  by_cases many : 536870912 ≤ z.toNat
  · left; omega
  let x := (grid c)[i.val]'i.isLt
  have b := small_p s i.val
  have val := grid_eq s i
  change x.toNat = _ at val
  simp only [List.length_cons] at room
  have add := UInt32.toNat_add z x
  have t : (z+x).toNat % 268435456 = z.toNat % 268435456 + c.p i := by
    split at val <;> omega
  have v : (x % 268435456).toNat = c.p i := by
    simp [UInt32.toNat_mod]
    split at val <;> omega
  obtain u|pay := h (z+x) (least w (x%268435456)) (by omega) ok
  · left
    cases e : masked c i.val <;> simp [e] at val ⊢ <;> omega
  · right
    rw [t,least_eq,v] at pay
    exact pay

theorem scan_sound (s : small c = true) (r : Route) :
    Sound allow c lim r.ids (scan allow (grid c) lim.toUInt32 r) := by
  induction r <;> intro z w room ok <;>
    by_cases high : 536870912 ≤ z
  all_goals try { left; simp [UInt32.le_iff_toNat_le] at high; omega }
  all_goals rw [scan,ite_eq_right high] at ok
  ·
    right
    simp only [Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le] at ok
    refine ⟨ok.1,?_⟩
    simp [Route.ids,priced]
    simp [UInt32.toNat_mod,UInt32.toNat_add] at ok
    omega
  · contradiction
  · rename_i i t ih
    exact step_sound s i ih z w room ok
  · rename_i p q r i j k l m n t ih
    exact step_sound s p (step_sound s q (step_sound s r
      (step_sound s i (step_sound s j (step_sound s k (step_sound s l
      (step_sound s m (step_sound s n ih)))))))) z w room ok
  · rename_i i j k l m n t ih
    exact step_sound s i (step_sound s j (step_sound s k (step_sound s l
      (step_sound s m (step_sound s n ih))))) z w room ok

structure Row where
  cost : UInt32
  path : Route
  short : Bool
  safe : short = true → path.ids.length < 256

def wrap (e : Entry) : Row :=
  ⟨e.1.toUInt32,route e.2,decide (e.2.length < 256),by simp [route_eq]⟩
def book := (supports.map wrap).toArray
theorem markBook (he : e ∈ supports) : wrap e ∈ book :=
  List.mem_toArray.mpr (List.mem_map.mpr ⟨_,he,rfl⟩)
theorem mul_cost (u j:Nat): u.toUInt32*j.toUInt32 = (u*j).toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_mul,Nat.mul_mod]

@[inline] def check (allow : Bool) (v : @& Grid) (u : UInt32) (e : @& Row) : Bool :=
  e.short && scan allow v (u*e.cost) e.path 0 1048576

theorem check_sound (s : small c = true) (e : Entry)
    (ok : check allow (grid c) (c.unit+c.excess).toUInt32 (wrap e) = true) :
    2 ≤ (e.2.filter (masked c)).length ∨ (allow=true ∧ supportOK c e = true) := by
  simp only [check,wrap,mul_cost,Bool.and_eq_true,decide_eq_true_eq] at ok
  have r := scan_sound s (route e.2) 0 1048576 (by simp [route_eq]; omega) ok.2
  simp [route_eq] at r
  rcases r with h|⟨a,h⟩
  · exact Or.inl h
  refine Or.inr ⟨a,?_⟩
  have t := (priced_ok c _ _ _ _ h).2
  unfold supportOK
  split
  · apply List.all_eq_true.mpr
    intro i hi
    have b := t i hi
    simp only [Int.natCast_mul,Int.natCast_add] at b
    simp only [decide_eq_true_eq]
    omega
  · rfl

def examine (c : Code) (rs : Array Row) (a : Array Bool) :=
  if !small c then inspect c supports else
  let g := table c a
  let u := (c.unit+c.excess).toUInt32
  rs.all (check true g u)

theorem packed_ok (ok : examine c rs (flags c.mask) = true) (mem : wrap e ∈ rs) (he : e ∈ supports) :
    supportOK c e = true := by
  cases b : small c
  · exact inspect_ok c _ (by simpa [examine,b] using ok) he
  simp only [examine,b,Bool.not_true,Bool.false_eq_true,ite_false,Array.all_eq_true_iff_forall_mem] at ok
  obtain h|h := check_sound b _ (ok _ mem)
  · simp [supportOK,show ¬(e.2.filter (masked c)).length ≤ 1 by omega]
  · exact h.2

def validFlags (c : Code) (a : Array Bool) := examine c book a
def valid (c : Code) := validFlags c (flags c.mask)

theorem valid_ok (c : Code) (h : valid c = true) : cycleCheck c = true :=
  List.all_eq_true.mpr (fun _ hit => packed_ok h (markBook hit) hit)

def emptyCard (m : Nat) : Code := ⟨0,0,0,m,false,false,0,0,0,#[]⟩

structure Slice where
  base : Nat
  rows : Array Row
  kept : ∀ e ∈ supports,
    2 ≤ (e.2.filter (masked (emptyCard base))).length ∨ wrap e ∈ rows

def build (base : Nat) : Slice :=
  let a := grid (emptyCard base)
  ⟨base,book.filter (fun e => !check false a 0 e),by
    intro e he
    cases ex : check false a 0 (wrap e)
    · exact Or.inr (Array.mem_filter.mpr ⟨markBook he,by simp [ex]⟩)
    · obtain ok|ok := check_sound (c:=emptyCard base) (by simp [small,emptyCard]) e ex
      · exact Or.inl ok
      · cases ok.1⟩

def cachedFlags (s : Slice) (c : Code) (a : Array Bool) : Bool :=
  (s.base &&& c.mask == s.base) && examine c s.rows a

def cached (s : Slice) (c : Code) := cachedFlags s c (flags c.mask)

theorem cached_ok (s : Slice) (c : Code) (h : cached s c = true) : cycleCheck c = true := by
  simp only [cached,cachedFlags,Bool.and_eq_true,beq_iff_eq] at h
  have sub : ∀ i, masked (emptyCard s.base) i=true → masked c i=true := by
    intro i hi
    simp only [masked,emptyCard,Bool.and_eq_true] at hi
    have t := congrArg (fun n : Nat => n.testBit i) h.1
    simp only [Nat.testBit_and,hi.2,Bool.true_and] at t
    simp [masked,hi.1,t]
  have mono (xs : List Nat) : (xs.filter (masked (emptyCard s.base))).length ≤
      (xs.filter (masked c)).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      cases a : masked (emptyCard s.base) i
      · cases b : masked c i <;> simp [a,b] <;> omega
      · simp [a,sub i a,ih]
  apply List.all_eq_true.mpr
  intro e he
  obtain q|q := s.kept e he
  · have u := mono e.2
    simp [supportOK,show ¬(e.2.filter (masked c)).length ≤ 1 by omega]
  · exact packed_ok h.2 q he

end Seven.RapidCycles
