import PairEngine
import SevenPlus.SlabProof
import SevenPlus.DFS
import SevenPlus.RowInfo
import DuetRoutes

section

namespace Seven.PositiveBridge.PairPay
open WholeGate

def count (a : Nat) (key : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (a.testBit (key v)).toNat + count a key (Index.turn v) k

theorem count_le (a c v k) : count a c v k ≤ k := by
  induction k generalizing v with
  | zero => simp [count]
  | succ k ih =>
    rw [count];have := ih (Index.turn v)
    cases a.testBit (c v) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem exactCharge (d : Code) (a b i : Nat) :
    takeCharge (charges d a b) (price d a b) i = price d a b i := by
  simp [takeCharge,charges]

theorem rowPay (d : Code) (a b v k : Nat) (c : Nat → Nat) :
    sumCharge (charges d a b) (price d a b) (row c v k) =
    (Fast.reference c d.p v k).pay*64+count a c v k*8+count b c v k := by
  induction k generalizing v with
  | zero => simp [row,sumCharge,Fast.reference,count]
  | succ k ih =>
    rw [row,sumCharge,ih,exactCharge,price,Fast.reference,count,count]
    dsimp only
    omega

theorem graph_eq (back : Bool) : graph back = Sole.grid 7 (route back) := by cases back <;> simp [graph,forwards,backwards]

theorem extract (d : Code) (a b v k : Nat) (c : Nat → Nat) (h : k ≤ 6) :
    let w := sumCharge (charges d a b) (price d a b) (row c v k)
    w/64 = (Fast.reference c d.p v k).pay ∧ w/8%8 = count a c v k ∧ w%8 = count b c v k := by
  rw [rowPay];have := count_le a c v k;have := count_le b c v k
  dsimp only
  omega
end Seven.PositiveBridge.PairPay

end

section

namespace Seven.PositiveBridge.PairPay
open Fast

def used (a : Nat) (key : Nat → Nat) (rs : List Row) :=
  (rs.map (fun r => count a key r.1 r.2)).sum

@[simp] theorem used_cons (a key r rs) :
    used a key (r::rs) = count a key r.1 r.2 + used a key rs := by simp [used]

theorem marked (a key v k) :
    let row := reference key (flag a) v k
    (0 < count a key v k → row.mask.testBit 720 = true) ∧
    (row.distinct = true → count a key v k ≤ 1) := by
  induction k generalizing v with
  | zero => simp [reference,count]
  | succ k ih =>
    have h := ih (Index.turn v)
    simp only [count,reference]
    by_cases hit : a.testBit (key v) = true
    · have t : tag (flag a) (key v) = 720 := by simp [tag,flag,hit]
      simp only [t,hit,Bool.toNat_true]
      refine ⟨fun _ => by simp [Nat.testBit_or],?_⟩
      intro nd
      have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp nd).1
      have z := congrArg (fun i : Nat => i.testBit 720) e
      by_cases p : 0 < count a key (Index.turn v) k
      · simp [Nat.testBit_and,h.1 p] at z
      · omega
    · simp only [Bool.eq_false_iff.mpr hit,Bool.toNat_false,Nat.zero_add]
      exact ⟨fun p => by simp [Nat.testBit_or,h.1 p],
        fun nd => h.2 (Bool.and_eq_true_iff.mp nd).2⟩

theorem unused (a key rs) (fresh : ∀ r ∈ rs, (reference key (flag a) r.1 r.2).mask.testBit 720 ≠ true) :
    used a key rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := (marked a key r.1 r.2).1
    have n := fresh r (.head _)
    rw [used_cons,ih (fun v m => fresh v (.tail _ m))]
    by_cases p : 0 < count a key r.1 r.2
    · exact (n (h p)).elim
    · omega

theorem used_once (h : valid (table u m key (flag a)) rs) : used a key rs ≤ 1 := by
  induction rs with
  | nil => simp [used]
  | cons r rs ih =>
    have t := ih (tailValid h)
    have z := marked a key r.1 r.2
    have small := z.2 (h.1 r (.head _)).2.2.2.1
    rw [used_cons]
    by_cases pos : 0 < count a key r.1 r.2
    · rw [unused]
      · omega
      intro s mem eq
      have e := (List.pairwise_cons.mp h.2.1).1 s mem
      have x := congrArg (fun n : Nat => n.testBit 720) e
      simp [Nat.testBit_and,info,table,eq,z.1 pos] at x
    · omega
end Seven.PositiveBridge.PairPay

end

section

namespace Seven.PositiveBridge.PairPay
open WholeGate Fast
abbrev plain (rev : Bool) := table 0 0 (index rev) (fun _ => 1)
abbrev paid (d : Code) (rev : Bool) := table d.unit d.cap (index rev) d.p

def go (d : Code) (a b : Nat) (rev : Bool) :=
  run (graph rev) (charges d a b) (price d a b) d.unit d.cap

theorem next (d : Code) (a b : Nat) (rev : Bool) (n k v seen x y gas : Nat)
    (le : k < 6) (hi : d.unit < gas + (info (paid d rev) (v,k+1)).pay)
    (ok : go d a b rev (n+1) (k+1) v (Slab.pack seen) x y gas = true) :
    let xa := x+count a (index rev) v (k+1)
    let yb := y+count b (index rev) v (k+1)
    let r := info (plain rev) (v,k+1)
    let z := gas+(info (paid d rev) (v,k+1)).pay-d.unit
    go d a b rev n k v (Slab.pack seen) x y gas = true ∧
    (xa ≤ 1 → yb ≤ 1 → seen &&& r.mask = 0 → z ≤ d.cap ∧
     ∀ i, i < 5 → go d a b rev n 6 (Index.next r.last i)
       (Slab.pack (seen ||| r.mask)) xa yb z = true) := by
  unfold go at ok
  rw [run] at ok
  split at ok <;> rename_i valid <;> try contradiction
  split at ok <;> rename_i col <;> try contradiction
  have e : (graph rev)[v][k+1] = route rev v (k+1) := by simp [graph_eq,Sole.grid]
  obtain ⟨hp,ha,hb⟩ := extract d a b v (k+1) (index rev) (by omega)
  simp only [e,route,hp,ha,hb] at ok
  change d.unit < gas+(reference (index rev) d.p v (k+1)).pay at hi
  rw [ite_eq_right (by omega : ¬gas+(reference (index rev) d.p v (k+1)).pay ≤ d.unit),
    Bool.and_eq_true] at ok
  refine ⟨ok.2,?_⟩
  intro lh rh clear
  have here := ok.1
  change seen &&& (reference (index rev) (fun _ => 1) v (k+1)).mask = 0 at clear
  simp only [Slab.overlap_false clear,Slab.join_ok,Bool.or_false] at here
  split at here <;> rename_i bad
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at bad
    omega
  split at here <;> rename_i expensive
  · contradiction
  refine ⟨Nat.le_of_not_gt expensive,?_⟩
  apply Fast.all5_ok
  exact here
end Seven.PositiveBridge.PairPay

end

section

namespace Seven.PositiveBridge.PairPay
open Fast WholeGate

theorem arm (d : Code) (a b : Nat) (rev : Bool) (n k seen x y gas : Nat)
    (r : Row) (rs : List Row)
    (ok : go d a b rev n k r.1 (Slab.pack seen) x y gas = true)
    (lo : r.2 ≤ k) (hi : k ≤ 6) (v : valid (plain rev) (r::rs))
    (j : x+used a (index rev) (r::rs) ≤ 1)
    (i : y+used b (index rev) (r::rs) ≤ 1)
    (clear : ∀ s ∈ r::rs, seen &&& (info (plain rev) s).mask = 0)
    (later : suffixes (paid d rev) rs) :
    gas + payments (paid d rev) (r::rs) ≤ (r::rs).length*d.unit+d.cap := by
  induction n generalizing k seen x y gas r rs with
  | zero => cases ok
  | succ n ih =>
    have pos := (v.1 r (.head _)).2.1
    cases k with
    | zero => omega
    | succ k =>
      by_cases low : gas+(info (paid d rev) r).pay ≤ d.unit
      · have z := later [] rs rfl
        change payments (paid d rev) rs ≤ rs.length*d.unit+d.cap at z
        rw [payments_cons,List.length_cons,Nat.succ_mul]
        omega
      have large : d.unit < gas+(info (paid d rev) (r.1,k+1)).pay := by
        have c := Dense.Encoding.monotone (index rev) d.p r.1 r.2 (k+1) lo
        change (info (paid d rev) r).pay ≤ (info (paid d rev) (r.1,k+1)).pay at c
        omega
      obtain ⟨short,exactK⟩ := next d a b rev n k _ _ _ _ _ (by omega) large ok
      by_cases diff : k+1 ≠ r.2
      · exact ih k _ _ _ _ r rs short (by omega) (by omega) v j i clear later
      have same : k+1 = r.2 := by omega
      rw [same] at exactK
      rw [show (r.1,r.2)=r from rfl] at exactK
      rw [used_cons] at j i
      obtain ⟨cap,more⟩ := exactK (by omega) (by omega) (clear r (.head _))
      rw [payments_cons,List.length_cons,Nat.succ_mul]
      cases rs with
      | nil =>
        simp only [payments,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul]
        omega
      | cons t ts =>
        obtain ⟨w,lt,e⟩ := v.2.2 [] r t ts rfl
        change Index.next _ _ = t.1 at e
        have sub := more w lt
        rw [e] at sub
        have vv := tailValid v
        have distinct : ∀ s ∈ t::ts, (seen ||| (info (plain rev) r).mask) &&&
            (info (plain rev) s).mask = 0 := by
          intro s m
          rw [Nat.and_or_distrib_right,clear s (.tail _ m),
            (List.pairwise_cons.mp v.2.1).1 s m]
          rfl
        have bound := ih 6 _ _ _ _ t ts sub (vv.1 t (.head _)).2.2.1 (by omega)
          vv (by omega) (by omega) distinct (fun l z eq => later (t::l) z (by simp [eq]))
        omega

theorem ordinary (d : Code) (a b : Nat)
    (ok : ∀ v, v < 5040 → go d a b false 721 6 v (Slab.pack 0) 0 0 0 = true)
    (rs : List Row) (v : valid (plain false) rs)
    (j : used a (index false) rs ≤ 1) (i : used b (index false) rs ≤ 1) :
    suffixes (paid d false) rs := by
  induction rs with
  | nil =>
    intro l z e
    have : z = [] := (List.append_eq_nil_iff.mp e.symm).2
    simp [this,bounded,payments]
  | cons r rs ih =>
    have ja := j; have ia := i
    rw [used_cons] at ja ia
    have rest := ih (tailValid v) (by omega) (by omega)
    intro l z e
    cases l with
    | nil =>
      simp only [List.nil_append] at e
      subst z
      have sz := v.1 r (.head _)
      have h := arm d a b false 721 6 0 0 0 0 r rs (ok _ sz.1) sz.2.2.1 (by omega)
        v (by omega) (by omega) (by simp) rest
      rw [Nat.zero_add] at h
      exact h
    | cons x xs => exact rest xs z (List.cons.inj e).2
end Seven.PositiveBridge.PairPay

end

section

namespace Seven.PositiveBridge.PairPay
open ClassTree Prefix Dense Cuts.Early.Interval

def ids (rev : Bool) (rs : List Row) :=
  (if rev then back rs else rs).map liftRow

def Record (mask : Nat) (q : List V) := ∀ i, mask.testBit (Index.cId i) = true ↔ hits cls q i

theorem validPlain (v : Valid rs) (rev : Bool) : Fast.valid (plain rev) (ids rev rs) := by
  have one : atMostOne cls [] (states rs) := by simp [atMostOne,hits]
  have zero : ∀ i, Dense.price (fun _ => 1) i = 0 → hits cls [] i := by simp [Dense.price]
  cases rev
  · exact liftValidF 0 0 _ _ _ v one zero
  · exact liftValidB 0 0 _ _ _ v one zero

theorem single (v : Valid rs) (rev : Bool) (f : Record mask q)
    (one : atMostOne cls q (states rs)) : used mask (index rev) (ids rev rs) ≤ 1 := by
  have zero : ∀ i, Dense.price (flag mask) i = 0 → hits cls q i := by
    intro i e; apply (f _).mp
    simpa [Dense.price,flag] using e
  apply used_once (u:=0) (m:=0)
  cases rev
  · exact liftValidF _ _ _ _ _ v one zero
  · exact liftValidB _ _ _ _ _ v one zero

theorem untouched (v : Valid rs) (rev : Bool) (f : Record mask q)
    (no : ∀ i, hits cls (states rs) i → ¬ hits cls q i) : used mask (index rev) (ids rev rs) = 0 := by
  have zero : ∀ i, hits cls (states rs) i → Dense.price (flag mask) i ≠ 0 := by
    intro i h
    simp [Dense.price,flag,f i,no i h]
  have clean : ∀ r ∈ ids rev rs, Fast.bit 720 &&&
      (Fast.reference (index rev) (flag mask) r.1 r.2).mask = 0 := by
    cases rev
    · exact armFreshF 0 0 _ _ v.sizes zero
    · exact armFreshB 0 0 _ _ v.sizes zero
  apply unused
  intro r h e
  have := congrArg (fun i : Nat => i.testBit 720) (clean r h)
  simp [Nat.testBit_and,e] at this

@[simp] theorem length (rev rs) : (ids rev rs).length = rs.length := by cases rev <;> simp [ids]

theorem payment (d : Triple) (rev : Bool) (v : Valid rs) :
    (Fast.payments (paid d.c rev) (ids rev rs) : Int) = Payment.value d.price (states rs) := by
  cases rev
  · exact paymentsF _ _ _ _ v.sizes
  · exact paymentsB _ _ _ _ v.sizes

theorem basic (d : Triple) (ok : check d = true) (fixed : trial.fixed j) (desc : Describes d.g mid)
    (v : Valid rs) (one : atMostOne cls j (states rs)) (two : atMostOne cls (states mid) (states rs)) :
    surplus d.price d.unit rs ≤ d.limit := by
  have ord := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have h := ordinary d.c trial.mask d.g.mask
    (fun i hi => by
      unfold go
      rw [show graph false = forwards by simp [graph]]
      exact List.all_eq_true.mp ord i (List.mem_range.mpr hi))
    _ (validPlain v false) (single v false fixed one) (single v false desc.mask two) [] _ rfl
  change Fast.payments (paid d.c false) (ids false rs) ≤ (ids false rs).length*d.unit+d.limit at h
  rw [length] at h
  unfold surplus
  rw [←payment d false v,Int.mul_comm,←Int.natCast_mul]
  omega

theorem stringOK (d : Triple) (ok : check d = true) (fixed : trial.fixed j) (desc : Describes d.g mid)
    (good : Cuts.good v) (one : atMostOne cls j v) (two : atMostOne cls (states mid) v) :
    Payment.value d.price v ≤ d.unit * Cuts.charge v := by
  have cap : d.limit ≤ d.unit := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨rs,eq,val,n⟩ := packGood good
  rw [←eq] at one two
  have h := basic d ok fixed desc val one two
  unfold surplus at h
  rw [eq] at h
  rw [Cuts.charge,n,Int.mul_add,Int.mul_one]
  omega

end Seven.PositiveBridge.PairPay

end
