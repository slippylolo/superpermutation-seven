import SevenPlus.DFS
namespace Seven.PositiveBridge.Walk
open Fast
abbrev Path := List Row
def sum (t : Table) (xs : Path) : Int :=
  (payments t xs : Int) - (t.unit:Int)*xs.length

theorem append (t : Table) (a b : Path) : sum t (a++b) = sum t a + sum t b := by
  simp only [sum,payments,List.map_append,List.sum_append,List.length_append,Int.natCast_add,Int.mul_add]
  omega

structure Wanted (t : Table) (xs : Path) : Prop where
  goal : (t.unit:Int) < sum t xs
  high : ∀ a b, xs = a++b → a ≠ [] → 0 < sum t a
  early : ∀ a b, xs = a++b → b ≠ [] → sum t a ≤ t.unit
  late : ∀ a b, xs = a++b → a ≠ [] → sum t b ≤ t.unit

abbrev Search := Nat → Nat → Int → Int → Path → Bool

def step (t : Table) (offer : Path → Bool) (more : Search)
    (v k mask : Nat) (s low : Int) (acc : Path) (i : Info) :=
  if !i.distinct || mask &&& i.mask != 0 then true else
    let y := s + i.pay - t.unit
    let rows := (v,k)::acc
    if y > (t.unit:Int) then
      if !acc.isEmpty && decide (y-low > (t.unit:Int)) then true else offer rows.reverse
    else all5 (fun j => more (t.next i.last j) (mask ||| i.mask) y
                         (if acc.isEmpty then y else min y low) rows)

def widths (t : Table) (offer : Path → Bool) (more : Search)
    (v mask : Nat) (s low : Int) (acc : Path) : Nat → Bool
  | 0 => true
  | k+1 =>
    let i := t.get v (k+1)
    if s+i.pay ≤ (t.unit:Int) then true else
      step t offer more v (k+1) mask s low acc i && widths t offer more v mask s low acc k

def walk (t : Table) (offer : Path → Bool) : Nat → Search
  | 0 => fun _ _ _ _ _ => false
  | n+1 => fun v mask s low acc => widths t offer (walk t offer n) v mask s low acc 6

def checkAt (t : Table) (offer : Path → Bool) (fuel start : Nat) :=
  walk t offer fuel start 0 0 0 []

private theorem pick (live : (t.unit:Int) < s+(t.get v k).pay)
    (pos : 0 < k) (le : k ≤ n)
    (mono : ∀ j, k ≤ j → j ≤ n → (t.get v k).pay ≤ (t.get v j).pay)
    (ok : widths t offer more v mask s low acc n = true) :
    step t offer more v k mask s low acc (t.get v k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := mono (n+1) le (by omega)
    have big : ¬ s+(t.get v (n+1)).pay ≤ (t.unit:Int) := by omega
    simp only [widths,ite_eq_right big,Bool.and_eq_true] at ok
    by_cases eq : k=n+1
    · subst k;exact ok.1
    · exact ih (by omega) (fun j l h => mono j l (by omega)) ok.2

private def Bottom (t : Table) (pre : Path) (low : Int) :=
  pre ≠ [] → ∃ a b, pre = a++b ∧ a ≠ [] ∧ sum t a = low

private theorem sound (t : Table) (offer : Path → Bool) (fuel : Nat)
    (pre : Path) (r : Row) (rs : Path) (mask : Nat) (low : Int)
    (ok : walk t offer fuel r.1 mask (sum t pre) low pre.reverse = true)
    (valid : Fast.valid t (r::rs)) (want : Wanted t (pre++r::rs))
    (bot : Bottom t pre low) (free : ∀ a ∈ r::rs, mask &&& (info t a).mask = 0) :
    offer (pre++r::rs) = true := by
  induction fuel generalizing r rs pre mask low with
  | zero => simp [walk] at ok
  | succ n ih =>
    let head := pre++[r]
    have e : pre++r::rs = head++rs := by simp [head]
    have rev : r::pre.reverse = head.reverse := by simp [head]
    have ne : head ≠ [] := by simp [head]
    have inc : sum t pre + (info t r).pay - t.unit = sum t head := by
      rw [show head = pre++[r] from rfl,append]
      simp [sum,payments];omega
    have hi := want.high _ _ e ne
    obtain ⟨_,pos,le,distinct,mono⟩ := valid.1 r (by simp)
    have live : (t.unit:Int) < sum t pre + (info t r).pay := by omega
    have go := pick live pos le mono ok
    change step t offer (walk t offer n) r.1 r.2 mask (sum t pre) low pre.reverse (info t r) = true at go
    simp only [step,distinct,free r (by simp),Bool.not_true,bne_self_eq_false,
      Bool.false_or,Bool.false_eq_true,ite_false,inc,rev] at go
    rw [e] at want ⊢
    cases rs with
    | nil =>
      rw [List.append_nil] at want ⊢
      rw [ite_eq_left want.goal] at go
      have small : (!pre.reverse.isEmpty && decide (sum t head-low > (t.unit:Int))) = false := by
        by_cases empty : pre = []
        · simp [empty]
        · obtain ⟨a,b,k,nz,bottom⟩ := bot empty
          have split : head = a++(b++[r]) := by simp [head,k,List.append_assoc]
          have hi := want.late _ _ split nz
          have eq := append t a (b++[r])
          rw [←split,bottom] at eq
          have : ¬ sum t head-low > (t.unit:Int) := by omega
          simp [this]
      simpa only [small,Bool.false_eq_true,ite_false,List.reverse_reverse] using go
    | cons x xs =>
      have lim := want.early head (x::xs) rfl (by simp)
      rw [ite_eq_right (show ¬ sum t head > (t.unit:Int) by omega)] at go
      obtain ⟨j,hj,join⟩ := valid.2.2 [] r x xs rfl
      have call := Fast.all5_ok go j hj
      rw [join] at call
      apply ih head x xs _ _ call (tailValid valid) want
      · intro _
        by_cases empty : pre = []
        · simp only [empty,List.reverse_nil,List.isEmpty_nil,ite_true]
          exact ⟨head,[],by simp,ne,rfl⟩
        · obtain ⟨a,b,k,nz,eq⟩ := bot empty
          have no : pre.reverse.isEmpty = false := by simp [empty]
          rw [no,ite_eq_right (by decide : false ≠ true)]
          by_cases hit : sum t head ≤ low
          · exact ⟨head,[],by simp,ne,by omega⟩
          · exact ⟨a,b++[r],by simp [head,k,List.append_assoc],nz,by omega⟩
      · intro a h
        rw [Nat.and_or_distrib_right,free _ (.tail _ h),(List.pairwise_cons.mp valid.2.1).1 _ h];rfl

theorem at_ok (ok : checkAt t offer n r.1 = true) (valid : Fast.valid t (r::rs))
    (want : Wanted t (r::rs)) : offer (r::rs) = true := by
  apply sound t offer n [] r rs 0 0 _ valid want (by simp [Bottom]) (by simp)
  simpa [sum,payments,checkAt] using ok
end Seven.PositiveBridge.Walk
