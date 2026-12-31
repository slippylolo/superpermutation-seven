import OrbitWalk
import OrbitBand
namespace Seven.PositiveBridge.High.Orbit
open Fast
theorem shadow_ok (r : Row) : shadow r=claim r := by
  unfold shadow marks
  rw [Sole.read_eq,Sole.stored_eq]
  rfl

theorem endpoints (p : Path) (z : Row) : Orbit.endpoint z p = High.endpoint z p := by
  induction p generalizing z with
  | nil => rfl
  | cons x p ih =>
    rw [High.endpoint,←ih]
    cases p <;> simp [Orbit.endpoint,List.getLast?_cons]

theorem adjacent (b : Bool) : neighbors b = raw b := by
  cases b <;> simp only [neighbors,Bool.false_eq_true,↓reduceIte,ahead,behind_eq,Sole.read_eq]

theorem clearMap (d : ∀ a∈p, ∀ b∈u, claim a &&& claim b=0) :
    clearOf (reservations p) u := by
  intro b m
  induction p with
  | nil => simp [reservations]
  | cons a p ih =>
    have h := ih (fun z k=>d z (.tail _ k))
    simp only [reservations,List.map_cons,List.foldr_cons,Nat.and_or_distrib_right,
      shadow_ok,d a (.head _) b m,Nat.zero_or]
    exact h

theorem clear (s : Gravity xs) (e : xs=p++u++t) : clearOf (reservations (p++t)) u := by
  apply clearMap
  have pr:=s.survived.apart
  rw [e,List.pairwise_append,List.pairwise_append] at pr
  intro a h b k
  rcases List.mem_append.mp h with h|h
  · exact pr.1.2.2 a h b k
  · rw [Nat.and_comm];exact pr.2.2 b (List.mem_append_right _ k) a h

theorem window_ok (s : Gravity xs) (e : xs=p++u++t) (h : Nat.testBit v (key ex xs)) :
    (window (build ex) false p.length (holes p) t.length (holes t) v).testBit (key ex xs) ∧
    (window (build ex) true t.length (holes t) p.length (holes p) v).testBit (key ex xs) := by
  obtain ⟨a,b,c⟩:=screen s e ex
  simp only [window,Bool.false_eq_true,↓reduceIte,Nat.add_comm t.length,Nat.add_comm (holes t),
    Nat.testBit_and,h,a,b,c,Bool.true_and,and_self]

theorem folded {v : Nat} (f : Nat → Nat → Nat) (t : List Nat)
    (init : v.testBit i) (step : ∀ n∈t, ∀ k : Nat, k.testBit i → (f k n).testBit i) :
    (t.foldl f v).testBit i := by
  induction t generalizing v with
  | nil => exact init
  | cons a t ih => exact ih (step a (.head _) v init) (fun n k=>step n (.tail _ k))

theorem limits_ok (s : Gravity xs) (e : xs=p++u++t) :
    (limits (build ex) p t).testBit (key ex xs) := by
  unfold limits
  apply folded
  · apply folded
    · exact (screen s e _).1
    · intro i mem k bit
      have len : (p.take i).length=i := by have:=List.mem_range.mp mem;simp;omega
      have joint : xs=p.take i++(p.drop i++u++t)++[] := by
        rw [List.append_nil,←List.append_assoc,←List.append_assoc,List.take_append_drop,e]
      simpa [len,show holes []=0 from rfl] using (window_ok s joint bit).1
  · intro i mem k bit
    have len : (t.drop (t.length-i)).length=i := by have:=List.mem_range.mp mem;simp;omega
    have joint : xs=p++(u++t.take (t.length-i))++t.drop (t.length-i) := by simp [e]
    simpa [len] using (window_ok s joint bit).2

theorem notZero (h : Nat.testBit v i) : v≠0 := by rintro rfl;simp at h

def amount (w : Walk) (p : Path) := (p.map w.get).sum
@[simp] theorem amount_join (w : Walk) (p t : Path) :
    amount w (p++t)=amount w p+amount w t := by simp [amount]
@[simp] theorem amount_rev (w : Walk) (p : Path) :
    amount w p.reverse=amount w p := by simp [amount]

structure Terms (w : Walk) (xs p t : Path) : Prop where
  partialPay : ∀ a u b, xs=p++a++u++b++t → w.minPay≤amount w a+amount w b
  allPay : ∀ a b, xs=p++a++b++t → w.fullPay≤amount w a+amount w b ∧ w.finish a b=false

structure Known (w : Walk) (a : Side) (p : Path) : Prop where
  count : a.n=p.length
  depth : a.h=holes p
  total : a.value=amount w a.more
  bottom : ∃ l r, a.more=l++r ∧ a.low=amount w r

theorem knownStep (h : Known w a p) {r : Pick} (dep : r.h=holes q)
    (len : q.length=p.length+1) (pay : r.value=a.value+w.get r.row) :
    Known w (step a r) q := by
  have v : r.value=amount w (r.row::a.more) := by rw [pay,h.total];simp [amount,Int.add_comm]
  refine ⟨by simp [step,h.count,len],dep,v,?_⟩
  change ∃ l z, r.row::a.more=l++z ∧ min a.low r.value=amount w z
  by_cases low : a.low≤r.value
  · obtain ⟨l,z,e,d⟩:=h.bottom
    exact ⟨r.row::l,z,by simp [e],by omega⟩
  · exact ⟨[],r.row::a.more,rfl,by omega⟩
end Seven.PositiveBridge.High.Orbit
