import SevenPlus.Reroot
import SevenPlus.Cycle

namespace Seven.Payment
open ClassTree
variable {α : Type}

def sum (f : α → Int) (xs : List α) : Int := (xs.map f).sum
@[simp] theorem nil (f : α → Int) : sum f [] = 0 := rfl
@[simp] theorem cons (f : α → Int) (a : α) (xs : List α) :
    sum f (a::xs) = f a + sum f xs := by simp [sum]
@[simp] theorem append (f : α → Int) (xs ys : List α) :
    sum f (xs++ys) = sum f xs + sum f ys := by simp [sum, List.sum_append]

theorem permSum (f : α → Int) {xs ys : List α} (perm : xs.Perm ys) :
    sum f xs = sum f ys := by
  induction perm <;> simp_all <;> omega

variable (p : K → Nat)
def weight (a : K) : Int := p a
def value (w : List V) := sum (weight p) (w.map cls)
def full := sum (weight p) catalogue.univ

def least (p : K → Nat) : List K → Nat
  | [] => 0
  | [a] => p a
  | a::b::xs => min (p a) (least p (b::xs))

theorem leastBound (xs : List K) (a : K) (h : a ∈ xs) : least p xs ≤ p a := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    cases xs with
    | nil => simp_all [least]
    | cons c xs =>
      rcases List.mem_cons.mp h with eq | mem
      · subst b; rw [least]; omega
      · have := ih mem
        rw [least]
        omega

def newValue (w : List V) := value p w - (least p (w.map cls) : Int)

theorem subsetSum (xs ys : List K) (nd : xs.Nodup) (sub : ∀ a ∈ xs, a ∈ ys) :
    sum (weight p) xs ≤ sum (weight p) ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [nil]
    clear sub
    induction ys with
    | nil => simp
    | cons b ys ih => rw [cons, weight]; omega
  | cons a xs ih =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem (sub a (by simp))
    subst ys
    have h := ih (l++r) (List.nodup_cons.mp nd).2 (by
      intro b hb
      have := sub b (by simp [hb])
      have := (List.nodup_cons.mp nd).1
      grind)
    simp only [append, cons] at *
    omega

theorem collect {ws : List (List V)} (ord : Order cls ws) :
    ∃ q tail seen, ws = q::tail ∧ (∀ a, reached cls ws a → a ∈ seen) ∧
      sum (weight p) seen ≤ value p q + sum (newValue p) tail := by
  induction ord with
  | root q => exact ⟨q,[],q.map cls,rfl,by simp [reached,hits],by simp [value]⟩
  | @add ws _ w one ih =>
    obtain ⟨q,tail,seen,eq,all,bound⟩ := ih
    obtain ⟨a,ha⟩ := one
    obtain ⟨hit,mem⟩ := (ha a).mpr rfl
    have h := leastBound p _ a mem
    obtain ⟨l,r,split⟩ := List.append_of_mem mem
    refine ⟨q,tail++[w],seen++l++r,by simp [eq],?_,?_⟩
    · rw [reached_add]
      intro b hb
      have := all a hit
      unfold grow hits at hb
      rw [split] at hb
      grind
    · have val : value p w = sum (weight p) l + (p a : Int) + sum (weight p) r := by
        unfold value
        rw [split, append, cons, weight]
        omega
      simp only [append,cons,nil]
      rw [newValue, val]
      omega

theorem rerootBound (path : List V) (ws : List (List V))
    (tree : attaches cls (hits cls path) ws) (q : List V) (rest : List (List V))
    (perm : (path::ws).Perm (q::rest)) :
    full p ≤ value p q + sum (newValue p) rest ∧
      (∀ w ∈ rest, atMostOne cls q w) := by
  obtain ⟨tail,h,ord,all,one⟩ := reroot cls path ws tree q (perm.mem_iff.mpr (by simp))
  have tp := List.Perm.cons_inv (h.symm.trans perm)
  obtain ⟨q',tail',seen,eq,hc,hb⟩ := collect p ord
  cases eq
  have := subsetSum p catalogue.univ seen catalogue.nodup (fun a _ => hc a (all a))
  rw [permSum _ tp] at hb
  exact ⟨Int.le_trans this hb, fun w hw => one w (tp.mem_iff.mpr hw)⟩

theorem treeCost (path : List V) (ws : List (List V)) :
    cost delta path ws = openCost path + sum cycleCost ws := by
  induction ws with
  | nil => simp [cost,openCost,added,tours]
  | cons w ws ih =>
    simp only [cost,openCost,added,tours,List.map_cons,List.sum_cons,cons,cycleCost] at *
    omega

theorem paySum (f g : α → Int) (U : Int) (ws : List α)
    (test : ∀ w ∈ ws, f w ≤ U*g w) : sum f ws ≤ U*sum g ws := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have := test w (by simp)
    have := ih (fun v hv => test v (by simp [hv]))
    rw [cons,cons,Int.mul_add]
    omega

theorem pathRoot (path : List V) (ws : List (List V))
    (tree : attaches cls (hits cls path) ws) (U ε : Int)
    (test : ∀ w ∈ ws, atMostOne cls path w → newValue p w ≤ (U+ε)*cycleCost w) :
    full p ≤ value p path + (U+ε)*sum cycleCost ws := by
  obtain ⟨bound,one⟩ := rerootBound p path ws tree path ws (.refl _)
  have := paySum (newValue p) cycleCost (U+ε) ws (fun w hw => test w hw (one w hw))
  omega

theorem cycleRoot (path q : List V) (ws rest : List (List V))
    (tree : attaches cls (hits cls path) ws) (perm : ws.Perm (q::rest)) (U ε M : Int)
    (kernel : atMostOne cls q path → newValue p path ≤ U*openCost path + M)
    (test : ∀ w ∈ rest, atMostOne cls q w → newValue p w ≤ (U+ε)*cycleCost w) :
    U*cycleCost q + full p - value p q - M - ε*sum cycleCost rest ≤ U*cost delta path ws := by
  obtain ⟨bound,one⟩ := rerootBound p path ws tree q (path::rest)
    ((perm.cons path).trans (.swap _ _ _))
  have := kernel (one path (by simp))
  have h := paySum (newValue p) cycleCost (U+ε) rest
    (fun w hw => test w hw (one w (by simp [hw])))
  rw [cons] at bound
  rw [Int.add_mul] at h
  rw [treeCost,permSum _ perm,cons,Int.mul_add,Int.mul_add]
  omega

@[simp] theorem valueAppend (l r : List V) : value p (l++r) = value p l + value p r := by
  simp [value]

theorem zeroValue (w : List V) (h : ∀ a, hits cls w a → p a = 0) : value p w = 0 := by
  induction w with
  | nil => simp [value]
  | cons a xs ih =>
    have hz := h (cls a) (by simp [hits])
    have hr := ih (fun b hb => h b (by simp only [hits,List.map_cons,List.mem_cons]; exact .inr hb))
    unfold value at *
    simp [weight,hz,hr]

theorem arms (A B F : List V) (ws : List (List V))
    (tree : attaches cls (hits cls (B++A++F)) ws)
    (U ε a b f x v d maxD backD : Int)
    (costs : b+a+f = openCost (B++A++F))
    (budget : cost delta (B++A++F) ws = 137)
    (he : 0 ≤ ε) (hv : sum cycleCost ws ≤ v)
    (hz : ∀ i, hits cls A i → p i = 0)
    (test : ∀ w ∈ ws, atMostOne cls (B++A++F) w → newValue p w ≤ (U+ε)*cycleCost w)
    (hd : d ≤ maxD ∧ d ≤ backD)
    (strict : U*a + full p > U*137+x)
    (front : value p F - U*f ≤ x+d-ε*v)
    (back : value p B - U*b ≤ max (-maxD) (-backD)) : False := by
  have hb := pathRoot p _ ws tree U ε test
  rw [valueAppend,valueAppend,zeroValue p A hz,Int.add_mul] at hb
  rw [treeCost,←costs] at budget
  have eq := congrArg (fun i => U*i) budget
  simp only [Int.mul_add] at eq
  have := Int.mul_le_mul_of_nonneg_left hv he
  omega

theorem singleArm (A B : List V) (ws : List (List V))
    (tree : attaches cls (hits cls (B++A)) ws) (U ε a b x v : Int)
    (costs : b+a = openCost (B++A)) (budget : cost delta (B++A) ws = 137)
    (he : 0 ≤ ε) (hv : sum cycleCost ws ≤ v)
    (hz : ∀ i, hits cls A i → p i = 0)
    (test : ∀ w ∈ ws, atMostOne cls (B++A) w → newValue p w ≤ (U+ε)*cycleCost w)
    (strict : U*a + full p > U*137+x)
    (back : value p B - U*b ≤ x-ε*v) : False := by
  have hb := pathRoot p _ ws tree U ε test
  rw [valueAppend,zeroValue p A hz,Int.add_mul] at hb
  rw [treeCost,←costs] at budget
  have eq := congrArg (fun i => U*i) budget
  simp only [Int.mul_add] at eq
  have := Int.mul_le_mul_of_nonneg_left hv he
  omega

end Seven.Payment
