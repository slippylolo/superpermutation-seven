import SevenPlus.EndTest
namespace Seven.EndCost

abbrev Arc := Bool × Item
abbrev Path := List Arc

def toll (g : Graph) (b : Bool) := if b then g.unit else 0
def money (g : Graph) : Path → Int
  | [] => 0
  | (b,r)::rs => r.value - toll g b + money g rs

def within (u v : Nat) := ∀ i, u.testBit i=true → v.testBit i=true

theorem within.union (h : within u v) (w : Nat) : within (u ||| w) (v ||| w) := by
  intro i
  simp only [Nat.testBit_or,Bool.or_eq_true]
  exact fun a => a.elim (fun x => .inl (h i x)) Or.inr

theorem within.more (h : within u v) (w : Nat) : within u (v ||| w) := by
  intro i hi
  simp [Nat.testBit_or,h i hi]

theorem within.free (h : within u v) (f : v &&& w = 0) : u &&& w = 0 := by
  apply Fast.noMeet
  intro i a b
  have := congrArg (fun z : Nat => z.testBit i) f
  simp [Nat.testBit_and,h i a,b] at this

def route (g : Graph) (v u : Nat) : Path → Prop
  | [] => True
  | (b,r)::xs =>
    r ∈ choices g v b ∧ (∃ z<30240, g.rows.read z=r) ∧ u &&& r.mask = 0 ∧
      route g r.next (u ||| r.mask) xs

theorem rises_ok {xs : List Item} (ord : xs.Pairwise (fun a b => earns a b=true))
    (mem : r ∈ xs) (h : rises g next u s xs=true) : positive g next u s r=true := by
  induction xs with
  | nil => simp at mem
  | cons z xs ih =>
    rw [List.pairwise_cons] at ord
    by_cases low : s+z.value ≤ 0
    · have le : r.value ≤ z.value := by
        rcases List.mem_cons.mp mem with rfl|m
        · exact Int.le_refl _
        · exact of_decide_eq_true (ord.1 r m)
      simp [positive,show s+r.value ≤ 0 by omega]
    · rw [rises,ite_eq_right low,Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl|m
      · exact h.1
      · exact ih ord.2 m h.2

theorem extend_ok (h : extend g (ordered g) (k+1) v u s=true)
    (mem : r ∈ choices g v false) : positive g (extend g (ordered g) k) u s r=true := by
  rw [extend] at h
  apply rises_ok _ _ h
  · simp only [ordered,build_eq]
    apply List.pairwise_mergeSort
    · intro a b c; simp only [earns,decide_eq_true_eq];omega
    · intro a b; simp only [earns,Bool.or_eq_true,decide_eq_true_eq];omega
  · simpa only [ordered,build_eq,List.mem_mergeSort] using mem

def funded (g : Graph) (v m u : Nat) (s : Int) :=
  s ≤ 0 ∨ ∃ k used paid, m ≤ k ∧ within used u ∧ s ≤ paid ∧ paid ≤ g.limit ∧
    extend g (ordered g) k v used paid=true

theorem generic_limit (h : generic g=true) : 0 ≤ g.limit ∧ g.limit ≤ g.unit :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem funded.limit (h : funded g v m u s) (check : generic g=true) : s ≤ g.limit := by
  rcases h with h|⟨_,_,_,_,_,_,_,_⟩ <;> have := generic_limit check <;> omega

theorem after {used : Nat} (h : positive g (extend g (ordered g) k) used s r=true)
    (w : within used u) (dis : u &&& r.mask = 0) (len : m ≤ k) (le : z ≤ s) :
    funded g r.next m (u ||| r.mask) (z+r.value) := by
  simp only [positive,w.free dis,bne_self_eq_false,Bool.or_false,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨a,b⟩
  · left;omega
  · exact .inr ⟨k,_,s+r.value,len,w.union _,by omega,a,b⟩

theorem restart (h : generic g=true) (known : ∃ z<30240, g.rows.read z=r)
    (w : within g.fixed u) (dis : u &&& r.mask = 0) (len : m ≤ 137) (le : s ≤ 0) :
    funded g r.next m (u ||| r.mask) (s+r.value) := by
  obtain ⟨z,hz,rfl⟩ := known
  exact after (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 z (List.mem_range.mpr hz))
    w dis len le

theorem cap (check : generic g=true) (xs : Path) (small : xs.length ≤ 137)
    (w : within g.fixed u) (way : route g v u xs)
    (cur : funded g v xs.length u s) : s+money g xs ≤ g.limit := by
  induction xs generalizing s v u with
  | nil => simpa [money] using cur.limit check
  | cons a xs ih =>
    obtain ⟨b,r⟩ := a
    obtain ⟨mem,known,dis,rest⟩ := way
    simp only [List.length_cons] at small cur
    have next : funded g r.next xs.length (u ||| r.mask) (s-toll g b+r.value) := by
      cases b
      · simp only [toll,Bool.false_eq_true,↓reduceIte,Int.sub_zero]
        rcases cur with zero | ⟨k,p,q,le,cov,lo,hi,test⟩
        · exact restart check known w dis (by omega) zero
        cases k with
        | zero => omega
        | succ k =>
          exact after (extend_ok test mem) cov dis (by omega) lo
      · have := cur.limit check
        have := generic_limit check
        exact restart check known w dis (by omega) (by change s-g.unit ≤ 0;omega)
    have := ih (by omega) (w.more _) rest next
    rw [money];omega

theorem first_cap (check : generic g=true)
    (small : xs.length ≤ 137) (w : within g.fixed u) (way : route g v u ((b,r)::xs)) :
    r.value+money g xs ≤ g.limit := by
  obtain ⟨_,known,dis,rest⟩ := way
  have f := restart check known w dis small (show (0:Int)≤0 by omega)
  simpa only [Int.zero_add] using cap check xs small (w.more _) rest f
end Seven.EndCost
