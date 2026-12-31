import SevenPlus.EndCeiling
namespace Seven.EndCost
open EndNames

def weight (b : Bool) : Nat := if b then 2 else 1
def drift (b : Bool) (r : Item) : Int := r.score-(if b then 26 else 0)

def live (d : Code) (A L : Int) (must : Bool) (n f : Nat) (D : Int) : Path → Prop
  | [] => (n:Int)+A=137 ∧ D=38+A+5*L
  | (b,r)::rs =>
    (must=true → b=true) ∧ good d (n+weight b) (f+r.five) (D+drift b r)=true ∧
    live d A L false (n+weight b) (f+r.five) (D+drift b r) rs

theorem run_ok {xs : List Step} (ord : xs.Pairwise (fun x y=>desc x y=true)) (mem : r ∈ xs)
    (allowed : must=true → r.cost=2) (ok : good d (n+r.cost) (f+r.five) (D+r.drift)=true)
    (free : u &&& r.mask = 0) (gt : t < s+r.top)
    (check : runSteps d t go must u s D n f xs=true) :
    go r.next (u ||| r.mask) (s+r.cash) (D+r.drift) (n+r.cost) (f+r.five)=true := by
  induction xs with
  | nil => simp at mem
  | cons z xs ih =>
    rw [List.pairwise_cons] at ord
    rcases List.mem_cons.mp mem with rfl|a
    · have gate : (must && r.cost != 2)=false := by cases must <;> simp_all
      rw [runSteps,ite_eq_right (by omega)] at check
      simpa [gate,ok,free] using (Bool.and_eq_true_iff.mp check).1
    · have le := ord.1 r a
      simp only [desc,decide_eq_true_eq] at le
      rw [runSteps,ite_eq_right (by omega)] at check
      exact ih ord.2 a (Bool.and_eq_true_iff.mp check).2

theorem stopped (l : live d A L must n f D []) (nn : 0 ≤ L) (sm : A<6 → L=0)
    (ok : stop d n s D=true) : s ≤ d.x-(d.c.excess:Int)*A := by
  obtain ⟨e,sc⟩ := l
  simp only [stop,show 137-(n:Int)=A by omega,decide_eq_true_eq] at ok
  omega

theorem checked (g : Graph) (check : generic g=true) (nn : 0 ≤ L) (sm : A<6 → L=0)
    (way : route g v u xs) (w : within g.fixed u) (lim : xs.length ≤ 137)
    (l : live d A L must n f D xs) (size : xs.length ≤ fuel)
    (gt : t < s+money g xs)
    (ok : walk d (menus g (ceilings g k).read) t fuel must v u s D n f=true) :
    s+money g xs ≤ d.x-(d.c.excess:Int)*A := by
  induction xs generalizing v u s D n f must fuel with
  | nil =>
    rw [money,Int.add_zero]
    cases fuel with
    | zero => exact stopped l nn sm ok
    | succ fuel => exact stopped l nn sm (Bool.and_eq_true_iff.mp ok).1
  | cons a xs ih =>
    obtain ⟨b,r⟩ := a
    simp only [List.length_cons] at size lim
    cases fuel with
    | zero => omega
    | succ fuel =>
      let h := (ceilings g k).read
      let z := step g h b r
      have bound : money g ((b,r)::xs) ≤ z.top := top_bound check (by omega) w way k
      have next := run_ok (ordered_menu g h v) (mem_menu way.1)
        (show must=true → z.cost=2 from fun e => by simp [z,step,l.1 e])
        l.2.1 way.2.2.1 (show t < s+z.top by omega) (Bool.and_eq_true_iff.mp ok).2
      change walk d _ t fuel false _ _ (s+(r.value-toll g b)) _ _ _ =true at next
      rw [money] at gt ⊢
      have h := ih way.2.2.2 (w.more _) (by omega) l.2.2 (by omega) (by omega) next
      omega
end Seven.EndCost
