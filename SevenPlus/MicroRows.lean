import SevenPlus.MicroCheck
import SevenPlus.Score

namespace Seven.Micro
open ShortHoles Prefix ClassTree

def Route : V → List Row → V → Prop
  | x, [], y => x = y
  | x, r::rs, y => x = r.1 ∧ sized r ∧
      ∃ z, delta (last r) z = 2 ∧ cls (last r) ≠ cls z ∧ Route z rs y

theorem route_append (x y : V) (p q : List Row) :
    Route x (p++q) y ↔ ∃ z, Route x p z ∧ Route z q y := by
  induction p generalizing x with
  | nil => simp [Route]
  | cons r rs ih =>
    simp only [List.cons_append,Route,ih]
    constructor
    · rintro ⟨h,sz,u,d,ne,z,left,right⟩
      exact ⟨z,⟨h,sz,u,d,ne,left⟩,right⟩
    · rintro ⟨z,⟨h,sz,u,d,ne,left⟩,right⟩
      exact ⟨h,sz,u,d,ne,z,left,right⟩

def token (r : Row) : Token := (asWord r.1,r.2)
def rename (f : Nat → Nat) (t : Token) : Token := (relabel f t.1,t.2)
def name (v : V) (i : Nat) := (digits (asWord v)).idxOf i
def normalized (v : V) (rs : List Row) := (rs.map token).map (rename (name v))

theorem name_unit (x : V) : relabel (name x) (asWord x) = unit := by
  have a := (asWord_nd x).idxOf_getElem
  have e0 := a 0 (by simp [digits])
  have e1 := a 1 (by simp [digits])
  have e2 := a 2 (by simp [digits])
  have e3 := a 3 (by simp [digits])
  have e4 := a 4 (by simp [digits])
  have e5 := a 5 (by simp [digits])
  have e6 := a 6 (by simp [digits])
  simp only [unit,relabel,Word.mk.injEq]
  exact ⟨e0,e1,e2,e3,e4,e5,e6⟩

private theorem advance_name (f : Nat → Nat) (x : Word) (p : Step) :
    advance (relabel f x) p = relabel f (advance x p) := by
  have turn : ∀ (i : Nat) (x : Word),
      iter tau i (relabel f x) = relabel f (iter tau i x) := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; exact ih (tau x)
  unfold advance
  rw [turn]
  unfold next
  split <;> rfl

theorem after_name (f : Nat → Nat) (x : Word) (ps : List Step) :
    after (relabel f x) ps = relabel f (after x ps) := by
  induction ps generalizing x <;> simp_all [after,advance_name]

theorem tokens_name (f : Nat → Nat) (x : Word) (ps : List Step) :
    tokens (relabel f x) ps = (tokens x ps).map (rename f) := by
  induction ps generalizing x <;> simp_all [tokens,advance_name,rename]

private theorem rotate_word (x : V) (k : Nat) (h : k < 6) :
    asWord (rotate x k) = iter tau k (asWord x) := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters x
  unfold asWord
  rw [rotateMarker]
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rotate,List.rotateLeft,eq,tau,iter]

private theorem row_snoc (n : Nat) (x : Word) :
    row (n+1) x = row n x ++ [iter tau (n+1) x] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg (x::·) (ih (tau x))

private theorem row_word (x : V) (k : Nat) (h : k < 6) :
    (visits (x,k+1)).map asWord = row k (asWord x) := by
  induction k with
  | zero => simp [visits,rotate_zero,row]
  | succ k ih =>
    have eq : visits (x,k+1+1) = visits (x,k+1) ++ [rotate x (k+1)] := by
      simp [visits,List.range_succ]
    rw [eq,List.map_append,ih (by omega),row_snoc]
    simp [rotate_word x (k+1) h]

theorem encodeRoute (h : Route x rs y) :
    ∃ ps : List Step, after (asWord x) ps = asWord y ∧
      trace (asWord x) ps = (states rs).map asWord ∧ tokens (asWord x) ps = rs.map token := by
  induction rs generalizing x with
  | nil => exact ⟨[],congrArg asWord h,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨x',k⟩ := r
    obtain ⟨eq,sz,z,d,ne,h⟩ := h
    change x = x' at eq
    subst x'
    change 1 ≤ k ∧ k ≤ 6 at sz
    obtain ⟨ps,a,b,c⟩ := ih h
    have m := asWord_move _ _ ne
    rw [d] at m
    obtain ⟨j,hj⟩ := (distance_two _ _ (asWord_nd _)).mp m
    let i : Fin 6 := ⟨k-1,by omega⟩
    have i1 : i.val+1=k := by dsimp [i]; omega
    have step : advance (asWord x) (i,j) = asWord z := by
      rw [hj,advance,←rotate_word _ _ i.isLt]
      rfl
    refine ⟨(i,j)::ps,by simpa [after,step] using a,?_,?_⟩
    · rw [trace,step,b,states_cons,List.map_append,←row_word _ _ i.isLt,i1]
    · simp [tokens,step,c,token,i1]

end Seven.Micro
