import SevenPlus.Claims
namespace Seven.Prefix
open ClassTree

theorem rowWeight (f : V → V → Nat) (c : Nat)
    (h : ∀ x y, delta x y = 1 → f x y = c) (r : Row) (ok : sized r) :
    path f (visits r) = (r.2-1)*c := by
  obtain ⟨x,n⟩ := r
  cases n with
  | zero => simp [sized] at ok
  | succ n =>
    induction n with
    | zero => simp [visits,path]
    | succ n ih =>
      have hi : n < 6 := by simp [sized] at ok; omega
      have smaller := ih (by simp [sized]; omega)
      obtain ⟨l,ending⟩ := rear (x,n+1) (by simp)
      have ext : visits (x,n+1+1) = visits (x,n+1) ++ [rotate x (n+1)] := by
        simp [visits,List.range_succ]
      rw [ext,ending,List.append_assoc,List.singleton_append,pathJoin,← ending,smaller]
      simp only [last,Nat.add_sub_cancel,path,h _ _ (rotateNext x n hi),Nat.add_zero,Nat.add_mul,
        Nat.one_mul]

private theorem weightJoin (f : V → V → Nat) (r t : Row) (ts : List Row)
    (sr : sized r) (st : sized t) :
    path f (states (r :: t :: ts)) =
      path f (visits r) + f (last r) t.1 + path f (states (t :: ts)) := by
  obtain ⟨l,eq⟩ := rear r sr.1
  obtain ⟨u,start,_⟩ := endpoints t st.1
  simp only [states_cons,eq,start,List.append_assoc,List.cons_append,List.nil_append]
  rw [pathJoin f l]
  simp only [path,Nat.add_assoc]

def heavies : List Row → Nat
  | [] => 0
  | [_] => 0
  | r :: t :: ts => seam r t - 2 + heavies (t :: ts)

def units (rs : List Row) := rs.length + heavies rs

def score (rs : List Row) : Int := 5*(states rs).length - 26*units rs

theorem lawfulHead (r : Row) (rs : List Row) (h : lawful (r :: rs)) : sized r := by
  cases rs with
  | nil => exact h
  | cons _ _ => exact h.1

theorem rowAccounts (r : Row) (rs : List Row) (h : lawful (r :: rs)) :
    path (excess 2) (states (r :: rs)) = heavies (r :: rs) ∧
    openCost (states (r :: rs)) = units (r :: rs) := by
  have one : ∀ v, sized v → path delta (visits v) = v.2-1 := by
    intro v hv; simpa using rowWeight delta 1 (by simp) v hv
  have zero : ∀ v, sized v → path (excess 2) (visits v) = 0 := by
    intro v hv; simpa using rowWeight (excess 2) 0 (by unfold excess; grind) v hv
  induction rs generalizing r with
  | nil =>
    simp only [states,List.flatMap_cons,List.flatMap_nil,List.append_nil,openCost,units,
      heavies,zero r h,one r h]
    simp [visits]; have := (lawfulHead r [] h).1; omega
  | cons t ts ih =>
    obtain ⟨sr,leg,ok⟩ := h
    have st := lawfulHead t ts ok
    obtain ⟨w,c⟩ := ih t ok
    constructor
    · rw [weightJoin _ _ _ _ sr st,zero r sr,w,heavies]
      simp [excess,seam]
    · unfold openCost units at c ⊢
      rw [weightJoin _ _ _ _ sr st,one r sr,heavies,states_cons r]
      have d := leg.1
      have lo := sr.1
      simp only [List.length_cons,List.length_append,visits,List.length_map,List.length_range,seam] at *
      omega

theorem scoreStep (r t : Row) (ts : List Row) :
    score (r :: t :: ts) = 5*(r.2 : Int)-26 - 26*((seam r t-2 : Nat) : Int) + score (t :: ts) := by
  simp only [score,units,heavies,states_cons,List.length_append,List.length_cons,visits,
    List.length_map,List.length_range]
  omega

theorem scoreSingle (r : Row) : score [r] = 5*(r.2 : Int)-26 := by
  simp [score,units,heavies,states,visits]
end Seven.Prefix
