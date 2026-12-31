import SevenPlus.Line
import SevenPlus.Omissions
import SevenPlus.Intermediate
namespace Seven.Prefix
open ClassTree

def sized (r : Row) := 1 ≤ r.2 ∧ r.2 ≤ 6

theorem endpoints (r : Row) (pos : 1 ≤ r.2) :
    ∃ tail, visits r = r.1 :: tail ∧ finish r.1 tail = last r := by
  obtain ⟨x,n⟩ := r
  cases n with
  | zero => simp at pos
  | succ n =>
    induction n with
    | zero => exact ⟨[],by simp [visits,rotate_zero],by simp [finish,last,rotate_zero]⟩
    | succ n ih =>
      obtain ⟨tail,eq,_⟩ := ih (by simp)
      refine ⟨tail ++ [rotate x (n+1)],?_,?_⟩
      · unfold visits
        rw [List.range_succ,List.map_append]
        change visits (x,n+1) ++ [rotate x (n+1)] = _
        rw [eq]; rfl
      · simpa [last] using finish_last x (rotate x (n+1)) tail

theorem rear (r : Row) (pos : 1 ≤ r.2) :
    ∃ front, visits r = front ++ [last r] := by
  obtain ⟨x,n⟩ := r
  cases n with
  | zero => simp at pos
  | succ n => exact ⟨visits (x,n),by simp [visits,last,List.range_succ]⟩

theorem fullClose (r : Row) (h : r.2 = 6) : delta (last r) r.1 = 1 := by
  simpa [last,h,rotate_six] using rotateNext r.1 5 (by decide)

private theorem spelling (x y : V) (h : delta x y = 2 ∨ delta x y = 3) :
    ∃ s, window s 0 = x.val ∧ window s (delta x y) = y.val ∧
      window s 1 = x.val.drop 1 ++ [y.val.getD (6-delta x y) 0] ∧
      window s (delta x y-1) = x.val.getD (delta x y-1) 0 :: y.val.take 5 := by
  let n := delta x y
  refine ⟨x.val.take n ++ y.val,?_⟩
  have e := (fits_iff x y n).mp (search_ok _ _ _)
  obtain ⟨a,b,c,d,j,f,u⟩ := sixLetters x
  obtain ⟨g,i,k,l,m,o,v⟩ := sixLetters y
  rcases h with h|h <;> simp [window,n,h,u,v] at e ⊢ <;> grind

theorem adjacent (q : Config) (mn : q.minimal) (l z : List V) (r t : Row)
    (hr : sized r) (ht : sized t) (d : seam r t = 2 ∨ seam r t = 3)
    (eq : q.p = l ++ visits r ++ visits t ++ z) : legal r t := by
  obtain ⟨s,start,stop,out,inn⟩ := spelling (last r) t.1 d
  obtain ⟨u,eu,fu⟩ := endpoints r hr.1
  obtain ⟨v,ev,fv⟩ := endpoints t ht.1
  have heavy : 2 ≤ delta (last r) t.1 := by unfold seam at d; omega
  refine ⟨d,?_,?_⟩
  · intro full
    have n : 1 ≤ u.length := by have := congrArg List.length eu; simp [visits, full] at this; omega
    have split : q.p = l ++ (r.1 :: (u ++ t.1 :: (v ++ z))) := by
      simp [eq,eu,ev,List.append_assoc]
    have bad := repeatedOnExit q mn _ _ _ _ _ split n _ fu.symm (fullClose r full)
      heavy s start stop
    rw [out] at bad
    have nd := (last r).property.2
    have lend : ((last r).val.drop 1).Nodup := (List.drop_sublist _ _).nodup nd
    simp only [List.nodup_append] at bad
    unfold seam
    grind
  · intro full
    have n : 1 ≤ v.length := by have := congrArg List.length ev; simp [visits, full] at this; omega
    obtain ⟨front,endR⟩ := rear r hr.1
    have split : q.p = ((l ++ front) ++ [last r]) ++ (t.1 :: (v ++ z)) := by
      simp [eq,endR,ev,List.append_assoc]
    have bad := repeatedOnEntry q mn _ _ _ _ _ split n (by rw [fv]; exact fullClose t full)
      heavy s start stop
    rw [inn] at bad
    have nd := (List.take_sublist 5 t.1.val).nodup t.1.property.2
    unfold seam
    grind

def omitted (r : Row) := rotate r.1 5

theorem omission (q : Config) (mn : q.minimal) (l z : List V) (r : Row)
    (five : r.2 = 5) (eq : q.p = l ++ visits r ++ z)
    (entry : entrySeam l r.1) (exit : exitSeam (last r) z) :
    validOmission q (l ++ z, cls (omitted r)) := by
  obtain ⟨u,eu,fu⟩ := endpoints r (by omega)
  have split : q.p = l ++ (r.1 :: (u ++ z)) := by simp [eq,eu,List.append_assoc]
  rw [← fu] at exit
  have one : delta (finish r.1 u) (omitted r) = 1 := by
    rw [fu]; simpa [last,omitted,five] using rotateNext r.1 4 (by decide)
  have two : delta (omitted r) r.1 = 1 := by
    simpa [omitted,rotate_six] using rotateNext r.1 5 (by decide)
  have absent : ¬ hits cls (r.1 :: u) (cls (omitted r)) := by
    rw [← eu]
    intro h
    obtain ⟨x,hx,same⟩ := List.mem_map.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have lt := List.mem_range.mp hi
    have t := rotateInj r.1 i 5 (by omega) (by decide) same
    omega
  exact missingBranch q mn _ _ _ _ split entry exit _ one two absent

theorem claimCases (r : Row) (a : K) (h : hits cls (claims r) a) :
    hits cls (visits r) a ∨ (r.2 = 5 ∧ a = cls (omitted r)) := by
  by_cases f : r.2 = 5
  · have eq : claims r = visits r ++ [omitted r] := by
      simp only [claims,visits,omitted,f,↓reduceIte]
      rw [List.range_succ, List.map_append]
      rfl
    simpa [eq,hits,f] using h
  · left; simpa [claims,f] using h

def packed : List Row → Prop
  | [] => True
  | [r] => sized r
  | r :: t :: ts => sized r ∧ (seam r t = 2 ∨ seam r t = 3) ∧ packed (t :: ts)

def states (rs : List Row) := rs.flatMap visits

end Seven.Prefix
