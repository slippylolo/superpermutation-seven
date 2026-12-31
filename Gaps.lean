import TwoEnds

section

namespace Seven.PositiveBridge.High
open Prefix

def disjoint (xs : Path) := decide (xs.Pairwise (fun a b =>
  reserved (Sole.stored plain) a.1 a.2 &&& reserved (Sole.stored plain) b.1 b.2=0))

def angles (p t : Path) :=
  decide (21*p.length ≤ 4*size p ∧ 8*size t ≤ 43*t.length ∧ size t*p.length ≤ size p*t.length)

def room (p t : Path) :=
  let n := p.length+t.length
  let m := size p+size t
  decide (m+H n ≤ 6*n) &&
    (List.range (136-n)).any fun k => decide (21*(n+k) + 4*H k < 4*(m+6*k))

def partialReject (select : Pick) (complete : Bool) (p t : Path) :=
  !angles p t || !disjoint (p++t) || !room p t || blocked select complete (t++p)

theorem addSize (x y : Path) : size (x++y) = size x+size y := by simp [size]

theorem angleBound (s : possible xs = true) (split : xs=p++u++t) : angles p t = true := by
  obtain ⟨test,mean⟩ := Bool.and_eq_true_iff.mp s
  obtain ⟨n,hi,lo,_,_⟩ := of_decide_eq_true test
  have point (a b : Path) (e : xs=a++b) :
      a.length * size xs ≤ xs.length * size a := by
    have h := of_decide_eq_true (List.all_eq_true.mp mean a.length
      (List.mem_range.mpr (by simp [e];omega)))
    simpa [e] using h
  have fst := point p (u++t) (by rw [split,List.append_assoc])
  have snd := point (p++u) t split
  have last : xs.length * size t ≤ t.length * size xs := by
    simp only [split,List.length_append,addSize,Nat.mul_add,Nat.add_mul] at snd ⊢
    omega
  apply decide_eq_true
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=xs.length) _ (by omega)
    have := Nat.mul_le_mul_left p.length (Nat.le_of_lt lo)
    grind
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=xs.length) _ (by omega)
    have := Nat.mul_le_mul_left t.length (Nat.le_of_lt hi)
    grind
  · apply Nat.le_of_mul_le_mul_left (c:=xs.length) _ (by omega)
    have := Nat.mul_le_mul_left p.length last
    have := Nat.mul_le_mul_left t.length fst
    grind

theorem accept (s : Survives stems xs) (e : xs=p++u++t) :
    partialReject select u.isEmpty p t = false := by
  have slope := angleBound s.possible e
  have apart : disjoint (p++t) = true := by
    have pr := s.apart
    rw [e] at pr
    unfold disjoint
    rw [Sole.stored_eq]
    apply decide_eq_true
    exact List.Pairwise.sublist ((List.sublist_append_left p u).append (.refl t)) pr
  obtain ⟨space,press⟩ := s.segments (p++u) t (t++p) u e (by simp)
  have mid := (s.segments p (u++t) u (t++p) (by simp [e]) (by simp)).1
  have cap : room p t = true := by
    have lim := s.limit
    have low := (of_decide_eq_true (Bool.and_eq_true_iff.mp s.possible).1).2.2.1
    simp only [e,List.length_append,addSize] at lim low
    simp only [List.length_append,addSize,Nat.add_comm t.length] at space
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (by omega),List.any_eq_true.mpr ?_⟩
    exact ⟨u.length,List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩
  have paid : blocked select u.isEmpty (t++p)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨f,_,h⟩ := List.any_eq_true.mp h
    obtain ⟨no,ok⟩ := Bool.and_eq_true_iff.mp h
    rw [press f ok] at no
    cases no
  simp [partialReject,slope,apart,cap,paid]

def twoCheck (paths : Stems) (back : Choice) (select : Pick) :=
  paths.toList.all (fromStem back (partialReject select false) (partialReject select true))

theorem two_sound (ok : twoCheck paths back select) : ∀ xs, ¬Survives paths xs := by
  intro xs s
  refine covers s ?_ ?_ (List.all_eq_true.mp ok _ (Std.HashSet.mem_toList.mpr s.prefix20))
  · intro p t u split ne
    have := accept (select:=select) s split
    cases u with
    | nil => exact (ne rfl).elim
    | cons => exact this
  · intro p t split
    exact accept (select:=select) (u:=[]) s (by simpa using split)

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Prefix

def ceiling (n m : Nat) (p : Path) :=
  min m (if p.length=0 then m else n*size p/p.length)

def best (p t : Path) (k : Nat) :=
  let n := p.length+t.length+k
  ceiling n (min (size p+size t+6*k-H k) (min (6*n-H n) ((43*n-1)/8))) p

def viable (p t : Path) (k : Nat) :=
  let n := p.length+t.length+k
  let m := best p t k
  decide (28 ≤ n ∧ 21*n < 4*m ∧ 11*n ≤ 59+2*m ∧ 6*n ≤ 95+m ∧ n*size t ≤ t.length*m)

def gap (closed : Bool) (p t : Path) :=
  if closed then viable p t 0 else
    (List.range (135-p.length-t.length)).any (fun k=>viable p t (k+1))

theorem crossing (s : Survives stems xs) (e : xs=p++u++t) :
    gap u.isEmpty p t=true := by
  obtain ⟨pr,mean⟩ := Bool.and_eq_true_iff.mp s.possible
  obtain ⟨len,hi,lo,one,two⟩ := of_decide_eq_true pr
  have point (a b : Path) (h : xs=a++b) :
      a.length * size xs ≤ xs.length * size a := by
    have h' := of_decide_eq_true (List.all_eq_true.mp mean a.length
      (List.mem_range.mpr (by simp [h];omega)))
    simpa [h] using h'
  have fst := point p (u++t) (by rw [e,List.append_assoc])
  have snd := point (p++u) t e
  have last : xs.length * size t ≤ t.length * size xs := by
    simp only [e,List.length_append,addSize,Nat.mul_add,Nat.add_mul] at snd ⊢
    omega
  have n : p.length + t.length + u.length = xs.length := by simp [e];omega
  have m : size xs ≤ best p t u.length := by
    have mid := (s.segments p (u++t) u (t++p) (by simp [e]) (by simp)).1
    have full := (s.segments [] xs xs [] rfl rfl).1
    have z : size xs = size p + size u + size t := by simp only [e,addSize]
    unfold best ceiling
    simp only [n]
    split
    · omega
    · rename_i h
      have cap : size xs ≤ xs.length * size p / p.length :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact fst)
      omega
  have hit : viable p t u.length=true := by
    unfold viable
    simp only [n]
    have t' := Nat.mul_le_mul_left t.length m
    apply decide_eq_true
    omega
  cases u with
  | nil => exact hit
  | cons z l =>
    have lim := s.limit
    rw [←n,List.length_cons] at lim
    exact List.any_eq_true.mpr ⟨l.length,List.mem_range.mpr (by omega),hit⟩

def shut (pick : Pick) (final : Bool) (p t : Path) :=
  partialReject pick final p t || !gap final p t

theorem passBoth (s : Survives stems xs) (e : xs=p++u++t) :
    shut pick u.isEmpty p t=false := by simp [shut,accept s e,crossing s e]

def bothCheck (paths : Stems) (back : Choice) (select : Pick) :=
  paths.toList.all (fromStem back (shut select false) (shut select true))

theorem both_sound (ok : bothCheck paths back select) : ∀ xs, ¬Survives paths xs := by
  intro xs s
  refine covers s ?_ ?_ (List.all_eq_true.mp ok _ (Std.HashSet.mem_toList.mpr s.prefix20))
  · intro p t u split ne
    have := passBoth (pick:=select) s split
    cases u with
    | nil => exact (ne rfl).elim
    | cons => exact this
  · intro p t split
    exact passBoth (pick:=select) (u:=[]) s (by simpa using split)

end Seven.PositiveBridge.High

end
