import Std

namespace ShortHoles

structure Word where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
deriving DecidableEq

def unit : Word := ⟨0,1,2,3,4,5,6⟩

def relabel (s : Nat → Nat) (x : Word) : Word :=
  ⟨s x.a,s x.b,s x.c,s x.d,s x.e,s x.f,s x.g⟩

def labels (x : Word) : Nat → Nat
  | 0 => x.a | 1 => x.b | 2 => x.c | 3 => x.d
  | 4 => x.e | 5 => x.f | _ => x.g

def rot (x : Word) : Word := ⟨x.b,x.c,x.d,x.e,x.f,x.g,x.a⟩
def tau (x : Word) : Word := ⟨x.b,x.c,x.d,x.e,x.f,x.a,x.g⟩

def next (x : Word) (j : Fin 5) : Word :=
  match j.val with
  | 0 => ⟨x.c,x.d,x.e,x.f,x.b,x.a,x.g⟩
  | 1 => ⟨x.c,x.d,x.e,x.f,x.a,x.b,x.g⟩
  | 2 => ⟨x.c,x.d,x.e,x.f,x.a,x.g,x.b⟩
  | 3 => ⟨x.c,x.d,x.e,x.f,x.b,x.g,x.a⟩
  | _ => ⟨x.c,x.d,x.e,x.f,x.g,x.b,x.a⟩

def iter (f : Word → Word) : Nat → Word → Word
  | 0, x => x
  | n+1, x => iter f n (f x)

def Apart (x y : Word) : Prop :=
  ∀ k : Fin 7, iter rot k.val x ≠ y

abbrev Step := Fin 6 × Fin 5

def row : Nat → Word → List Word
  | 0, x => [x]
  | n+1, x => x :: row n (tau x)

def advance (x : Word) (p : Step) := next (iter tau p.1.val x) p.2

def trace : Word → List Step → List Word
  | _, [] => []
  | x, p::ps => row p.1.val x ++ trace (advance x p) ps

def holes : List Step → Nat
  | [] => 0
  | p::ps => (5-p.1.val) + holes ps

def bound (n : Nat) : Nat :=
  if n < 6 then 0 else if n < 10 then 2 else if n < 14 then 4
  else if n < 17 then 6 else if n < 21 then 8 else if n < 25 then 10
  else if n < 28 then 12 else 14

private theorem iter_map (s : Nat → Nat) (f : Word → Word)
    (h : ∀ x, f (relabel s x) = relabel s (f x)) (n : Nat) (x : Word) :
    iter f n (relabel s x) = relabel s (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [iter, h, ih]

private theorem row_map (s : Nat → Nat) (n : Nat) (x : Word) :
    row n (relabel s x) = (row n x).map (relabel s) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [row, List.map_cons, show tau (relabel s x) = relabel s (tau x) from rfl, ih]

private theorem advance_map (s : Nat → Nat) (x : Word) (p : Step) :
    advance (relabel s x) p = relabel s (advance x p) := by
  unfold advance
  rw [iter_map s tau (fun _ => rfl)]
  unfold next
  split <;> rfl

private theorem trace_map (s : Nat → Nat) (x : Word) (ps : List Step) :
    trace (relabel s x) ps = (trace x ps).map (relabel s) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp only [trace, row_map, advance_map, ih, List.map_append]

theorem normalize (x : Word) (ps : List Step)
    (h : (trace x ps).Pairwise Apart) : (trace unit ps).Pairwise Apart := by
  change (trace (relabel (labels x) unit) ps).Pairwise Apart at h
  rw [trace_map, List.pairwise_map] at h
  apply List.Pairwise.imp _ h
  intro a b hab k eq
  apply hab k
  rw [iter_map (labels x) rot (fun _ => rfl), eq]

inductive Ticket where
  | leaf (tag : Nat)
  | node (tag : Nat) (children : List Ticket)
deriving Inhabited

def Ticket.code : Ticket → Nat
  | .leaf a => a | .node a _ => a

def Ticket.child : Ticket → Nat → Ticket
  | .leaf _, _ => .leaf 0
  | .node _ cs, i => cs[i]?.getD (.leaf 0)

def limit (tag : Nat) (x : Word) (seen : List Word) : Nat :=
  if tag = 0 then 6 else
  let u := tag-1
  match seen[u/42]? with
  | none => 6
  | some z => if iter rot (u/6%7) z = iter tau (u%6) x then u%6 else 6

private theorem iter_mem_row (k n : Nat) (x : Word) (hk : k ≤ n) :
    iter tau k x ∈ row n x := by
  induction n generalizing x k with
  | zero => have : k = 0 := by omega
            simp [this, row, iter]
  | succ n ih =>
    cases k with
    | zero => simp [row,iter]
    | succ k => exact List.mem_cons_of_mem _ (ih k (tau x) (by omega))

private theorem safe_limit (i : Fin 6) (x : Word) (seen : List Word) (tag : Nat)
    (hf : ∀ z ∈ seen, ∀ y ∈ row i.val x, Apart z y) : i.val < limit tag x seen := by
  unfold limit
  split
  · exact i.isLt
  dsimp only
  split
  · exact i.isLt
  · rename_i z hz
    split
    · rename_i eq
      apply Classical.byContradiction
      intro h
      have hm := iter_mem_row ((tag-1)%6) i.val x (by omega)
      exact hf z (List.mem_of_getElem? hz) _ hm ⟨_,Nat.mod_lt _ (by decide)⟩ eq
    · exact i.isLt

private def bucket : Word → List Step → Nat
  | _, [] => 0
  | x, p::ps =>
    if ps.length = 17 then x.d % 7 else bucket (advance x p) ps

private theorem bucket_lt (x : Word) (ps : List Step) : bucket x ps < 7 := by
  induction ps generalizing x with
  | nil => simp [bucket]
  | cons p ps ih =>
    rw [bucket]
    split
    · omega
    · apply ih

def certify (q : Nat) : Nat → Nat → Word → List Word → Ticket → Bool
  | 0, b, _, _, _ => decide (b = 0)
  | n+1, b, x, seen, c =>
    if q < 7 ∧ n = 17 ∧ x.d % 7 ≠ q then true else
    let t := limit c.code x seen
    if b ≤ 6-t + bound n ∨ t=0 then true else
    (List.finRange 6).all fun i =>
      if t ≤ i.val ∨ b ≤ 5-i.val + bound n then true else
      (List.finRange 5).all fun j =>
        certify q n (b-(5-i.val)) (advance x (i,j)) (row i.val x ++ seen)
          (c.child (((if c.code=0 then 6 else (c.code-1)%6)-1-i.val)*5+j.val))

theorem certified (N : Nat)
    (small : ∀ (ps : List Step) (x : Word), ps.length < N →
      (trace x ps).Pairwise Apart → bound ps.length ≤ holes ps)
    (ps : List Step) (x : Word) (seen : List Word) (b : Nat) (c : Ticket)
    (sz : ps.length ≤ N) (valid : (trace x ps).Pairwise Apart)
    (fresh : ∀ z ∈ seen, ∀ y ∈ trace x ps, Apart z y)
    (sel : q = 7 ∨ ps.length < 18 ∨ bucket x ps = q)
    (ok : certify q ps.length b x seen c = true) : b ≤ holes ps := by
  induction ps generalizing x seen b c with
  | nil => simpa [certify, holes] using ok
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [List.length_cons] at sz ok
    simp only [trace, List.pairwise_append] at valid
    have run : ¬ (q < 7 ∧ ps.length = 17 ∧ x.d % 7 ≠ q) := by
      simp only [List.length_cons,bucket] at sel
      split at sel <;> omega
    have tail : q = 7 ∨ ps.length < 18 ∨ bucket (advance x (i,j)) ps = q := by
      simp only [List.length_cons,bucket] at sel
      split at sel <;> omega
    have hl := safe_limit i x seen c.code (fun z hz y hy =>
      fresh z hz y (List.mem_append_left _ hy))
    have tf : ∀ z ∈ row i.val x ++ seen, ∀ y ∈ trace (advance x (i,j)) ps, Apart z y := by
      intro z hz y hy
      rcases List.mem_append.mp hz with h | h
      · exact valid.2.2 z h y hy
      · exact fresh z h y (List.mem_append_right _ hy)
    simp only [holes]
    by_cases cut : b ≤ 5-i.val + bound ps.length
    · have := small ps _ (by omega) valid.2.1
      omega
    · have h1 : ¬ (b ≤ 6-limit c.code x seen + bound ps.length ∨ limit c.code x seen=0) := by omega
      have h2 : ¬ (limit c.code x seen ≤ i.val ∨ b ≤ 5-i.val + bound ps.length) := by omega
      simp only [certify, ite_eq_right run, ite_eq_right h1] at ok
      have hi := List.all_eq_true.mp ok i (List.mem_finRange i)
      simp only [ite_eq_right h2] at hi
      have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
      have := ih _ _ _ _ (by omega) valid.2.1 tf tail hj
      omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def k0 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433]
private def k1 : Ticket := .node 0 [k0, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433]
private def k2 : Ticket := .node 0 [k1, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k3 : Ticket := .node 0 [k2, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k4 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147]
private def k5 : Ticket := .node 0 [k4, .leaf 43, .leaf 7, .leaf 896, .leaf 860]
private def k6 : Ticket := .node 0 [k5, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k7 : Ticket := .node 0 [k6, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k8 : Ticket := .node 0 [k3, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k7, .leaf 1, .leaf 42, .leaf 35, .leaf 180]
private def k9 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433]
private def k10 : Ticket := .node 0 [k9, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k11 : Ticket := .node 0 [k10, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k12 : Ticket := .node 0 [k11, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k13 : Ticket := .node 0 [.leaf 280, .leaf 43, .leaf 7, .leaf 77, .leaf 41, .leaf 348, .leaf 1, .leaf 42, .leaf 349, .leaf 602]
private def k14 : Ticket := .node 0 [.leaf 490, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k15 : Ticket := .node 138 [k14, .leaf 1, .leaf 349, .leaf 35, .leaf 212]
private def k16 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063]
private def k17 : Ticket := .node 0 [k16, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k18 : Ticket := .node 0 [k17, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k19 : Ticket := .node 0 [k18, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k20 : Ticket := .node 0 [.leaf 532, .leaf 43, .leaf 7, .leaf 364, .leaf 328]
private def k21 : Ticket := .node 0 [k20, .leaf 43, .leaf 7, .leaf 77, .leaf 254]
private def k22 : Ticket := .node 0 [.leaf 525, .leaf 43, .leaf 7, .leaf 364, .leaf 328]
private def k23 : Ticket := .node 0 [k22, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k24 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k19, .leaf 3, k21, k23, .leaf 96]
private def k25 : Ticket := .node 0 [k24, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433]
private def k26 : Ticket := .node 0 [k25, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k27 : Ticket := .node 0 [k26, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k28 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105]
private def k29 : Ticket := .node 0 [k28, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k30 : Ticket := .node 0 [k29, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k31 : Ticket := .node 0 [k30, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k32 : Ticket := .node 0 [.leaf 280, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k33 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147, .leaf 253, .leaf 1, .leaf 1106, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k34 : Ticket := .node 0 [k33, .leaf 43, .leaf 7, .leaf 896, .leaf 860]
private def k35 : Ticket := .node 0 [k34, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k36 : Ticket := .node 0 [k35, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k37 : Ticket := .node 0 [k27, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k36, .leaf 1, .leaf 42, .leaf 35, .leaf 180]
private def k38 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k19, .leaf 3, k21, k23, .leaf 96]
private def k39 : Ticket := .node 0 [k38, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k40 : Ticket := .node 0 [k39, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k41 : Ticket := .node 0 [k40, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k42 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k43 : Ticket := .node 0 [k42, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k44 : Ticket := .node 0 [k43, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k45 : Ticket := .node 0 [k44, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k46 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433, k41, .leaf 2, .leaf 392, k13, k15, k45, .leaf 3, k21, k23, .leaf 96]
private def k47 : Ticket := .node 0 [k46, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433]
private def k48 : Ticket := .node 0 [k47, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k49 : Ticket := .node 0 [k48, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k50 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k51 : Ticket := .node 0 [k50, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k52 : Ticket := .node 0 [k51, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k53 : Ticket := .node 0 [k52, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k54 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147, .leaf 253, .leaf 1, .leaf 1106, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k55 : Ticket := .node 0 [k54, .leaf 43, .leaf 7, .leaf 896, .leaf 860]
private def k56 : Ticket := .node 0 [k55, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k57 : Ticket := .node 0 [k56, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k58 : Ticket := .node 0 [k49, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k57, .leaf 1, .leaf 42, .leaf 35, .leaf 180]
private def k59 : Ticket := .node 0 [.leaf 3613, .leaf 43, .leaf 7, .leaf 3577, .leaf 3541, .leaf 253, .leaf 1, .leaf 3500, .leaf 217, .leaf 433]
private def k60 : Ticket := .node 0 [k59, .leaf 43, .leaf 7, .leaf 3290, .leaf 3506, .leaf 253, .leaf 1, .leaf 3465, .leaf 217, .leaf 433]
private def k61 : Ticket := .node 0 [k60, .leaf 43, .leaf 7, .leaf 3255, .leaf 3219, .leaf 212, .leaf 1, .leaf 3178, .leaf 602, .leaf 349]
private def k62 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k61, .leaf 2, .leaf 392, .leaf 2968, .leaf 2932, .leaf 2857, .leaf 3, .leaf 2891, .leaf 2821, .leaf 2785]
private def k63 : Ticket := .node 0 [k62, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k19, .leaf 3, k21, k23, .leaf 96]
private def k64 : Ticket := .node 0 [k63, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k65 : Ticket := .node 0 [k64, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k66 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, .leaf 2185, .leaf 2, .leaf 392, .leaf 2149, .leaf 2113]
private def k67 : Ticket := .node 0 [k66, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k68 : Ticket := .node 0 [k67, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k69 : Ticket := .node 0 [k68, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k70 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k65, .leaf 2, .leaf 392, k13, k15, k69, .leaf 3, k21, k23, .leaf 96]
private def k71 : Ticket := .node 0 [.leaf 2185, .leaf 43, .leaf 7, .leaf 2149, .leaf 2113]
private def k72 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k73 : Ticket := .node 0 [k72, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k74 : Ticket := .node 0 [k73, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k75 : Ticket := .node 0 [k74, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k76 : Ticket := .node 0 [k70, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k75, .leaf 2, .leaf 392, k13, k15, k45, .leaf 3, k21, k23, .leaf 96]
private def k77 : Ticket := .node 0 [k76, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k78 : Ticket := .node 0 [k77, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k79 : Ticket := .node 0 [.leaf 2857, .leaf 43, .leaf 7, .leaf 2821, .leaf 2785]
private def k80 : Ticket := .node 0 [k79, .leaf 43, .leaf 7, .leaf 2534, .leaf 2498]
private def k81 : Ticket := .node 0 [k80, .leaf 43, .leaf 7, .leaf 2247, .leaf 2463]
private def k82 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k81, .leaf 2, .leaf 392, .leaf 2212, .leaf 2176]
private def k83 : Ticket := .node 0 [k82, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 2185, .leaf 2, .leaf 392, .leaf 2149, .leaf 2113]
private def k84 : Ticket := .node 0 [k83, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k85 : Ticket := .node 0 [k84, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k86 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k85, .leaf 2, .leaf 392, k32, .leaf 138]
private def k87 : Ticket := .node 0 [k86, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k88 : Ticket := .node 0 [k87, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k89 : Ticket := .node 0 [k88, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k90 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433, k78, .leaf 2, .leaf 392, k13, k15, k89, .leaf 3, k21, k23, .leaf 96]
private def k91 : Ticket := .node 0 [k66, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k92 : Ticket := .node 0 [k91, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k93 : Ticket := .node 0 [k92, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k94 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k41, .leaf 2, .leaf 392, k13, k15, k93, .leaf 3, k21, k23, .leaf 96]
private def k95 : Ticket := .node 0 [k94, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k96 : Ticket := .node 0 [k95, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k97 : Ticket := .node 0 [k96, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k98 : Ticket := .node 0 [k82, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k99 : Ticket := .node 0 [k98, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k100 : Ticket := .node 0 [k99, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k101 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k100, .leaf 2, .leaf 392, k32, .leaf 138]
private def k102 : Ticket := .node 0 [k101, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k103 : Ticket := .node 0 [k102, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k104 : Ticket := .node 0 [k103, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k105 : Ticket := .node 0 [k90, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433, k97, .leaf 2, .leaf 392, k13, k15, k104, .leaf 3, k21, k23, .leaf 96]
private def k106 : Ticket := .node 0 [k105, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k107 : Ticket := .node 0 [k106, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k108 : Ticket := .node 0 [.leaf 3571, .leaf 43, .leaf 7, .leaf 3535, .leaf 818]
private def k109 : Ticket := .node 0 [k108, .leaf 43, .leaf 7, .leaf 567, .leaf 3464]
private def k110 : Ticket := .node 0 [k109, .leaf 43, .leaf 7, .leaf 3213, .leaf 3177]
private def k111 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k110, .leaf 2, .leaf 392, .leaf 2926, .leaf 2890]
private def k112 : Ticket := .node 0 [k111, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k113 : Ticket := .node 0 [k112, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k114 : Ticket := .node 0 [k113, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k115 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k114, .leaf 2, .leaf 392, k32, .leaf 138]
private def k116 : Ticket := .node 0 [k115, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k117 : Ticket := .node 0 [k116, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k118 : Ticket := .node 0 [k117, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k119 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147, .leaf 253, .leaf 1, .leaf 1106, .leaf 217, .leaf 433, k118, .leaf 2, .leaf 392, k32, .leaf 138]
private def k120 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k121 : Ticket := .node 0 [k120, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k122 : Ticket := .node 0 [k121, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k123 : Ticket := .node 0 [k122, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k124 : Ticket := .node 0 [k119, .leaf 43, .leaf 7, .leaf 896, .leaf 860, .leaf 253, .leaf 1, .leaf 819, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k125 : Ticket := .node 0 [k124, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k126 : Ticket := .node 0 [k125, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k127 : Ticket := .node 0 [k107, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k126, .leaf 1, .leaf 42, .leaf 35, .leaf 180]
private def k128 : Ticket := .node 0 [.leaf 3613, .leaf 43, .leaf 7, .leaf 3577, .leaf 3541, .leaf 253, .leaf 1, .leaf 3500, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k19, .leaf 3, k21, k23, .leaf 96]
private def k129 : Ticket := .node 0 [k128, .leaf 43, .leaf 7, .leaf 3290, .leaf 3506, .leaf 253, .leaf 1, .leaf 3465, .leaf 217, .leaf 433]
private def k130 : Ticket := .node 0 [k129, .leaf 43, .leaf 7, .leaf 3255, .leaf 3219, .leaf 212, .leaf 1, .leaf 3178, .leaf 602, .leaf 349]
private def k131 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k130, .leaf 2, .leaf 392, .leaf 2968, .leaf 2932, .leaf 2857, .leaf 3, .leaf 2891, .leaf 2821, .leaf 2785]
private def k132 : Ticket := .node 0 [k131, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k75, .leaf 2, .leaf 392, k13, k15, k45, .leaf 3, k21, k23, .leaf 96]
private def k133 : Ticket := .node 0 [k132, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k134 : Ticket := .node 0 [k133, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k135 : Ticket := .node 0 [k66, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k136 : Ticket := .node 0 [k135, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k137 : Ticket := .node 0 [k136, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k138 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k134, .leaf 2, .leaf 392, k13, k15, k137, .leaf 3, k21, k23, .leaf 96]
private def k139 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k41, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k140 : Ticket := .node 0 [k139, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k141 : Ticket := .node 0 [k140, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k142 : Ticket := .node 0 [k141, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k143 : Ticket := .node 0 [k138, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k142, .leaf 2, .leaf 392, k13, k15, k104, .leaf 3, k21, k23, .leaf 96]
private def k144 : Ticket := .node 0 [k143, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k145 : Ticket := .node 0 [k144, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k146 : Ticket := .node 0 [.leaf 2857, .leaf 43, .leaf 7, .leaf 2821, .leaf 2785, .leaf 253, .leaf 1, .leaf 2744, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k147 : Ticket := .node 0 [k146, .leaf 43, .leaf 7, .leaf 2534, .leaf 2498]
private def k148 : Ticket := .node 0 [k147, .leaf 43, .leaf 7, .leaf 2247, .leaf 2463]
private def k149 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k148, .leaf 2, .leaf 392, .leaf 2212, .leaf 2176]
private def k150 : Ticket := .node 0 [k149, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 2185, .leaf 2, .leaf 392, .leaf 2149, .leaf 2113]
private def k151 : Ticket := .node 0 [k150, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k152 : Ticket := .node 0 [k151, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k153 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k152, .leaf 2, .leaf 392, k32, .leaf 138]
private def k154 : Ticket := .node 0 [k153, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k155 : Ticket := .node 0 [k154, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k156 : Ticket := .node 0 [k155, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k157 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433, k145, .leaf 2, .leaf 392, k13, k15, k156, .leaf 3, k21, k23, .leaf 96]
private def k158 : Ticket := .node 0 [k157, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433]
private def k159 : Ticket := .node 0 [k158, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k160 : Ticket := .node 0 [k159, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k161 : Ticket := .node 0 [.leaf 3571, .leaf 43, .leaf 7, .leaf 3535, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k162 : Ticket := .node 0 [k161, .leaf 43, .leaf 7, .leaf 567, .leaf 3464]
private def k163 : Ticket := .node 0 [k162, .leaf 43, .leaf 7, .leaf 3213, .leaf 3177]
private def k164 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k163, .leaf 2, .leaf 392, .leaf 2926, .leaf 2890]
private def k165 : Ticket := .node 0 [k164, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k166 : Ticket := .node 0 [k165, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k167 : Ticket := .node 0 [k166, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k168 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k167, .leaf 2, .leaf 392, k32, .leaf 138]
private def k169 : Ticket := .node 0 [k168, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k170 : Ticket := .node 0 [k169, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k171 : Ticket := .node 0 [k170, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k172 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147, .leaf 253, .leaf 1, .leaf 1106, .leaf 217, .leaf 433, k171, .leaf 2, .leaf 392, k32, .leaf 138]
private def k173 : Ticket := .node 0 [k172, .leaf 43, .leaf 7, .leaf 896, .leaf 860]
private def k174 : Ticket := .node 0 [k173, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k175 : Ticket := .node 0 [k174, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k176 : Ticket := .node 0 [k160, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k175, .leaf 1, .leaf 42, .leaf 35, .leaf 180]
private def k177 : Ticket := .node 0 [.leaf 3613, .leaf 43, .leaf 7, .leaf 3577, .leaf 3541, .leaf 253, .leaf 1, .leaf 3500, .leaf 217, .leaf 433, k75, .leaf 2, .leaf 392, k13, k15, k45, .leaf 3, k21, k23, .leaf 96]
private def k178 : Ticket := .node 0 [k177, .leaf 43, .leaf 7, .leaf 3290, .leaf 3506, .leaf 253, .leaf 1, .leaf 3465, .leaf 217, .leaf 433]
private def k179 : Ticket := .node 0 [k178, .leaf 43, .leaf 7, .leaf 3255, .leaf 3219, .leaf 212, .leaf 1, .leaf 3178, .leaf 602, .leaf 349]
private def k180 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k179, .leaf 2, .leaf 392, .leaf 2968, .leaf 2932, .leaf 2857, .leaf 3, .leaf 2891, .leaf 2821, .leaf 2785]
private def k181 : Ticket := .node 0 [.leaf 4705, .leaf 43, .leaf 7, .leaf 4669, .leaf 4633]
private def k182 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k181, .leaf 3, k21, .leaf 4382, .leaf 4346]
private def k183 : Ticket := .node 0 [k182, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k184 : Ticket := .node 0 [k183, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k185 : Ticket := .node 0 [k184, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k186 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k185, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k187 : Ticket := .node 0 [k186, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k188 : Ticket := .node 0 [k187, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k189 : Ticket := .node 0 [k188, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k190 : Ticket := .node 0 [k180, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k189, .leaf 2, .leaf 392, k13, k15, k104, .leaf 3, k21, k23, .leaf 96]
private def k191 : Ticket := .node 0 [k190, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k192 : Ticket := .node 0 [k191, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k193 : Ticket := .node 0 [k66, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k194 : Ticket := .node 0 [k193, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k195 : Ticket := .node 0 [k194, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k196 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k192, .leaf 2, .leaf 392, k13, k15, k195, .leaf 3, k21, k23, .leaf 96]
private def k197 : Ticket := .node 0 [k196, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k198 : Ticket := .node 0 [k197, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k199 : Ticket := .node 0 [k198, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k200 : Ticket := .node 0 [k181, .leaf 43, .leaf 7, .leaf 4382, .leaf 4346]
private def k201 : Ticket := .node 0 [k200, .leaf 43, .leaf 7, .leaf 4095, .leaf 4311]
private def k202 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k201, .leaf 2, .leaf 392, .leaf 4060, .leaf 4024]
private def k203 : Ticket := .node 0 [k202, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k204 : Ticket := .node 0 [k203, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k205 : Ticket := .node 0 [k204, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k206 : Ticket := .node 0 [.leaf 2857, .leaf 43, .leaf 7, .leaf 2821, .leaf 2785, .leaf 253, .leaf 1, .leaf 2744, .leaf 217, .leaf 433, k205, .leaf 2, .leaf 392, k32, .leaf 138]
private def k207 : Ticket := .node 0 [k206, .leaf 43, .leaf 7, .leaf 2534, .leaf 2498]
private def k208 : Ticket := .node 0 [k207, .leaf 43, .leaf 7, .leaf 2247, .leaf 2463]
private def k209 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k208, .leaf 2, .leaf 392, .leaf 2212, .leaf 2176]
private def k210 : Ticket := .node 0 [k209, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 2185, .leaf 2, .leaf 392, .leaf 2149, .leaf 2113]
private def k211 : Ticket := .node 0 [k210, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k212 : Ticket := .node 0 [k211, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k213 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k212, .leaf 2, .leaf 392, k32, .leaf 138]
private def k214 : Ticket := .node 0 [k213, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k215 : Ticket := .node 0 [k214, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k216 : Ticket := .node 0 [k215, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k217 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433, k199, .leaf 2, .leaf 392, k13, k15, k216, .leaf 3, k21, k23, .leaf 96]
private def k218 : Ticket := .node 0 [k217, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433]
private def k219 : Ticket := .node 0 [k218, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k220 : Ticket := .node 0 [k219, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k221 : Ticket := .node 0 [.leaf 3571, .leaf 43, .leaf 7, .leaf 3535, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k222 : Ticket := .node 0 [k221, .leaf 43, .leaf 7, .leaf 567, .leaf 3464]
private def k223 : Ticket := .node 0 [k222, .leaf 43, .leaf 7, .leaf 3213, .leaf 3177]
private def k224 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k223, .leaf 2, .leaf 392, .leaf 2926, .leaf 2890]
private def k225 : Ticket := .node 0 [k224, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k226 : Ticket := .node 0 [k225, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k227 : Ticket := .node 0 [k226, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k228 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k227, .leaf 2, .leaf 392, k32, .leaf 138]
private def k229 : Ticket := .node 0 [k228, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k230 : Ticket := .node 0 [k229, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k231 : Ticket := .node 0 [k230, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k232 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147, .leaf 253, .leaf 1, .leaf 1106, .leaf 217, .leaf 433, k231, .leaf 2, .leaf 392, k32, .leaf 138]
private def k233 : Ticket := .node 0 [k232, .leaf 43, .leaf 7, .leaf 896, .leaf 860]
private def k234 : Ticket := .node 0 [k233, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k235 : Ticket := .node 0 [k234, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k236 : Ticket := .node 0 [k220, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k235, .leaf 1, .leaf 42, .leaf 35, .leaf 180]
private def k237 : Ticket := .node 0 [.leaf 6217, .leaf 43, .leaf 7, .leaf 6181, .leaf 6145, .leaf 253, .leaf 1, .leaf 6104, .leaf 217, .leaf 433]
private def k238 : Ticket := .node 0 [k237, .leaf 43, .leaf 7, .leaf 5894, .leaf 5858, .leaf 253, .leaf 1, .leaf 5817, .leaf 217, .leaf 433]
private def k239 : Ticket := .node 0 [k238, .leaf 43, .leaf 7, .leaf 5607, .leaf 5571, .leaf 212, .leaf 1, .leaf 5530, .leaf 602, .leaf 349]
private def k240 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k239, .leaf 2, .leaf 392, .leaf 5320, .leaf 5536, .leaf 5461, .leaf 3, .leaf 5495, .leaf 5425, .leaf 5389]
private def k241 : Ticket := .node 0 [k240, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 4957, .leaf 2, .leaf 392, .leaf 4921, .leaf 4885, k19, .leaf 3, .leaf 4844, k23, .leaf 96]
private def k242 : Ticket := .node 0 [k241, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k243 : Ticket := .node 0 [k242, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k244 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k243, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k245 : Ticket := .node 0 [.leaf 2605, .leaf 43, .leaf 7, .leaf 2569, .leaf 2533, .leaf 253, .leaf 1, .leaf 2492, .leaf 217, .leaf 433]
private def k246 : Ticket := .node 0 [k245, .leaf 43, .leaf 7, .leaf 2282, .leaf 2498, .leaf 212, .leaf 1, .leaf 2457, .leaf 602, .leaf 349]
private def k247 : Ticket := .node 0 [k244, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k246, .leaf 2, .leaf 392, .leaf 2247, .leaf 2211, k45, .leaf 3, .leaf 2170, k23, .leaf 96]
private def k248 : Ticket := .node 0 [k247, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k249 : Ticket := .node 0 [k248, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k250 : Ticket := .node 0 [.leaf 2101, .leaf 43, .leaf 7, .leaf 2065, .leaf 2029]
private def k251 : Ticket := .node 0 [k86, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k250, .leaf 2, .leaf 392, .leaf 1778, .leaf 1742]
private def k252 : Ticket := .node 0 [k251, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k253 : Ticket := .node 0 [k252, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k254 : Ticket := .node 0 [.leaf 3613, .leaf 43, .leaf 7, .leaf 3577, .leaf 3541, .leaf 253, .leaf 1, .leaf 3500, .leaf 217, .leaf 433, k249, .leaf 2, .leaf 392, k13, k15, k253, .leaf 3, k21, k23, .leaf 96]
private def k255 : Ticket := .node 0 [.leaf 1177, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 212, .leaf 1, .leaf 1064, .leaf 602, .leaf 349]
private def k256 : Ticket := .node 0 [k254, .leaf 43, .leaf 7, .leaf 3290, .leaf 3506, .leaf 253, .leaf 1, .leaf 3465, .leaf 217, .leaf 433, k255, .leaf 2, .leaf 392, .leaf 854, .leaf 1070, k104, .leaf 3, .leaf 1029, k23, .leaf 96]
private def k257 : Ticket := .node 0 [k256, .leaf 43, .leaf 7, .leaf 3255, .leaf 3219, .leaf 212, .leaf 1, .leaf 3178, .leaf 602, .leaf 349]
private def k258 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k257, .leaf 2, .leaf 392, .leaf 2968, .leaf 2932, .leaf 2857, .leaf 3, .leaf 2891, .leaf 2821, .leaf 2785]
private def k259 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, .leaf 3447, .leaf 2, .leaf 392, .leaf 3577, .leaf 3541, .leaf 2773, .leaf 3, .leaf 3500, .leaf 2737, .leaf 96]
private def k260 : Ticket := .node 0 [.leaf 5209, .leaf 43, .leaf 7, .leaf 5173, .leaf 5137]
private def k261 : Ticket := .node 0 [k260, .leaf 43, .leaf 7, .leaf 4886, .leaf 4850]
private def k262 : Ticket := .node 0 [k259, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k261, .leaf 3, k21, .leaf 4599, .leaf 4563]
private def k263 : Ticket := .node 0 [k262, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k264 : Ticket := .node 0 [k263, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k265 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k264, .leaf 2, .leaf 392, k13, k15, k181, .leaf 3, k21, .leaf 4382, .leaf 4346]
private def k266 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, .leaf 3445, .leaf 2, .leaf 392, .leaf 3409, .leaf 3373]
private def k267 : Ticket := .node 0 [k266, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k268 : Ticket := .node 0 [k267, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k269 : Ticket := .node 0 [k268, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k270 : Ticket := .node 0 [k265, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k75, .leaf 2, .leaf 392, k13, k15, k269, .leaf 3, k21, k23, .leaf 96]
private def k271 : Ticket := .node 0 [k270, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k272 : Ticket := .node 0 [k271, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k273 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k272, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k274 : Ticket := .node 0 [k273, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k246, .leaf 2, .leaf 392, .leaf 2247, .leaf 2211, k104, .leaf 3, .leaf 2170, k23, .leaf 96]
private def k275 : Ticket := .node 0 [k274, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k276 : Ticket := .node 0 [k275, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k277 : Ticket := .node 0 [k153, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k250, .leaf 2, .leaf 392, .leaf 1778, .leaf 1742]
private def k278 : Ticket := .node 0 [k277, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k279 : Ticket := .node 0 [k278, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k280 : Ticket := .node 0 [k258, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k276, .leaf 2, .leaf 392, k13, k15, k279, .leaf 3, k21, k23, .leaf 96]
private def k281 : Ticket := .node 0 [k280, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k282 : Ticket := .node 0 [k281, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k283 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, .leaf 3448, .leaf 2, .leaf 392, .leaf 3535, .leaf 3499]
private def k284 : Ticket := .node 0 [k283, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k285 : Ticket := .node 0 [k284, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k286 : Ticket := .node 0 [k285, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k287 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k286, .leaf 2, .leaf 392, k32, .leaf 138]
private def k288 : Ticket := .node 0 [k287, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 3445, .leaf 2, .leaf 392, .leaf 3409, .leaf 3373]
private def k289 : Ticket := .node 0 [k288, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k290 : Ticket := .node 0 [k289, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k291 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k290, .leaf 2, .leaf 392, k32, .leaf 138]
private def k292 : Ticket := .node 0 [k291, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k293 : Ticket := .node 0 [k292, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k294 : Ticket := .node 0 [k293, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k295 : Ticket := .node 0 [k66, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k294, .leaf 2, .leaf 392, k32, .leaf 138]
private def k296 : Ticket := .node 0 [k295, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k297 : Ticket := .node 0 [k296, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k298 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k282, .leaf 2, .leaf 392, k13, k15, k297, .leaf 3, k21, k23, .leaf 96]
private def k299 : Ticket := .node 0 [k259, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k75, .leaf 2, .leaf 392, k13, k15, k45, .leaf 3, k21, k23, .leaf 96]
private def k300 : Ticket := .node 0 [k299, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k301 : Ticket := .node 0 [k300, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k302 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k301, .leaf 2, .leaf 392, k13, k15, k137, .leaf 3, k21, k23, .leaf 96]
private def k303 : Ticket := .node 0 [.leaf 4957, .leaf 43, .leaf 7, .leaf 4921, .leaf 4885, .leaf 253, .leaf 1, .leaf 4844, .leaf 217, .leaf 433]
private def k304 : Ticket := .node 0 [k303, .leaf 43, .leaf 7, .leaf 4634, .leaf 4598, .leaf 212, .leaf 1, .leaf 4557, .leaf 602, .leaf 349]
private def k305 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k304, .leaf 2, .leaf 392, .leaf 4347, .leaf 4311, k19, .leaf 3, .leaf 4270, k23, .leaf 96]
private def k306 : Ticket := .node 0 [k305, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k307 : Ticket := .node 0 [k306, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k308 : Ticket := .node 0 [k307, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k309 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k308, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k310 : Ticket := .node 0 [k309, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k311 : Ticket := .node 0 [k310, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k312 : Ticket := .node 0 [k311, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k313 : Ticket := .node 0 [k302, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k312, .leaf 2, .leaf 392, k13, k15, k269, .leaf 3, k21, k23, .leaf 96]
private def k314 : Ticket := .node 0 [k313, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k315 : Ticket := .node 0 [k314, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k316 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k315, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k317 : Ticket := .node 0 [k316, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k318 : Ticket := .node 0 [k317, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k319 : Ticket := .node 0 [k318, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k320 : Ticket := .node 0 [k298, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k319, .leaf 2, .leaf 392, k13, k15, k216, .leaf 3, k21, k23, .leaf 96]
private def k321 : Ticket := .node 0 [k320, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k322 : Ticket := .node 0 [k321, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k323 : Ticket := .node 0 [.leaf 4705, .leaf 43, .leaf 7, .leaf 4669, .leaf 4633, .leaf 253, .leaf 1, .leaf 4592, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k324 : Ticket := .node 0 [k323, .leaf 43, .leaf 7, .leaf 4382, .leaf 4346]
private def k325 : Ticket := .node 0 [k324, .leaf 43, .leaf 7, .leaf 4095, .leaf 4311]
private def k326 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k325, .leaf 2, .leaf 392, .leaf 4060, .leaf 4024]
private def k327 : Ticket := .node 0 [k326, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 4033, .leaf 2, .leaf 392, .leaf 3997, .leaf 3961]
private def k328 : Ticket := .node 0 [k327, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k329 : Ticket := .node 0 [k328, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k330 : Ticket := .node 0 [.leaf 2857, .leaf 43, .leaf 7, .leaf 2821, .leaf 2785, .leaf 253, .leaf 1, .leaf 2744, .leaf 217, .leaf 433, k329, .leaf 2, .leaf 392, k32, .leaf 138]
private def k331 : Ticket := .node 0 [.leaf 1177, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105]
private def k332 : Ticket := .node 0 [k330, .leaf 43, .leaf 7, .leaf 2534, .leaf 2498, .leaf 253, .leaf 1, .leaf 2457, .leaf 217, .leaf 433, k331, .leaf 2, .leaf 392, .leaf 854, .leaf 1070]
private def k333 : Ticket := .node 0 [k332, .leaf 43, .leaf 7, .leaf 2247, .leaf 2463]
private def k334 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k333, .leaf 2, .leaf 392, .leaf 2212, .leaf 2176]
private def k335 : Ticket := .node 0 [k334, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 2185, .leaf 2, .leaf 392, .leaf 2149, .leaf 2113]
private def k336 : Ticket := .node 0 [k335, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k337 : Ticket := .node 0 [k336, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k338 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k337, .leaf 2, .leaf 392, k32, .leaf 138]
private def k339 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k260, .leaf 2, .leaf 392, .leaf 4886, .leaf 4850]
private def k340 : Ticket := .node 0 [k339, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k341 : Ticket := .node 0 [k340, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k342 : Ticket := .node 0 [k341, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k343 : Ticket := .node 0 [k283, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k342, .leaf 2, .leaf 392, k32, .leaf 138]
private def k344 : Ticket := .node 0 [k343, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k345 : Ticket := .node 0 [k344, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k346 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k345, .leaf 2, .leaf 392, k32, .leaf 138]
private def k347 : Ticket := .node 0 [k346, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k348 : Ticket := .node 0 [k347, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k349 : Ticket := .node 0 [k348, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k350 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k349, .leaf 2, .leaf 392, k32, .leaf 138]
private def k351 : Ticket := .node 0 [k350, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k352 : Ticket := .node 0 [k351, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k353 : Ticket := .node 0 [k352, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k354 : Ticket := .node 0 [k338, .leaf 43, .leaf 7, .leaf 812, .leaf 776, .leaf 253, .leaf 1, .leaf 735, .leaf 217, .leaf 433, k353, .leaf 2, .leaf 392, k32, .leaf 138]
private def k355 : Ticket := .node 0 [k354, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k356 : Ticket := .node 0 [k355, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k357 : Ticket := .node 0 [.leaf 1009, .leaf 43, .leaf 7, .leaf 1225, .leaf 1189, .leaf 253, .leaf 1, .leaf 1148, .leaf 217, .leaf 433, k322, .leaf 2, .leaf 392, k13, k15, k356, .leaf 3, k21, k23, .leaf 96]
private def k358 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, .leaf 3445, .leaf 2, .leaf 392, .leaf 3661, .leaf 3625, .leaf 2773, .leaf 3, .leaf 3584, .leaf 2737, .leaf 96]
private def k359 : Ticket := .node 0 [.leaf 4621, .leaf 43, .leaf 7, .leaf 4585, .leaf 41]
private def k360 : Ticket := .node 0 [.leaf 4585, .leaf 43, .leaf 7, .leaf 4621, .leaf 41]
private def k361 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k12, .leaf 2, .leaf 392, k13, k15, k359, .leaf 3, k21, k360, .leaf 96]
private def k362 : Ticket := .node 0 [k361, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k363 : Ticket := .node 0 [k362, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k364 : Ticket := .node 0 [k363, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k365 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k364, .leaf 2, .leaf 392, k13, k15, k71, .leaf 3, k21, .leaf 1862, .leaf 1826]
private def k366 : Ticket := .node 0 [k365, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k367 : Ticket := .node 0 [k366, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k368 : Ticket := .node 0 [k367, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k369 : Ticket := .node 0 [k358, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k368, .leaf 2, .leaf 392, k13, k15, k104, .leaf 3, k21, k23, .leaf 96]
private def k370 : Ticket := .node 0 [k369, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k371 : Ticket := .node 0 [k370, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k372 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k371, .leaf 2, .leaf 392, k13, k15, k195, .leaf 3, k21, k23, .leaf 96]
private def k373 : Ticket := .node 0 [k372, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k374 : Ticket := .node 0 [k373, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k375 : Ticket := .node 0 [k374, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k376 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k375, .leaf 2, .leaf 392, k13, k15, k93, .leaf 3, k21, k23, .leaf 96]
private def k377 : Ticket := .node 0 [k376, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433]
private def k378 : Ticket := .node 0 [k377, .leaf 43, .leaf 7, .leaf 567, .leaf 531, .leaf 253, .leaf 1, .leaf 490, .leaf 217, .leaf 433]
private def k379 : Ticket := .node 0 [k378, .leaf 43, .leaf 7, .leaf 280, .leaf 41, .leaf 212, .leaf 1, .leaf 42, .leaf 602, .leaf 349]
private def k380 : Ticket := .node 0 [k209, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k381 : Ticket := .node 0 [k380, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k382 : Ticket := .node 0 [k381, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k383 : Ticket := .node 0 [.leaf 1012, .leaf 43, .leaf 7, .leaf 1099, .leaf 1063, .leaf 253, .leaf 1, .leaf 1022, .leaf 217, .leaf 433, k382, .leaf 2, .leaf 392, k32, .leaf 138]
private def k384 : Ticket := .node 0 [k383, .leaf 43, .leaf 7, .leaf 812, .leaf 776]
private def k385 : Ticket := .node 0 [k384, .leaf 43, .leaf 7, .leaf 525, .leaf 328]
private def k386 : Ticket := .node 0 [k385, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k387 : Ticket := .node 0 [k357, .leaf 43, .leaf 7, .leaf 938, .leaf 902, .leaf 253, .leaf 1, .leaf 861, .leaf 217, .leaf 433, k379, .leaf 2, .leaf 392, k13, k15, k386, .leaf 3, k21, k23, .leaf 96]
private def k388 : Ticket := .node 0 [k387, .leaf 43, .leaf 7, .leaf 651, .leaf 615, .leaf 253, .leaf 1, .leaf 574, .leaf 217, .leaf 433]
private def k389 : Ticket := .node 0 [k388, .leaf 43, .leaf 7, .leaf 364, .leaf 328, .leaf 253, .leaf 1, .leaf 287, .leaf 217, .leaf 433]
private def k390 : Ticket := .node 0 [.leaf 6175, .leaf 43, .leaf 7, .leaf 6139, .leaf 6103]
private def k391 : Ticket := .node 0 [k390, .leaf 43, .leaf 7, .leaf 5852, .leaf 5816]
private def k392 : Ticket := .node 0 [k391, .leaf 43, .leaf 7, .leaf 5565, .leaf 41]
private def k393 : Ticket := .node 0 [.leaf 5565, .leaf 43, .leaf 7, .leaf 77, .leaf 41]
private def k394 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k392, .leaf 2, .leaf 392, k393, .leaf 5494]
private def k395 : Ticket := .node 0 [k394, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, .leaf 4957, .leaf 2, .leaf 392, .leaf 4921, .leaf 4885]
private def k396 : Ticket := .node 0 [k395, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k397 : Ticket := .node 0 [k396, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k398 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k397, .leaf 2, .leaf 392, k32, .leaf 138]
private def k399 : Ticket := .node 0 [.leaf 2605, .leaf 43, .leaf 7, .leaf 2569, .leaf 2533]
private def k400 : Ticket := .node 0 [k399, .leaf 43, .leaf 7, .leaf 2282, .leaf 2498]
private def k401 : Ticket := .node 0 [k398, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k400, .leaf 2, .leaf 392, .leaf 2247, .leaf 2211]
private def k402 : Ticket := .node 0 [k401, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k403 : Ticket := .node 0 [k402, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k404 : Ticket := .node 0 [.leaf 3571, .leaf 43, .leaf 7, .leaf 3535, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k403, .leaf 2, .leaf 392, k32, .leaf 138]
private def k405 : Ticket := .node 0 [k404, .leaf 43, .leaf 7, .leaf 567, .leaf 3464, .leaf 253, .leaf 1, .leaf 3423, .leaf 217, .leaf 433, k331, .leaf 2, .leaf 392, .leaf 854, .leaf 1070]
private def k406 : Ticket := .node 0 [k405, .leaf 43, .leaf 7, .leaf 3213, .leaf 3177]
private def k407 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k406, .leaf 2, .leaf 392, .leaf 2926, .leaf 2890]
private def k408 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, .leaf 3447, .leaf 2, .leaf 392, .leaf 3577, .leaf 3541]
private def k409 : Ticket := .node 0 [k408, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k31, .leaf 2, .leaf 392, k32, .leaf 138]
private def k410 : Ticket := .node 0 [k409, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k411 : Ticket := .node 0 [k410, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k412 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k411, .leaf 2, .leaf 392, k32, .leaf 138]
private def k413 : Ticket := .node 0 [k412, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k414 : Ticket := .node 0 [k413, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k415 : Ticket := .node 0 [k414, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k416 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k415, .leaf 2, .leaf 392, k32, .leaf 138]
private def k417 : Ticket := .node 0 [k416, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k400, .leaf 2, .leaf 392, .leaf 2247, .leaf 2211]
private def k418 : Ticket := .node 0 [k417, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k419 : Ticket := .node 0 [k418, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k420 : Ticket := .node 0 [k407, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k419, .leaf 2, .leaf 392, k32, .leaf 138]
private def k421 : Ticket := .node 0 [k420, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k422 : Ticket := .node 0 [k421, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k423 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k422, .leaf 2, .leaf 392, k32, .leaf 138]
private def k424 : Ticket := .node 0 [k408, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k53, .leaf 2, .leaf 392, k32, .leaf 138]
private def k425 : Ticket := .node 0 [k424, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k426 : Ticket := .node 0 [k425, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k427 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k426, .leaf 2, .leaf 392, k32, .leaf 138]
private def k428 : Ticket := .node 0 [.leaf 4957, .leaf 43, .leaf 7, .leaf 4921, .leaf 4885]
private def k429 : Ticket := .node 0 [k428, .leaf 43, .leaf 7, .leaf 4634, .leaf 4598]
private def k430 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k429, .leaf 2, .leaf 392, .leaf 4347, .leaf 4311]
private def k431 : Ticket := .node 0 [k430, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k432 : Ticket := .node 0 [k431, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k433 : Ticket := .node 0 [k432, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k434 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k433, .leaf 2, .leaf 392, k32, .leaf 138]
private def k435 : Ticket := .node 0 [k434, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k436 : Ticket := .node 0 [k435, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k437 : Ticket := .node 0 [k436, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k438 : Ticket := .node 0 [k427, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k437, .leaf 2, .leaf 392, k32, .leaf 138]
private def k439 : Ticket := .node 0 [k438, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k440 : Ticket := .node 0 [k439, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k441 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k440, .leaf 2, .leaf 392, k32, .leaf 138]
private def k442 : Ticket := .node 0 [k441, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k443 : Ticket := .node 0 [k442, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k444 : Ticket := .node 0 [k443, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k445 : Ticket := .node 0 [k423, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k444, .leaf 2, .leaf 392, k32, .leaf 138]
private def k446 : Ticket := .node 0 [k445, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k447 : Ticket := .node 0 [k446, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k448 : Ticket := .node 0 [.leaf 1010, .leaf 43, .leaf 7, .leaf 1183, .leaf 1147, .leaf 253, .leaf 1, .leaf 1106, .leaf 217, .leaf 433, k447, .leaf 2, .leaf 392, k32, .leaf 138]
private def k449 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, .leaf 3446, .leaf 2, .leaf 392, .leaf 3619, .leaf 3583]
private def k450 : Ticket := .node 0 [k449, .leaf 43, .leaf 7, .leaf 854, .leaf 818, .leaf 253, .leaf 1, .leaf 777, .leaf 217, .leaf 433, k123, .leaf 2, .leaf 392, k32, .leaf 138]
private def k451 : Ticket := .node 0 [k450, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k452 : Ticket := .node 0 [k451, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k453 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k452, .leaf 2, .leaf 392, k32, .leaf 138]
private def k454 : Ticket := .node 0 [k453, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k455 : Ticket := .node 0 [k454, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k456 : Ticket := .node 0 [k455, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k457 : Ticket := .node 0 [.leaf 1011, .leaf 43, .leaf 7, .leaf 1141, .leaf 1105, .leaf 253, .leaf 1, .leaf 1064, .leaf 217, .leaf 433, k456, .leaf 2, .leaf 392, k32, .leaf 138]
private def k458 : Ticket := .node 0 [k457, .leaf 43, .leaf 7, .leaf 854, .leaf 818]
private def k459 : Ticket := .node 0 [k458, .leaf 43, .leaf 7, .leaf 567, .leaf 531]
private def k460 : Ticket := .node 0 [k459, .leaf 43, .leaf 7, .leaf 280, .leaf 41]
private def k461 : Ticket := .node 0 [k448, .leaf 43, .leaf 7, .leaf 896, .leaf 860, .leaf 253, .leaf 1, .leaf 819, .leaf 217, .leaf 433, k460, .leaf 2, .leaf 392, k32, .leaf 138]
private def k462 : Ticket := .node 0 [k461, .leaf 43, .leaf 7, .leaf 609, .leaf 573]
private def k463 : Ticket := .node 0 [k462, .leaf 43, .leaf 7, .leaf 322, .leaf 286]
private def k464 : Ticket := .node 0 [k389, .leaf 43, .leaf 7, .leaf 77, .leaf 41, k463, .leaf 1, .leaf 42, .leaf 35, .leaf 180]

private def data6 : Ticket := k8
theorem verify6 : certify 7 6 (bound 6) unit [] data6 = true := by decide +kernel

private def data10 : Ticket := k37
theorem verify10 : certify 7 10 (bound 10) unit [] data10 = true := by decide +kernel

private def data14 : Ticket := k58
theorem verify14 : certify 7 14 (bound 14) unit [] data14 = true := by decide +kernel

private def data17 : Ticket := k127
theorem verify17 : certify 7 17 (bound 17) unit [] data17 = true := by decide +kernel

private def data21 : Ticket := k176
theorem verify21 : certify 7 21 (bound 21) unit [] data21 = true := by decide +kernel

private def data25 : Ticket := k236
theorem verify25 : certify 7 25 (bound 25) unit [] data25 = true := by decide +kernel

private def data28 : Ticket := k464
private theorem v0 : certify 0 28 14 unit [] data28 = true := by decide +kernel
private theorem v1 : certify 1 28 14 unit [] data28 = true := by decide +kernel
private theorem v2 : certify 2 28 14 unit [] data28 = true := by decide +kernel
private theorem v3 : certify 3 28 14 unit [] data28 = true := by decide +kernel
private theorem v4 : certify 4 28 14 unit [] data28 = true := by decide +kernel
private theorem v5 : certify 5 28 14 unit [] data28 = true := by decide +kernel
private theorem v6 : certify 6 28 14 unit [] data28 = true := by decide +kernel

private theorem verify28 (q : Nat) (hq : q < 7) : certify q 28 14 unit [] data28 = true := by
  have : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6

private theorem done (n : Nat) (hn : n ≤ 28) (h28 : n ≠ 28) :
    ∃ c, certify 7 n (bound n) unit [] c = true := by
  by_cases h6 : n = 6
  · subst n; exact ⟨data6, verify6⟩
  by_cases h10 : n = 10
  · subst n; exact ⟨data10, verify10⟩
  by_cases h14 : n = 14
  · subst n; exact ⟨data14, verify14⟩
  by_cases h17 : n = 17
  · subst n; exact ⟨data17, verify17⟩
  by_cases h21 : n = 21
  · subst n; exact ⟨data21, verify21⟩
  by_cases h25 : n = 25
  · subst n; exact ⟨data25, verify25⟩
  refine ⟨.leaf 0, ?_⟩
  cases n with
  | zero => rfl
  | succ n =>
    have all : (List.range 28).all (fun m =>
        decide (m+1 ∈ [6,10,14,17,21,25,28] ∨ bound (m+1) ≤ bound m)) = true := by
      decide +kernel
    have hb := of_decide_eq_true (List.all_eq_true.mp all n (List.mem_range.mpr (by omega)))
    simp only [List.mem_cons, List.not_mem_nil, h6,h10,h14,h17,h21,h25,h28, false_or] at hb
    simp [certify, Ticket.code, limit, hb]

private theorem from_checks (N : Nat) (hn : N ≤ 28) (ps : List Step) (x : Word)
    (len : ps.length = N) (valid : (trace x ps).Pairwise Apart) :
    bound ps.length ≤ holes ps := by
  induction N using Nat.strongRecOn generalizing ps x with
  | ind N ih =>
    by_cases eq : ps.length = 28
    · have hh : certify (bucket unit ps) ps.length (bound ps.length) unit [] data28 = true := by
        rw [eq]
        exact verify28 _ (bucket_lt unit ps)
      exact certified N (fun qs y h v => ih qs.length h (by omega) qs y rfl v)
        ps unit [] _ data28 (by omega) (normalize x ps valid) (by simp) (.inr (.inr rfl)) hh
    obtain ⟨c,hc⟩ := done ps.length (by omega) eq
    exact certified N (fun qs y h v => ih qs.length h (by omega) qs y rfl v)
      ps unit [] _ c (by omega) (normalize x ps valid) (by simp) (.inl rfl) hc

theorem short_bound (ps : List Step) (x : Word) (hn : ps.length ≤ 28)
    (valid : (trace x ps).Pairwise Apart) : bound ps.length ≤ holes ps :=
  from_checks ps.length hn ps x rfl valid

def after : Word → List Step → Word
  | x, [] => x
  | x, p::ps => after (advance x p) ps

theorem trace_append (x : Word) (ps qs : List Step) :
    trace x (ps ++ qs) = trace x ps ++ trace (after x ps) qs := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp [trace, after, ih, List.append_assoc]

theorem holes_append (ps qs : List Step) : holes (ps ++ qs) = holes ps + holes qs := by
  induction ps with
  | nil => simp [holes]
  | cons p ps ih => simp [holes, ih, Nat.add_assoc]

inductive Capacity : Nat → Nat → Prop where
  | zero (n) : Capacity n 0
  | short (n) (h : n ≤ 28) : Capacity n (bound n)
  | split : Capacity i a → Capacity j b → Capacity (i+j) (a+b)

theorem capacity_bound (h : Capacity n b) (ps : List Step) (x : Word)
    (len : ps.length = n) (valid : (trace x ps).Pairwise Apart) : b ≤ holes ps := by
  induction h generalizing ps x with
  | zero => omega
  | short n hn => subst n; exact short_bound ps x hn valid
  | @split i a j b _ _ ih jh =>
    rw [← List.take_append_drop i ps, trace_append, List.pairwise_append] at valid
    rw [← List.take_append_drop i ps, holes_append]
    exact Nat.add_le_add (ih _ _ (by simp [len]) valid.1)
      (jh _ _ (by simp [len]) valid.2.1)

theorem enough (n : Nat) : ∃ b, Capacity n b ∧ n ≤ 2*b+5 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 28
    · refine ⟨bound n, .short n h, ?_⟩
      unfold bound
      repeat first | omega | split
    · obtain ⟨b,hb,hn⟩ := ih (n-28) (by omega)
      have hc := Capacity.split (Capacity.short 28 (by decide)) hb
      rw [show 28+(n-28) = n by omega] at hc
      exact ⟨14+b, hc, by omega⟩

theorem linear_bound (ps : List Step) (x : Word)
    (valid : (trace x ps).Pairwise Apart) : ps.length ≤ 2*holes ps+5 := by
  obtain ⟨b,hb,hn⟩ := enough ps.length
  have := capacity_bound hb ps x rfl valid
  omega

private theorem row_size (n : Nat) (x : Word) : (row n x).length = n+1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [row, ih]

theorem count_holes (ps : List Step) (x : Word) :
    holes ps + (trace x ps).length = 6*ps.length := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have := ih (advance x p)
    have := p.1.isLt
    simp only [holes, trace, List.length_append, row_size, List.length_cons]
    omega

end ShortHoles

namespace ShortHoles

def digits (x : Word) := [x.a,x.b,x.c,x.d,x.e,x.f,x.g]
def window (x : Word) := (digits x).take 6
def overlap (n : Nat) (x y : Word) :=
  (window x).drop n = (window y).take (6-n)
def move (n : Nat) (x y : Word) : Prop :=
  (digits y).Nodup ∧ (∀ a ∈ digits y, a ∈ digits x) ∧
  overlap n x y ∧ (∀ k < n, ¬overlap k x y) ∧ Apart x y

private theorem forward_two (x y : Word) (h : move 2 x y) :
    ∃ j, y = next x j := by
  obtain ⟨d,s,o,_,v⟩ := h
  have a := v 2
  have e := s y.e (by simp [digits])
  have f := s y.f (by simp [digits])
  have g := s y.g (by simp [digits])
  suffices y = next x 0 ∨ y = next x 1 ∨ y = next x 2 ∨ y = next x 3 ∨ y = next x 4 by
    rcases this with h | h | h | h | h <;> exact ⟨_,h⟩
  clear s v
  cases x; cases y
  simp [digits, overlap, window, next, rot, iter] at *
  grind

private theorem forward_one (x y : Word) (h : move 1 x y) : y = tau x := by
  obtain ⟨d,s,o,_,v⟩ := h
  have a := v 1
  have f := s y.f (by simp [digits])
  have g := s y.g (by simp [digits])
  clear s v
  cases x; cases y
  simp [digits, overlap, window, tau, rot, iter] at *
  grind

private theorem apart_iff (x y : Word) : Apart x y ↔
    x ≠ y ∧ rot x ≠ y ∧ iter rot 2 x ≠ y ∧ iter rot 3 x ≠ y ∧
    iter rot 4 x ≠ y ∧ iter rot 5 x ≠ y ∧ iter rot 6 x ≠ y := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6⟩
  · intro h k
    have : k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 ∨ k.val=6 := by omega
    rcases this with h'|h'|h'|h'|h'|h'|h' <;> rw [h'] <;> grind [iter]

private theorem least_one (x y : Word) :
    (∀ k < 1, ¬overlap k x y) ↔ ¬overlap 0 x y := by simp
private theorem least_two (x y : Word) :
    (∀ k < 2, ¬overlap k x y) ↔ ¬overlap 0 x y ∧ ¬overlap 1 x y := by
  constructor
  · exact fun h => ⟨h 0 (by decide),h 1 (by decide)⟩
  · intro h k hk
    have : k=0 ∨ k=1 := by omega
    rcases this with rfl|rfl <;> grind

theorem distance_one (x y : Word) (d : (digits x).Nodup) :
    move 1 x y ↔ y = tau x := by
  refine ⟨forward_one x y, ?_⟩
  rintro rfl
  cases x
  simp only [move, least_one, apart_iff]
  simp [overlap, window, digits, rot, iter, tau] at *
  grind

set_option maxHeartbeats 2000000 in
theorem distance_two (x y : Word) (d : (digits x).Nodup) :
    move 2 x y ↔ ∃ j, y = next x j := by
  refine ⟨forward_two x y, ?_⟩
  rintro ⟨j,rfl⟩
  cases x
  simp only [move, least_two, apart_iff]
  unfold next
  split <;> simp [overlap, window, digits, rot, iter] at * <;> grind

theorem next_injective (x : Word) (d : (digits x).Nodup) :
    Function.Injective (next x) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  simp [digits] at d
  unfold next at h
  split at h <;> split at h <;> grind

inductive Walk : Word → List Word → Nat → Prop where
  | single : (digits x).Nodup → Walk x [] 1
  | one : (digits x).Nodup → move 1 x y → Walk y ys n → Walk x (y::ys) n
  | two : (digits x).Nodup → move 2 x y → Walk y ys n → Walk x (y::ys) (n+1)

theorem encode (w : Walk x xs n) (v : (x::xs).Pairwise Apart) :
    ∃ ps, ps.length = n ∧ trace x ps = x::xs := by
  induction w with
  | single => exact ⟨[(0,0)],rfl,rfl⟩
  | @two x y ys n d m _ ih =>
    obtain ⟨ps,hl,ht⟩ := ih (List.pairwise_cons.mp v).2
    obtain ⟨j,rfl⟩ := forward_two x y m
    exact ⟨(0,j)::ps, by simp [hl], by simp [trace,row,advance,iter,ht]⟩
  | @one x y ys n d m _ ih =>
    obtain ⟨ps,hl,ht⟩ := ih (List.pairwise_cons.mp v).2
    have := forward_one x y m
    subst y
    cases ps with
    | nil => simp [trace] at ht
    | cons p ps =>
      obtain ⟨i,j⟩ := p
      have sz : i.val+1 < 6 := by
        apply Classical.byContradiction; intro h
        have eq : i.val = 5 := by omega
        have hx : x ∈ tau x :: ys := by
          rw [← ht, trace]
          apply List.mem_append_left
          simp [eq,row,tau]
        exact (List.pairwise_cons.mp v).1 x hx 0 rfl
      refine ⟨(⟨i.val+1,sz⟩,j)::ps, hl, ?_⟩
      change x :: trace (tau x) ((i,j)::ps) = _
      rw [ht]

theorem walk_bounds (w : Walk x xs n) (v : (x::xs).Pairwise Apart) :
    let h := 6*n - (x::xs).length
    (x::xs).length ≤ 6*n ∧ (n ≤ 28 → bound n ≤ h) ∧ n ≤ 2*h+5 ∧
      (∀ b, Capacity n b → b ≤ h) := by
  obtain ⟨ps,rfl,ht⟩ := encode w v
  rw [← ht] at v ⊢
  have hc := count_holes ps x
  have eq : 6*ps.length - (trace x ps).length = holes ps := by omega
  dsimp only
  rw [eq]
  exact ⟨by omega, fun hn => short_bound ps x hn v, linear_bound ps x v,
    fun _ hb => capacity_bound hb ps x rfl v⟩

end ShortHoles
