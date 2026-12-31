import Ports

namespace Seven.PositiveBridge.High.Orbit

def brief (n : Nat) : Nat :=
  if n < 6 then 0 else if n < 10 then 2 else if n < 14 then 4
  else if n < 17 then 6 else if n < 21 then 8 else if n < 25 then 10
  else if n < 28 then 12 else 14
def bound (n : Nat) := 14*(n/28)+brief (n%28)

def gap (n : Nat) := max (bound n) (max ((5*n-36)/8) (max ((3*n-19)/5) ((4*n-20)/7)))
def holes (xs : Path) := 6*xs.length-size xs

def shape (n h : Nat) : Bool :=
  let c := n+1
  let g := n-h-6
  decide (36≤c ∧ c≤136 ∧ 0<g ∧ 3*(g+6)≤n ∧ 8*g+75≤3*c ∧ 2*g+30≤c ∧ c≤4*g+24 ∧ c≤2*g+72 ∧ h≤95)

def shapes := (List.range 136).flatMap fun n=> ((List.range 96).filter (shape n)).map fun h=>(n,h)

def bucket (exact : Bool) (p : Nat × Nat) :=
  if exact then shapes.idxOf p else p.2*720/p.1-480

structure Profile where
  n : Nat
  h : Nat
  label : Nat

def tag (exact : Bool) (p : Nat × Nat) : Profile := ⟨p.1,p.2,2^bucket exact p⟩
def profiles (exact : Bool) := shapes.map (tag exact)

def mask (ps : List Profile) (use : Profile → Bool) :=
  ps.foldl (fun acc p=> if use p then acc ||| p.label else acc) 0

theorem mask_bit (e : p∈shapes) (ok : use (tag exact p) = true) :
    (mask (profiles exact) use).testBit (bucket exact p) := by
  let i := bucket exact p
  have h : ∀ (ps : List Profile) a, tag exact p∈ps ∨ Nat.testBit a i →
      (ps.foldl (fun a v=>if use v then a ||| v.label else a) a).testBit i := by
    intro ps a t
    induction ps generalizing a with
    | nil => simpa using t
    | cons v ps ih =>
      rw [List.foldl_cons]
      apply ih
      rcases t with m|b
      · rcases List.mem_cons.mp m with eq|m
        · subst v
          right
          simp [ok,show (tag exact p).label=2^i from rfl,Nat.testBit_or]
        · exact .inl m
      · right; split <;> simp [b,Nat.testBit_or]
  exact h _ _ (.inl (List.mem_map.mpr ⟨p,e,rfl⟩))

def field (f : Nat → Nat → Nat) : Array (Array Nat) :=
  Array.ofFn fun n : Fin 136 => Array.ofFn fun h : Fin 96 => f n h

@[inline] def lookup (t : Array (Array Nat)) (n h : Nat) := (t[n]?.getD #[])[h]?.getD 0

theorem field_eq (a : n<136) (b : h<96) : lookup (field f) n h=f n h := by simp [lookup,field,a,b]

def room (n h : Nat) (p : Profile) :=
  decide (n≤p.n ∧ h+gap (p.n-n)≤p.h ∧ p.h≤h+5*(p.n-n))

def tilt (back : Bool) (n h : Nat) (p : Profile) :=
  if back then decide (n*p.h≤h*p.n) else decide (h*p.n≤n*p.h)

def done (n h : Nat) (p : Profile) := p.n==n && p.h==h

structure Field where
  allows : Array (Array Nat)
  front : Array (Array Nat)
  rear : Array (Array Nat)
  finish : Array (Array Nat)

def build (exact : Bool) : Field :=
  let ps:=profiles exact
  let tab := fun f=>field fun n h=> mask ps (f n h)
  ⟨tab room,tab (tilt false),tab (tilt true),tab done⟩

end Seven.PositiveBridge.High.Orbit
