import SevenPlus.Reflect
import SevenPlus.Counterexample

namespace Seven.Reflection
open ClassTree Prefix

def flip (xs : List V) := xs.reverse.map rev

@[simp] theorem flip_cons (x : V) (xs : List V) : flip (x::xs) = flip xs ++ [rev x] := by
  simp [flip]
@[simp] theorem flip_length (xs : List V) : (flip xs).length = xs.length := by simp [flip]

def mirror (a : K) : K := ⟨a.val.reverse,(List.reverse_perm _).trans a.property⟩
@[simp] theorem twice (a : K) : mirror (mirror a) = a := Subtype.ext (List.reverse_reverse _)

theorem hit_flip (xs : List V) (a : K) : hits cls (flip xs) a ↔ hits cls xs (mirror a) := by
  have key : ∀ v, cls (rev v) = mirror (cls v) := fun v => Subtype.ext (rev_cls v)
  simp only [flip,hits,List.map_map,List.mem_map,List.mem_reverse,Function.comp_apply,key]
  constructor
  · rintro ⟨v,m,h⟩; exact ⟨v,m,by rw [←h,twice]⟩
  · rintro ⟨v,m,h⟩; exact ⟨v,m,by rw [h,twice]⟩

theorem tree_flip (ws : List (List V)) (R : K → Prop) (h : attaches cls R ws) :
    attaches cls (R ∘ mirror) (ws.map flip) := by
  induction ws generalizing R with
  | nil => exact fun a => h (mirror a)
  | cons w ws ih =>
    obtain ⟨sp,⟨a,one⟩,⟨b,hb,nb⟩,tail⟩ := h
    have eq : grow cls (R ∘ mirror) (flip w) = grow cls R w ∘ mirror := by
      funext x; simp [grow,hit_flip]
    refine ⟨rev_simple _ sp,⟨mirror a,?_⟩,⟨mirror b,by simpa [hit_flip],by simpa⟩,?_⟩
    · intro x
      simp only [Function.comp_apply,hit_flip,one]
      constructor
      · intro t; rw [←t,twice]
      · intro t; rw [t,twice]
    · rw [eq]; exact ih _ tail

def swap (q : Config) : Config where
  p := flip q.p
  ws := q.ws.map flip
  nonempty := by simp [flip,q.nonempty]
  distinct := rev_simple _ q.distinct
  tree := by
    have eq : hits cls (flip q.p) = hits cls q.p ∘ mirror := by funext a; simp [hit_flip]
    rw [eq]; exact tree_flip _ _ q.tree

def symmetric (f : V → V → Nat) := ∀ x y, f (rev y) (rev x) = f x y

theorem path_flip (f : V → V → Nat) (sym : symmetric f) (xs : List V) :
    path f (flip xs) = path f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [flip_cons,flip_cons,List.append_assoc,List.singleton_append,pathJoin]
      rw [flip_cons] at ih
      simp only [path,ih,sym x y,Nat.add_zero]
      omega

private theorem via_tail (f : V → V → Nat) (x y z : V) (ws : List V) :
    via f x (ws ++ [y]) z = via f x ws y + f y z := by
  induction ws generalizing x with
  | nil => rfl
  | cons a as ih => simp [via,ih,Nat.add_assoc]

theorem via_flip (f : V → V → Nat) (sym : symmetric f) (x y : V) (xs : List V) :
    via f (rev y) (flip xs) (rev x) = via f x xs y := by
  induction xs generalizing x with
  | nil => exact sym x y
  | cons z zs ih => rw [flip_cons,via_tail,ih,via,sym x z,Nat.add_comm]

theorem tour_flip (f : V → V → Nat) (sym : symmetric f) (xs : List V) :
    tour f (flip xs) = tour f xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have t := via_flip f sym x x xs
    rw [flip_cons]
    cases h : flip xs with
    | nil => simpa [tour,h] using t
    | cons y ys =>
      rw [h,via] at t
      simp only [List.cons_append,tour]
      rw [via_tail]; omega

theorem tours_flip (f : V → V → Nat) (sym : symmetric f) (ws : List (List V)) :
    tours f (ws.map flip) = tours f ws := by
  simp [tours,Function.comp_def,tour_flip f sym]

@[simp] theorem cycle_flip (w : List V) : cycleCost (flip w) = cycleCost w := by
  simp [cycleCost,tour_flip delta rev_delta]

@[simp] theorem gain_flip (w : List V) : Cuts.gain (flip w) = Cuts.gain w := by
  simp [Cuts.gain,Cuts.mass]

@[simp] theorem size_swap (q : Config) : (swap q).p.length = q.p.length := flip_length _

@[simp] theorem cost_swap (q : Config) : (swap q).cost = q.cost := by
  rw [costEqTravel,costEqTravel]
  simp [Config.travel,swap,tours_flip delta rev_delta,path_flip delta rev_delta]

@[simp] theorem nonpure_swap (q : Config) : nonpureSize (swap q) = nonpureSize q := by
  simp [nonpureSize,swap,List.filter_map,Function.comp_def]

theorem min_swap (q : Config) (h : q.minimal) : (swap q).minimal := by
  intro t; simpa using h t

theorem noPositive_swap (q : Config) (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0) :
    ∀ w ∈ (swap q).ws, Cuts.gain w ≤ 0 := by
  intro w m; obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  simpa using np x h

theorem discount_swap (q : Config) :
    Cuts.discounted (swap q).p (swap q).ws = Cuts.discounted q.p q.ws := by
  have h : symmetric Cuts.extra := by intro x y; simp [Cuts.extra,rev_delta]
  have m : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,rev_delta]
  have sc : ∀ w, Cuts.surcharge (flip w) = Cuts.surcharge w := by
    intro w; rw [Cuts.surcharge_eq,Cuts.surcharge_eq,tour_flip _ m]
  have eq := cost_swap q
  unfold Config.cost at eq
  unfold Cuts.discounted; rw [eq]
  simp [swap,Cuts.surplus,Cuts.total,Function.comp_def,tours_flip _ h,path_flip _ h,sc]
end Seven.Reflection
