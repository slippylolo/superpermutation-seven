import SevenPlus.LossMean

namespace Seven.SmallLoss
open ShortHoles Prefix ClassTree
open Micro (tokens token Route normalized rename name_unit after_name tokens_name)

theorem classifyOpening (h : check d = true) (closed : Route x rs x)
    (sp : simple cls (states rs)) (size : (states rs).length = 5*rs.length + target d)
    (len : rs.length ≤ quota d) (rise : Rises d rs) :
    normalized x rs ∈ patterns d ∧
      rs.map token = (normalized x rs).map (rename (labels (asWord x))) := by
  obtain ⟨ps,cycle,visits,rows⟩ := Micro.encodeRoute closed
  have count : ps.length = rs.length := by
    simpa [Micro.tokens_length] using congrArg List.length rows
  have ok := viability (asWord x) ps d [] rs rows rise size
  have apart := normalize _ _ (visits.symm ▸ asWord_simple _ sp)
  have cl : after unit ps = unit := by
    rw [←name_unit x,after_name,cycle]
  have eq : normalized x rs = tokens unit ps := by
    rw [normalized,←rows,←tokens_name,name_unit]
  rw [eq]
  refine ⟨sound d ps (quota d) _ 0 0 [] {} (by omega) ok cl apart (by simp [Fresh]) h,?_⟩
  rw [←rows,←tokens_name]
  rfl

private theorem rotateBlocks (a b : List V) (h : Cuts.Rot w (a++b)) :
    Cuts.Rot w (b++a) := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x xs ih =>
    have step : ∀ l : List V, Cuts.Rot w (x::l) → Cuts.Rot w (l++[x]) := by
      intro l hx
      cases l with
      | nil => exact hx
      | cons y ys => exact .step hx
    have hh := step (xs++b) h
    rw [List.append_assoc] at hh
    simpa [List.append_assoc] using ih _ hh

def inRange (c : Int) (d : Nat) := d ≤ 4 ∧ (c+4*(d:Int)<25 ∨ c<14)

private theorem numbers (hd : d ≤ 4) (h : n ≤ quota d) (size : b=5*n+target d) :
    0 ≤ (quota d:Int)*b - ((5*quota d+target d:Nat):Int)*n := by
  have e : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [quota,target] at * <;> omega

structure Shape (w : List V) (d : Nat) (rs : List Row) (y : V) (p : List Micro.Token) : Prop where
  rotation : Cuts.Rot w (states rs)
  route : Route y rs y
  rises : Rises d rs
  cost : cycleCost w = rs.length+1
  loss : Micro.loss w = d
  pattern : p ∈ patterns d
  normalizedEq : normalized y rs = p
  original : rs.map token = p.map (rename (labels (asWord y)))

theorem Shape.vertices (h : Shape w d rs y p) :
    (states rs).map asWord = Micro.restored y p := by
  rw [Micro.restored,←h.original,Micro.spellRoute h.route]

theorem Shape.classes (h : Shape w d rs y p) :
    (Micro.support y p).Perm (w.map fun v => (cls v).val) := by
  rw [Micro.support,←h.vertices,List.map_map]
  simpa [Function.comp_def,Micro.key_eq] using h.rotation.perm.map (fun v => (cls v).val)

theorem Shape.hits_iff (h : Shape w d rs y p) (c : K) :
    hits cls w c ↔ c.val ∈ Micro.support y p := by
  rw [h.classes.mem_iff]
  constructor
  · intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  · intro hit
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨v,hv,Subtype.ext eq⟩

theorem lightOfCheck (h : check d = true) (sp : simple cls w) (two : 2 ≤ w.length)
    (low : Cuts.light w 2) (np : cycleCost w ≠ 1)
    (loss : Micro.loss w = d) (rng : inRange (cycleCost w) d) :
    ∃ rs y p, Shape w d rs y p := by
  obtain ⟨r,rs,rot,seams⟩ := Micro.packLight w sp two low np
  have c := Micro.costProfile seams
  rw [rot.cost] at c
  have n : (r::rs).length ≤ quota d := by
    unfold inRange at rng
    unfold quota
    omega
  have size : (states (r::rs)).length = 5*(r::rs).length+target d := by
    rw [rot.perm.length_eq]
    have := rng.1
    unfold Micro.loss at loss
    unfold target
    omega
  have ne : rs ≠ [] := by
    intro eq
    have hi := seams.size.2
    have := rng.1
    simp [eq,states,visits,target] at size
    omega
  have closed := Micro.closedRoute seams ((rot.perm.map cls).nodup_iff.mpr sp) ne
  have total : 0 ≤ deviation d (r::rs) := numbers rng.1 n size
  obtain ⟨a,b,eq,rise⟩ := rotate_mean total
  rw [eq] at closed
  obtain ⟨y,left,right⟩ := (Micro.route_append _ _ _ _).mp closed
  have route := (Micro.route_append y y b a).mpr ⟨r.1,right,left⟩
  have shift : Cuts.Rot w (states (b++a)) := by
    rw [eq,states,List.flatMap_append] at rot
    rw [states,List.flatMap_append]
    exact rotateBlocks _ _ rot
  have same : (r::rs).length = (b++a).length := by simp [eq,Nat.add_comm]
  have eqSize : (states (b++a)).length = 5*(b++a).length+target d := by
    rw [shift.perm.length_eq,←rot.perm.length_eq,←same]
    exact size
  obtain ⟨hm,he⟩ := classifyOpening h route ((shift.perm.map cls).nodup_iff.mpr sp)
    eqSize (by omega) rise
  exact ⟨b++a,y,_,shift,route,rise,by omega,loss,hm,rfl,he⟩

theorem configOfCheck (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) (d : Nat) (loss : Micro.loss w = d)
    (rng : inRange (cycleCost w) d) (ok : check d = true) :
    ∃ rs y p, Shape w d rs y p := by
  obtain ⟨sp,len⟩ := Micro.treeCycles q.tree w mem
  exact lightOfCheck ok sp len ((Micro.noHeavy q hi lb).2 _ mem) np loss rng


theorem zeroCount : zeroPatterns.length = 26 := by decide +kernel

theorem Shape.cases (h : Shape w d rs y p) :
    (d=0 ∧ (cycleCost w=23 ∨ cycleCost w=24) ∧ p ∈ zeroPatterns) ∨
    (d=1 ∧ cycleCost w=6 ∧ p=Micro.five) ∨
    (d=2 ∧ (cycleCost w=11 ∨ cycleCost w=13) ∧ p ∈ Micro.prototypes) := by
  have eq : rs.length = p.length := by
    simpa [normalized] using congrArg List.length h.normalizedEq
  have c := h.cost
  have mem := h.pattern
  match d with
  | 0 =>
    have all : zeroPatterns.all (fun t => decide (t.length=22 ∨ t.length=23)) = true :=
      by decide +kernel
    have sz := of_decide_eq_true (List.all_eq_true.mp all _ mem)
    exact .inl ⟨rfl,by omega,mem⟩
  | 1 =>
    have same : p=Micro.five := by simpa [patterns] using mem
    have sz : p.length=5 := by rw [same]; rfl
    exact .inr (.inl ⟨rfl,by omega,same⟩)
  | 2 =>
    have all : Micro.prototypes.all (fun t => decide (t.length=10 ∨ t.length=12)) = true :=
      by decide +kernel
    have sz := of_decide_eq_true (List.all_eq_true.mp all _ mem)
    exact .inr (.inr ⟨rfl,by omega,mem⟩)
  | _+3 => simp [patterns] at mem

end Seven.SmallLoss
