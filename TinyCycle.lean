import TinyRoute
import SevenPlus.MicroConfig
import TinyChunk06

namespace Seven.Tiny
open ShortHoles Prefix ClassTree
open Micro (token Route normalized rename Seams support restored)

theorem uniqueRows (r : Row) (rs : List Row) (h : Seams r r rs)
    (sp : simple cls (states (r::rs))) (len : (r::rs).length ≤ 20)
    (pos : 0 < Cuts.gain (states (r::rs))) :
    ∃ a b y, r::rs = a++b ∧ Route y (b++a) y ∧ Rises (b++a) ∧
      normalized y (b++a) = prototype ∧
      (b++a).map token = prototype.map (rename (labels (asWord y))) := by
  have c := Micro.costProfile h
  unfold Cuts.gain Cuts.mass at pos
  have size : 5*(r::rs).length+7 ≤ (states (r::rs)).length := by omega
  have ne : rs ≠ [] := by
    intro eq
    have hi := h.size.2
    simp [eq,states,visits] at size
    omega
  exact classifyRotation _ _ (Micro.closedRoute h sp ne) sp size len checked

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

private theorem sizeEq (rs : List Row) (y : V) :
    (states rs).length = ((normalized y rs).map Prod.snd).sum := by
  induction rs <;> simp_all [states,visits,normalized,token,rename]

structure Exceptional (w : List V) (rs : List Row) (y : V) : Prop where
  cost : cycleCost w = 17
  count : w.length = 88
  gain : Cuts.gain w = 2
  rows : rs.length = 16
  rotation : Cuts.Rot w (states rs)
  route : Route y rs y
  rises : Rises rs
  pattern : normalized y rs = prototype
  reconstruction : rs.map token = prototype.map (rename (labels (asWord y)))

theorem Exceptional.vertices (h : Exceptional w rs y) :
    (states rs).map asWord = restored y prototype := by
  rw [restored,←h.reconstruction,Micro.spellRoute h.route]

theorem Exceptional.classes (h : Exceptional w rs y) :
    (support y prototype).Perm (w.map fun v => (cls v).val) := by
  rw [support,←h.vertices,List.map_map]
  simpa [Function.comp_def,Micro.key_eq] using h.rotation.perm.map (fun v => (cls v).val)

theorem Exceptional.hits_iff (h : Exceptional w rs y) (c : K) :
    hits cls w c ↔ c.val ∈ support y prototype := by
  rw [h.classes.mem_iff]
  constructor
  · intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  · intro hit
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨v,hv,Subtype.ext eq⟩

theorem uniqueCheap (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (low : Cuts.light w 2) (limit : cycleCost w ≤ 21) (pos : 0 < Cuts.gain w) :
    ∃ rs y, Exceptional w rs y := by
  have np : cycleCost w ≠ 1 := by
    intro eq
    have := (pureSize w sp len).2 eq
    unfold Cuts.gain Cuts.mass at pos
    omega
  obtain ⟨r,rs,rot,h⟩ := Micro.packLight w sp len low np
  have c := Micro.costProfile h
  rw [rot.cost] at c
  have g : 0 < Cuts.gain (states (r::rs)) := by
    simpa only [Cuts.gain,Cuts.mass,rot.cost,rot.perm.length_eq] using pos
  obtain ⟨a,b,y,cut,rt,rise,shape,recon⟩ :=
    uniqueRows _ _ h ((rot.perm.map cls).nodup_iff.mpr sp) (by omega) g
  have shift : Cuts.Rot w (states (b++a)) := by
    rw [cut,states,List.flatMap_append] at rot
    rw [states,List.flatMap_append]
    exact rotateBlocks _ _ rot
  have same : (r::rs).length = (b++a).length := by simp [cut,Nat.add_comm]
  have num : (b++a).length = 16 := by
    have := congrArg List.length shape
    rw [show prototype.length=16 by decide] at this
    simpa only [normalized,List.length_map] using this
  have size := sizeEq (b++a) y
  rw [shape,shift.perm.length_eq,show (prototype.map Prod.snd).sum=88 by decide] at size
  refine ⟨_,_,by omega,size,?_,num,shift,rt,rise,shape,recon⟩
  unfold Cuts.gain Cuts.mass
  omega

theorem configUncut (q : Config) (mem : w ∈ q.ws) (low : Cuts.light w 2)
    (limit : cycleCost w ≤ 21) (pos : 0 < Cuts.gain w) : ∃ rs y, Exceptional w rs y := by
  obtain ⟨sp,len⟩ := Micro.treeCycles q.tree w mem
  exact uniqueCheap w sp len low limit pos

theorem configPositive (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (limit : cycleCost w ≤ 21) (pos : 0 < Cuts.gain w) :
    ∃ rs y, Exceptional w rs y :=
  configUncut q mem ((Micro.noHeavy q hi lb).2 w mem) limit pos

theorem positiveCostGap (q : Config) (mem : w ∈ q.ws) (low : Cuts.light w 2)
    (pos : 0 < Cuts.gain w) :
    (cycleCost w = 17 ∧ Cuts.gain w = 2) ∨ 22 ≤ cycleCost w := by
  by_cases small : cycleCost w ≤ 21
  · obtain ⟨_,_,h⟩ := configUncut q mem low small pos
    exact .inl ⟨h.cost,h.gain⟩
  · omega

end Seven.Tiny
