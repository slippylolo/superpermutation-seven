import SevenPlus.MicroPack
import SevenPlus.MicroFive

namespace Seven.Micro
open ShortHoles Prefix ClassTree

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

def spellToken (t : Token) := (List.range t.2).map fun k => iter tau k t.1
def spell (ts : List Token) := ts.flatMap spellToken
def classKey (x : Word) : W := canonical ((digits x).map (Fin.ofNat 7)) []

theorem key_eq (x : V) : classKey (asWord x) = (cls x).val := by
  rw [classKey,asWord_digits,cls_val]
  simp [completed,Function.comp_def]

private theorem spellRow (r : Row) (h : sized r) :
    spellToken (token r) = (visits r).map asWord := by
  unfold spellToken token visits
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  have hi : k < 6 := Nat.lt_of_lt_of_le (List.mem_range.mp hk) h.2
  change iter tau k (asWord r.1) = asWord (rotate r.1 k)
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters r.1
  unfold asWord
  rw [rotateMarker]
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rotate,List.rotateLeft,eq,tau,iter]

theorem spellRoute (h : Route x rs y) :
    spell (rs.map token) = (states rs).map asWord := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨_,size,z,_,_,tail⟩ := h
    change spellToken (token r) ++ spell (rs.map token) = _
    rw [spellRow r size,ih tail,states_cons,List.map_append]

def restored (y : V) (proto : List Token) :=
  spell (proto.map (rename (labels (asWord y))))
def support (y : V) (proto : List Token) := (restored y proto).map classKey

structure Realization (w : List V) (rs : List Row) (y : V) (proto : List Token) : Prop where
  rotation : Cuts.Rot w (states rs)
  route : Route y rs y
  simpleRows : simple cls (states rs)
  pattern : proto ∈ five :: prototypes
  normalizedEq : normalized y rs = proto
  original : rs.map token = proto.map (rename (labels (asWord y)))
  byLoss : (loss w = 1 ∧ proto = five) ∨
    (loss w = 2 ∧ Rises rs.length rs ∧ proto ∈ prototypes)

theorem Realization.vertices (h : Realization w rs y proto) :
    (states rs).map asWord = restored y proto := by
  rw [restored,←h.original,spellRoute h.route]

theorem Realization.classes (h : Realization w rs y proto) :
    (support y proto).Perm (w.map fun v => (cls v).val) := by
  rw [support,←h.vertices,List.map_map]
  simpa [Function.comp_def,key_eq] using h.rotation.perm.map (fun v => (cls v).val)

theorem Realization.hits_iff (h : Realization w rs y proto) (c : K) :
    hits cls w c ↔ c.val ∈ support y proto := by
  rw [h.classes.mem_iff]
  constructor
  · intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  · intro hit
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨v,hv,Subtype.ext eq⟩

theorem lightSmallCycle (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (low : Cuts.light w 2) (prof : smallProfile w) :
    ∃ rs y proto, Realization w rs y proto := by
  have np : cycleCost w ≠ 1 := by unfold smallProfile at prof; omega
  obtain ⟨r,rs,rot,h⟩ := packLight w sp len low np
  have lossEq : loss (states (r::rs)) = loss w := by
    unfold loss
    rw [rot.cost,rot.perm.length_eq]
  have profileRows : smallProfile (states (r::rs)) := by
    simpa only [smallProfile,rot.cost,lossEq] using prof
  have nd := (rot.perm.map cls).nodup_iff.mpr sp
  obtain ⟨a,b,y,cut,rt,shape,recon,sep⟩ := smallCycle _ _ h nd profileRows
  have shift : Cuts.Rot w (states (b++a)) := by
    rw [cut,states,List.flatMap_append] at rot
    rw [states,List.flatMap_append]
    exact rotateBlocks _ _ rot
  have same : (r::rs).length = (b++a).length := by simp [cut,Nat.add_comm]
  rw [lossEq,same] at sep
  exact ⟨b++a,y,_,shift,rt,(shift.perm.map cls).nodup_iff.mpr sp,shape,rfl,recon,sep⟩

theorem configSmallCycle (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (w : List V) (mem : w ∈ q.ws) (prof : smallProfile w) :
    ∃ rs y proto, Realization w rs y proto := by
  obtain ⟨nd,len⟩ := treeCycles q.tree w mem
  exact lightSmallCycle w nd len ((noHeavy q lim lb).2 _ mem) prof

theorem loss_eq (w : List V) : loss w = -Cuts.gain w := by
  unfold loss Cuts.gain Cuts.mass
  omega

theorem configSupport (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws)
    (prof : (cycleCost w = 6 ∧ Cuts.gain w = -1) ∨
      ((cycleCost w = 11 ∨ cycleCost w = 13) ∧ Cuts.gain w = -2)) :
    ∃ y proto, proto ∈ five :: prototypes ∧
      (∀ c : K, hits cls w c ↔ c.val ∈ support y proto) := by
  have small : smallProfile w := by unfold smallProfile; rw [loss_eq]; omega
  obtain ⟨rs,y,proto,h⟩ := configSmallCycle q lim lb w mem small
  exact ⟨y,proto,h.pattern,h.hits_iff⟩

end Seven.Micro
