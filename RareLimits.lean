import ThreeResult
import SoloHoCycleMean
import SevenPlus.MicroLineSound
import SoloHoBounded
import SoloEnds
import Edge26Accepted
import Edge26Bounded
import SoloBoundary
import TwoExclude
import SevenPlus.Remaining
import ClaimFocus
import PeakSplit

section

namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early.LossTest

theorem costOfRest (a : Account q w ks s ell) (has : q.ws ≠ [w]) : 1 ≤ s := by
  obtain ⟨rest,perm,e,_⟩ := a.other
  have non : rest ≠ [] := by
    intro z
    rw [z] at perm
    cases t : q.ws with
    | nil => simp [t] at perm
    | cons y ys =>
      have := perm.length_eq
      have ey := perm.mem_iff.mp (show y ∈ q.ws by simp [t])
      simp [t] at this ey
      exact has (by simp_all)
  have each : ∀ x ∈ rest, 1 ≤ cycleCost x := by
    intro x m
    obtain ⟨sp,n⟩ := Micro.treeCycles q.tree _ (perm.mem_iff.mpr (.tail _ m))
    exact (pureSize x sp n).1
  cases rest with
  | nil => contradiction
  | cons x xs =>
    have := each _ (.head _)
    have nn : 0 ≤ total cycleCost xs := Payment.sumNonneg cycleCost xs (by
      intro y m
      have := each _ (.tail _ m)
      omega)
    rw [total_cons] at e
    omega

theorem threeBound (e : Reflection.Eligible q rs b) (a : Account q w ks s ell)
    (h : cycleCost w=3) : Micro.loss w = 6 ∧ 1 ≤ s := by
  obtain ⟨v,y,_,pm,_⟩ := threeOnly e a.mem h
  have len : w.length=10 := by rw [←pm.length_eq];simp [Prefix.visits]
  refine ⟨?_,costOfRest a (threeNotAlone e h)⟩
  unfold Micro.loss
  omega
end Seven.SoloLoss

end

section

namespace Seven.SoloHoLoss
open ShortHoles Prefix ClassTree
open Micro (tokens token Route normalized rename name_unit after_name tokens_name)

theorem classifyOpening (h : check d = true) (closed : Route x rs x)
    (sp : simple cls (states rs)) (size : (states rs).length = 5*rs.length + target d)
    (len : rs.length ≤ quota d) (rise : Rises d rs) (wanted : 3 ≤ rs.length) :
    normalized x rs ∈ patterns d ∧
      rs.map Micro.token = (normalized x rs).map (rename (labels (asWord x))) := by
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
  refine ⟨sound d ps (quota d) _ 0 0 [] {} (by omega) ok cl apart (by simp [Fresh]) h (by omega),?_⟩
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

def inRange (c : Int) (d : Nat) := (d=5 ∨ d=6) ∧ 4 ≤ c ∧ c ≤ 1+quota d

private theorem numbers (hd : d=5 ∨ d=6) (h : n ≤ quota d) (size : b=5*n+target d) :
    0 ≤ (quota d:Int)*b - ((5*quota d+target d:Nat):Int)*n := by
  rcases hd with rfl|rfl <;> simp [quota,target] at * <;> omega

structure Shape (w : List V) (d : Nat) (rs : List Row) (y : V) (p : List Micro.Token) : Prop where
  rotation : Cuts.Rot w (states rs)
  route : Route y rs y
  rises : Rises d rs
  cost : cycleCost w = rs.length+1
  loss : Micro.loss w = d
  pattern : p ∈ patterns d
  normalizedEq : normalized y rs = p
  original : rs.map Micro.token = p.map (rename (labels (asWord y)))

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
    omega
  have size : (states (r::rs)).length = 5*(r::rs).length+target d := by
    rw [rot.perm.length_eq]
    have := rng.1
    unfold Micro.loss at loss
    unfold target
    omega
  have ne : rs ≠ [] := by
    intro eq
    rw [eq] at c
    have := rng.2.1
    simp at c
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
    eqSize (by omega) rise (by have := rng.2.1;omega)
  exact ⟨b++a,y,_,shift,route,rise,by omega,loss,hm,rfl,he⟩

theorem configOfCheck (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) (d : Nat) (loss : Micro.loss w = d)
    (rng : inRange (cycleCost w) d) (ok : check d = true) :
    ∃ rs y p, Shape w d rs y p := by
  obtain ⟨sp,len⟩ := Micro.treeCycles q.tree w mem
  exact lightOfCheck ok sp len ((Micro.noHeavy q hi lb).2 _ mem) np loss rng

end Seven.SoloHoLoss

end

section

namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early.LossTest Dense Prefix

theorem highCase (h : Reflection.Eligible q rs b) (a : Account q w ks s ell)
    (loss : 5 ≤ Micro.loss w) :
    (cycleCost w=3 ∧ Micro.loss w=6 ∧ 1 ≤ s) ∨
      (31 ≤ cycleCost w+4*Micro.loss w ∧ (Micro.loss w=5 → 16 ≤ cycleCost w)) := by
  have hi := Two.eligible h a.mem
  have lo := a.cost
  by_cases special : cycleCost w=3
  · exact .inl ⟨special,threeBound h a special⟩
  apply Or.inr
  apply Classical.byContradiction;intro bad
  let d := (Micro.loss w).toNat
  have val : Micro.loss w = d := by unfold d;omega
  have rng : SoloHoLoss.inRange (cycleCost w) d := by
    unfold SoloHoLoss.inRange SoloHoLoss.quota
    split <;> omega
  have ok := List.all_eq_true.mp SoloHoLoss.walked d (by simpa using rng.1)
  obtain ⟨_,_,_,sh⟩ := SoloHoLoss.configOfCheck q (Int.le_of_eq h.2.2.1) h.2.2.2.1 a.mem
    (by omega) d val rng ok
  have := sh.pattern
  simp [SoloHoLoss.patterns] at this

theorem highEnds (h : Reflection.Eligible q rs root) (a : Account q w [u] s ell)
    (loss : 5 ≤ Micro.loss w) :
    ∃ original z l f b t, Solo q w s ell original z l f b t ∧
      31 ≤ Ends.D z ∧
      ((cycleCost w=3 ∧ Micro.loss w=6 ∧ 1 ≤ s ∧ s ≤ 2 ∧ ell=0) ∨
        (33 ≤ Ends.D z ∧ 26 ≤ l.length ∧ 26 ≤ t.length)) := by
  have k := highCase h a loss
  have rc := a.restCost
  have rl := a.restLoss
  obtain ⟨original,z,l,f,b,t,v⟩ := solo a (by omega)
  have score := v.value
  refine ⟨original,z,l,f,b,t,v,by omega,?_⟩
  by_cases gap : 33 ≤ Ends.D z
  · have base : 26 ≤ l.length := by
      apply Classical.byContradiction; intro bad
      have bound := LongScan.height_bound (v.interval.cuts.left ▸ v.interval.valid).parts.1
        (n:=25) (by omega)
      change Ends.D l ≤ 32 at bound
      have := v.interval.cuts.peaks.1
      omega
    exact .inr ⟨gap,base,Nat.le_trans base v.interval.longer⟩
  · exact .inl (by omega)
end Seven.SoloLoss

end

section

namespace Seven.Edge26Loss
open ClassTree

theorem boundary (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (cost : 3 ≤ cycleCost w) (nn : 0 ≤ Micro.loss w)
    (not14 : cycleCost w ≠ 14)
    (above : 25 ≤ cycleCost w + 4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    27 ≤ cycleCost w + 4*Micro.loss w := by
  have prev := SoloLoss.boundary q hi lb mem (by omega) nn above
  apply Classical.byContradiction; intro bad
  let d := (Micro.loss w).toNat
  have loss : Micro.loss w = d := by unfold d;omega
  have rng : inRange (cycleCost w) d := by unfold inRange;omega
  have ok := List.all_eq_true.mp walked d (List.mem_range.mpr (by have := rng.1;omega))
  obtain ⟨xs,y,p,sh⟩ := configOfCheck q hi lb mem (by omega) d loss rng ok
  have test := List.all_eq_true.mp checkedPrices _ sh.pattern
  have length : p.length=xs.length := by rw [←sh.normalizedEq]; simp [Micro.normalized]
  have count := sh.cost
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  exact blockOne data q hi mem sh (test.resolve_left (by omega))
theorem unique (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (c : cycleCost w=14) (d : Micro.loss w=3) :
    ∃ xs y, Shape w 3 xs y special := by
  have ok := List.all_eq_true.mp walked 3 (by decide)
  obtain ⟨xs,y,p,sh⟩ := configOfCheck q hi lb mem (by omega) 3 d (by simp [inRange,c]) ok
  have test := List.all_eq_true.mp checkedPrices _ sh.pattern
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with ⟨rfl,_⟩|good
  · exact ⟨xs,y,sh⟩
  · exact (blockOne data q hi mem sh good).elim
end Seven.Edge26Loss

end

section

namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early.LossTest Dense Prefix
theorem strong (h : Reflection.Eligible q rs b) (a : Account q w ks s ell)
    (exception : ¬ (cycleCost w = 14 ∧ Micro.loss w = 3))
    (above : 25 ≤ cycleCost w+4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    27 ≤ cycleCost w+4*Micro.loss w := by
  have := Two.eligible h a.mem
  have := a.cost
  by_cases eq : cycleCost w=14
  · omega
  exact Edge26Loss.boundary q (Int.le_of_eq h.2.2.1) h.2.2.2.1 a.mem (by omega) a.loss eq above

theorem ends (h : Reflection.Eligible q rs root) (a : Account q w [u] s ell)
    (exception : ¬ (cycleCost w = 14 ∧ Micro.loss w = 3))
    (above : 25 ≤ cycleCost w+4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    ∃ original z l f b t, Solo q w s ell original z l f b t ∧ 30 ≤ Ends.D z ∧
      24 ≤ l.length ∧ 24 ≤ t.length := by
  have high := strong h a exception above
  obtain ⟨original,z,l,f,b,t,v⟩ := solo a (by omega)
  have drift : 30 ≤ Ends.D z := by have := v.value; have := a.restCost;have := a.restLoss;omega
  have base : 24 ≤ l.length := by
    apply Classical.byContradiction; intro bad
    have bound := LongScan.height_bound (v.interval.cuts.left ▸ v.interval.valid).parts.1 (n:=23) (by omega)
    change Ends.D l ≤ 29 at bound
    have := v.interval.cuts.peaks.1
    omega
  exact ⟨original,z,l,f,b,t,v,drift,base,Nat.le_trans base v.interval.longer⟩
end Seven.SoloLoss

namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early.LossTest Dense Prefix

theorem dichotomy (h : Reflection.Eligible q rs b) (a : Account q w ks s ell)
    (above : 25 ≤ cycleCost w+4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    27 ≤ cycleCost w+4*Micro.loss w ∨ (cycleCost w=14 ∧ Micro.loss w=3) := by
  by_cases exception : cycleCost w=14 ∧ Micro.loss w=3
  · exact Or.inr exception
  · exact Or.inl (strong h a exception above)
end Seven.SoloLoss

end

section

namespace Seven.Cost137
open ClassTree Prefix Reflection Cuts.Early.LossTest

def Stamp (w : List V) (s : Int) :=
  let c := cycleCost w
  let d := Micro.loss w
  3 ≤ c ∧ (27 ≤ c+4*d ∨ (c=14 ∧ d=3)) ∧
  ((d ≤ 4 ∧ 14 ≤ c) ∨
    (5 ≤ d ∧ ((c=3 ∧ d=6 ∧ 1 ≤ s) ∨ (31 ≤ c+4*d ∧ (d=5 → 16 ≤ c)))))

theorem stamp (h : Eligible q rs b) (a : Account q w ks s l)
    (bad : ¬ Micro.smallProfile w) : Stamp w s := by
  have lim := Int.le_of_eq h.2.2.1
  have lb := h.2.2.2.1
  have not2 := Two.eligible h a.mem
  have minimum : 3 ≤ cycleCost w := by have := a.cost;omega
  by_cases high : 5 ≤ Micro.loss w
  · exact ⟨minimum,SoloLoss.dichotomy h a (.inr high),.inr ⟨high,SoloLoss.highCase h a high⟩⟩
  have low : Micro.loss w ≤ 4 := by omega
  rcases ZeroLoss.alternatives q lim lb a.mem (by omega) a.loss low with ⟨n,k⟩|known
  · exact ⟨minimum,SoloLoss.dichotomy h a (.inl k),.inl ⟨low,n⟩⟩
  · apply False.elim
    apply bad
    unfold Micro.smallProfile
    omega

end Seven.Cost137

end

section

namespace Seven.Cost137
open ClassTree Reflection Cuts.Early.LossTest

noncomputable def rare (w : List V) : Int := by
  classical exact if cycleCost w = 1 ∨ Micro.smallProfile w then 0 else 1

def threes (w : List V) : Int := if cycleCost w = 3 then 1 else 0

def Budget (k r t c d : Int) : Prop :=
  0 ≤ t ∧ t ≤ r ∧ r ≤ k ∧ 3*r ≤ c ∧ 6*t ≤ d ∧
  27*r ≤ c+5*d ∧ 57*t + 66*(r-t) + 3*(k-r) ≤ 3*c+8*d

theorem debit (h : Eligible q rs b) (member : w∈q.ws) :
    Budget 1 (rare w) (threes w) (cycleCost w) (Micro.loss w) := by
  have d := h.2.2.2.2.1 w member
  unfold Cuts.gain Cuts.mass at d
  have pos : 0 ≤ Micro.loss w := by unfold Micro.loss;omega
  by_cases ordinary : cycleCost w=1 ∨ Micro.smallProfile w
  · rw [show rare w=0 by simp [rare,ordinary]]
    unfold Micro.smallProfile at ordinary
    unfold Budget threes
    split <;> omega
  have nw : cycleCost w ≠ 1 := fun e => ordinary (.inl e)
  obtain ⟨ks,s,l,a⟩ := account q (Int.le_of_eq h.2.2.1) h.2.2.2.1 h.2.2.2.2.1 member nw
  have sig := stamp h a (fun hp=>ordinary (.inr hp))
  unfold Stamp at sig
  dsimp only at sig
  rw [show rare w=1 by simp [rare,ordinary]]
  unfold Budget threes
  split <;> omega

theorem debits (h : Eligible q rs b) :
    Budget q.ws.length (Cuts.total rare q.ws) (Cuts.total threes q.ws) (attached q) (loss q) := by
  have fees (xs : Cuts.Strings) (inc : ∀ v∈xs, v∈q.ws) :
      Budget xs.length (Cuts.total rare xs) (Cuts.total threes xs)
        (Cuts.total cycleCost xs) (-Cuts.total Cuts.gain xs) := by
    induction xs with
    | nil => simp [Cuts.total,Budget]
    | cons w ws ih =>
      have dp := debit h (inc w (.head _))
      have dt := ih (fun v m=>inc v (.tail _ m))
      have e : Micro.loss w = -Cuts.gain w := by unfold Micro.loss Cuts.gain Cuts.mass;omega
      rw [e] at dp
      unfold Budget at *
      simp only [List.length_cons,Cuts.total_cons]
      omega
  have eq := Payment.treeCost q.p q.ws
  have same : Cuts.total cycleCost q.ws = attached q := by
    change Payment.sum cycleCost q.ws = attached q
    unfold ClassTree.cost openCost attached at *
    omega
  rw [←same]
  exact fees q.ws (fun _ m=>m)

def tally (q : Config) (rs : List Prefix.Row) :=
  let r := Cuts.total rare q.ws
  let n := Prefix.units (Prefix.terminal rs)
  r ≤ 3 ∧ (2 ≤ r → 79 ≤ n) ∧
  (r=3 → Cuts.total threes q.ws=3 ∧ q.ws.length ≤ 4 ∧ 9 ≤ attached q ∧ attached q ≤ 10 ∧
    loss q=18 ∧ 127 ≤ n)

theorem quotas (h : Eligible q rs b) (a : Account q w ks s l) : tally q rs := by
  have dp := debits h
  unfold Budget at dp
  have hi := (Losses137.profile a).1
  obtain ⟨ca,da⟩ := Losses137.totals a
  have sums := peaks h
  rcases sums.2.2.2.2 with left | right
  · have cap := left.2.2
    have y := h.2.2.2.2.2.exactScore
    have top := sums.2.2.2.1
    unfold tally;dsimp only;omega
  · have sz := right.1
    have three (e : Cuts.total rare q.ws=3) : Cuts.total threes q.ws=3 := by omega
    by_cases eq : Cuts.total rare q.ws=3
    · have := three eq
      have : 18 ≤ loss q := by omega
      unfold tally;dsimp only;omega
    unfold tally;dsimp only;omega
end Seven.Cost137

end
