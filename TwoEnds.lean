import GateDense
import StemTest
import Ports

section

namespace Seven.PositiveBridge.High

def bottom (c : Nat) : Nat := max ((c-21)/4) (max ((c-71)/2) (c-102))
def upper (c : Nat) : Nat := (3*c-4)/8 - 6

def count : Nat := ((List.range 108).map fun n =>
  let c := 29+n
  upper c + 1 - bottom c).sum

set_option maxRecDepth 16384 in
theorem profiles : count = 1044 := by decide +kernel

theorem exactProfile (c g : Nat) (lo : 29 ≤ c) :
    (bottom c ≤ g ∧ g ≤ upper c) ↔
    (0 < g ∧ 8*(g+6)<3*(c-1) ∧ c ≤ 24+4*g ∧ c ≤ 72+2*g ∧ c ≤ 102+g) := by
  unfold bottom upper
  omega
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Prefix ClassTree

theorem inStems (s : Stems) (ok : checkStems s)
    (path : journey 5251 1000 xs 0 true 0 0) (hi : xs.length ≤ 135)
    (disjoint : xs.Pairwise (fun a b=>claim a &&& claim b=0))
    (poss : possible xs) : xs.take 20 ∈ s := by
  apply Classical.byContradiction
  intro missing
  have stable : allowed (listed s) xs := by
    intro a b eq _
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨n,m⟩ := Bool.and_eq_true_iff.mp found
    have len := of_decide_eq_true n
    rw [eq,←len,List.take_left] at missing
    exact missing m
  rw [checkStems,Sole.stored_eq] at ok
  have complete := guided ok stable path hi disjoint (by simp)
  simp [poss] at complete

theorem coveredStems (stems : Stems) (ok : checkStems stems)
    (h : Candidate q) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 29 ≤ cycleCost j) (top : cycleCost j ≤ 136)
    (hi : 8*(Cuts.gain j+6)<3*(cycleCost j-1))
    (defi : Cuts.Early.deficit j ≤ 24) (s : Cuts.Early.slack j ≤ 72)
    (r : 35 ≤ 137-cycleCost j+Cuts.gain j) (o : Opening j rs y) :
    (pathOf (Rename.normalize y) rs).take 20 ∈ stems := by
  obtain ⟨mn,third,lim,_⟩ := h
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have cycle := o.cost
  unfold Cuts.gain Cuts.mass at pos
  have choose : Chosen q j (a++b) :=
    ⟨mn,third,by rw [eq];exact List.perm_middle,by omega,by omega⟩
  let P := Rename.normalize y
  have poss := possibleOf o P lo hi defi s r
  unfold Cuts.Early.deficit Cuts.gain Cuts.mass at defi
  obtain ⟨way,nd⟩ := ground 5251 1000 (by decide) o choose (by omega) (by omega) (by omega)
  exact inStems _ ok way (by simp;omega) nd poss
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open ClassTree Prefix

structure Survives (s : Stems) (xs : Path) : Prop where
  journey : journey 5251 1000 xs 0 true 0 0
  apart : xs.Pairwise (fun a b=>claim a &&& claim b=0)
  possible : possible xs = true
  prefix20 : xs.take 20 ∈ s
  limit : xs.length ≤ 135
  ids : ∀ r ∈ xs, r.1 < 5040
  segments : ∀ l t a b, xs=l++t → t++l=a++b →
    size a + H a.length ≤ 6*a.length ∧ ∀ f, approved f → pressure f a b.isEmpty

private theorem pathJoin (P : Rename.Perm) (a b : List Row) :
    pathOf P (a++b) = pathOf P a ++ pathOf P b := by simp [pathOf,Lead.ids]

private theorem splitPathOf {P : Rename.Perm} (h : pathOf P rs = xs++ys) :
    ∃ a b, rs=a++b ∧ pathOf P a=xs ∧ pathOf P b=ys := by
  simp only [pathOf,Lead.ids,List.map_map] at h ⊢
  exact List.map_eq_append_iff.mp h

theorem survives (s : Stems) (check : checkStems s)
    (h : Candidate q) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 29 ≤ cycleCost j) (top : cycleCost j ≤ 136)
    (hi : 8*(Cuts.gain j+6)<3*(cycleCost j-1))
    (defi : Cuts.Early.deficit j ≤ 24) (slack : Cuts.Early.slack j ≤ 72)
    (r : 35 ≤ 137-cycleCost j+Cuts.gain j) (o : Opening j rs y) :
    Survives s (pathOf (Rename.normalize y) rs) := by
  obtain ⟨mn,third,lim,_⟩ := h
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have cycle := o.cost
  unfold Cuts.gain Cuts.mass at pos
  have choose : Chosen q j (a++b) :=
    ⟨mn,third,by rw [eq];exact List.perm_middle,by omega,by omega⟩
  let P := Rename.normalize y
  have poss := possibleOf o P lo hi defi slack r
  unfold Cuts.Early.deficit Cuts.gain Cuts.mass at defi
  obtain ⟨way,nd⟩ := ground 5251 1000 (by decide) o choose (by omega) (by omega) (by omega)
  have n : (pathOf P rs).length ≤ 135 := by rw [pathLength];omega
  refine ⟨way,nd,poss,inStems _ check way n nd poss,n,?_,?_⟩
  · intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact Index.vId_lt _
  intro l t a b h₁ h₂
  obtain ⟨u,v,split,el,et⟩ := splitPathOf h₁
  have shift : Closed j (v++u) := (show Closed j (u++v) by rw [←split];exact ⟨o.turn,y,o.route⟩).flip
  rw [←el,←et,←pathJoin] at h₂
  obtain ⟨pre,post,parts,e₁,e₂⟩ := splitPathOf h₂
  have cost : cycleCost j = (pre++post).length+1 := by rw [←parts,cycle,split];simp [Nat.add_comm]
  have e : b.isEmpty = post.isEmpty := by rw [←e₂];cases post <;> rfl
  rw [parts] at shift
  rw [←e₁,e]
  constructor
  · simp only [pathSize,pathLength]
    by_cases emp : pre=[]
    · simp [emp,H,states,ShortHoles.bound]
    have ok := (shift.valid (Micro.treeCycles q.tree j mem).1).parts.1
    have gd := BridgePrice.validGood ok emp
    obtain ⟨n,cost,b,_,_,holes⟩ := cheapBounds _ gd.1 gd.2.1 gd.2.2
    have k := ok.cost emp
    have t : n=pre.length := by omega
    subst n
    have i := holes _ (H_capacity pre.length)
    omega
  intro f passed
  exact fits_pressure q (by omega) choose.perm shift cost f passed P
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Fast

theorem admitted (a : Row) (h : 1 ≤ a.2) (t : a.2 ≤ 6) : a ∈ widths a.1 :=
  List.mem_map.mpr ⟨a.2-1, List.mem_range.mpr (by omega), by simp [Nat.sub_add_cancel h]⟩

private theorem arrives (m : Arrivals) (xs : List (Nat × Row))
    (ok : a ∈ m.getD v [] ∨ (v,a) ∈ xs) :
    a ∈ (xs.foldl feed m).getD v [] := by
  induction xs generalizing m with
  | nil => simpa using ok
  | cons b xs ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at ok
    rcases ok with h|e|h
    · left
      unfold feed
      rw [Std.HashMap.getD_insert]
      split
      · rename_i eq
        rw [eq_of_beq eq]
        exact List.mem_cons_of_mem _ h
      · exact h
    · left
      subst b
      simp [feed]
    · exact Or.inr h

theorem previous (ha : a ∈ widths a.1) (hi : a.1 < 5040) (ok : b ∈ nextRows a) :
    a ∈ prevRows b := by
  refine List.mem_filter.mpr ⟨arrives _ _ (Or.inr ?_), by simpa using ok⟩
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ok
  obtain ⟨k,_,e⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  have va : p.1=b.1 := congrArg Prod.fst e
  exact List.mem_flatMap.mpr ⟨a,List.mem_flatMap.mpr ⟨a.1,List.mem_range.mpr hi,ha⟩,
     List.mem_map.mpr ⟨p,hp,by rw [va]⟩⟩

def passage : Row → Path → Row → Prop
  | a, [], b => b ∈ nextRows a
  | a, r::rs, b => r ∈ nextRows a ∧ passage r rs b

theorem passage_last (h : passage a (xs++[z]) b) : passage a xs z ∧ b ∈ nextRows z := by
  induction xs generalizing a with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨s,t⟩ := ih h.2
    exact ⟨⟨h.1,s⟩,t⟩

private theorem join (j : Nat) (hi : j < 5)
    (hb : b ∈ widths b.1)
    (e : b.1=Index.next (plain.get a.1 a.2).last j)
    (l : a.2=6 → lock (plain.get a.1 a.2).last j=true)
    (r : b.2=6 → lock (plain.get a.1 a.2).last j=true) : b ∈ nextRows a := by
  let w := (plain.get a.1 a.2).last
  refine List.mem_flatMap.mpr ⟨(b.1,lock w j),?_,List.mem_filter.mpr ⟨hb,?_⟩⟩
  · unfold ports
    rw [Sole.stored_eq]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hi,by rw [e]⟩
  by_cases f : lock w j=true
  · simp [f]
  have z : a.2 ≠ 6 := fun u=>f (l u)
  have y : b.2 ≠ 6 := fun u=>f (r u)
  simp [z,y]

theorem routed (h : journey num den (a::xs) v flag n m) : passage a xs seed := by
  induction xs generalizing a v flag n m with
  | nil =>
    obtain ⟨e,_,_,_,_,j,hj,l,eq,t,_,_⟩ := h
    subst v
    exact join j hj (admitted seed (by decide) (by decide)) eq.symm l (fun _=>t)
  | cons b xs ih =>
    obtain ⟨e,_,_,_,_,j,hj,l,q⟩ := h
    subst v
    exact ⟨join j hj (admitted b q.2.1 q.2.2.1) q.1 l q.2.2.2.1,ih q⟩

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Fast

abbrev Choice := Path → Path → Bool

def canClose (close : Choice) (p t : Path) (a b : Row) :=
  !((nextRows a).contains b) || !possible (p++t) || close p t

def ends (back cut close : Choice) : Nat → Path → Path → Row → Row → Bool
  | 0,p,t,a,b => canClose close p t a b
  | d+1,p,t,a,b => canClose close p t a b && (cut p t ||
    if back p t then
      (prevRows b).all fun r=> ends back cut close d p (r::t) a r
    else
      (nextRows a).all fun r=> ends back cut close d (p++[r]) t r b)

theorem journey_width (h : journey u d xs v b n m) (hx : a ∈ xs) : a ∈ widths a.1 := by
  induction xs generalizing v b n m with
  | nil => simp at hx
  | cons x xs ih =>
    obtain ⟨_,lo,hi,_,_,j,_,_,t⟩ := h
    rcases List.mem_cons.mp hx with e|inxs
    · subst a
      exact admitted x lo hi
    · exact ih t inxs

theorem ends_sound {fuel : Nat} {p t u xs : Path} {a b : Row} {back cut close : Choice} (s : Survives stems xs)
    (safe : ∀ p t u, xs=p++u++t → u≠[] → cut p t=false)
    (done : ∀ p t, xs=p++t → close p t=false)
    (split : xs=p++u++t) (arc : passage a u b) (lim : u.length ≤ fuel)
    (pass : ends back cut close fuel p t a b = true) : False := by
  induction fuel generalizing p t a b u with
  | zero =>
    have empty : u=[] := List.length_eq_zero_iff.mp (by omega)
    subst u
    simp only [List.append_nil] at split
    have conn : (nextRows a).contains b = true := List.contains_iff_mem.mpr arc
    have endok := done _ _ split
    have poss := s.possible
    rw [split] at poss
    rw [ends,canClose,conn,poss,endok] at pass
    cases pass
  | succ fuel ih =>
    rw [ends] at pass
    obtain ⟨last,next⟩ := Bool.and_eq_true_iff.mp pass
    by_cases zero : u=[]
    · subst u
      simp only [List.append_nil] at split
      have conn : (nextRows a).contains b = true := List.contains_iff_mem.mpr arc
      have endok := done _ _ split
      have poss := s.possible
      rw [split] at poss
      rw [canClose,conn,poss,endok] at last
      cases last
    rw [safe p t u split zero,Bool.false_or] at next
    split at next
    · obtain h|⟨l,z,e⟩ := List.eq_nil_or_concat u
      · exact zero h
      rw [List.concat_eq_append] at e
      subst u
      obtain ⟨pre,con⟩ := passage_last arc
      have m : z∈xs := by simp [split]
      have hit := previous (journey_width s.journey m) (s.ids _ m) con
      exact ih (p:=p) (t:=z::t) (u:=l) (a:=a) (b:=z) (by simpa [List.append_assoc] using split) pre (by simp at lim;omega)
        (List.all_eq_true.mp next z hit)
    · cases u with
      | nil => exact zero rfl
      | cons z l =>
        exact ih (p:=p++[z]) (t:=t) (u:=l) (a:=z) (b:=b) (by simpa [List.append_assoc] using split) arc.2 (by simp at lim;omega)
          (List.all_eq_true.mp next z arc.1)

def endpoint (a : Row) : Path → Row
  | [] => a
  | r::l => endpoint r l

theorem passage_tail (h : passage a (l++u) b) : passage (endpoint a l) u b := by
  induction l generalizing a with
  | nil => exact h
  | cons r l ih => exact ih h.2

def fromStem (back cut close : Choice) (p : Path) : Bool :=
  ends back cut close (135-p.length) p [] (endpoint seed p) seed

theorem covers (s : Survives stems xs)
    (safe : ∀ p t u, xs=p++u++t → u≠[] → cut p t=false)
    (done : ∀ p t, xs=p++t → close p t=false)
    (hit : fromStem back cut close (xs.take 20)) : False := by
  have lim := s.limit
  have arc : passage (endpoint seed (xs.take 20)) (xs.drop 20) seed := by
    cases xs with
    | nil => have := s.journey; simp [journey] at this
    | cons r l =>
      have a := routed s.journey
      rw [←List.take_append_drop 19 l] at a
      exact passage_tail (a:=r) (l:=l.take 19) (u:=l.drop 19) a
  exact ends_sound s safe done (by simp) arc (by simp;omega) hit

end Seven.PositiveBridge.High

end
