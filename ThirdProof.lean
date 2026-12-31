import HighSound
import RaisedSound
import LowTest
import SevenPlus.SprintSound
import LowRun
import PositiveTests
import SevenPlus.WholeSound
import HighRun
import Gaps
import StemRun
import Narrow
import SparseStart

section

namespace Seven.PositiveBridge.High
open ClassTree Prefix

theorem rejectBetter (cs : List WholeGate.Code) (all : cs.all better) (c : Chosen q j rest)
    (lim : q.cost ≤ 137) (o : Opening j rs y) (P : Rename.Perm)
    (listed : book cs (pathOf P rs)) : False := by
  obtain ⟨f,m,h⟩ := List.any_eq_true.mp listed
  obtain ⟨rate,mask⟩ := Bool.and_eq_true_iff.mp h
  have cost : (f.rows:Int)+1 = cycleCost j := by
    have eq := of_decide_eq_true rate
    simp [pathOf,Lead.ids] at eq
    rw [eq,o.cost]
  let ns := rs.map (Rename.row P)
  have sz : Dense.Sizes ns := by
    intro t hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    obtain ⟨l,r,e⟩ := List.append_of_mem ha
    have r := o.route
    rw [e] at r
    obtain ⟨_,_,k⟩ := (Micro.route_append _ _ _ _).mp r
    exact k.2.1
  have fixed : f.fixed (states ns) := by
    intro i
    have eq : f.mask = (Lead.profile ns).mask := of_decide_eq_true mask
    rw [eq,Lead.mask_rows ns sz]
    constructor
    · rintro ⟨b,hb,e⟩
      rwa [Index.cId_inj e] at hb
    · exact fun h=>⟨i,h,rfl⟩
  have ok := List.all_eq_true.mp all f m
  simp only [better,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pass,strict⟩ := ok
  have cert := paid f pass fixed
  simp only [ns,Rename.states_map] at cert
  have localPrice := cert.pull P
  have bill := localPrice.pressure q lim c.perm (fun k => (o.turn.perm.map cls).mem_iff.mp)
  have zero := Payment.zeroValue _ j (fun k h =>
    localPrice.normal.1 k ((o.turn.perm.map cls).mem_iff.mpr h))
  rw [Rename.full_map,f.full,zero] at bill
  rw [cost] at strict
  omega

theorem lowOfCheck (cs : List WholeGate.Code) (checked : low cs = true)
    (q : Config) (mn : q.minimal) (third : Reflection.tertiary q) (lim : q.cost ≤ 137)
    (lb : 137 ≤ Cuts.discounted q.p q.ws) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 22 ≤ cycleCost j) : 29 ≤ cycleCost j := by
  obtain ⟨rs,y,o⟩ := opening q lim lb mem pos
  have len := o.cost
  unfold Cuts.gain Cuts.mass at pos
  obtain ⟨a,b,e⟩ := List.append_of_mem mem
  have c : Chosen q j (a++b) := ⟨mn,third,by rw [e];exact List.perm_middle,by omega,by omega⟩
  obtain ⟨cov,all⟩ := Bool.and_eq_true_iff.mp checked
  apply Int.le_of_not_gt
  intro small
  have found := foundBy 142 27 27 (by decide) o c (by omega) (by omega)
    (by omega) (by omega) cov
  exact rejectBetter cs all c lim o _ found

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High

theorem passLow (ok : lowTest cs) : low cs = true := by
  obtain ⟨walk,all⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨walk,List.all_eq_true.mpr ?_⟩
  intro c m
  have p := List.all_eq_true.mp all c m
  simp only [direct,Bool.and_eq_true] at p
  simp only [better,payable,Bool.and_eq_true]
  exact ⟨⟨⟨Sprint.sound c p.1.1.1,p.1.1.2⟩,p.1.2⟩,p.2⟩
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High

theorem notMiddle (q : Config) (mn : q.minimal) (third : Reflection.tertiary q) (lim : q.cost ≤ 137)
    (lb : 137 ≤ Cuts.discounted q.p q.ws) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 22 ≤ cycleCost j) : 29 ≤ cycleCost j :=
  lowOfCheck lowCards (passLow checkedLow) q mn third lim lb mem pos lo

theorem minimumCost (tiny : TinyTests) (q : Config) (h : Candidate q)
    (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j) : 29 ≤ cycleCost j := by
  obtain ⟨mn,third,l,c⟩ := h
  have lim : q.cost ≤ 137 := by omega
  have lb : 137 ≤ Cuts.discounted q.p q.ws := by omega
  by_cases small : cycleCost j ≤ 21
  · exact (noTiny tiny q lim lb mem small pos).elim
  · exact notMiddle q mn third lim lb mem pos (by omega)
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open ClassTree Prefix

theorem reject (cs : List WholeGate.Code) (all : cs.all good) (c : Chosen q j rest)
    (lim : q.cost ≤ 137) (o : Opening j rs y) (P : Rename.Perm)
    (listed : book cs (pathOf P rs)) : False := by
  obtain ⟨f,m,h⟩ := List.any_eq_true.mp listed
  obtain ⟨rate,mask⟩ := Bool.and_eq_true_iff.mp h
  have cost : (f.rows:Int)+1 = cycleCost j := by
    have eq := of_decide_eq_true rate
    simp [pathOf,Lead.ids] at eq
    rw [eq,o.cost]
  let ns := rs.map (Rename.row P)
  have sz : Dense.Sizes ns := by
    intro t hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    obtain ⟨l,r,e⟩ := List.append_of_mem ha
    have r := o.route
    rw [e] at r
    obtain ⟨_,_,k⟩ := (Micro.route_append _ _ _ _).mp r
    exact k.2.1
  have fixed : f.fixed (states ns) := by
    intro i
    have eq : f.mask = (Lead.profile ns).mask := of_decide_eq_true mask
    rw [eq,Lead.mask_rows ns sz]
    constructor
    · rintro ⟨b,hb,e⟩
      rwa [Index.cId_inj e] at hb
    · exact fun h=>⟨i,h,rfl⟩
  have ok := List.all_eq_true.mp all f m
  simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨paid,zero⟩,strict⟩ := ok
  obtain ⟨cap,pass⟩ := f.paid paid fixed
  simp only [ns,Rename.states_map,zero,Int.natCast_zero] at pass
  obtain ⟨p,total,pulled⟩ := MovePrice.transport_perm P pass
  have test := pulled.replace (a:=j) (fun _=>(o.turn.perm.map cls).mem_iff.symm)
  have hu : 0 ≤ (f.unit:Int) := by omega
  have bill := Payment.cyclePrices p q.p j q.ws rest q.nonempty q.distinct q.tree c.perm
    f.unit f.cap 0 hu (by omega) (by decide) test.2.1 test.2.2 test.1
  have top := Int.mul_le_mul_of_nonneg_left lim hu
  rw [total,f.full] at bill
  rw [cost] at strict
  unfold Config.cost at top
  omega

theorem densityOfCheck (cs : List WholeGate.Code)
    (check : (covered 43 8 (book cs) && cs.all good) = true)
    (q : Config) (mn : q.minimal) (third : Reflection.tertiary q) (lim : q.cost ≤ 137)
    (lb : 137 ≤ Cuts.discounted q.p q.ws) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136) :
    8*(Cuts.gain j + 6) < 3*(cycleCost j - 1) := by
  obtain ⟨rs,y,o⟩ := opening q lim lb mem pos
  have len := o.cost
  unfold Cuts.gain Cuts.mass at pos ⊢
  obtain ⟨a,b,e⟩ := List.append_of_mem mem
  have c : Chosen q j (a++b) := ⟨mn,third,by rw [e];exact List.perm_middle,by omega,by omega⟩
  obtain ⟨cov,all⟩ := Bool.and_eq_true_iff.mp check
  apply Int.lt_of_not_ge
  intro high
  exact reject cs all c lim o _ (found o c (by omega) (by omega) (by omega) (by omega) cov)
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High

theorem density (q : Config) (mn : q.minimal) (third : Reflection.tertiary q) (lim : q.cost ≤ 137)
    (lb : 137 ≤ Cuts.discounted q.p q.ws) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136) :
    8*(Cuts.gain j + 6) < 3*(cycleCost j - 1) :=
  densityOfCheck cards checked q mn third lim lb mem pos lo hi

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open ClassTree Cuts

theorem necessary (h : Candidate q) (mem : j ∈ q.ws)
    (pos : 0 < gain j) (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136)
    (d : Early.deficit j ≤ 24) (o : Opening j rs y) :
    29 ≤ cycleCost j ∧ bottom (cycleCost j).toNat ≤ (gain j).toNat ∧
    (gain j).toNat ≤ upper (cycleCost j).toNat ∧
    Survives stems (pathOf (Rename.normalize y) rs) := by
  have limit : q.cost ≤ 137 := by rw [h.2.2.1]; omega
  have lb : 137 ≤ discounted q.p q.ws := by rw [h.2.2.2]; omega
  have big := notMiddle q h.1 h.2.1 limit lb mem pos lo
  have small := density q h.1 h.2.1 limit lb mem pos lo hi
  obtain ⟨s,r⟩ := Early.range q limit mem
  have survive := survives stems stemsCheck.1 h mem pos big hi small d s r o
  unfold Early.deficit at d
  unfold Early.slack at s
  have t := (exactProfile (cycleCost j).toNat (gain j).toNat (by omega)).mpr (by omega)
  exact ⟨big,t.1,t.2,survive⟩

theorem finishFromProfiles (no : ∀ xs, ¬Survives stems xs) : DenseTests := by
  intro q h j mem pos lo hi d _ _ rs y o
  exact (no _ (necessary h mem pos lo hi d o).2.2.2).elim

theorem finishFromEnds (ok : bothCheck stems back select) : DenseTests :=
  finishFromProfiles (both_sound ok)

theorem finishFromGuide (ok : checkDense select) : DenseTests := by
  intro q h j mem pos lo hi d s r rs y o
  have lim : q.cost ≤ 137 := by rw [h.2.2.1]; omega
  have lb : 137 ≤ discounted q.p q.ws := by rw [h.2.2.2]; omega
  have big := notMiddle q h.1 h.2.1 lim lb mem pos lo
  have small := density q h.1 h.2.1 lim lb mem pos lo hi
  exact (checkedResidual ok h mem pos big hi small d s r o).elim

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Cuts

theorem stretchSound (pass : stretch num den depth cs) (above : 5*den<num)
    (h : Candidate q) (mem : j∈q.ws) (pos : 0 < gain j)
    (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136)
    (d : Early.deficit j ≤ 24) (o : Opening j rs y)
    (short : rs.length ≤ depth) (rich : num*rs.length ≤ den*j.length) : False := by
  have lim : q.cost ≤ 137 := by rw [h.2.2.1];omega
  have lb : 137 ≤ discounted q.p q.ws := by rw [h.2.2.2];omega
  have old := density q h.1 h.2.1 lim lb mem pos lo hi
  have big := notMiddle q h.1 h.2.1 lim lb mem pos lo
  obtain ⟨cov,all⟩ := Bool.and_eq_true_iff.mp pass
  have good : cs.all better := by
    apply List.all_eq_true.mpr
    intro c m
    have p := List.all_eq_true.mp all c m
    simp only [direct,Bool.and_eq_true] at p
    simp only [better,payable,Bool.and_eq_true]
    exact ⟨⟨⟨Sprint.sound c p.1.1.1,p.1.1.2⟩,p.1.2⟩,p.2⟩
  obtain ⟨s,r⟩ := Early.range q lim mem
  let P := Rename.normalize y
  have poss := possibleOf o P big old d s r
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have cycle := o.cost
  unfold gain mass at pos
  have choose : Chosen q j (a++b) :=
    ⟨h.1,h.2.1,by rw [eq];exact List.perm_middle,by omega,by omega⟩
  have check := foundBy num den depth (offer:=fun p=> !possible p || book cs p)
    above o choose (by omega) short (by omega) rich cov
  change (!possible (pathOf P rs) || book cs (pathOf P rs)) = true at check
  simp only [poss,Bool.not_true,Bool.false_or] at check
  exact rejectBetter cs good choose lim o P check

theorem narrowSound (pass : narrowTest cs)
    (h : Candidate q) (mem : j∈q.ws) (pos : 0 < gain j)
    (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136)
    (d : Early.deficit j ≤ 24) (o : Opening j rs y) : 33 ≤ cycleCost j := by
  have lim : q.cost ≤ 137 := by rw [h.2.2.1];omega
  have lb : 137 ≤ discounted q.p q.ws := by rw [h.2.2.2];omega
  have big := notMiddle q h.1 h.2.1 lim lb mem pos lo
  by_cases cap : 33 ≤ cycleCost j
  · exact cap
  have c := o.cost
  have rich : 163*rs.length ≤ 31*j.length := by
    unfold Early.deficit gain mass at d
    omega
  exact (stretchSound (num:=163) (den:=31) (depth:=31) pass (by decide)
    h mem pos lo hi d o (by omega) rich).elim

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Cuts

theorem startMatches (n : 29 ≤ cycleCost j) (g : gain j=1)
    (o : Opening j rs y) (P : Rename.Perm) : matching (pathOf P rs) = true := by
  simp only [matching,pathLength,pathSize,o.mass,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range]
  have c := o.cost
  unfold gain mass at g
  refine ⟨by omega,?_⟩
  intro i h
  have pre := o.mean (rs.take i) (rs.drop i) (List.take_append_drop ..).symm
  have l : (rs.take i).length=i := by simp;omega
  have t : (pathOf P rs).take i = pathOf P (rs.take i) := by simp [pathOf,Lead.ids]
  rw [l,Int.mul_comm,←Int.natCast_mul,←Int.natCast_mul] at pre
  rw [t,pathSize]
  omega

theorem minimumStart (pass : testStarts cs) (small : narrowTest us)
    (h : Candidate q) (mem : j∈q.ws) (pos : 0 < gain j)
    (lo : 29 ≤ cycleCost j) (hi : cycleCost j ≤ 136)
    (o : Opening j rs y) : 32 ≤ cycleCost j := by
  by_cases big : 32 ≤ cycleCost j
  · exact big
  by_cases d : Early.deficit j ≤ 24
  · have bound := narrowSound small h mem pos (by omega) hi d o
    omega
  have lim : q.cost ≤ 137 := by rw [h.2.2.1];omega
  have g : gain j = 1 := by unfold Early.deficit at d;omega
  obtain ⟨cov,all⟩ := Bool.and_eq_true_iff.mp pass
  have good : cs.all better := by
    apply List.all_eq_true.mpr
    intro c m
    have p := List.all_eq_true.mp all c m
    simp only [direct,Bool.and_eq_true] at p
    simp only [better,payable,Bool.and_eq_true]
    exact ⟨⟨⟨Sprint.sound c p.1.1.1,p.1.1.2⟩,p.1.2⟩,p.2⟩
  let P := Rename.normalize y
  have poss := startMatches lo g o P
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have cycle := o.cost
  unfold gain mass at pos
  have choose : Chosen q j (a++b) :=
    ⟨h.1,h.2.1,by rw [eq];exact List.perm_middle,by omega,by omega⟩
  have check := foundBy 157 30 30 (offer:=fun p=> !matching p || book cs p)
    (by decide) o choose (by omega) (by omega) (by omega) (by omega) cov
  change (!matching (pathOf P rs) || book cs (pathOf P rs)) = true at check
  simp only [poss,Bool.not_true,Bool.false_or] at check
  exact (rejectBetter cs good choose lim o P check).elim

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Cuts ClassTree

theorem thirdSound (ok : stretch 2161 405 135 cs) (h : Candidate q)
    (mem : j∈q.ws) (pos : 0 < gain j) (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136) :
    3*(gain j+6) ≤ cycleCost j-1 := by
  have lim : q.cost ≤ 137 := by rw [h.2.2.1];omega
  have lb : 137 ≤ discounted q.p q.ws := by rw [h.2.2.2];omega
  obtain ⟨rs,y,o⟩ := opening q lim lb mem pos
  by_cases no : 3*(gain j+6) ≤ cycleCost j-1
  · exact no
  have d : Early.deficit j ≤ 24 := by unfold Early.deficit;omega
  have cost := o.cost
  have rich : 2161*rs.length ≤ 405*j.length := by unfold gain mass at no;omega
  exact (stretchSound ok (by decide) h mem pos lo hi d o (by omega) rich).elim

def thirdTop (c : Nat) := (c-1)/3-6
def thirdCount := ((List.range 104).map fun n=>thirdTop (33+n)+1-bottom (33+n)).sum
set_option maxRecDepth 16384 in
theorem thirdPairs : thirdCount = 692 := by decide +kernel

def InRange (j : List V) : Prop :=
  32 ≤ cycleCost j ∧ cycleCost j ≤ 136 ∧ 3*(gain j+6) ≤ cycleCost j-1 ∧
  (∃ rs y, Opening j rs y) ∧
  (Early.deficit j ≤ 24 →
    33 ≤ cycleCost j ∧ bottom (cycleCost j).toNat ≤ (gain j).toNat ∧
    (gain j).toNat ≤ thirdTop (cycleCost j).toNat ∧
    ∀ rs y, Opening j rs y → Survives stems (pathOf (Rename.normalize y) rs))

private theorem cap (q : Config) (hi : q.cost ≤ 137) (mem : j ∈ q.ws) :
    cycleCost j ≤ 136 := by
  have e := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + Payment.sum cycleCost q.ws at e
  obtain ⟨l,r,k⟩ := List.append_of_mem mem
  have re : q.ws.Perm (j::(l++r)) := by rw [k]; exact List.perm_middle
  rw [Payment.permSum _ re,Payment.cons] at e
  have a := Payment.sumNonneg cycleCost (l++r) (fun v m => by
    obtain ⟨sp,n⟩ := Payment.cycleInfo _ _ q.tree v (re.mem_iff.mpr (.tail _ m))
    have := (pureSize v sp n).1
    omega)
  have : (q.p.length:Int) ≤ 6 * openCost q.p := openBound q.p q.distinct
  have := List.length_pos_iff.mpr q.nonempty
  omega

theorem rangeOfChecks (first : testStarts fs) (tiny : TinyTests) (small : narrowTest us)
    (large : stretch 2161 405 135 cs) (q : Config) (h : Candidate q)
    (mem : j∈q.ws) (pos : 0 < gain j) : InRange j := by
  have lim : q.cost ≤ 137 := by rw [h.2.2.1];omega
  have lb : 137 ≤ discounted q.p q.ws := by rw [h.2.2.2];omega
  have lo := minimumCost tiny q h mem pos
  have hi := cap q lim mem
  have bound := thirdSound large h mem pos (by omega) hi
  have start := opening q lim lb mem pos
  have raised : 32 ≤ cycleCost j := by
    obtain ⟨rs,y,o⟩ := start
    exact minimumStart first small h mem pos lo hi o
  refine ⟨raised,hi,bound,start,?_⟩
  intro d
  obtain ⟨rs,y,o⟩ := start
  have big := narrowSound small h mem pos (by omega) hi d o
  exact ⟨big,(necessary h mem pos (by omega) hi d o).2.1,by unfold thirdTop;omega,
    fun _ _ path => (necessary h mem pos (by omega) hi d path).2.2.2⟩

end Seven.PositiveBridge.High

end
