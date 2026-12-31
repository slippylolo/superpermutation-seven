import FerrisScored
import SevenPlus.TableT
import PagesFerrisT00

import SevenPlus.TableA
import PagesFerrisA00

import PagesFerrisA01

import PagesFerrisA02

import PagesFerrisA03

import PagesFerrisA04

import PagesFerrisA05

import PagesFerrisA06

import PagesFerrisA07

import TipPressSound
import FerrisIntervals
import SevenPlus.ABounds
import TipOwn
import EscapePrice
import SevenPlus.Bridges
import SevenPlus.PairTest
import MediumCovered
import SevenPlus.PBounds
import PressTip0
import PressTip1
import PressTip2
import PressTip3
import PressTip4
import PressTip5
import Primary
import ForestBound
import WideFinal
import TinyDone

section

namespace Seven.PositiveBridge.Ferris
set_option maxRecDepth 8192 in
theorem bookT : AllScored Tables.tableT :=
  both _ _ (markAll _ _ okT00) (
  both _ _ (markAll _ _ okT01) (
  both _ _ (markAll _ _ okT02) (
  both _ _ (markAll _ _ okT03) (
  markAll _ _ okT04))))
end Seven.PositiveBridge.Ferris

end

section

namespace Seven.PositiveBridge.Ferris
set_option maxRecDepth 8192 in
theorem bookA : AllScored Tables.tableA :=
  both _ _ (markAll _ _ okA00) (
  both _ _ (markAll _ _ okA01) (
  both _ _ (markAll _ _ okA02) (
  both _ _ (markAll _ _ okA03) (
  both _ _ (markAll _ _ okA04) (
  both _ _ (markAll _ _ okA05) (
  both _ _ (markAll _ _ okA06) (
  both _ _ (markAll _ _ okA07) (
  both _ _ (markAll _ _ okA08) (
  both _ _ (markAll _ _ okA09) (
  both _ _ (markAll _ _ okA10) (
  both _ _ (markAll _ _ okA11) (
  both _ _ (markAll _ _ okA12) (
  both _ _ (markAll _ _ okA13) (
  both _ _ (markAll _ _ okA14) (
  both _ _ (markAll _ _ okA15) (
  both _ _ (markAll _ _ okA16) (
  both _ _ (markAll _ _ okA17) (
  both _ _ (markAll _ _ okA18) (
  both _ _ (markAll _ _ okA19) (
  both _ _ (markAll _ _ okA20) (
  both _ _ (markAll _ _ okA21) (
  both _ _ (markAll _ _ okA22) (
  both _ _ (markAll _ _ okA23) (
  both _ _ (markAll _ _ okA24) (
  both _ _ (markAll _ _ okA25) (
  both _ _ (markAll _ _ okA26) (
  both _ _ (markAll _ _ okA27) (
  both _ _ (markAll _ _ okA28) (
  both _ _ (markAll _ _ okA29) (
  both _ _ (markAll _ _ okA30) (
  both _ _ (markAll _ _ okA31) (
  both _ _ (markAll _ _ okA32) (
  both _ _ (markAll _ _ okA33) (
  both _ _ (markAll _ _ okA34) (
  both _ _ (markAll _ _ okA35) (
  both _ _ (markAll _ _ okA36) (
  both _ _ (markAll _ _ okA37) (
  markAll _ _ okA38))))))))))))))))))))))))))))))))))))))
end Seven.PositiveBridge.Ferris

end

section

namespace Seven.Tables
open Lead WholeGate
theorem pathFromMember (cs : List Code)
    (all : cs.all Code.payable = true) (test : Code → Record → Bool)
    (ok : cs.all (whichPath test) = true)
    (eq : cs.map Code.pieces = List.range records.size)
    {i : Nat} {r : Record} (find : records[i]? = some r) :
    ∃ c ∈ cs, c.payable = true ∧ c.excess = 0 ∧ c.rows = r.size ∧
      c.mask = r.mask ∧ test c r = true := by
  have small : i < records.size := by
    by_cases yes : i < records.size
    · exact yes
    · simp [yes] at find
  have mem : i ∈ cs.map Code.pieces := eq ▸ (List.mem_range.mpr small)
  obtain ⟨c,mc,idx⟩ := List.mem_map.mp mem
  have yes := List.all_eq_true.mp ok c mc
  simp only [whichPath,idx,find,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨c,mc,List.all_eq_true.mp all c mc,yes.1.1,yes.1.2.1,yes.1.2.2,yes.2⟩

end Seven.Tables

namespace Seven.PositiveBridge.Ferris
open Dense Prefix Cuts.Early.Interval WholeGate
theorem protectedRename (P : Rename.Perm)
    (h : protectedArms n (permute P b) (permute P a) (permute P e)) : protectedArms n b a e := by
  obtain ⟨p,U,M,ok,s,g⟩ := h
  rw [Rename.states_map] at ok g
  refine ⟨Rename.pull P p,U,M,ok.rename P,?_,g.rename P⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem undo (P : Rename.Perm) (e : permute P w = a++b) :
    w = permute P.symm a ++ permute P.symm b := by
  have := congrArg (List.map (Rename.row P.symm)) e
  simpa only [permute,Rename.rows_left,List.map_append] using this

theorem toArms (cs : List Code) (all : cs.all Code.payable = true)
    (tests : cs.all Tables.paths = true)
    (eq : cs.map Code.pieces = List.range Lead.records.size) (score : AllScored cs) : sparseArms := by
  have pass : ∀ n z l f b t, Case 2 z l f b t → 21 ≤ t.length →
      (∀ y ys, t = y::ys → Index.vId y.1 = 0) → ∃ a e, t = a++e ∧ protectedArms n b a e := by
    intro n z l f b t h sz first
    obtain ⟨i,r,a,e,mem,rfl,ready⟩ := Lead.anchor _ Lead.ok.2 h sz first
    obtain ⟨c,mc,pay,zero,len,m,ok⟩ := Tables.pathFromMember cs all _ tests eq mem
    have key := LongScan.fix_of_ready c ready m
    obtain ⟨lim,test⟩ := c.paid pay key
    rw [zero] at test
    refine ⟨a,e,rfl,price c.p,c.unit,c.cap,⟨by omega,by omega,test⟩,
      LongScan.validValue c ready h sz m len pay zero ok, (score c mc _ key pay).weaker ?_⟩
    unfold room; split <;> omega
  intro n z l f b t c _ _ _ long
  have len := long.1
  cases t with
  | nil => simp at len
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys e
      have eq := (List.cons.inj e).1
      rw [←eq]
      exact Index.vId_zero _ (Rename.normalized x.1)
    obtain ⟨a,e,split,ok⟩ := pass n _ _ _ _ _ (c.rename P) (by simpa [permute] using len) start
    refine ⟨permute P.symm a,permute P.symm e,undo P split,protectedRename P ?_⟩
    simpa [permute,List.map_map,Function.comp_def] using ok

open Tables
theorem fromPaths (score : AllScored allPaths) : sparseArms :=
  toArms allPaths (paid allPaths (allBoth economic tableA tableT paidA paidT))
    (allBoth paths tableA tableT pathsA pathsT) labelsA score
end Seven.PositiveBridge.Ferris

end

section

namespace Seven.PositiveBridge
theorem tipPaid : ∀ c ∈ tipOwn, Escape.ownOK c := by simp [tipOwn]
end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge
open WholeGate
theorem tipsFromTable (cs : List Code)
    (own : List Code) (good : ∀ k ∈ own, Escape.ownOK k)
    (all : cs.all Code.payable = true) (pass : cs.all Tables.joins = true)
    (eq : cs.map Code.score = Pairs.approved)
    (pressed : cs.all (tipGuard own) = true) : sparseBridges := by
  apply pressureBridges Pairs.tipSuccess Pairs.successful good
  intro i h
  rw [←eq,List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,rfl,List.all_eq_true.mp all c mc,List.all_eq_true.mp pass c mc,
    List.all_eq_true.mp pressed c mc⟩
end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge
open Tables
private theorem slices : tableP = tipSlice0 ++ tipSlice1 ++ tipSlice2 ++ tipSlice3 ++ tipSlice4 ++ tipSlice5 := by
  simp only [tableP,tipSlice0,tipSlice1,tipSlice2,tipSlice3,tipSlice4,tipSlice5,List.append_assoc]

theorem guardedTips : tableP.all tipGate = true := by
  simp only [slices,List.all_append,tipSlicePaid0,tipSlicePaid1,tipSlicePaid2,tipSlicePaid3,tipSlicePaid4,tipSlicePaid5,Bool.true_and]

theorem bridgesCovered : sparseBridges :=
  tipsFromTable tableP tipOwn tipPaid (paid tableP paidP) joinsP labelsP guardedTips

theorem sparseArmOnly (arms : sparseArms) : SparseTests :=
  sparseLong arms bridgesCovered

end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge

theorem sparseArmsVerified : sparseArms :=
  Ferris.fromPaths (Ferris.both _ _ Ferris.bookA Ferris.bookT)

theorem sparseVerified : SparseTests := sparseArmOnly sparseArmsVerified

end Seven.PositiveBridge

end

section

namespace Seven.Forest

theorem fromChecks (dense : PositiveBridge.DenseTests) (bad : ¬ Cost137.Wide)
    (roots : Primary.Block 0 35348) (trees : Primary.Residue 0 161706) :
    Almanac.LowerBoundAt 7 5902 := by
  have np := PositiveBridge.noPositive PositiveBridge.tinyVerified dense PositiveBridge.sparseVerified
  apply Remaining.lower_of_exclusions ?_ (fun h => bad (Cost137.wide h))
    (done table checked (Primary.joined roots trees))
  rintro ⟨q,m,t,c,d,j,h,pos⟩
  have non := np q m t c d j h
  omega
end Seven.Forest

end
