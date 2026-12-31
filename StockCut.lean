import NearFiveChecks
import NearFiveTest
import RestrictedLosses
import PeakSplit
import SevenPlus.LossLedger

section

namespace Seven.NearFive
open Losses137 Prefix ClassTree Cuts
theorem marked (rs : List Row) (sz : Dense.Sizes rs) (i used : Nat)
    (bit : (mask t (rs.map Dense.liftRow) used).testBit i = true) :
    used.testBit i = true ∨ ∃ v ∈ states rs, Index.cId (cls v) = i := by
  induction rs generalizing used with
  | nil => exact .inl bit
  | cons r rs ih =>
    rcases ih (fun s m => sz s (.tail _ m)) (used ||| (Fast.info t (Dense.liftRow r)).mask)
      bit with a|⟨v,m,e⟩
    · rw [Nat.testBit_or,Bool.or_eq_true] at a
      rcases a with a|a
      · exact .inl a
      obtain ⟨v,m,e⟩ := List.mem_map.mp
        (((Dense.rowInfoF 43 43 (fun _ => 8) r (sz r (.head _))).1 i).mp a)
      exact .inr ⟨v,List.mem_append_left _ m,by simpa [Dense.mark,Fast.tag] using e⟩
    · exact .inr ⟨v,List.mem_append_right _ m,e⟩

def close (u : List V) := 3*charge u-8*earning u ≤ 5

structure Describes (u : List V) (x : V) (a : Nat × Nat) : Prop where
  mem : a ∈ patterns
  cost : openCost u = a.1
  seen : ∀ i, a.2.testBit i = true →
    ∃ v ∈ u, Index.cId (cls (Rename.state (Rename.normalize x) v)) = i

theorem describe (h : good u) (big : close u) : ∃ x a, Describes u x a := by
  obtain ⟨rs,repr,hv,cost⟩ := Dense.packGood h
  cases rs with
  | nil => simp [states] at repr;exact (h.1 repr).elim
  | cons r xs =>
    let p := Rename.normalize r.1
    let head := Rename.row p r
    let tail := xs.map (Rename.row p)
    have h' : Dense.Valid (head::tail) := Rename.valid_map p (r::xs) hv
    have len : (head::tail).length = (r::xs).length := by simp [tail]
    have same : states (head::tail) = u.map (Rename.state p) := by
      rw [show head::tail = (r::xs).map (Rename.row p) from rfl,Rename.states_map,repr]
    have later : Fast.suffixes t (tail.map Dense.liftRow) := by
      intro l z eq
      let rts := tail.drop l.length
      have ext : rts.map Dense.liftRow = z := by simp [rts,List.map_drop,eq]
      have hd : Dense.Valid rts := by
        have ht := (Dense.Valid.parts (l := [head]) (r := tail) h').2
        rw [←List.take_append_drop l.length tail] at ht
        exact ht.parts.2
      rw [←ext,Fast.bounded,t,castPay 8 43 43 _ hd.sizes,List.length_map]
      exact allRows 8 43 43 (by decide) fortyThree _ hd
    have start : (Dense.liftRow head).1 = 0 := atZero r
    have ok := scanned
    rw [ZeroLoss.stored_eq,Bool.and_eq_true] at ok
    have high : ((head::tail).map Dense.liftRow).length*43 + 43 ≤
        5+ Fast.payments t ((head::tail).map Dense.liftRow) := by
      rw [t,castPay 8 43 43 _ h'.sizes,List.length_map,len,same,List.length_map]
      unfold close earning charge at big
      omega
    have result := sound t ok.1 128 0 5 0 (Dense.liftRow head) (tail.map Dense.liftRow)
      (by rw [start];exact ok.2) (valid 8 43 43 (by decide) _ h') (by simp) later high
    let w := mask t ((head::tail).map Dense.liftRow)
    have hit : ((r::xs).length,w) ∈ patterns := by simpa [w,tail] using result
    refine ⟨r.1,_,hit,cost,?_⟩
    intro i hi
    rcases marked _ h'.sizes i 0 hi with no|⟨v,m,e⟩
    · simp at no
    rw [same] at m
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    exact ⟨z,k,e⟩

theorem Describes.width (d : Describes u x a) : shape a.1 :=
  of_decide_eq_true (List.all_eq_true.mp widths _ d.mem)

end Seven.NearFive

end

section

namespace Seven.NearFive
open ClassTree Cuts
def gap (u : List V) := 3*charge u-8*earning u

theorem gap0 (gu : good u) : 0 ≤ gap u := by
  have := (Losses137.single u gu).1
  unfold gap;omega

theorem gradeEq (gu : good u) (near : gap u ≤ 5) (e : openCost u = a.1) :
    (grade a : Int) = gap u := by
  have := gap0 gu
  unfold grade gap charge at *
  omega

def located (P : Rename.Perm) (u : List V) (a : Card) :=
  ∀ i, a.2.testBit i = true → ∃ z ∈ u, Index.cId (cls (Rename.state P z)) = i

theorem noShare (sp : simple cls (u++v)) (P : Rename.Perm) (z t : V)
    (mz : z∈u) (mt : t∈v) :
    Index.cId (cls (Rename.state P z)) ≠ Index.cId (cls (Rename.state P t)) := by
  intro eq
  have same := Rename.cell_inj P (show Rename.cell P (cls z) = Rename.cell P (cls t) by
    simpa using Index.cId_inj eq)
  rw [simple,List.map_append,List.nodup_append] at sp
  exact sp.2.2 _ (List.mem_map.mpr ⟨z,mz,rfl⟩) _ (List.mem_map.mpr ⟨t,mt,rfl⟩) same

theorem located.apart (a : located P u f) (b : located P v g) (sp : simple cls (u++v)) :
    f.2 &&& g.2 = 0 := by
  apply Fast.noMeet
  intro i ma mb
  obtain ⟨z,mz,ez⟩ := a _ ma
  obtain ⟨t,mt,et⟩ := b _ mb
  exact noShare sp P z t mz mt (ez.trans et.symm)

private theorem unpack (is : List Nat) (i : Nat) (m : (pack is).testBit i = true) : i ∈ is := by
  induction is with
  | nil => simp [pack] at m
  | cons j js ih =>
    simp only [pack,Nat.testBit_or,Bool.or_eq_true] at m
    rcases m with a|b
    · simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at a
      simp [a]
    · exact .tail _ (ih b)

theorem neighbor (da : Describes u x a) (gu : good u) (gv : good v)
    (tiny : gap v ≤ 1) (lim : gap u + gap v ≤ 5) (sp : simple cls (u++v)) :
    ∃ b ∈ neighbors a, located (Rename.normalize x) v b ∧ openCost v = b.1 := by
  have zu := gap0 gu
  have zv := gap0 gv
  let P := Rename.normalize x
  let w := v.map (Rename.state P)
  have gw : good w := (Rename.good_map P v).mpr gv
  have hw : close w := by
    have t : close v := (show gap v ≤ 5 by omega)
    simpa [w,close,earning,charge] using t
  obtain ⟨y,b,db⟩ := describe gw hw
  let k := Index.vId y
  have eq : openCost v = b.1 := (Rename.openCost_map P v).symm.trans db.cost
  have cost : grade a + grade b ≤ 5 ∧ grade b ≤ 1 := by
    have := gradeEq gu (by omega) da.cost
    have := gradeEq gv (by omega) eq
    omega
  have restoreSeen (i) (hi : b.2.testBit i = true) :
      ∃ z ∈ v, Index.cId (cls (Rename.state P z)) = move k i := by
    obtain ⟨s,ms,es⟩ := db.seen i hi
    have same := MovePrice.trans_index y false (Rename.state (Rename.normalize y) s)
    rw [es] at same
    simp only [MovePrice.trans,Bool.cond_false,Rename.state_left] at same
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ms
    rw [move_eq];exact ⟨t,mt,same⟩
  have avoids (is : List Nat) (sub : ∀ i∈is, b.2.testBit i = true) : clear a is k = true := by
    apply List.all_eq_true.mpr
    intro i m
    obtain ⟨t,mt,et⟩ := restoreSeen i (sub i m)
    cases e : a.2.testBit (move k i)
    · rfl
    obtain ⟨z,mz,ez⟩ := da.seen _ e
    exact (noShare sp P z t mz mt (ez.trans et.symm)).elim
  have first := avoids core (by
    intro i m
    have t := List.all_eq_true.mp (List.mem_filter.mp m).2 b db.mem
    simpa [cost.2] using t)
  have full := avoids (indices b) (fun i m => (List.mem_filter.mp m).2)
  refine ⟨restore k b,?_,?_,by simpa only [restore] using eq⟩
  · apply List.mem_flatMap.mpr
    refine ⟨b,db.mem,?_⟩
    rw [ite_eq_left cost]
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (Index.vId_lt y),first⟩,full⟩,rfl⟩
  · intro i m
    simp only [restore] at m
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp (unpack _ _ m)
    exact restoreSeen j (List.mem_filter.mp mj).2
end Seven.NearFive

end

section

namespace Seven.NearFive
open ClassTree Cuts
set_option maxHeartbeats 1000000

private theorem ordered (ks : Strings) (valid : ∀ u∈ks, good u) (sp : simple cls ks.flatten)
    (order : (∀ v∈ks, gap v ≤ 1) ∨ (∃ v vs, ks=v::vs ∧ 2 ≤ gap v))
    (g : 3*total charge ks-8*total earning ks ≤ 5) :
    ks.length ≤ 2 ∧ total charge ks ≤ 71 ∧ total earning ks ≤ 26 := by
  cases ks with
  | nil => simp [total]
  | cons u xs =>
    have gu := valid u (.head _)
    have pos := gap0 gu
    have tail := (Losses137.sums xs (fun x h => valid x (.tail _ h))).1
    rw [total_cons,total_cons] at g
    have hu : gap u ≤ 5 := by unfold gap;omega
    obtain ⟨x,a,da⟩ := describe gu hu
    have ac := da.cost
    have ga := gradeEq gu hu ac
    have low (v) (m : v∈xs) (gv : good v) (sum : gap u + gap v ≤ 5) : gap v ≤ 1 := by
      rcases order with small|⟨v',tail',eq,high⟩
      · exact small v (.tail _ m)
      have uv := (List.cons.inj eq).1
      rw [←uv] at high
      have g' : gap v ≤ 5 := by omega
      obtain ⟨_,b,db⟩ := describe gv g'
      have gb := gradeEq gv g' db.cost
      have na : grade a ≠ 2 := da.width.2
      have nb : grade b ≠ 2 := db.width.2
      omega
    have ok := List.all_eq_true.mp success a da.mem
    cases xs with
    | nil =>
      have width := da.width
      unfold shape at width
      unfold gap charge at pos
      simp [total,charge]
      omega
    | cons v ys =>
      have gv := valid v (by simp)
      have posV := gap0 gv
      have tailV := (Losses137.sums ys (fun y h => valid y (by simp [h]))).1
      rw [total_cons,total_cons] at g
      have huv : gap u + gap v ≤ 5 := by unfold gap;omega
      have split : simple cls ((u++v) ++ ys.flatten) := by simpa [List.append_assoc] using sp
      rw [simple,List.map_append,List.nodup_append] at split
      obtain ⟨b,m,bl,bc⟩ := neighbor da gu gv (low v (.head _) gv huv) huv split.1
      have gb := gradeEq gv (by omega) bc
      have pass := List.all_eq_true.mp ok b m
      simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
      cases ys with
      | nil =>
        have width := pass.1
        unfold gap charge at pos posV
        simp [total,charge]
        omega
      | cons w zs =>
        have gw := valid w (by simp)
        have posW := gap0 gw
        have tailW := (Losses137.sums zs (fun z h => valid z (by simp [h]))).1
        rw [total_cons,total_cons] at g
        have all : gap u + gap v + gap w ≤ 5 := by unfold gap;omega
        simp only [simple,List.flatten_cons,List.map_append,List.nodup_append] at sp
        have uw : simple cls (u++w) := by simp only [simple,List.map_append,List.nodup_append];grind
        have vw : simple cls (v++w) := by simp only [simple,List.map_append,List.nodup_append];grind
        obtain ⟨c,mc,cl,cc⟩ := neighbor da gu gw (low w (by simp) gw (by omega)) (by omega) uw
        have gc := gradeEq gw (by omega) cc
        have clash := of_decide_eq_true (List.all_eq_true.mp pass.2 c mc)
        have hit := clash (by omega)
        exact (hit (bl.apart cl vw)).elim

theorem nearGrade (ks : Strings) (valid : ∀ u∈ks, good u) (sp : simple cls ks.flatten)
    (g : 3*total charge ks-8*total earning ks ≤ 5) :
    ks.length ≤ 2 ∧ total charge ks ≤ 71 ∧ total earning ks ≤ 26 := by
  by_cases high : ∃ v∈ks, 2 ≤ gap v
  · obtain ⟨v,m,hv⟩ := high
    obtain ⟨l,r,split⟩ := List.append_of_mem m
    let re := v::(l++r)
    have pm : ks.Perm re := by rw [split]; exact List.perm_middle
    have flat : ks.flatten.Perm re.flatten := by
      simp only [re,split,List.flatten_cons,List.flatten_append,←List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    have sp' : simple cls re.flatten := (flat.map cls).nodup_iff.mp sp
    have ok := ordered re (fun u h => valid u (pm.mem_iff.mpr h)) sp' (.inr ⟨v,l++r,rfl,hv⟩)
    have len := pm.length_eq
    have cost : total charge ks = total charge re := Payment.permSum _ pm
    have earn : total earning ks = total earning re := Payment.permSum _ pm
    rw [len,cost,earn]
    exact ok (by omega)
  · exact ordered ks valid sp (.inl (by intro v m; have no : ¬ 2 ≤ gap v := fun t => high ⟨v,m,t⟩;omega)) g

theorem atMost26 (ks : Strings) (valid : ∀ u∈ks, good u) (sp : simple cls ks.flatten)
    (grade : 3*total charge ks-8*total earning ks ≤ 5) : total earning ks ≤ 26 :=
  (nearGrade ks valid sp grade).2.2
end Seven.NearFive

end

section

namespace Seven.Cost137.Stock
open ClassTree Reflection Cuts Cuts.Early.LossTest

theorem pathStats (cfg : Eligible q rs b) :
    ∃ ks, Partition q.p ks ∧
      Cuts.total charge ks=138-attached q ∧ Cuts.total earning ks=30+loss q := by
  have lim := Int.le_of_eq cfg.2.2.1
  have lb := cfg.2.2.2.1
  have np := cfg.2.2.2.2.1
  obtain ⟨ks,ss,ps,act,h⟩:=treeLedger q.p q.ws q.nonempty q.distinct q.tree
  obtain ⟨es,ep,ea,_⟩ := h.extremal lb lim np
  have disc := h.discount
  change discounted q.p q.ws ≤ q.cost at disc
  have e : discounted q.p q.ws = 137 := by omega
  have same : Cuts.total cycleCost q.ws = attached q := by
    have d := Payment.treeCost q.p q.ws
    change Payment.sum cycleCost q.ws = attached q
    unfold ClassTree.cost openCost attached at *
    omega
  have cost := h.charges
  have gain := h.earnings
  simp only [es,ep,ea,e,List.append_nil,List.length_nil,same] at cost gain
  refine ⟨ks,h.kernel,?_,?_⟩
  · omega
  · unfold loss;omega
end Seven.Cost137.Stock

end

section

namespace Seven.Cost137.Stock
open ClassTree Cuts Reflection

theorem cut (e : Eligible q rs b) : 3*attached q+8*loss q ≤ 168 := by
  have low (xs : Strings) (h : ∀ w∈xs, gain w≤0) : Cuts.total gain xs≤0 := by
    induction xs with
    | nil => simp [Cuts.total]
    | cons x xs ih =>
      rw [total_cons]
      have v := h x (.head _)
      have u := ih (fun _ z=>h _ (.tail _ z))
      omega
  have non : 0≤loss q := by unfold loss;have v:=low _ e.2.2.2.2.1;omega
  obtain ⟨ks,p,c,y⟩:=pathStats e
  have sp : ClassTree.simple cls ks.flatten := by rw [p.flatten];exact q.distinct
  by_cases few : 3*Cuts.total charge ks - 8*Cuts.total earning ks ≤ 5
  · have h:= NearFive.atMost26 ks p.allGood sp few
    omega
  · omega
end Seven.Cost137.Stock

end
