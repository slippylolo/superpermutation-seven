import BandSweep
import SevenPlus.SprintSound
import SevenPlus.RowInfo
import SevenPlus.ZeroSound
import LowRotate
import SevenPlus.DirectCycle

section

namespace Seven.LowLoss.Band
open Slab Sprint WholeGate

theorem zeros_le (c : Code) (v k : Nat) : (costs c v k).zeros ≤ k := by
  induction k generalizing v with
  | zero => simp [costs]
  | succ k ih =>
    have b := ih (Index.turn v)
    cases e : c.p (Quick.klass v) == 0 <;> simp [costs,e] <;> omega

theorem there (v j : Nat) (small : j < 5) : Index.next v j ∈ starts v := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases this with e|e|e|e|e <;> simp [starts,Quick.targets_eq,Quick.five,e]

theorem home (u v : Nat) : back (key v 0) (address u v) = true := by
  have := limit_high u v 6
  unfold back address key
  simp only [Bool.and_eq_true,decide_eq_true_eq];omega

theorem proceed (a : Search) (c : Code) (first fuel n b v u z g j k next : Nat)
    (gridOK : a.pay = grid (entry c))
    (checked : walk a (key first 0) fuel n b (key v k) (pack u) z g = true)
    (lo : 1 ≤ j) (le : j ≤ k) (hi : k ≤ 6)
    (live : a.unit < g+(costs c v j).pay)
    (sm : z+(costs c v j).zeros ≤ 1)
    (fresh : u &&& (raw v j).mask = 0)
    (edge : next ∈ starts (raw v j).last) :
    let s := pack (u ||| (raw v j).mask)
    (2 ≤ n+1 → next=first → a.accept (n+1+1) (b+j) (g+(costs c v j).pay-a.unit) = true) ∧
    (n+1 < a.stop → ∃ m, walk a (key first 0) m (n+1) (b+j) (address (raw v j).mask next)
      s (z+(costs c v j).zeros) (g+(costs c v j).pay-a.unit) = true) := by
  induction fuel generalizing k with
  | zero => cases checked
  | succ fuel ih =>
    have high := pay_mono c v j k le
    have nz := zeros_le c v k
    have test : (decide (g+(costs c v k).pay ≤ a.unit) || (costs c v k).zeros == 7) = false := by
      simp;omega
    rw [walk,gridOK] at checked
    split at checked
    next w =>
      have r := read_key (entry c) v k hi w
      rw [entry,ite_eq_right (show k ≠ 0 by omega)] at r
      simp only [r,test,Bool.false_eq_true,↓reduceIte] at checked
      split at checked
      next h =>
        have box : graph[key v k] = node v k := read_key _ _ _ hi h
        simp only [box,Bool.and_eq_true] at checked
        by_cases top : j=k
        · subst k
          have hit := checked.1
          have width : key v j % 7 = j := by unfold key;omega
          simp only [width,node,original_eq,Slab.overlap_false fresh,Bool.false_eq_true,
            ite_false,ite_eq_right (Nat.not_lt.mpr sm),Slab.join_ok,Bool.and_eq_true,Bool.or_eq_true] at hit
          simp only [starts,List.mem_cons,List.mem_nil_iff,or_false] at edge
          constructor
          · intro large close
            have early := hit.1
            have eq := home (raw v j).mask first
            rcases edge with e|e|e|e|e <;>
              simp only [returns,←e,close,eq,Bool.or_true,Bool.true_or,Bool.not_true,
                Bool.false_eq_true,decide_eq_true_eq,show ¬ n+1 < 2 by omega,or_false,false_or] at early <;> exact early
          · intro room
            refine ⟨fuel,?_⟩
            have more := hit.2
            simp only [beq_iff_eq,show n+1 ≠ a.stop by omega,false_or] at more
            rcases edge with e|e|e|e|e <;> rw [e]
            · exact more.1.1.1.1
            · exact more.1.1.1.2
            · exact more.1.1.2
            · exact more.1.2
            · exact more.2
        · have eq : key v k - 1 = key v (k-1) := by unfold key;omega
          rw [eq] at checked
          exact ih _ checked.2 (by omega) (by omega)
      next => cases checked
    next => cases checked
end Seven.LowLoss.Band

end

section

namespace Seven.LowLoss.Band
open ClassTree Dense Prefix Slab Sprint WholeGate

def base (r : Row) := raw (Index.vId r.1) r.2

theorem baseSpec (r : Row) (h : sized r) :
    (∀ i, (base r).mask.testBit i = true ↔ i ∈ (visits r).map (Index.cId ∘ cls)) ∧
    (base r).last = Index.vId (last r) := by
  obtain ⟨hit,_,stop,_⟩ := rowInfoF 0 0 (fun _ => 1) r h
  unfold base raw
  rw [Quick.klass_eq]
  exact ⟨hit,stop⟩

def balance (a : Search) (c : Code) (pre : List Row) :=
  1 + Payment.value (price c.p) (states pre) - (a.unit:Int)*pre.length

theorem moreBalance (a : Search) (c : Code) (pre : List Row) (sz : sized r) :
    balance a c (pre++[r]) = balance a c pre +
      (costs c (Index.vId r.1) r.2).pay - a.unit := by
  have b := (priceInfo c (Index.vId r.1) r.2).2.1
  rw [info_eq] at b
  have h := (rowInfoF c.unit c.cap c.p r sz).2.1
  have p : (costs c (Index.vId r.1) r.2).pay = ((visits r).map (price c.p ∘ cls)).sum := b.trans h
  simp only [balance,states,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Payment.valueAppend,List.length_append,List.length_singleton,
    Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,p,sumValue]
  omega

theorem routeFound {root : V} (a : Search) (c : Code) (eq : a.pay = grid (entry c))
    (ts : List Row) (route : Micro.Route x ts root)
    (valid : Fast.valid c.ordinary (ts.map liftRow))
    (fresh : ∀ i ∈ ts.map liftRow, used &&& (Fast.info c.ordinary i).mask = 0)
    (coveredU : covered c mask used) (cap : z ≤ 1) (zero : 0 < z → used.testBit 720 = true)
    (pre : List Row)
    (lo : 2 ≤ (pre++ts).length) (hi : (pre++ts).length ≤ a.stop)
    (up : ∀ r l, pre++ts = r++l → 0 < balance a c r)
    (endOk : 2 ≤ pre.length → x=root → a.accept (pre.length+1) (states pre).length (balance a c pre).toNat = true)
    (h : ∀ r rest, ts=r::rest → ∃ fuel k, r.2 ≤ k ∧ k ≤ 6 ∧
       walk a (key (Index.vId root) 0) fuel pre.length (states pre).length (key (Index.vId x) k) (pack mask)
         z (balance a c pre).toNat = true) :
    a.accept ((pre++ts).length+1) (states (pre++ts)).length (balance a c (pre++ts)).toNat = true := by
  induction ts generalizing pre x used mask z with
  | nil =>
    simp only [List.append_nil] at lo ⊢
    exact endOk lo route
  | cons r ts ih =>
    obtain ⟨rfl,sz,v,seam,ne,tail⟩ := route
    obtain ⟨j,hj,link⟩ := Index.next_eq _ _ ne seam
    let tagged := Fast.info c.ordinary (liftRow r)
    let cell := base r
    let rate := costs c (Index.vId r.1) r.2
    have rel : covered c cell.mask tagged.mask := by
      have p := (priceInfo c (Index.vId r.1) r.2).2.2.1
      rw [info_eq] at p
      exact p
    have edge : Index.vId v ∈ starts cell.last := by
      rw [show cell.last = Index.vId (last r) from (baseSpec _ sz).2,←link]
      exact there _ _ hj
    have unused : used &&& tagged.mask = 0 := fresh _ (.head _)
    have good : tagged.distinct = true := (valid.1 _ (.head _)).2.2.2.1
    have zeros : z+rate.zeros ≤ 1 ∧ (0 < z+rate.zeros → (used ||| tagged.mask).testBit 720 = true) := by
      have ho : info c (Index.vId r.1) r.2 = tagged := by rw [info_eq];rfl
      have s := newZeros c z used cap zero (Index.vId r.1) r.2 (by rw [ho];exact good)
        (by rw [ho];exact unused)
      rw [ho] at s
      exact s
    have carry : ∀ i ∈ ts.map liftRow, (used ||| tagged.mask) &&& (Fast.info c.ordinary i).mask = 0 := by
      intro i m
      rw [Nat.and_or_distrib_right,fresh i (.tail _ m),(List.pairwise_cons.mp valid.2.1).1 i m]
      rfl
    obtain ⟨fuel,k,hle,hmax,check⟩ := h r ts rfl
    let p := pre++[r]
    have same : pre++r::ts = p++ts := by simp [p]
    have prev := up pre _ rfl
    rw [same] at up hi lo ⊢
    have plus := up p ts rfl
    have diff : balance a c p = balance a c pre + rate.pay - a.unit :=
      moreBalance a c pre sz
    have len : p.length = pre.length+1 := by simp [p]
    have mass : (states p).length = (states pre).length+r.2 := by simp [p,states,visits]
    have bal : (balance a c p).toNat = (balance a c pre).toNat + rate.pay - a.unit := by omega
    have live : a.unit < (balance a c pre).toNat + rate.pay := by omega
    obtain ⟨endYes,child⟩ := proceed a c _ fuel _ _ _ _ _ _ r.2 k (Index.vId v)
      eq check sz.1 hle hmax live zeros.1 (coveredU.apart rel unused) edge
    apply ih tail (Fast.tailValid valid) carry (coveredU.union rel) zeros.1 zeros.2 p lo hi up
    · intro bound back
      rw [len,mass,bal]
      exact endYes (by omega) (congrArg Index.vId back)
    · intro next more split
      have sz' := (Fast.tailValid valid).1 (liftRow next) (by simp [split])
      have cov : covered c (base next).mask (Fast.info c.ordinary (liftRow next)).mask := by
        have w := (priceInfo c (Index.vId next.1) next.2).2.2.1
        rw [info_eq] at w;exact w
      have pair := (List.pairwise_cons.mp valid.2.1).1 (liftRow next) (by simp [split])
      have dis := rel.apart cov pair
      have dst : v = next.1 := (show Micro.Route v (next::more) root by rwa [←split]).1
      have le : next.2 ≤ limit cell.mask (Index.vId v) 6 := by
        rw [dst];exact limit_low _ _ _ _ sz'.2.2.1 dis
      have hl : pre.length+1 < a.stop := by simp only [List.length_append,split,List.length_cons] at hi;omega
      obtain ⟨m,yes⟩ := child hl
      refine ⟨m,_,le,limit_high _ _ _,?_⟩
      rw [len,mass,bal]
      exact yes
end Seven.LowLoss.Band

end

section

namespace Seven.LowLoss.Band
open ClassTree Dense Prefix Slab Sprint WholeGate
set_option maxHeartbeats 600000

theorem zeroHits (c : Code) (pay : c.payable = true) (key : c.fixed a) :
    ∀ i, Dense.price c.p i = 0 → hits cls a i := by
  have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pay).1).1).2
  intro i hi
  have h := List.all_eq_true.mp z (Index.cId i) (List.mem_range.mpr (Index.cId_lt i))
  apply (key i).mp
  rw [←of_decide_eq_true h]
  exact beq_iff_eq.mpr hi

theorem checked (c : Code) (zero : ∀ i, price c.p i = 0 → hits cls s i)
    (ok : checkUpTo c stop accept = true)
    (route : Micro.Route y ts y) (sp : simple cls (states ts))
    (one : atMostOne cls s (states ts)) (lo : 2 ≤ ts.length) (hi : ts.length ≤ stop)
    (up : Rises (price c.p) c.unit ts) :
    accept (ts.length+1) (states ts).length (1+Cuts.Early.Interval.surplus (price c.p) c.unit ts).toNat = true := by
  have valid := liftValidF c.unit c.cap c.p _ ts (ZeroLoss.routeValid route sp) one zero
  let a := setup c stop accept
  have rise : ∀ b t, []++ts=b++t → 0 < balance a c b := by
    intro b t cut
    have h := up b t cut
    simp only [balance,a,setup,Cuts.Early.Interval.surplus] at *
    omega
  have each := List.all_eq_true.mp ok (Index.vId y) (List.mem_range.mpr (Index.vId_lt y))
  have eq : a.pay = grid (entry c) := by simp only [a,setup]
  have h := routeFound a c eq ts route valid (used:=0) (mask:=0) (z:=0)
    (by simp) (by simp [covered]) (by omega) (by omega) [] lo hi rise
    (by simp) (by
      intro r rest e
      have rx := valid.1 (liftRow r) (by simp [e])
      refine ⟨720,6,rx.2.2.1,by omega,?_⟩
      simp only [balance,states,List.flatMap_nil,Payment.value,List.map_nil,Payment.nil,
        List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Int.add_zero]
      exact each)
  simpa only [List.nil_append,balance,a,setup,Cuts.Early.Interval.surplus,Int.add_sub_assoc] using h

theorem checkUpTo_core (c : Code) (zero : ∀ i, price c.p i = 0 → hits cls s i)
    (ok : checkUpTo c stop accept = true)
    (sp : simple cls w) (sz : 2 ≤ w.length) (light : Cuts.light w 2)
    (one : atMostOne cls s w) (lo : 3 ≤ cycleCost w) (hi : cycleCost w ≤ (stop:Int)+1)
    (positive : 0 ≤ Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1)) :
    accept (cycleCost w).toNat w.length
      (1+(Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1))).toNat = true := by
  obtain ⟨r,rs,rot,seams⟩ := Micro.packLight w sp sz light (by omega)
  have len := Micro.costProfile seams
  rw [rot.cost] at len
  have ne : rs ≠ [] := by intro e; simp [e] at len;omega
  have closed := Micro.closedRoute seams ((rot.perm.map cls).nodup_iff.mpr sp) ne
  have reduce (xs : List Row) (perm : (states xs).Perm w) (n : xs.length=(r::rs).length) :
      Cuts.Early.Interval.surplus (price c.p) c.unit xs =
        Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1) := by
    unfold Cuts.Early.Interval.surplus Payment.value
    rw [Payment.permSum _ (perm.map cls),show (xs.length:Int)=cycleCost w-1 by omega]
  have up : 0 ≤ Cuts.Early.Interval.surplus (price c.p) c.unit (r::rs) := by
    rwa [reduce _ rot.perm rfl]
  obtain ⟨l,b,e,rise⟩ := rotate_mean up
  rw [e] at closed
  obtain ⟨y,g,h⟩ := (Micro.route_append _ _ _ _).mp closed
  have path : Micro.Route y (b++l) y := (Micro.route_append _ _ _ _).mpr ⟨_,h,g⟩
  have re : (states (b++l)).Perm w := by
    apply List.Perm.trans _ rot.perm
    simp only [e,states,List.flatMap_append]
    exact List.perm_append_comm
  have count : (b++l).length=(r::rs).length := by simp [e,Nat.add_comm]
  have paid := checked c zero ok path ((re.map cls).nodup_iff.mpr sp)
    (fun i j a x d z => one i j a ((re.map cls).mem_iff.mp x) d ((re.map cls).mem_iff.mp z))
    (by omega) (by omega) rise
  rw [reduce _ re count,re.length_eq,show (b++l).length+1=(cycleCost w).toNat by omega] at paid
  exact paid

theorem checkUpTo_ok (c : Code) (key : c.fixed s) (pay : c.payable = true)
    (ok : checkUpTo c stop accept = true)
    (sp : simple cls w) (sz : 2 ≤ w.length) (light : Cuts.light w 2)
    (one : atMostOne cls s w) (lo : 3 ≤ cycleCost w) (hi : cycleCost w ≤ (stop:Int)+1)
    (positive : 0 ≤ Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1)) :
    accept (cycleCost w).toNat w.length
      (1+(Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1))).toNat = true :=
  checkUpTo_core c (zeroHits c pay key) ok sp sz light one lo hi positive

theorem checkWith_ok (c : Code) (key : c.fixed s) (pay : c.payable = true)
    (ok : checkWith c accept = true)
    (sp : simple cls w) (sz : 2 ≤ w.length) (light : Cuts.light w 2)
    (one : atMostOne cls s w) (lo : 3 ≤ cycleCost w) (hi : cycleCost w ≤ 72)
    (positive : 0 ≤ Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1)) :
    accept (cycleCost w).toNat w.length
      (1+(Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1))).toNat = true :=
  checkUpTo_ok c key pay ok sp sz light one lo hi positive

theorem raw (c : Code) (key : c.fixed s) (pay : c.payable = true)
    (ok : check c fee mn d = true)
    (sp : simple cls w) (sz : 2 ≤ w.length) (light : Cuts.light w 2)
    (one : atMostOne cls s w) (lo : (mn:Int) ≤ cycleCost w) (hi : cycleCost w ≤ 72)
    (loss : (d:Int) ≤ Micro.loss w) :
    Payment.value (price c.p) w ≤ (c.unit:Int)*(cycleCost w-1)+(fee:Int) := by
  obtain ⟨minOk,test⟩ := Bool.and_eq_true_iff.mp ok
  have min3 : 3 ≤ mn := of_decide_eq_true minOk
  by_cases h : 0 ≤ Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1)
  · have b := checkWith_ok c key pay test sp sz light one (by omega) hi h
    unfold allowed at b
    have := of_decide_eq_true b
    unfold Micro.loss at loss
    omega
  · omega
end Seven.LowLoss.Band

end
