import SevenPlus.LossLedger
import SevenPlus.MicroLineSound
import SevenPlus.WholeCost
import SevenPlus.RejectLong
import SevenPlus.ABounds
import SevenPlus.PBounds
import SevenPlus.WBounds
import SevenPlus.Active

section

namespace Seven.Two
open ClassTree Prefix
theorem five (v : V) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 6)
    (d : seam (v,k) (v,k) = 2) : k = 5 := by
  change delta (rotate v (k-1)) v = 2 at d
  have h := search_ok (rotate v (k-1)).val v.val 6
  change Fits _ _ (delta (rotate v (k-1)) v) at h
  rw [d,fits_iff] at h
  obtain ⟨a,b,c,e,f,g,eq⟩ := sixLetters v
  have nd := v.property.2
  simp [eq] at nd
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rotate,eq,List.rotateLeft] at h <;> grind

theorem expansion (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (two : cycleCost w = 2) :
    ∃ L x, L.Perm (x::w) ∧ simple cls L ∧ L.length = 6 ∧ cycleCost L = 1 := by
  obtain ⟨sp,len⟩ := Micro.treeCycles q.tree w mem
  obtain ⟨⟨v,k⟩,rs,rot,seams⟩ := Micro.packLight w sp len ((Micro.noHeavy q hi lb).2 w mem) (by omega)
  have c := Micro.costProfile seams
  rw [rot.cost,two,List.length_cons] at c
  have z : rs = [] := List.length_eq_zero_iff.mp (by omega)
  subst rs
  have e := five v k seams.size.1 seams.size.2 seams.2
  subst k
  have pm : (visits (v,5)).Perm w := by simpa [states] using rot.perm
  let x := rotate v 5
  have hx : ¬ hits cls (visits (v,5)) (cls x) := by
    intro hit
    obtain ⟨y,m,ey⟩ := List.mem_map.mp hit
    obtain ⟨i,ix,rfl⟩ := List.mem_map.mp m
    have lt : i < 5 := List.mem_range.mp ix
    have := rotateInj v i 5 (by omega) (by decide) ey
    omega
  have perm : (visits (v,6)).Perm (x::visits (v,5)) := by
    have exp : visits (v,6) = visits (v,5)++[x] := by
      unfold visits; rw [show List.range 6 = List.range 5 ++ [5] from List.range_succ,List.map_append];rfl
    rw [exp];exact List.perm_append_comm
  exact ⟨_,x,perm.trans (pm.cons x),(perm.map cls).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨hx,(pm.map cls).nodup_iff.mpr sp⟩),by simp [visits],MicroGate.lineCost v⟩
end Seven.Two

end

section

namespace Seven.Two
open ClassTree
private theorem fromTree (ws : List (List V)) (R : K → Prop)
    (tree : attaches cls R ws) : connectedFrom cls R ws := by
  classical
  intro D contains gap
  induction ws generalizing R with
  | nil => obtain ⟨a,h⟩ := gap; exact False.elim (h (contains a (tree a)))
  | cons w ws ih =>
    obtain ⟨_,⟨a,one⟩,_,next⟩ := tree
    obtain ⟨seen,mem⟩ := (one a).mpr rfl
    by_cases all : ∀ b, hits cls w b → D b
    · obtain ⟨u,m,h⟩ := ih _ next (fun c hc => hc.elim (contains c) (all c))
      exact ⟨u,.tail _ m,h⟩
    · have ex : ∃ b, hits cls w b ∧ ¬ D b := by grind
      obtain ⟨b,h,notD⟩ := ex
      exact ⟨w,.head _,a,b,mem,h,contains a seen,notD⟩

theorem meet (q : Config) (mn : q.minimal) (pm : q.ws.Perm (w::rest))
    (move : L.Perm (x::w)) (c : cycleCost L = 1) (e : cycleCost w = 2) :
    atMostOne cls q.p L := by
  classical
  have one := (Payment.rerootBound (fun _ => 0) _ _ q.tree _ _ (pm.cons q.p)).2 w (.head _)
  have seen (a) : hits cls L a ↔ a = cls x ∨ hits cls w a := by
    unfold hits; rw [(move.map cls).mem_iff]; simp
  have apart (a) (ha : hits cls q.p a) (al : hits cls L a)
      (hx : hits cls q.p (cls x)) : a = cls x := by
    apply Classical.byContradiction;intro diff
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp hx
    obtain ⟨l,r,hp⟩ := List.append_of_mem hy
    let s := l++r
    have sl : s.Sublist q.p := by
      rw [hp]; exact (List.Sublist.refl l).append ((List.Sublist.refl r).cons y)
    have nd : simple cls s := (sl.map cls).nodup q.distinct
    have old (b) : hits cls q.p b ↔ hits cls s b ∨ b=cls x := by
      simp [hits,s,hp,ey];grind
    have sa := ((old a).mp ha).resolve_right diff
    have ne : s ≠ [] := by intro z;simp [hits,z] at sa
    have conn : connectedFrom cls (hits cls s) (L::rest) := by
      intro D inc gap
      by_cases all : ∀ b, hits cls L b → D b
      · have main (b) (h : hits cls q.p b) : D b :=
          ((old b).mp h).elim (inc b) (fun z => all b ((seen b).mpr (.inl z)))
        obtain ⟨u,m,h⟩ := fromTree _ _ q.tree D main gap
        rcases List.mem_cons.mp (pm.mem_iff.mp m) with eq|hit
        · subst u
          obtain ⟨_,b,_,hb,_,nb⟩ := h
          exact (nb (all b ((seen b).mpr (.inr hb)))).elim
        · exact ⟨u,.tail _ hit,h⟩
      · have ex : ∃ b, hits cls L b ∧ ¬ D b := by grind
        obtain ⟨b,hb,nb⟩ := ex
        exact ⟨L,.head _,a,b,al,hb,inc a sa,nb⟩
    obtain ⟨zs,tr,cheap⟩ := prune cls delta triangleV _ _ conn
    let t : Config := ⟨s,zs,ne,nd,tr⟩
    have shorter : t.p.length < q.p.length := by simp [t,s,hp]
    have strict : q.cost < t.cost := by have := (mn t).2;omega
    have pay := path_mono delta triangleV sl
    have eqSum (xs ys : List Nat) (perm : xs.Perm ys) : xs.sum = ys.sum := by
      induction perm <;> simp_all <;> omega
    have same := eqSum _ _ (pm.map (tour delta))
    have sz := move.length_eq
    rw [costEqTravel,costEqTravel] at strict
    simp only [Config.travel,t,tours,List.map_cons,List.sum_cons,cycleCost,List.length_cons] at cheap same sz c e strict
    omega
  intro a b ha la hb lb
  rcases (seen a).mp la with ax|aw
  · exact ax.trans (apart b hb lb (ax ▸ ha)).symm
  rcases (seen b).mp lb with bx|bw
  · exact (apart a ha la (bx ▸ hb)).trans bx.symm
  exact one a b ha aw hb bw
end Seven.Two

end

section

namespace Seven.Two
open ClassTree Cuts Cuts.Early Whole
structure Bill (q : Config) (ks : Strings) (b : Int) : Prop where
  cut : Partition q.p ks
  charges : total charge ks + b = 137
  pay : ∀ p a U M eps, within a q.p → 0 ≤ U → M ≤ U → 0 ≤ eps →
    Payment.cheapTest p a U M → Payment.pureTest p a U eps →
    Payment.full p ≤ total (Payment.value p) ks + (U+eps)*b

theorem bill (h : LossTest.Account q w ks s ell) (mn : q.minimal)
    (pm : L.Perm (x::w)) (sp : simple cls L) (n : L.length=6)
    (c : cycleCost L=1) (e : cycleCost w=2) : Bill q ks (1+s) := by
  refine ⟨h.cut,by have := h.charges;omega,?_⟩
  intro p a U M eps sub lo hi err cheap pure
  obtain ⟨rest,perm,eq,_⟩ := h.other
  obtain ⟨full,one⟩ := Payment.rerootBound p _ _ q.tree _ _ (perm.cons q.p)
  have restrict (v) (o : atMostOne cls q.p v) : atMostOne cls a v :=
    fun i j ai vi aj vj => o i j (sub i ai) vi (sub j aj) vj
  have pt := pure L sp n c (restrict L (meet q mn perm pm c e))
  have val : Payment.value p L = (p (cls x) : Int) + Payment.value p w :=
    Payment.permSum _ (pm.map cls)
  have least := Payment.leastBound p _ (cls x) ((pm.map cls).mem_iff.mpr (by simp))
  have top : Payment.newValue p w ≤ U+eps := by unfold Payment.newValue at pt ⊢;omega
  have other := Payment.paySum (Payment.newValue p) cycleCost (U+eps) rest (by
    intro v m
    obtain ⟨nd,len⟩ := Payment.cycleInfo _ _ q.tree v (perm.mem_iff.mpr (.tail _ m))
    exact Payment.attachedTest p a v U M eps lo hi err cheap pure
      (restrict v (one _ (.tail _ m))) nd len)
  change _ ≤ (U+eps)*total cycleCost rest at other
  rw [eq] at other
  rw [Payment.cons,←h.cut.flatten,Payment.valueFlat] at full
  change Payment.full p ≤ Payment.sum _ ks + (U+eps)*(1+s)
  rw [Int.mul_add,Int.mul_one]
  omega

theorem select (h : Bill q ks b) (re : ks.Perm (fix++left)) :
    selection ks [] fix ∧ within fix.flatten q.p := by
  have f : Focus q ks [] q.p ks [] :=
    ⟨.head _,by simp,by rw [h.cut.flatten],q.distinct,by simp⟩
  refine ⟨f.select re,?_⟩
  intro i hit
  obtain ⟨y,m,eq⟩ := List.mem_map.mp hit
  obtain ⟨s,ms,my⟩ := List.mem_flatten.mp m
  rw [←h.cut.flatten]
  exact List.mem_map.mpr ⟨y,List.mem_flatten.mpr
    ⟨s,re.mem_iff.mpr (List.mem_append_left _ ms),my⟩,eq⟩

theorem split (m : u ∈ (ks : Strings)) : ∃ tail, ks.Perm ([u]++tail) := by
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  exact ⟨l++r,by rw [e];exact List.perm_middle⟩
end Seven.Two

end

section

namespace Seven.Two
open ClassTree Cuts Cuts.Early Whole
private theorem totalCharge (ss : Strings) :
    total charge ss = total openCost ss + ss.length := by
  induction ss with
  | nil => rfl
  | cons x xs ih => simp only [total_cons,List.length_cons,charge]; omega

private theorem payStrings (ss : Strings) (p : K → Nat) (U M : Int)
    (ok : ∀ u ∈ ss, Payment.value p u ≤ U*openCost u + M) :
    total (Payment.value p) ss ≤ U * total openCost ss + (ss.length:Int)*M := by
  induction ss with
  | nil => simp [total]
  | cons x xs ih =>
    have a := ok x (.head _)
    have b := ih (fun v m => ok v (.tail _ m))
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.mul_add,Int.add_mul]
    omega

theorem reject (h : Bill q ks b) (pm : ks.Perm (fix++tail))
    (bad : Whole.excludes fix ks.length b 136) : False := by
  obtain ⟨p,U,M,eps,ok,strict⟩ := bad
  obtain ⟨sel,sub⟩ := select h pm
  obtain ⟨rest,re,one⟩ := sel
  have easy := payStrings rest p U M (fun u m => ok.cheap u
    (h.cut.allGood _ (re.mem_iff.mpr (List.mem_append_right _ m)))
    (one _ (List.mem_append_left _ m)))
  have full := h.pay p _ _ _ _ sub ok.scale ok.cap ok.fee ok.cheap ok.pure
  have e := Payment.permSum (Payment.value p) re
  rw [Payment.append _ fix rest,←Payment.valueFlat p fix,Payment.zeroValue p _ ok.zero,Int.zero_add] at e
  change total (Payment.value p) ks = total (Payment.value p) rest at e
  rw [e] at full
  have count := re.length_eq
  rw [List.length_append (as := fix)] at count
  have charges := h.charges
  have costs := Payment.permSum openCost re
  change total openCost ks = total openCost (fix++rest) at costs
  rw [totalCharge,costs,total_append] at charges
  have deltaF : (136:Int) = (total openCost fix + (ks.length:Int) - 1) +
      total openCost rest + b := by omega
  have n : (ks.length:Int) - fix.length = rest.length := by omega
  unfold lhs at strict
  rw [deltaF,n,Int.mul_add,Int.mul_add] at strict
  rw [Int.add_mul,Int.mul_comm eps] at full
  omega

open Interval
theorem demand (h : Bill q ks b) (mem : u ∈ ks)
    (count : k ≤ ks.length) (sub : within a u) (ok : Prices p a U M) :
    target p U M k 0 ≤ Payment.value p u - U*openCost u := by
  obtain ⟨tail,pm⟩ := split mem
  obtain ⟨⟨rest,re,one⟩,root⟩ := select h pm
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at root
  have each : ∀ s ∈ rest++[], atMostOne cls a s := by
    intro s m i j hi si hj sj
    have only := one s m
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
    exact only i j (sub _ hi) si (sub _ hj) sj
  have easy := payStrings rest p U M (fun v m => ok.test.2.1 v
    (h.cut.allGood _ (re.mem_iff.mpr (List.mem_append_right _ m)))
    (each _ (List.mem_append_left _ m)))
  have full := h.pay p a U M 0 (fun i m => root i (sub i m)) ok.scale ok.limit
    (by decide) ok.test.2.1 ok.test.2.2
  rw [Int.add_zero] at full
  have e := Payment.permSum (Payment.value p) re
  change total (Payment.value p) ks = total (Payment.value p) (u::rest) at e
  rw [e,total_cons] at full
  have len := re.length_eq
  change ks.length = rest.length+1 at len
  have charges := h.charges
  have costs := Payment.permSum openCost re
  change total openCost ks = total openCost (u::rest) at costs
  rw [totalCharge,costs,total_cons] at charges
  have cap := Int.mul_le_mul_of_nonneg_left
    (show openCost u + total openCost rest + (rest.length:Int) + b ≤ 136 by omega)
    ok.scale
  have limit := ok.limit
  have n := Int.mul_le_mul_of_nonneg_right
    (show (k:Int)-1 ≤ rest.length by omega) (show 0 ≤ U-M by omega)
  rw [Int.mul_sub (rest.length:Int),Int.mul_comm (rest.length:Int) U] at n
  simp only [Int.mul_add] at cap
  unfold target
  omega

open Prefix Dense Reflection
theorem required (h : Bill q ks b) (mem : u ∈ ks)
    (count : k ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) : Required k z := by
  intro p a U M sub ok
  rcases dir with E|E
  · rw [E,repr] at sub
    simpa [E,Interval.surplus,repr,cost] using Two.demand h mem count sub ok
  · rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := Two.demand h mem count backSub backTest
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
theorem rejectLong (arms : LongTests) (bridges : BridgeTests) (h : Bill q ks b) :
    ∀ u, ¬ longTest ks u := by
  rintro u ⟨mem,lo,hi,pos,only⟩
  obtain ⟨w,z,l,f,b,t,v,repr,cost,drift,d⟩ :=
    Ends.goodEnds u (h.cut.allGood u mem) (by omega) (by omega)
  have sz := d.sameLength
  have same := d.sameDrift
  have mass : (states z).length = u.length := by
    unfold Ends.D at same
    rw [repr] at same
    omega
  have nonempty := List.length_pos_of_mem mem
  by_cases one : ks.length = 1
  · obtain ⟨g,s⟩ := only one
    unfold earning charge at g
    have c : Case 1 z l f b t :=
      ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inl ⟨rfl,by omega,by omega⟩⟩
    exact rejectCase arms bridges c d.cases
      (Two.required h mem (by omega) v repr cost d.direction)
  · have c : Case 2 z l f b t :=
      ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
    exact rejectCase arms bridges c d.cases
      (Two.required h mem (by omega) v repr cost d.direction)

end Seven.Two

end

section

namespace Seven.Two
open ClassTree Required Cuts Cuts.Early WholeGate
private theorem unit_sum (xs : Strings) (h : ∀ x ∈ xs, good x) :
    (xs.length : Int) ≤ total charge xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have g := h x (by simp)
    have k := openBound x g.2.1
    have h' := ih (fun v hv => h v (.tail _ hv))
    rw [List.length_cons,total_cons,charge,openCost]
    omega

private theorem branches1 (s : Shape) (t : Nat) (b : Int) (n : s.pieces=1)
    (r : (s.rows:Int)=openCost u) (x : (s.score:Int)=score u)
    (win : Cuts.Early.window t 1 (score u) (max 3 (score u)) b (21 ≤ openCost u)) :
    ∃ flag, candidate s t b flag := by
  rcases win with other|pos
  · exact ⟨false,by simpa [candidate,n,x] using other⟩
  refine ⟨true,?_⟩
  have sizes : t=4 → 21 ≤ s.rows := by intro z; have := pos.2.2 z; omega
  simpa [candidate,n,x] using And.intro pos.1 (And.intro pos.2.1 sizes)

private theorem branches2 (s : Shape) (t : Nat) (b : Int) (n : s.pieces=2)
    (x : (s.score:Int)=score u+score v)
    (win : Cuts.Early.window t 2 (score u+score v) 3 b True) :
    ∃ flag, candidate s t b flag := by
  rcases win with other|pos
  · exact ⟨false,by simpa [candidate,n,x] using other⟩
  exact ⟨true,by simpa [candidate,n,x] using pos⟩

theorem refute (ok : ready book) (cov : matched book pick)
    (arms : Interval.NormalLongTests) (bridges : Interval.BridgeTests)
    (h : Bill q ks b) (bp : 1 ≤ b) (bad : LossTest.highObstruction ks b) : False := by
  have count : ks.length ≤ 137 := by
    have := unit_sum ks h.cut.allGood
    have := h.charges
    omega
  have posBill : 0 ≤ b := by omega
  rcases bad with ⟨u,yes,_⟩|⟨u,m,pos,lo,hi,win⟩|⟨u,v,same,sp,tu,tv,win⟩
  · exact rejectLong (Interval.longOfNormal arms) bridges h u yes
  · obtain ⟨P,s,hit,n,r,x,mask⟩ := medium u (h.cut.allGood u m) lo hi pos
    obtain ⟨flag,accept⟩ := branches1 s _ _ n r x win
    have pay := supply ok cov s (List.mem_append_left _ hit) P [u] (by simpa using mask)
      (by simpa [total] using r) n accept posBill count
    obtain ⟨tail,pm⟩ := split m
    exact reject h pm pay
  · have pair : positivePair ks u v := by simpa [samePart] using same
    obtain ⟨_,_,tail,pm⟩ := pair
    have gu := h.cut.allGood u (pm.mem_iff.mpr (by simp))
    have gv := h.cut.allGood v (pm.mem_iff.mpr (by simp))
    obtain ⟨P,s,hit,n,r,x,mask⟩ := Required.pair u v gu gv sp tu tv
    simp only [List.append_nil] at win
    obtain ⟨flag,accept⟩ := branches2 s _ _ n x win
    have pay := supply ok cov s (List.mem_append_right _ hit) P [u,v] (by simpa using mask)
      (by simpa [total] using r) n accept posBill count
    exact reject h (fix := [u,v]) (tail := tail) pm pay

theorem noTwoOfTests (ok : ready book) (cov : matched book pick)
    (arms : Interval.NormalLongTests) (bridges : Interval.BridgeTests)
    (q : Config) (mn : q.minimal) (lim : q.cost ≤ 137) (lb : 137 ≤ discounted q.p q.ws)
    (np : ∀ w ∈ q.ws, gain w ≤ 0) (mem : w ∈ q.ws) : cycleCost w ≠ 2 := by
  intro two
  obtain ⟨ks,s,ell,a⟩ := LossTest.account q lim lb np mem (by omega)
  obtain ⟨L,x,pm,sp,n,c⟩ := expansion q lim lb mem two
  have h := bill a mn pm sp n c two
  have len := pm.length_eq
  rw [List.length_cons] at len
  have loss : Micro.loss w = 6 := by unfold Micro.loss; omega
  have := a.restCost
  have := a.restLoss
  have := a.charges
  have := a.gains
  have := a.scores
  exact refute ok cov arms bridges h (by omega)
    (LossTest.highCases a.cut q.distinct (by omega) (by omega) (by omega) (by omega))
end Seven.Two

end

section

namespace Seven.Two
open Cuts Cuts.Early Tables

theorem readyW : WholeGate.ready tableW.toArray :=
  fun _ _ mem => lookup tableW WholeGate.Code.valid (fullyPaid tableW paidW) mem

theorem noTwo (q : Config) (mn : q.minimal) (lim : q.cost ≤ 137)
    (np : ∀ w ∈ q.ws, gain w ≤ 0) (mem : w ∈ q.ws) : cycleCost w ≠ 2 := by
  obtain ⟨ks,ss,ps,ac,h⟩ := treeLedger q.p q.ws q.nonempty q.distinct q.tree
  exact noTwoOfTests readyW labelsW longEnds shortEnds q mn lim
    (Interval.effective137 shortStrings longEnds shortEnds q h) np mem

theorem eligible (h : Reflection.Eligible q rs b) (mem : w ∈ q.ws) : cycleCost w ≠ 2 :=
  noTwoOfTests readyW labelsW longEnds shortEnds q h.1 (Int.le_of_eq h.2.2.1)
    h.2.2.2.1 h.2.2.2.2.1 mem
end Seven.Two

end
