import SoloTwo
import ThreeCases
import TwoExclude

section

namespace Seven.SoloLoss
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
    (sub : w.map cls ⊆ L.map cls) (cost : tour delta L ≤ tour delta w) :
    atMostOne cls q.p L := by
  classical
  intro a x ha al hx xl
  apply Classical.byContradiction;intro diff
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp hx
  obtain ⟨l,r,hp⟩ := List.append_of_mem hy
  let s := l++r
  have sl : s.Sublist q.p := by
    rw [hp]; exact (List.Sublist.refl l).append ((List.Sublist.refl r).cons y)
  have nd : simple cls s := (sl.map cls).nodup q.distinct
  have old (b) : hits cls q.p b ↔ hits cls s b ∨ b=x := by
    simp [hits,s,hp,ey];grind
  have sa := ((old a).mp ha).resolve_right diff
  have ne : s ≠ [] := by intro z;simp [hits,z] at sa
  have conn : connectedFrom cls (hits cls s) (L::rest) := by
    intro D inc gap
    by_cases all : ∀ b, hits cls L b → D b
    · have main (b) (h : hits cls q.p b) : D b :=
        ((old b).mp h).elim (inc b) (fun z => all b (z.symm ▸ xl))
      obtain ⟨u,m,h⟩ := fromTree _ _ q.tree D main gap
      rcases List.mem_cons.mp (pm.mem_iff.mp m) with eq|hit
      · subst u
        obtain ⟨_,b,_,hb,_,nb⟩ := h
        exact (nb (all b (sub hb))).elim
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
  rw [costEqTravel,costEqTravel] at strict
  simp only [Config.travel,t,tours,List.map_cons,List.sum_cons] at cheap same strict
  omega
end Seven.SoloLoss

end

section

namespace Seven.SoloLoss
open ClassTree Prefix Payment

private theorem leastLE (p : K → Nat) (v z : List K) (h : v ⊆ z) (ne : v ≠ []) :
    Payment.least p z ≤ Payment.least p v := by
  induction v with
  | nil => contradiction
  | cons x xs ih =>
    have a := Payment.leastBound p z _ (h (.head _))
    cases xs with
    | nil => exact a
    | cons y ys =>
      have b := ih (fun _ h' => h (.tail _ h')) (by simp)
      rw [Payment.least];omega

theorem smaller (p : K → Nat) (v z : List V) (h : v.map cls ⊆ z.map cls) (ne : v ≠ [])
    (sp : simple cls v) : newValue p v ≤ newValue p z := by
  have a := leastLE p _ _ h (by simpa)
  have b := subsetSum p _ _ sp h
  unfold newValue value
  omega

theorem six (v : V) : ls v 6 = ls v 5 ++ [cls (rotate v 5)] := by
  unfold ls visits
  rw [show List.range 6 = List.range 5 ++ [5] from List.range_succ,List.map_append,List.map_append]
  rfl

theorem five (v : V) : ls v 5 = ls v 4 ++ [cls (rotate v 4)] := by
  unfold ls visits
  rw [show List.range 5 = List.range 4 ++ [4] from List.range_succ,List.map_append,List.map_append]
  rfl

theorem grows (v : V) (n : Nat) (h : n ≤ 6) : ls v n ⊆ ls v 6 := by
  simp only [ls,visits,List.map_map]
  intro i hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  exact List.mem_map.mpr ⟨x,List.mem_range.mpr (by have := List.mem_range.mp hx;omega),rfl⟩

def val (p : K → Nat) (v : V) (n : Nat) := sum (Payment.weight p) (ls v n)
def net (p : K → Nat) (v : V) := val p v 6 - (Payment.least p (ls v 6) : Int)

theorem paid5 (p : K → Nat) (v : V) : val p v 5 ≤ net p v := by
  have h := Payment.leastBound p (ls v 6) (cls (rotate v 5)) (by simp [six])
  unfold net val
  have step : sum (Payment.weight p) (ls v 6) =
      sum (Payment.weight p) (ls v 5) + (p (cls (rotate v 5)):Int) := by simp [six,Payment.weight]
  omega

theorem paid46 (p : K → Nat) (v y : V) (h : ls v 6 ⊆ ls v 4 ++ ls y 6) :
    val p v 4 + val p y 6 ≤ net p v + net p y := by
  have a := paid5 p v
  have hx : cls (rotate v 4) ∈ ls v 6 := by simp [six,five]
  have sp : (ls v 6).Nodup := lineSimple v
  rw [six,five,List.nodup_append] at sp
  have no : cls (rotate v 4) ∉ ls v 4 := by
    intro m
    exact (List.nodup_append.mp sp.1).2.2 _ m _ (.head _) rfl
  have inY := (List.mem_append.mp (h hx)).resolve_left no
  have b := Payment.leastBound p _ _ inY
  have step : val p v 5 = val p v 4 + (p (cls (rotate v 4)):Int) := by simp [val,five,Payment.weight]
  unfold net at a ⊢
  omega

theorem addLines (p : K → Nat) (v y : V) (n k : Nat) (a : n ≤ 6) (b : k ≤ 6)
    (sz : n+k=10) (h : ls v 6 ++ ls y 6 ⊆ ls v n ++ ls y k ∨ (n=5 ∧ k=5)) :
    val p v n + val p y k ≤ net p v + net p y := by
  rcases (show (n=4 ∧ k=6) ∨ (n=5 ∧ k=5) ∨ (n=6 ∧ k=4) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact paid46 p v y (fun _ m => h.resolve_right (by omega) (List.mem_append_left _ m))
  · have := paid5 p v
    have := paid5 p y
    omega
  · have g := paid46 p y v (fun _ m => List.mem_append.mpr
        (List.mem_append.mp (h.resolve_right (by omega) (List.mem_append_right _ m))).symm)
    omega
end Seven.SoloLoss

end

section

namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early Whole Tables

theorem pressure (h : Reflection.Eligible q rs b) (mem : w ∈ q.ws) (cost : 2 ≤ cycleCost w)
    (loss : 5 ≤ Micro.loss w) :
    ∃ (p : K → Nat) (A : List V) (U M eps : Int), within A q.p ∧ 0 ≤ U ∧ M ≤ U ∧
      0 ≤ eps ∧ Payment.cheapTest p A U M ∧ Payment.pureTest p A U eps ∧
      (U+eps)*(cycleCost w-1) < Payment.newValue p w := by
  apply Classical.byContradiction;intro no
  obtain ⟨ks,s,ell,a⟩ := LossTest.account q (Int.le_of_eq h.2.2.1) h.2.2.2.1 h.2.2.2.2.1 mem (by omega)
  have bill : Two.Bill q ks (cycleCost w-1+s) := by
    refine ⟨a.cut,by have := a.charges;omega,?_⟩
    intro p A U M eps sub lo hi err cheap pure
    obtain ⟨rest,perm,eq,_⟩ := a.other
    obtain ⟨full,one⟩ := Payment.rerootBound p _ _ q.tree _ _ (perm.cons q.p)
    have restrict (v) (o : atMostOne cls q.p v) : atMostOne cls A v :=
      fun i j ai vi aj vj => o i j (sub i ai) vi (sub j aj) vj
    have top : Payment.newValue p w ≤ (U+eps)*(cycleCost w-1) := by
      apply Classical.byContradiction; intro bad
      exact no ⟨p,A,U,M,eps,sub,lo,hi,err,cheap,pure,by omega⟩
    have other := Payment.paySum (Payment.newValue p) cycleCost (U+eps) rest (by
      intro v m
      obtain ⟨nd,len⟩ := Payment.cycleInfo _ _ q.tree v (perm.mem_iff.mpr (.tail _ m))
      exact Payment.attachedTest p A v U M eps lo hi err cheap pure
        (restrict v (one _ (.tail _ m))) nd len)
    change _ ≤ (U+eps)*total cycleCost rest at other
    rw [eq] at other
    rw [Payment.cons,←a.cut.flatten,Payment.valueFlat] at full
    change Payment.full p ≤ Payment.sum _ ks + (U+eps)*(cycleCost w-1+s)
    rw [Int.mul_add]
    omega
  have := a.restCost
  have := a.restLoss
  have := a.charges
  have := a.gains
  have := a.scores
  exact Two.refute Two.readyW labelsW longEnds shortEnds bill (by omega)
    (LossTest.highCases a.cut q.distinct (by omega) (by omega) (by omega) (by omega))
end Seven.SoloLoss

end

section

namespace Seven.SoloLoss
open ClassTree Prefix Payment

theorem threeDetailed (h : Reflection.Eligible q rs b) (mem : w ∈ q.ws) (cost : cycleCost w=3) :
    ∃ v y, y.val = v.val.take 4 ++ (v.val.drop 4).reverse ∧
      (visits (v,5) ++ visits (y,5)).Perm w ∧ PositiveBridge.Closed w [(v,5),(y,5)] ∧
      (¬ atMostOne cls q.p (visits (v,6)) ∨ ¬ atMostOne cls q.p (visits (y,6))) := by
  obtain ⟨v,y,n,k,lo,a,lo',e,pm,cl,opt⟩ :=
    three q (Int.le_of_eq h.2.2.1) h.2.2.2.1 mem cost
  have count : n+k=w.length := by simpa [visits] using pm.length_eq
  have modes : n+k=4 ∨ n+k=10 := by rcases opt with sm|lg|⟨rfl,rfl,_⟩ <;> omega
  have loss : 5 ≤ Micro.loss w := by unfold Micro.loss;omega
  obtain ⟨p,A,U,M,eps,sub,nn,_,err,_,pure,large⟩ := pressure h mem (by omega) loss
  rw [cost] at large
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  have order : q.ws.Perm (w::(l++r)) := by rw [eq];exact List.perm_middle
  have one := (Payment.rerootBound p _ _ q.tree _ _ (order.cons q.p)).2 w (.head _)
  have support : (ls v n ++ ls y k).Perm (w.map cls) := by simpa [ls] using pm.map cls
  have scale (z : V) (ok : atMostOne cls q.p (visits (z,6))) : net p z ≤ U+eps :=
    pure _ (lineSimple z) (by simp [visits]) (MicroGate.lineCost z)
      (fun i j ai vi aj vj => ok i j (sub i ai) vi (sub j aj) vj)
  have enough (sz : n+k=10) (sets : ls v 6 ++ ls y 6 ⊆ ls v n ++ ls y k ∨ (n=5 ∧ k=5))
      (g : atMostOne cls q.p (visits (v,6))) (g' : atMostOne cls q.p (visits (y,6))) : False := by
    have x := scale v g
    have y' := scale y g'
    have vals : val p v n + val p y k = Payment.value p w := by
      simpa [val,Payment.value] using Payment.permSum (Payment.weight p) support
    have := addLines p v y n k a e sz sets
    unfold Payment.newValue at large
    omega
  rcases opt with ⟨sm,cover⟩|⟨lg,cover⟩|⟨rfl,rfl,special⟩
  · have inLine : w.map cls ⊆ ls v 6 := fun _ m =>
      (List.mem_append.mp (support.mem_iff.mpr m)).elim (fun t => grows v n a t) (fun t => cover t)
    have travel : tour delta (visits (v,6)) ≤ tour delta w := by
      have len : (visits (v,6)).length=6 := by simp [visits]
      have := MicroGate.lineCost v
      unfold cycleCost at cost this
      omega
    have cap := scale v (meet q h.1 order inLine travel)
    have low := smaller p w (visits (v,6)) inLine (by intro bad;simp [bad] at count;omega)
      (Micro.treeCycles q.tree _ mem).1
    change newValue p w ≤ net p v at low
    omega
  · have absorb (z : V) (inL : ls z 6 ⊆ ls v 6 ++ ls y 6) :
        atMostOne cls q.p (visits (z,6)) := by
      intro i j ai vi aj vj
      exact one i j ai (support.mem_iff.mp (cover (inL vi))) aj (support.mem_iff.mp (cover (inL vj)))
    exact (enough lg (.inl cover) (absorb v (fun _ => List.mem_append_left _))
      (absorb y (fun _ => List.mem_append_right _))).elim
  · refine ⟨v,y,special,pm,cl,?_⟩
    by_cases g : atMostOne cls q.p (visits (v,6))
    · exact .inr (enough rfl (.inr ⟨rfl,rfl⟩) g)
    · exact .inl g
end Seven.SoloLoss

namespace Seven.SoloLoss
open ClassTree Prefix Payment PositiveBridge
theorem threeOnly (h : Reflection.Eligible q rs b) (mem : w ∈ q.ws) (cost : cycleCost w=3) :
    ∃ v y, y.val = v.val.take 4 ++ (v.val.drop 4).reverse ∧
      (visits (v,5) ++ visits (y,5)).Perm w ∧
      (¬ atMostOne cls q.p (visits (v,6)) ∨ ¬ atMostOne cls q.p (visits (y,6))) := by
  obtain ⟨v,y,e,p,_,g⟩ := threeDetailed h mem cost
  exact ⟨v,y,e,p,g⟩

theorem threeNotAlone (h : Reflection.Eligible q rs b) (cost : cycleCost w=3) : q.ws ≠ [w] := by
  intro eq
  have mem : w ∈ q.ws := by simp [eq]
  obtain ⟨v,y,_,perm,cl,_⟩ := threeDetailed h mem cost
  have len : 7 ≤ w.length := by rw [←perm.length_eq];simp [visits]
  have focus := cl.kernelClaims h.1 h.2.1 mem (by omega) len
  have rules := (cl.rules h.1 h.2.1 mem (by omega) len).2
  have ap : apart (v,5) (y,5) := (List.pairwise_cons.mp rules).1 _ (.head _)
  have bad := (List.pairwise_cons.mp focus).1 _ (.head _)
  have all := q.tree
  rw [eq] at all
  have cover : ∀ i, hits cls q.p i ∨ hits cls w i := all.2.2.2
  have both (x z : V) (no : apart (x,5) (z,5))
      (matchW : (visits (x,5) ++ visits (z,5)).Perm w) : touches q.p (x,5) := by
    let i := cls (rotate x 5)
    have hit : i ∈ ls x 6 := by simp [six,i]
    refine ⟨i,?_,hit⟩
    apply (cover i).resolve_right
    intro yes
    have place := (matchW.map cls).mem_iff.mpr yes
    rw [List.map_append] at place
    rcases List.mem_append.mp place with a|a
    · have nd : (ls x 6).Nodup := lineSimple x
      rw [six,List.nodup_append] at nd
      exact nd.2.2 _ a _ (.head _) rfl
    · exact no i hit (grows z 5 (by omega) a)
  exact bad ⟨both v y ap perm,both y v (fun i hi hj => ap i hj hi)
    (List.perm_append_comm.trans perm)⟩
end Seven.SoloLoss

end
