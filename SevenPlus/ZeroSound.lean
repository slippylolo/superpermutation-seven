import SevenPlus.ZeroTest
import SevenPlus.Small
import SevenPlus.Support
import SevenPlus.Tagged
import SevenPlus.Lines135
import SevenPlus.RenameDense
import SevenPlus.RenameWord
import SevenPlus.LossShape

namespace Seven.ZeroLoss
open ClassTree Prefix Prices135

def excludes (u : List V) (cost : Int) : Prop :=
  ∃ p : K → Nat, ∃ m : Int, m ≤ 100000 ∧
    (∀ i, hits cls u i → p i = 0) ∧
    Payment.cheapTest p u 100000 m ∧
    Payment.pureTest p u 100000 0 ∧
    13700000 + m < Payment.full p + 100000 * cost

theorem pull {cost : Int} (a : Rename.Perm) (u : List V) (h : excludes (u.map (Rename.state a)) cost) :
    excludes u cost := by
  obtain ⟨p,m,cap,z,h,pure,t⟩ := h
  refine ⟨Rename.pull a p,m,cap,?_,?_,?_,by simpa [Rename.full_map] using t⟩
  · intro i hi
    apply z
    rw [hits,Rename.classes_map]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  · intro v good one
    have hh := h _ ((Rename.good_map a _).mpr good) (Rename.one_map a one)
    simpa [Rename.value_map] using hh
  · intro v sp len c one
    have hh := pure (v.map (Rename.state a)) (by simpa) (by simpa) (by simpa) (Rename.one_map a one)
    simpa [Rename.newValue_map] using hh

def cert (c : Card) : Cert := ⟨c.rows,c.p,c.maximum,0,0⟩

theorem covered (rs : List Row) (hv : Dense.Valid rs)
    (c : Card)
    (same : rs.map Dense.liftRow = c.rows) (ok : valid c) :
    excludes (states rs) (rs.length+1) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, stored_eq] at ok
  obtain ⟨⟨⟨⟨cap,ineq⟩,zeros⟩,lines⟩,scan⟩ := ok
  have inj : Function.Injective Index.cId := fun _ _ h => Index.cId_inj h
  have matchZero (i : K) : Dense.price c.p i = 0 ↔ hits cls (states rs) i := by
    have t := zeros _ (Index.cId_lt i)
    have h := seedSpec Dense.encoding Index.cId Index.cls_eq inj (cert c) rs hv.sizes same i
    rw [← h,Cert.inSeed,← Cert.seedMask_spec]
    change c.p (Index.cId i) = 0 ↔ (Cert.seedMask c.rows).testBit (Index.cId i) = true
    rw [← of_decide_eq_true t]
    simp
  refine ⟨Dense.price c.p,c.maximum,by omega,(fun i => (matchZero i).mpr),?_,?_,?_⟩
  · intro x good one
    obtain ⟨xs,eq,v,n⟩ := Dense.packGood good
    rw [←eq] at one
    have h := Fast.generic _ 720 scan _ (Dense.liftValidF 100000 c.maximum c.p _ xs v one
      (fun i => (matchZero i).mp))
    have pay := Dense.paymentsF 100000 c.maximum c.p xs v.sizes
    rw [List.length_map] at h
    change Fast.payments (Dense.fwd 100000 c.maximum c.p) (xs.map Dense.liftRow)
        ≤ xs.length * 100000 + c.maximum at h
    rw [eq] at pay
    omega
  · apply Dense.pureLines (cert c) _ _ (fun i => (matchZero i).mp)
    intro i hi di j hj
    change ((Fast.table 100000 c.maximum Index.cls c.p).get (6*i) 6).distinct = true at di
    have l := lines i hi
    simp only [di,Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range,decide_eq_true_eq] at l
    exact l j hj
  · have t := total Index.cId c.p (universePerm _ inj Index.cId_lt Index.cId_surj)
    change Payment.full (Dense.price c.p) = _ at t
    have len := congrArg List.length same
    simp only [List.length_map] at len
    omega

theorem routeValid (h : Micro.Route x rs y) (sp : simple cls (states rs)) :
    Dense.Valid rs := by
  refine ⟨?_,?_,sp⟩
  · intro r hr
    obtain ⟨a,b,e⟩ := List.append_of_mem hr
    rw [e] at h
    obtain ⟨_,_,hr⟩ := (Micro.route_append _ _ _ _).mp h
    exact hr.2.1
  · intro l r t z e
    rw [e] at h
    obtain ⟨_,_,hr⟩ := (Micro.route_append _ _ _ _).mp h
    obtain ⟨v,hv,_,ht⟩ := hr.2.2
    rw [ht.1] at hv
    exact hv

theorem named (h : Micro.Route y rs y) :
    (rs.map (Rename.row (Rename.normalize y))).map Micro.token = Micro.normalized y rs := by
  let a := Rename.normalize y
  have e : (rs.map (Rename.row a)).map Micro.token =
      (rs.map Micro.token).map (Micro.rename (Rename.symbol a)) := by
    simp [List.map_map,Function.comp_def,Micro.token,Micro.rename,Rename.row,Rename.asWord_map]
  obtain ⟨ps,_,_,tk⟩ := Micro.encodeRoute h
  rw [e,Micro.normalized,←tk,←Micro.tokens_name,←Micro.tokens_name,Micro.name_unit,
      ←Rename.asWord_map,Rename.normalized_word]

theorem reorder (perm : v.Perm w) (h : excludes v c) : excludes w c := by
  obtain ⟨p,m,cap,z,h,pure,t⟩ := h
  have e : hits cls v = hits cls w := funext fun _ => propext (perm.map cls).mem_iff
  refine ⟨p,m,cap,e ▸ z,?_,?_,t⟩
  · simpa only [Payment.cheapTest,atMostOne,e] using h
  · simpa only [Payment.pureTest,atMostOne,e] using pure

theorem impossible (q : Config) (hi : q.cost ≤ 137) (mem : w ∈ q.ws)
    (h : excludes w (cycleCost w)) : False := by
  obtain ⟨p,m,cap,z,h,pure,t⟩ := h
  obtain ⟨a,b,e⟩ := List.append_of_mem mem
  have perm : q.ws.Perm (w::(a++b)) := by rw [e]; exact List.perm_middle
  have limit := Payment.cyclePrices p q.p w q.ws _ q.nonempty q.distinct q.tree perm
    100000 m 0 (by decide) cap (by decide) h pure z
  unfold Config.cost at hi
  omega

theorem noZero (data : Array (Nat × Array Nat))
    (ok : SmallLoss.zeroPatterns.all (fun p => valid (card data p)) = true)
    (q : Config) (hi : q.cost ≤ 137) (mem : w ∈ q.ws)
    (h : SmallLoss.Shape w 0 rs y p) : False := by
  have sp := (Micro.treeCycles q.tree _ mem).1
  have v := routeValid h.route ((h.rotation.perm.map cls).nodup_iff.mpr sp)
  let a := Rename.normalize y
  let ns := rs.map (Rename.row a)
  have eq : ns.map Micro.token = p := (named h.route).trans h.normalizedEq
  have same : ns.map Dense.liftRow = (card data p).rows := by
    change ns.map Dense.liftRow = p.map toID
    simp only [←eq,List.map_map]
    rfl
  have ex := covered ns (Rename.valid_map a _ v) _ same (List.all_eq_true.mp ok _ h.pattern)
  simp only [ns,Rename.states_map,List.length_map,←h.cost] at ex
  exact impossible q hi mem (reorder h.rotation.perm (pull a _ ex))

end Seven.ZeroLoss
