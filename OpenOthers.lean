import SevenPlus.Focus
namespace Seven.PositiveBridge
open ClassTree Cuts Cuts.Early.Whole

structure Bank (q : Config) (j : List V) (gs : List Group) (ps : Strings) : Prop where
  order : (q.p::q.ws).Perm (j::(parts gs++ps))
  cover : ∀ g ∈ gs, g.2.flatten.Perm g.1
  goodAll : ∀ u ∈ strings gs, good u
  pure : ∀ v ∈ ps, simple cls v ∧ v.length = 6 ∧ cycleCost v = 1
  cap : total charge (strings gs) + ps.length + cycleCost j ≤ q.cost+1

private theorem opens (rest : Strings) (valid : ∀ w ∈ rest, simple cls w ∧ 2 ≤ w.length) :
    ∃ gs ps, rest.Perm (parts gs++ps) ∧ (∀ g ∈ gs, g.2.flatten.Perm g.1) ∧
      (∀ u ∈ strings gs, good u) ∧ (∀ v ∈ ps, simple cls v ∧ v.length = 6 ∧ cycleCost v = 1) ∧
      total charge (strings gs) + ps.length ≤ total cycleCost rest := by
  induction rest with
  | nil => exact ⟨[],[],by simp [parts,strings,total]⟩
  | cons w rest ih =>
    obtain ⟨gs,ps,re,perm,gd,line,cap⟩ := ih (fun v m => valid v (.tail _ m))
    obtain ⟨sp,len⟩ := valid w (.head _)
    by_cases pure : cycleCost w = 1
    · refine ⟨gs,w::ps,(re.cons _).trans List.perm_middle.symm,perm,gd,?_,?_⟩
      · intro v m; rcases List.mem_cons.mp m with rfl|m
        · exact ⟨sp,(pureSize _ sp len).2 pure,pure⟩
        · exact line v m
      · rw [total_cons,pure,List.length_cons]; omega
    · obtain ⟨ts,h⟩ := cyclePartition w sp len pure
      refine ⟨(w,ts)::gs,ps,re.cons _,?_,?_,line,?_⟩
      · intro g m; rcases List.mem_cons.mp m with rfl|m
        · exact h.perm
        · exact perm g m
      · intro u m; rcases List.mem_append.mp m with m|m
        · exact h.allGood _ m
        · exact gd _ m
      · change total charge (ts++strings gs) + ps.length ≤ _
        rw [total_append,total_cons]
        have := h.cost
        have : 0 ≤ surcharge w := by unfold surcharge;split <;> omega
        omega

theorem bank (q : Config) (m : j ∈ q.ws) : ∃ gs ps, Bank q j gs ps := by
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  have re : q.ws.Perm (j::(l++r)) := by rw [e];exact List.perm_middle
  obtain ⟨gs,ps,g,perm,gd,line,cap⟩ := opens (l++r) (fun w hit =>
    Payment.cycleInfo _ _ q.tree w (re.mem_iff.mpr (.tail _ hit)))
  obtain ⟨ks,k⟩ := openPartition q.p q.nonempty q.distinct
  refine ⟨(q.p,ks)::gs,ps,?_,?_,?_,line,?_⟩
  · exact ((re.trans (g.cons _)).cons _).trans (List.Perm.swap ..)
  · intro w hit; rcases List.mem_cons.mp hit with rfl|hit
    · rw [k.flatten]
    · exact perm _ hit
  · intro u hit;rcases List.mem_append.mp hit with hit|hit
    · exact k.allGood _ hit
    · exact gd _ hit
  · have total := Payment.treeCost q.p q.ws
    rw [Payment.permSum _ re,Payment.cons] at total
    change q.cost = openCost q.p + (cycleCost j + Cuts.total cycleCost (l++r)) at total
    have := k.cost
    change Cuts.total charge (ks++strings gs) + ps.length + cycleCost j ≤ _
    rw [total_append]
    omega

theorem Bank.one (h : Bank q j gs ps) :
    ∀ u ∈ strings gs++ps, atMostOne cls j u := by
  have one := (Payment.rerootBound (fun _ => 0) q.p q.ws q.tree j _ h.order).2
  intro u m;rcases List.mem_append.mp m with m|m
  · obtain ⟨g,mg,mu⟩ := List.mem_flatMap.mp m
    exact Payment.pieceOne j g.1 g.2 (h.cover g mg)
      (one _ (List.mem_append_left _ (List.mem_map.mpr ⟨g,mg,rfl⟩))) _ mu
  · exact one _ (List.mem_append_right _ m)

private theorem bulk (p : K → Nat) (gs : List Group) (cover : ∀ g ∈ gs, g.2.flatten.Perm g.1) :
    Payment.sum (Payment.newValue p) (parts gs) ≤ total (Payment.value p) (strings gs) := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons g gs ih =>
    have k := ih (fun w m => cover w (.tail _ m))
    have equal : Payment.value p g.2.flatten = Payment.value p g.1 :=
      Payment.permSum _ ((cover g (.head _)).map cls)
    rw [Payment.valueFlat] at equal
    change total (Payment.value p) g.2 = _ at equal
    change Payment.sum _ (g.1::parts gs) ≤ total _ (g.2++strings gs)
    rw [Payment.cons,total_append,Payment.newValue]
    omega

theorem Bank.value (h : Bank q j gs ps) (p : K → Nat) :
    Payment.full p ≤ Payment.value p j + total (Payment.value p) (strings gs)
      + total (Payment.newValue p) ps := by
  have bound := (Payment.rerootBound p q.p q.ws q.tree j _ h.order).1
  rw [Payment.append] at bound
  have cap := bulk p gs h.cover
  change Payment.full p ≤ _ + Payment.sum (Payment.newValue p) ps
  omega

private theorem Bank.focus (h : Bank q j gs ps) (m : u ∈ strings gs) :
    ∃ w ts oth, Focus q (strings gs) (j::ps) w ts oth ∧ u ∈ ts := by
  have perm : (q.p::q.ws).Perm (parts gs++j::ps) :=
    h.order.trans List.perm_middle.symm
  have cover := h.cover
  obtain ⟨g,mg,mu⟩ := List.mem_flatMap.mp m
  obtain ⟨l,r,k⟩ := List.append_of_mem mg
  let os := l++r
  have re : gs.Perm (g::os) := by rw [k]; exact List.perm_middle
  have psplit : (q.p::q.ws).Perm (g.1::(parts os++j::ps)) :=
    perm.trans (List.Perm.append_right (j::ps) (re.map Prod.fst))
  have ing := psplit.mem_iff.mpr (List.mem_cons_self ..)
  have one := (Payment.rerootBound (fun _ => 0) q.p q.ws q.tree g.1 _ psplit).2
  refine ⟨g.1,g.2,strings os,⟨ing,?_,cover g mg,?_,?_⟩,mu⟩
  · exact (re.map Prod.snd).flatten
  · rcases List.mem_cons.mp ing with e|a
    · rw [e]; exact q.distinct
    · exact (Payment.cycleInfo _ _ q.tree _ a).1
  · intro s hit
    rcases List.mem_append.mp hit with b|b
    · obtain ⟨v,mv,ms⟩ := List.mem_flatMap.mp b
      exact Payment.pieceOne g.1 v.1 v.2 (cover v (re.mem_iff.mpr (.tail _ mv)))
        (one _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,mv,rfl⟩))) _ ms
    · exact one _ (List.mem_append_right _ b)

theorem Bank.pick (h : Bank q j gs ps) (m : u ∈ strings gs) :
    ∃ rest, (strings gs).Perm (u::rest) ∧ ∀ v ∈ rest++ps, atMostOne cls u v := by
  obtain ⟨w,ts,oth,f,here⟩ := h.focus m
  obtain ⟨a,b,eq⟩ := List.append_of_mem here
  have p : ts.Perm ([u]++(a++b)) := by rw [eq];exact List.perm_middle
  obtain ⟨rest,re,one⟩ := f.select p
  refine ⟨rest,re,?_⟩
  intro v m
  have more : v ∈ rest++j::ps := by simp only [List.mem_append,List.mem_cons] at *; grind
  simpa using one v more
end Seven.PositiveBridge
