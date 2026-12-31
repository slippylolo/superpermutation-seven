import SevenPlus.EndOrigin
namespace Seven.EndNames
open ClassTree Prefix Reflection Beginnings.Tip210

def price (P : Rename.Perm) (d : Code) := Rename.pull P (Dense.price d.c.p)

theorem pass (d : Code) (P : Rename.Perm) (h : Eligible q rs b)
    (short : units (terminal rs) ≤ 30)
    (ctx : Context d (move P r) (move P a) (attached q) (loss q))
    (g : gate d = true) (bk : Back d) :
    EndPass q r a (price P d) d.c.unit d.c.excess d.x := by
  simp only [gate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at g
  obtain ⟨⟨⟨mask,zero⟩,strict⟩,lines⟩ := g
  have fix := fixed d (suffix_law ctx.law ⟨_,rfl⟩) ctx.named mask
  rw [move_states] at fix
  refine ⟨by omega,?_,MicroGate.shortCycleRename h short P fix lines,?_,?_⟩
  · intro k mem
    have hit : hits cls ((states a).map (Rename.state P)) (Rename.cell P k) := by
      unfold hits
      rw [Rename.classes_map]
      exact List.mem_map.mpr ⟨k,mem,rfl⟩
    have bit := (fix _).mpr hit
    have test := zero _ (List.mem_range.mpr (Index.cId_lt (Rename.cell P k)))
    change d.c.p (Index.cId (Rename.cell P k)) = 0
    simpa [bit] using test
  · unfold price
    rw [Rename.full_map,d.c.full,← units_move P a,ctx.cost]
    exact strict
  · have arm := bk _ _ _ _ ctx
    rw [move_states,← Rename.value_map,cost_move] at arm
    exact arm

theorem namedPass (ds : List Code) (g : ds.all gate = true)
    (bk : ∀ d ∈ ds, Back d) (h : Eligible q rs b) (short : units (terminal rs) ≤ 30)
    (f : Naming) (inj : Function.Injective f) (small : ∀ i, f i < 7)
    (r prior : List Row) (parts : b = r++prior) (heavy : Bool)
    (matchCode : ds.any (fun d => fits d heavy (prior.map (token f)) ((terminal rs).map (token f))) = true)
    (entry : heavy = true → Heavy r (prior++terminal rs)) :
    ∃ p U eps x, EndPass q r (prior++terminal rs) p U eps x := by
  obtain ⟨P,ok⟩ := permutation f inj small
  obtain ⟨d,mem,eq⟩ := List.any_eq_true.mp matchCode
  have fit : fits d heavy (names (move P prior)) (names (move P (terminal rs))) = true := by
    rw [names_move P _ ok,names_move P _ ok];exact eq
  exact ⟨_,_,_,_,pass d P h short (context d h short P r prior parts fit entry)
    (List.all_eq_true.mp g _ mem) (bk _ mem)⟩

theorem shortPrices (ds : List Code) (cov : cover 30 ds = true)
    (g : ds.all gate = true) (bk : ∀ d ∈ ds, Back d) : ShortPrices := by
  simp only [cover,Bool.and_eq_true,List.all_eq_true] at cov
  obtain ⟨⟨general,heavy⟩,leaf⟩ := cov
  refine ⟨?_,?_,?_⟩
  · intro t ht ne q rs b h short f inj small eq
    have someCode := general t ht
    simp [ne] at someCode
    obtain ⟨p,U,eps,x,ok⟩ := namedPass ds g bk h short f inj small b [] (by simp) false
      (by simpa [eq] using someCode) (by simp)
    exact ⟨b,terminal rs,p,U,eps,x,h.2.2.2.2.2.split,⟨[],rfl⟩,ok⟩
  · intro q rs b h short f inj small eq entry
    exact namedPass ds g bk h short f inj small b [] (by simp) true
      (by simpa only [List.map_nil,eq] using heavy) (fun _ => entry)
  · intro lab mem q rs b h short f inj small eq r prior parts names _ _
    exact namedPass ds g bk h short f inj small r prior parts false
      (by rw [←names,eq];exact leaf _ mem) (by simp)

end Seven.EndNames
