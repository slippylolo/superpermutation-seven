import DuetGroups
set_option maxRecDepth 8192
namespace Seven.PositiveBridge
open ClassTree Prefix

def invariant (k : Nat) :=
  (List.range 720).all fun i => trial.p (MovePrice.index (Index.word k) false (Index.word i)) == trial.p i

def safeSeeds (seeds : List Nat) :=
  safe (seeds.map fun i => (i,false)) && seeds.all invariant

def completeStarts (seeds starts : List Nat) :=
  let table := Std.HashSet.ofList starts
  (List.range 5040).all fun i => seeds.any fun j => table.contains (stateId j i)

theorem pricesInvariant (ok : invariant (Index.vId x) = true) :
    Rename.pull (perm x) (Dense.price trial.p) = Dense.price trial.p := by
  funext i
  have e := MovePrice.trans_index x false (Index.representative i)
  change Index.cId (cls (Rename.state _ _)) = _ at e
  rw [Rename.cls_map,Index.representative_cls] at e
  have t := (List.all_eq_true.mp ok) _ (List.mem_range.mpr (Index.cId_lt i))
  rw [←e] at t
  change trial.p (Index.cId (Rename.cell (perm x) i)) = trial.p (Index.cId i)
  exact beq_iff_eq.mp t

theorem tinyBySeeds (keep : safe acts = true) (sym : safeSeeds seeds = true)
    (all : completeStarts seeds starts = true)
    (ok : walkStarts (offered acts gs (build gs)) starts = true)
    (prices : PaidGroups gs) : TinyTests := by
  intro j _ c f mid valid one hit
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil (hit.nonempty (by decide))
  have next := (List.all_eq_true.mp all) _ (List.mem_range.mpr (Index.vId_lt r.1))
  obtain ⟨s,m,here⟩ := List.any_eq_true.mp next
  have atStart : stateId s (Index.vId r.1) ∈ starts := by
    simpa [Std.HashSet.contains_iff_mem,Std.HashSet.mem_ofList] using here
  obtain ⟨safe,inv⟩ := Bool.and_eq_true_iff.mp sym
  have guard := of_decide_eq_true (List.all_eq_true.mp safe (s,false) (List.mem_map.mpr ⟨s,m,rfl⟩))
  obtain ⟨x,hx⟩ := Index.vId_surj s guard.1
  have eq := pricesInvariant (x:=x) (by rw [hx];exact List.all_eq_true.mp inv _ m)
  let P := perm x
  have fixed : trial.fixed (j.map (Rename.state P)) :=
    onCycle_fix x false f (by simpa [hx] using guard.2)
  have cost : cycleCost (j.map (Rename.state P)) = 17 := by simp [c]
  have v := Rename.valid_map P _ valid
  have one' : atMostOne cls (j.map (Rename.state P)) (states ((r::rs).map (Rename.row P))) := by
    rw [Rename.states_map];exact Rename.one_map _ one
  have high : Crossing (Rename.pull P (Dense.price trial.p)) 100000 (r::rs) := by rw [eq];exact hit
  have seed : Index.vId (Rename.row P r).1 ∈ starts := by
    rw [←hx,stateId_eq] at atStart
    exact atStart
  have offer := coveredStart (r:=Rename.row P r) (rs:=rs.map (Rename.row P))
    fixed v one' (high.rename P) ok seed
  obtain ⟨p,U,A,h⟩ := offer_sound fixed cost v (by simp) offer keep prices
  exact ⟨_,_,_,h.pull P⟩
end Seven.PositiveBridge
