import SparseGate

namespace Seven.PositiveBridge
open ClassTree Reflection Prefix Cuts MovePrice

private theorem rotateBlocks (a b : List V) (h : Cuts.Rot w (a++b)) :
    Cuts.Rot w (b++a) := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x xs ih =>
    have step : ∀ l : List V, Cuts.Rot w (x::l) → Cuts.Rot w (l++[x]) := by
      intro l hx
      cases l with
      | nil => exact hx
      | cons y ys => exact .step hx
    have hh := step (xs++b) h
    rw [List.append_assoc] at hh
    simpa [List.append_assoc] using ih _ hh


private theorem reopen (sp : simple cls j) (low : light j 2)
    (pf : profile (cycleCost j) j.length) : ∃ rs y, Opening j rs y := by
  have two : 2 ≤ j.length := by unfold profile at pf;omega
  have np : cycleCost j ≠ 1 := by have := pf.1;omega
  have pos : 0 < gain j := pf.2.2.1
  obtain ⟨r,rs,rot,seams⟩ := Micro.packLight j sp two low np
  have c := Micro.costProfile seams
  rw [rot.cost] at c
  have ne : rs ≠ [] := by
    intro empty
    have len := rot.perm.length_eq
    have := seams.size.2
    simp [empty,states,visits] at len c
    unfold Cuts.gain Cuts.mass at pos
    omega
  have closed := Micro.closedRoute seams ((rot.perm.map cls).nodup_iff.mpr sp) ne
  have val (xs : List V) : Payment.value (fun _=>1) xs = (xs.length:Int) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp_all [Payment.value,Payment.weight];omega
  have z : 0 ≤ Toll.deviation (fun _=>1) ((r::rs).length:Int) (j.length:Int) (r::rs) := by
    rw [Toll.deviation,val,rot.perm.length_eq,Int.mul_comm];omega
  obtain ⟨a,b,e,mean⟩ := Toll.rotate_mean z
  rw [e] at closed
  obtain ⟨y,l,t⟩ := (Micro.route_append _ _ _ _).mp closed
  have route := (Micro.route_append y y b a).mpr ⟨r.1,t,l⟩
  have shift : Cuts.Rot j (states (b++a)) := by
    rw [e,states,List.flatMap_append] at rot
    rw [states,List.flatMap_append]
    exact rotateBlocks _ _ rot
  have k : (r::rs).length = (b++a).length := by simp [e,Nat.add_comm]
  refine ⟨b++a,y,shift,route,(shift.perm.map cls).nodup_iff.mpr sp,by omega,
    shift.perm.length_eq,?_⟩
  intro l t eq
  have high := mean l t eq
  rw [Toll.deviation,val,k] at high
  omega

variable {W : Int}

theorem catches.guards (ok : catches a p U W f) : guards a p U W := by
  intro j sp low pf one
  obtain ⟨_,_,h⟩ := reopen sp low pf
  exact pressureLimit ok h pf one

private theorem viaRename (P : Rename.Perm) (a b : V) (xs : List V) :
    via heavyEdge (Rename.state P a) (xs.map (Rename.state P)) (Rename.state P b) =
      via heavyEdge a xs b := by
  induction xs generalizing a <;> simp_all [via,heavyEdge]

theorem guards.rename (P : Rename.Perm) (h : guards (a.map (Rename.state P)) p U W) :
    guards a (Rename.pull P p) U W := by
  intro j sp low pf one
  have k : light (j.map (Rename.state P)) 2 := by
    rw [light_iff] at low ⊢
    cases j <;> simp_all [tour,viaRename]
  rcases h _ ((Rename.simple_map P _).mpr sp) k (by simpa using pf) (Rename.one_map P one)
    with less|⟨q,A,M,sc,cap,ok,b⟩
  · left;simpa [pressure,Rename.newValue_map] using less
  · obtain ⟨t,full,ok⟩ := transport_perm P ok
    exact .inr ⟨t,A,M,sc,cap,ok,by simpa [full] using b⟩

theorem guards.reflect (h : guards (flip a) p U W) : guards a (reflected p) U W := by
  intro j sp low pf one
  have k : light (flip j) 2 := by
    rw [light_iff] at low ⊢
    have e : symmetric heavyEdge := by intro x y; simp [heavyEdge,rev_delta]
    rw [tour_flip _ e];exact low
  rcases h (flip j) (rev_simple _ sp) k (by simpa using pf) (one_flip one)
    with less|⟨q,A,M,sc,cap,ok,b⟩
  · left;simpa [pressure,newValue_flip] using less
  · exact .inr ⟨reflected q,A,M,sc,cap,transport_flip ok,by simpa [full_flip] using b⟩

theorem guards.replace (h : guards a p U W) (eq : ∀ i, hits cls b i ↔ hits cls a i) :
    guards b p U W := by
  intro j sp low pf one
  exact h j sp low pf (fun x y u v l r => one x y ((eq _).mpr u) v ((eq _).mpr l) r)

theorem transportGuard (P : Rename.Perm) (guard : guards (a.map (Rename.state P)) p U W) (h : Test p (a.map (Rename.state P)) U M eps) :
    ∃ q, Payment.full q = Payment.full p ∧ guards a q U W ∧ Test q a U M eps := by
  refine ⟨Rename.pull P p,Rename.full_map ..,guard.rename P,?_,?_,?_⟩
  · intro c hc
    apply h.1
    unfold hits
    rw [Rename.classes_map]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · intro s good one
    have := h.2.1 _ ((Rename.good_map P s).mpr good) (Rename.one_map P one)
    simpa [Rename.value_map] using this
  · intro s sm size cost one
    have := h.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size])
      (by simp [cost]) (Rename.one_map P one)
    simpa [Rename.newValue_map] using this

theorem mapGuard (x : V) (r : Bool) (guard : guards (a.map (trans x r)) p U W) (h : Test p (a.map (trans x r)) U M eps) :
    ∃ q, Payment.full q = Payment.full p ∧ guards a q U W ∧ Test q a U M eps := by
  let P := (Rename.normalize x).symm
  cases r with
  | false => exact transportGuard P guard h
  | true =>
    have he : Test p (flip (a.map (Rename.state P))) U M eps := by
      apply h.replace
      intro c
      simp [hits,Reflection.flip,List.map_map,Function.comp_def,MovePrice.trans,P]
    have g : guards (flip (a.map (Rename.state P))) p U W := by
      apply guard.replace
      intro c
      simp [hits,Reflection.flip,List.map_map,Function.comp_def,MovePrice.trans,P]
    obtain ⟨q,eq,ok⟩ := transportGuard P g.reflect (transport_flip he)
    exact ⟨q,eq.trans (full_flip p),ok⟩

end Seven.PositiveBridge
