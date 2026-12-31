import SevenPlus.RenameDense
import SevenPlus.MicroCycleGate
namespace Seven.Micro
open ClassTree Prefix

private theorem finishMove (P : Rename.Perm) (x : V) (xs : List V) :
    finish (Rename.state P x) (xs.map (Rename.state P)) = Rename.state P (finish x xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem rotMove (P : Rename.Perm) (r : Cuts.Rot w l) :
    Cuts.Rot (w.map (Rename.state P)) (l.map (Rename.state P)) := by
  induction r with
  | zero => exact .zero
  | step _ ih =>
    simp only [List.map_cons,List.map_append,List.map_nil] at ih ⊢
    exact .step ih

theorem lightMove (P : Rename.Perm) (h : Cuts.light w m) :
    Cuts.light (w.map (Rename.state P)) m := by
  intro x xs r
  have e := rotMove P.symm r
  simp only [List.map_map,Function.comp_def,Rename.state_left,List.map_id',List.map_cons] at e
  have le := h _ _ e
  rwa [finishMove,Rename.delta_map] at le

private theorem lightEntry (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (low : Cuts.light w 2) (cost : cycleCost w = 11 ∨ cycleCost w = 13) (d : loss w = 2) :
    cycleEntry w ∈ entries := by
  obtain ⟨rs,y,p,h⟩ := lightSmallCycle w sp len low (.inr ⟨cost,d⟩)
  have hm : p ∈ prototypes := by rcases h.byLoss with a|b; omega; exact b.2.2
  refine (entries_spec _).mpr ⟨p,hm,y,?_⟩
  have price := h.costEq d
  unfold cycleEntry entry
  rw [ordered_perm h.classes,show (cycleCost w).toNat=p.length+1 by omega]

private theorem allWidths (r : List Row) (h : Realization w r y proto) (d : loss w = 1) :
    r.length = 5 ∧ ∀ t ∈ r, t.2 = 6 := by
  have eq : proto = five := by
    rcases h.byLoss with a|b
    · exact a.2
    · omega
  have matchWidths := congrArg (List.map Prod.snd) h.original
  have same : r.map Prod.snd = [6,6,6,6,6] := by
    simpa [List.map_map,Function.comp_def,token,eq,five,rename] using matchWidths
  constructor
  · simpa using congrArg List.length same
  · intro t ht
    have mem : t.2 ∈ r.map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
    simpa [same] using mem

private theorem checkLine (p : Nat → Nat) (t : Int) (a : List V) (v : V)
    (check : affordable p t (blocked a)) (one : atMostOne cls a (visits (v,6)))
    (sp : simple cls (visits (v,6))) :
    Payment.newValue (fromKeys p) (visits (v,6)) ≤ t := by
  have h := pricedSupport p t a (visits (v,6)) 1 check one sp
    (by simp [visits]) (List.mem_append_left _ (lines_full v))
  simpa using h

theorem pricedLight (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (low : Cuts.light w 2)
    (profile : cycleCost w = 1 ∨ smallProfile w)
    (p : Nat → Nat) (t : Int) (a : List V)
    (check : affordable p t (blocked a)) (one : atMostOne cls a w) :
    Payment.newValue (fromKeys p) w ≤ t*cycleCost w := by
  rcases profile with pure|⟨cost,d⟩|⟨cost,d⟩
  · obtain ⟨v,e⟩ := pureLine w sp len pure
    rw [pure,Int.mul_one,e]
    exact checkLine p t a v check (e ▸ one) (e ▸ sp)
  · obtain ⟨rs,y,proto,h⟩ := lightSmallCycle w sp len low (.inl ⟨cost,d⟩)
    obtain ⟨n,sizes⟩ := allWidths rs h d
    have perm : (rs.map visits).flatten.Perm w := h.rotation.perm
    apply Payment.fiveRows (fromKeys p) w (rs.map visits) t (by simpa using n) perm cost
    intro z hz
    have overlap := Payment.pieceOne a w _ perm one z hz
    have simpleRow : simple cls z := by
      obtain ⟨l,r,eq⟩ := List.append_of_mem hz
      have nd := (perm.map cls).nodup_iff.mpr sp
      rw [eq] at nd
      simp only [List.flatten_append,List.flatten_cons,List.map_append,List.nodup_append] at nd
      exact nd.2.1.1
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have row : r = (r.1,6) := Prod.ext rfl (sizes r hr)
    rw [row] at overlap simpleRow ⊢
    exact ⟨by simp [visits], checkLine p t a r.1 check overlap simpleRow⟩
  · have hit := lightEntry w sp len low cost d
    have nonempty : w ≠ [] := by intro e; simp [e] at len
    have test := pricedSupport p t a w (cycleCost w).toNat check one sp nonempty
      (List.mem_append_right lines hit)
    have pos : ((cycleCost w).toNat:Int) = cycleCost w := by omega
    rwa [pos] at test

end Seven.Micro

namespace Seven.MicroGate
open ClassTree WholeGate Micro

theorem cycleRename (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (profiles : ∀ w ∈ q.ws, cycleCost w = 1 ∨ smallProfile w)
    (P : Rename.Perm) (fixed : Code.fixed c (a.map (Rename.state P)))
    (check : cycleCheck c = true) :
    ∀ w ∈ q.ws, atMostOne cls a w →
      Payment.newValue (Rename.pull P (Dense.price c.p)) w ≤ ((c.unit:Int)+c.excess)*cycleCost w := by
  have eq : fromKeys (c.p ∘ index) = Dense.price c.p := by
    funext k
    exact congrArg c.p (decode k)
  intro w mem one
  obtain ⟨sp,len⟩ := treeCycles q.tree w mem
  have pr : cycleCost (w.map (Rename.state P)) = 1 ∨ smallProfile (w.map (Rename.state P)) := by
    simpa [smallProfile,Micro.loss] using profiles w mem
  have hy := pricedLight _ ((Rename.simple_map P w).mpr sp) (by simpa using len)
    (lightMove P ((noHeavy q lim lb).2 _ mem)) pr _ _ _ (affordableCode fixed check)
    (Rename.one_map P one)
  simpa only [eq,Rename.newValue_map,Rename.cycleCost_map] using hy
end Seven.MicroGate
