import DuetAction
namespace Seven.PositiveBridge
open ClassTree Prefix

structure Group where
  count : Nat
  mask : Nat
  left : List Nat
  right : List Nat
  deriving Inhabited

def Group.accepts (g : Group) (z : Lead.Mark) (left : Nat) :=
  g.mask == z.mask && g.count == z.size && g.left.contains left && g.right.contains z.last

def maskKey (m : Nat) := m % 9223372036854775783

abbrev Book := Std.HashMap Nat Nat

def build (gs : Array Group) : Book :=
  (List.range gs.size).foldl (fun m i => m.insert (maskKey (gs[i]?.getD default).mask) i) {}

def matchGroup (gs : Array Group) (book : Book) (ids : Walk.Path) :=
  let z := Lead.mark ids
  match book[maskKey z.mask]? with
  | none => false
  | some i =>
    match gs[i]? with
    | none => false
    | some g => g.accepts z (Index.reverse (ids.headD (0,0)).1)

abbrev Action := Nat × Bool

def safe (acts : List Action) :=
  acts.all fun a => decide (a.1 < 5040 ∧ WholeGate.image trial.mask a.1 a.2 = trial.mask)

def offered (acts : List Action) (gs : Array Group) (book : Book) (ids : Walk.Path) :=
  acts.any fun a => matchGroup gs book (onIds a.1 a.2 ids)

structure Describes (g : Group) (a : List Row) : Prop where
  count : g.count = a.length
  mask : ∀ i, g.mask.testBit (Index.cId i) = true ↔ hits cls (states a) i
  left : ∃ x xs, a = x::xs ∧ Index.vId (Dense.rev x.1) ∈ g.left
  right : ∃ xs x, a = xs++[x] ∧ Index.vId (last x) ∈ g.right

theorem match_sound (valid : Dense.Valid a) (ne : a ≠ [])
    (ok : matchGroup gs book (Lead.ids a) = true) :
    ∃ (i : Nat) (g : Group), gs[i]? = some g ∧ Describes g a := by
  unfold matchGroup at ok
  cases n : book[maskKey (Lead.mark (Lead.ids a)).mask]? with
  | none => simp [n] at ok
  | some i =>
    cases h : gs[i]? with
    | none => simp [n,h] at ok
    | some g =>
      simp only [n,h,Group.accepts,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
      obtain ⟨⟨⟨support,size⟩,left⟩,right⟩ := ok
      refine ⟨i,g,h,size.trans (Lead.size_rows _),?_,?_,?_⟩
      · intro k
        rw [support]
        change (Lead.profile a).mask.testBit _ = true ↔ _
        rw [Lead.mask_rows _ valid.sizes]
        exact ⟨fun ⟨u,m,e⟩ => Index.cId_inj e ▸ m,fun m => ⟨k,m,rfl⟩⟩
      · obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil ne
        change Index.reverse (Index.vId r.1) ∈ g.left at left
        rw [Index.reverse_eq _ (Dense.rev r.1) rfl] at left
        exact ⟨r,rs,rfl,left⟩
      · obtain ⟨xs,x,split,eq⟩ := Lead.last_rows _ valid.sizes ne
        exact ⟨xs,x,split,eq.symm ▸ right⟩

def PaidGroups (gs : Array Group) :=
  ∀ (i : Nat) g, gs[i]? = some g → ∀ j a, trial.fixed j → cycleCost j = 17 →
    Dense.Valid a → Describes g a → ∃ p U A, Duet j a p U A

theorem offer_sound (fixed : trial.fixed j) (cost : cycleCost j = 17)
    (valid : Dense.Valid a) (ne : a ≠ []) (ok : offered acts gs book (Lead.ids a) = true)
    (keep : safe acts = true) (paid : PaidGroups gs) : ∃ p U A, Duet j a p U A := by
  obtain ⟨⟨n,r⟩,m,test⟩ := List.any_eq_true.mp ok
  obtain ⟨bound,mask⟩ := of_decide_eq_true (List.all_eq_true.mp keep _ m)
  obtain ⟨x,hx⟩ := Index.vId_surj n bound
  change matchGroup gs book (onIds n r (Lead.ids a)) = true at test
  rw [←hx,idsAction x r valid] at test
  have nz : onRows x r a ≠ [] := by
    have := List.length_pos_iff.mpr ne
    apply List.length_pos_iff.mp
    cases r <;> simpa [onRows]
  have v := onRows_valid x r valid
  obtain ⟨i,g,atI,d⟩ := match_sound v nz test
  have f := onCycle_fix x r fixed (by simpa [hx] using mask)
  obtain ⟨p,U,A,h⟩ := paid _ _ atI _ _ f ((onCycle_cost ..).trans cost) v d
  obtain ⟨q,qh⟩ := h.undoAction x r valid
  exact ⟨_,_,_,qh⟩

theorem tinyByScan (keep : safe acts = true)
    (ok : walkStarts (offered acts gs (build gs)) (List.range 5040) = true)
    (prices : PaidGroups gs) : TinyTests := by
  intro j _ c f mid valid one hit
  have nz := hit.nonempty (by decide)
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil nz
  exact offer_sound f c valid nz
    (coveredStart f valid one hit ok (List.mem_range.mpr (Index.vId_lt _))) keep prices
end Seven.PositiveBridge
