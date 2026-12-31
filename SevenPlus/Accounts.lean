import SevenPlus.Cuts

namespace Seven.Cuts
open ClassTree

def gain (w : List V) : Int := mass w - 1 - 5*cycleCost w
def passive (w : List V) := light w 2 ∧ gain w ≤ 0

def heavyEdge (x y : V) := if delta x y ≤ 2 then 0 else 1

private theorem lightZero (h : light w 2) (f : V → V → Nat)
    (zero : ∀ x y, delta x y ≤ 2 → f x y = 0) : tour f w = 0 := by
  cases w with
  | nil => rfl
  | cons x xs =>
    have hc := light_cheap h (Rot.zero (w := x::xs))
    have hd := h x xs .zero
    have no : ∀ p, cheap p → path f p = 0 := by
      intro p
      induction p with
      | nil => simp [path]
      | cons y ys ih =>
        cases ys with
        | nil => simp [path]
        | cons z zs =>
          intro h
          rw [path, ih h.2, zero y z h.1]
    simp [tour,via_cost,links_cost,no _ hc,zero _ _ hd]

theorem lightExtra (h : light w 2) : tour extra w = 0 :=
  lightZero h extra (fun _ _ hd => by unfold extra; omega)

theorem light_iff (w : List V) : light w 2 ↔ tour heavyEdge w = 0 := by
  constructor
  · intro h
    exact lightZero h heavyEdge (fun _ _ hd => by simp [heavyEdge,hd])
  · intro h x xs r
    have eq := (r.weight heavyEdge).trans h
    simp only [tour, via_cost,heavyEdge] at eq
    split at eq <;> omega

theorem surcharge_eq (w : List V) :
    surcharge w = if tour heavyEdge w = 0 then 0 else 1 := by
  simp [surcharge, light_iff]

theorem purePassive (sp : simple cls w) (len : 2 ≤ w.length)
    (hc : cycleCost w = 1) : passive w := by
  have size := (pureSize w sp len).2 hc
  refine ⟨?_,by simp [gain,mass,size,hc]⟩
  intro x xs r
  have h := openBound (x::xs) ((r.perm.map cls).nodup_iff.mpr sp)
  have c := r.cost.trans hc
  simp only [cycleCost,tour,via_cost,links_cost,List.length_cons] at c h
  omega

inductive Forest : Strings → Strings → Strings → Strings → Prop where
  | nil : Forest [] [] [] []
  | skip : passive w → 1 ≤ cycleCost w → Forest ws ss ps as →
      Forest (w::ws) ss (w::ps) as
  | take : ¬passive w → CyclePartition w ts → Forest ws ss ps as →
      Forest (w::ws) (ts++ss) ps (w::as)

theorem attachedSize (t : attaches cls R (w::ws)) : 2 ≤ w.length := by
  obtain ⟨_,⟨a,one⟩,⟨b,hb,nb⟩,_⟩ := t
  obtain ⟨ha,mem⟩ := (one a).mpr rfl
  cases w with
  | nil => simp [hits] at hb
  | cons x xs =>
    cases xs with
    | nil => simp [hits] at mem hb; grind
    | cons => simp

theorem forest (t : attaches cls R ws) : ∃ ss ps as, Forest ws ss ps as := by
  induction ws generalizing R with
  | nil => exact ⟨_,_,_,.nil⟩
  | cons w ws ih =>
    obtain ⟨ss,ps,as,h⟩ := ih t.2.2.2
    have sz := attachedSize t
    by_cases hp : passive w
    · exact ⟨_,_,_,.skip hp (pureSize w t.1 sz).1 h⟩
    · have np : cycleCost w ≠ 1 := fun e => hp (purePassive t.1 sz e)
      obtain ⟨ts,pt⟩ := cyclePartition w t.1 sz np
      exact ⟨_,_,_,.take hp pt h⟩

theorem total_append (f : List V → Int) (xs ys : Strings) :
    total f (xs++ys) = total f xs + total f ys := by simp [total]

theorem total_cons (f : List V → Int) (x : List V) (xs : Strings) :
    total f (x::xs) = f x + total f xs := by simp [total]

theorem total_scores (ss : Strings) :
    total earning ss = total mass ss - 5*total charge ss ∧
    total score ss = 4*total earning ss - total charge ss := by
  induction ss with
  | nil => simp [total]
  | cons x xs ih => simp only [total_cons,score,earning,mass]; omega

theorem Forest.allGood (h : Forest ws ss ps as) : ∀ s ∈ ss, good s := by
  induction h with
  | nil => simp
  | skip _ _ _ ih => exact ih
  | take _ cut _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact cut.allGood x a
    · exact ih x b

theorem Forest.perm (h : Forest ws ss ps as) : (ps++as).Perm ws ∧ ss.flatten.Perm as.flatten := by
  induction h with
  | nil => simp
  | skip _ _ _ ih => exact ⟨ih.1.cons _,ih.2⟩
  | take _ cut _ ih =>
    refine ⟨List.perm_middle.trans (ih.1.cons _),?_⟩
    simpa using cut.perm.append ih.2

theorem Forest.accounts (h : Forest ws ss ps as) :
    let s := total cycleCost ps
    let loss := -(total gain ps)
    let b := total surcharge ws
    0 ≤ s ∧ 0 ≤ loss ∧ 0 ≤ b ∧ b ≤ as.length ∧
    (tours delta ws : Int) - added ws = total charge ss + s + tours extra ws + b ∧
    added ws = total mass ss - as.length + 5*s - loss := by
  dsimp only
  induction h with
  | nil => simp [total,tours,added]
  | @skip w ws ss ps as hp lb _ ih =>
    have no := lightExtra hp.1
    have h0 : surcharge w = 0 := by simp [surcharge,hp.1]
    have gn := hp.2
    simp only [total_cons,tours,added,List.map_cons,List.sum_cons,no,h0,
      gain,mass,cycleCost] at gn lb ih ⊢
    omega
  | @take w ts ws ss ps as _ cp _ ih =>
    have c := cp.cost
    have m : total mass ts = (w.length : Int) := by rw [total_mass,cp.perm.length_eq]
    have sb : 0 ≤ surcharge w ∧ surcharge w ≤ 1 := by unfold surcharge; split <;> omega
    simp only [total_cons,total_append,added,tours,List.map_cons,List.sum_cons,
      List.length_cons,cycleCost] at c ih ⊢
    omega

def surplus (p : List V) (ws : Strings) := path extra p + tours extra ws
noncomputable def discounted (p : List V) (ws : Strings) :=
  cost delta p ws - surplus p ws - total surcharge ws

structure Ledger (p : List V) (ws ks ss ps as : Strings) : Prop where
  kernel : Partition p ks
  cycles : Forest ws ss ps as
  allGood : ∀ s ∈ ks++ss, good s
  discount : discounted p ws ≤ cost delta p ws
  nonnegative : 0 ≤ total cycleCost ps ∧ total gain ps ≤ 0 ∧
    0 ≤ total surcharge ws ∧ total surcharge ws ≤ as.length
  charges : total charge (ks++ss) = discounted p ws + 1 - total cycleCost ps
  classes : total mass (ks++ss) = 720 - (5*total cycleCost ps + total gain ps) + as.length
  earnings : total earning (ks++ss) = 715 - 5*discounted p ws + as.length - total gain ps
  scores : total score (ks++ss) = 2859 - 21*discounted p ws + total cycleCost ps +
    4*((as.length : Int) - total gain ps)

theorem treeLedger (p : List V) (ws : Strings) (ne : p ≠ []) (sp : simple cls p)
    (t : attaches cls (hits cls p) ws) : ∃ ks ss ps as, Ledger p ws ks ss ps as := by
  obtain ⟨ks,k⟩ := openPartition p ne sp
  obtain ⟨ss,ps,as,h⟩ := forest t
  have ok : ∀ s ∈ ks++ss, good s := by
    intro s hs
    rcases List.mem_append.mp hs with a|b
    · exact k.allGood _ a
    · exact h.allGood _ b
  have count := countTree cls catalogue.univ catalogue.nodup catalogue.full ws (p.map cls) sp t
  rw [List.length_map,catalogue.size] at count
  have base := k.cost
  have massK : total mass ks = (p.length : Int) := by rw [total_mass,k.flatten]
  have all := h.accounts
  have sums := total_scores (ks++ss)
  have raw : cost delta p ws = openCost p + tours delta ws - added ws := rfl
  have disc : discounted p ws = cost delta p ws - (path extra p + tours extra ws : Nat)
    - total surcharge ws := rfl
  have ch := total_append charge ks ss
  have ms := total_append mass ks ss
  dsimp only at all
  refine ⟨ks,ss,ps,as,k,h,ok,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem wordLedger (w : Almanac.Word 7) (sup : Almanac.IsSuperpermutation 7 w) :
    ∃ p ws ks ss ps as, p ≠ [] ∧ simple cls p ∧ attaches cls (hits cls p) ws ∧
      5764 + cost delta p ws ≤ (w.length : Int) ∧ Ledger p ws ks ss ps as := by
  obtain ⟨p,ws,ne,sp,t,h⟩ := reduction w sup
  obtain ⟨ks,ss,ps,as,l⟩ := treeLedger p ws ne sp t
  exact ⟨p,ws,ks,ss,ps,as,ne,sp,t,h,l⟩

theorem stringsDensity (ss : Strings) (ok : ∀ s ∈ ss, good s) :
    2 * total mass ss + 6*(ss.length : Int) ≤ 11*total charge ss := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    have a := openDensity s (ok s (by simp)).2.1
    have b := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    simp only [total_cons,mass,charge,openCost,List.length_cons]
    omega

theorem Ledger.discounted_bound (h : Ledger p ws ks ss ps as) : 131 ≤ discounted p ws := by
  have density := stringsDensity _ h.allGood
  have size := h.classes
  have cost := h.charges
  have nn := h.nonnegative
  have nz := List.length_pos_iff.mpr h.kernel.nonempty
  rw [List.length_append] at density
  omega

private theorem positive_term (f : List V → Int) (ss : Strings) (h : 0 < total f ss) :
    ∃ s ∈ ss, 0 < f s := by
  induction ss with
  | nil => simp [total] at h
  | cons x xs ih =>
    by_cases pos : 0 < f x
    · exact ⟨x,by simp,pos⟩
    rw [total_cons] at h
    obtain ⟨s,hs,hp⟩ := ih (by omega)
    exact ⟨s,List.mem_cons_of_mem _ hs,hp⟩

theorem good_charge (h : good s) : 2 ≤ charge s := by
  have nz := List.length_pos_iff.mpr h.1
  have cap := openBound _ h.2.1
  unfold charge openCost
  omega

private theorem charge_bound (ss : Strings) (ok : ∀ s ∈ ss, good s) :
    0 ≤ total charge ss ∧ ∀ s ∈ ss, charge s ≤ total charge ss := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    have a := good_charge (ok s (by simp))
    obtain ⟨b,c⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    rw [total_cons]
    refine ⟨by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · omega
    · have := c _ h
      omega

theorem Ledger.positive_score (h : Ledger p ws ks ss ps as) (low : discounted p ws ≤ 136) :
    35 ≤ total earning (ks++ss) ∧ 3 ≤ total score (ks++ss) ∧
      ∃ s ∈ ks++ss, good s ∧ 0 < score s ∧ openCost s ≤ 136 := by
  have earn := h.earnings
  have sc := h.scores
  have nn := h.nonnegative
  have ch := h.charges
  obtain ⟨s,hs,hp⟩ := positive_term score (ks++ss) (by omega)
  have cap := (charge_bound _ h.allGood).2 s hs
  change openCost s + 1 ≤ _ at cap
  exact ⟨by omega,by omega,s,hs,h.allGood _ hs,hp,by omega⟩

private theorem extract_dense (ss : Strings) (ne : ss ≠ [])
    (h : 16*total charge ss ≤ 3*total mass ss) :
    ∃ s ∈ ss, 16*charge s ≤ 3*mass s := by
  induction ss with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hd : 16*charge x ≤ 3*mass x
    · exact ⟨x,by simp,hd⟩
    simp only [total_cons] at h
    have nz : xs ≠ [] := by intro eq; simp [eq,total] at h; omega
    obtain ⟨s,hs,b⟩ := ih nz (by omega)
    exact ⟨s,List.mem_cons_of_mem _ hs,b⟩

theorem Ledger.dense134 (h : Ledger p ws ks ss ps as) (low : discounted p ws ≤ 134) :
    ∃ s ∈ ks++ss, good s ∧ 17 ≤ openCost s ∧ openCost s ≤ 134 ∧
      16*(openCost s+1) ≤ 3*(s.length : Int) := by
  have ch := h.charges
  have ms := h.classes
  have nn := h.nonnegative
  have ne : ks++ss ≠ [] := by simp [h.kernel.nonempty]
  obtain ⟨s,hs,d⟩ := extract_dense _ ne (by omega)
  have cap := (charge_bound _ h.allGood).2 s hs
  have g := h.allGood _ hs
  have den : 2*(s.length : Int) ≤ 11*openCost s+5 := openDensity _ g.2.1
  change openCost s+1 ≤ _ at cap
  change 16*(openCost s+1) ≤ 3*(s.length : Int) at d
  exact ⟨s,hs,g,by omega,by omega,d⟩

end Seven.Cuts
