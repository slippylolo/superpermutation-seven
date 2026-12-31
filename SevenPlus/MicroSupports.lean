import SevenPlus.MicroConfig

namespace Seven.Micro
open ClassTree

def key : W → Nat
  | [] => 1
  | a::t => 7*key t + a.val

private theorem key_pos (s : W) : 0 < key s := by
  induction s <;> simp only [key] <;> omega

theorem key_injective : Function.Injective key := by
  intro s
  induction s with
  | nil =>
    intro t eq
    cases t with
    | nil => rfl
    | cons b t => have := key_pos t; simp only [key] at eq; omega
  | cons a s ih =>
    intro t eq
    cases t with
    | nil => have := key_pos s; simp only [key] at eq; omega
    | cons b t =>
      simp only [key] at eq
      have h : a.val=b.val := by omega
      rw [Fin.ext h,ih (by omega : key s = key t)]

def unique : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x::y::xs => if x=y then unique (y::xs) else x :: unique (y::xs)

theorem unique_mem (x : Nat) (xs : List Nat) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => rw [unique]; split <;> simp_all

theorem unique_sorted (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (unique xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    cases xs with
    | nil => simp [unique]
    | cons b xs =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
      rw [unique]
      split
      · exact ih tail
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro x hx
      have ab := head b (by simp)
      rcases List.mem_cons.mp ((unique_mem x _).mp hx) with rfl|mem
      · omega
      · have := (List.pairwise_cons.mp tail).1 x mem
        omega

def ordered (s : List W) := unique ((s.map key).mergeSort Nat.ble)

private theorem sorted (s : List Nat) :
    (s.mergeSort Nat.ble).Pairwise (fun a b => Nat.ble a b = true) :=
  List.pairwise_mergeSort (by simp only [Nat.ble_eq]; omega)
    (by simp only [Bool.or_eq_true,Nat.ble_eq]; omega) s

theorem ordered_sorted (s : List W) : (ordered s).Pairwise (· < ·) := by
  apply unique_sorted
  simpa only [Nat.ble_eq] using sorted (s.map key)

theorem key_mem (c : W) (s : List W) : key c ∈ ordered s ↔ c ∈ s := by
  rw [ordered,unique_mem,(List.mergeSort_perm _ _).mem_iff]
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    rwa [key_injective eq] at hx
  · intro h
    exact List.mem_map.mpr ⟨c,h,rfl⟩

theorem ordered_perm (h : s.Perm t) : ordered s = ordered t := by
  unfold ordered
  apply congrArg unique
  exact List.Perm.eq_of_pairwise (by simp only [Nat.ble_eq]; omega) (sorted _) (sorted _)
    ((List.mergeSort_perm _ _).trans ((h.map key).trans (List.mergeSort_perm _ _).symm))

def starts (_defer : Unit := ()) : List V := catalogue.marks.map Prod.fst

theorem starts_full (v : V) : v ∈ starts := by
  have size := v.property.1
  have len : (completed v).length = 7 := by simp [completed,size]
  have nd : (completed v).Nodup := by
    simp [completed,List.nodup_append,v.property.2]
    grind [missing_spec]
  obtain ⟨e,mem,eq,_⟩ := marked _ len nd
  have h : e.1 = v := Subtype.ext (by simpa [completed,size] using eq.symm)
  exact List.mem_map.mpr ⟨_,mem,h⟩

abbrev Entry := Nat × List Nat

def entry (y : V) (p : List Token) : Entry := (p.length+1, ordered (support y p))

def candidates (_defer : Unit := ()) : List Entry :=
  prototypes.flatMap fun p => starts.map fun y => entry y p

def entries (_defer : Unit := ()) : List Entry := (Std.HashSet.ofList candidates).toList

theorem entries_spec (e : Entry) : e ∈ entries ↔ ∃ p ∈ prototypes, ∃ y, entry y p = e := by
  simp [entries,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,candidates,starts_full]

theorem entries_nodup : entries.Nodup := by
  have h := (Std.HashSet.ofList candidates).distinct_toList
  change (Std.HashSet.ofList candidates).toList.Pairwise (· ≠ ·)
  exact List.Pairwise.imp (by intro a b ne eq; subst b; simp at ne) h

private theorem support_length (y : V) (p : List Token) :
    (support y p).length = (p.map Prod.snd).sum := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [support,restored,spell,List.map_cons,List.flatMap_cons,List.length_map,
      List.length_append,List.sum_cons,spellToken,rename,List.length_range] at ih ⊢
    omega

theorem Realization.costEq (h : Realization w rs y proto) (d : loss w = 2) :
    cycleCost w = proto.length+1 := by
  have mem : proto ∈ prototypes := by rcases h.byLoss with a|b; omega; exact b.2.2
  have all : prototypes.all (fun p => decide ((p.map Prod.snd).sum = 5*p.length+4)) = true :=
    by decide +kernel
  have a := of_decide_eq_true (List.all_eq_true.mp all _ mem)
  have b := h.classes.length_eq
  rw [List.length_map,support_length] at b
  unfold loss at d
  omega

def cycleEntry (w : List V) : Entry := ((cycleCost w).toNat, ordered (w.map fun v => (cls v).val))

theorem configEntry (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (cost : cycleCost w = 11 ∨ cycleCost w = 13) (d : loss w = 2) :
    cycleEntry w ∈ entries := by
  obtain ⟨rs,y,p,h⟩ := configSmallCycle q lim lb w mem (.inr ⟨cost,d⟩)
  have hm : p ∈ prototypes := by rcases h.byLoss with a|b; omega; exact b.2.2
  refine (entries_spec _).mpr ⟨p,hm,y,?_⟩
  have price := h.costEq d
  unfold cycleEntry entry
  rw [ordered_perm h.classes,show (cycleCost w).toNat=p.length+1 by omega]

theorem cycleEntry_hits (w : List V) (c : K) : key c.val ∈ (cycleEntry w).2 ↔ hits cls w c := by
  simp only [cycleEntry,key_mem,hits,List.mem_map]
  constructor
  · rintro ⟨v,m,e⟩
    exact ⟨v,m,Subtype.ext e⟩
  · rintro ⟨v,m,e⟩
    exact ⟨v,m,congrArg Subtype.val e⟩

end Seven.Micro
