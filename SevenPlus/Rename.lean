import SevenPlus.RowSpec
import SevenPlus.Payment
import SevenPlus.Chains

namespace Seven.Rename
open ClassTree

structure Perm where
  toFun : Fin 7 → Fin 7
  inv : Fin 7 → Fin 7
  left : ∀ x, inv (toFun x) = x
  right : ∀ x, toFun (inv x) = x

def Perm.symm (p : Perm) : Perm := ⟨p.inv,p.toFun,p.right,p.left⟩

@[simp] theorem Perm.symm_symm (p : Perm) : p.symm.symm = p := rfl

private theorem injective {α β} (f : α → β) (g : β → α)
    (h : ∀ x, g (f x) = x) : Function.Injective f := by
  intro a b e
  rw [← h a,← h b,e]

private theorem surjective {α β} (f : α → β) (g : β → α)
    (h : ∀ x, f (g x) = x) : Function.Surjective f :=
  fun x => ⟨g x,h x⟩

theorem Perm.inj (p : Perm) : Function.Injective p.toFun := injective _ _ p.left
theorem Perm.surj (p : Perm) : Function.Surjective p.toFun := surjective _ _ p.right

private theorem nodup {α β} {f : α → β} (inj : Function.Injective f)
    (xs : List α) : (xs.map f).Nodup ↔ xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

def state (p : Perm) (v : V) : V :=
  ⟨v.val.map p.toFun,by simp [v.property.1],(nodup p.inj _).mpr v.property.2⟩

@[simp] theorem state_left (p : Perm) (x : V) : state p.symm (state p x) = x := by
  apply Subtype.ext
  simp [state,List.map_map,Function.comp_def,Perm.symm,p.left]

@[simp] theorem state_right (p : Perm) (x : V) : state p (state p.symm x) = x :=
  state_left p.symm x

theorem state_inj (p : Perm) : Function.Injective (state p) := injective _ _ (state_left p)
theorem state_surj (p : Perm) : Function.Surjective (state p) := surjective _ _ (state_right p)

@[simp] theorem missing_map (p : Perm) (x : V) : missing (state p x) = p.toFun (missing x) := by
  apply missing_unique
  intro h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  exact missing_spec x (p.inj eq ▸ hy)

@[simp] theorem completed_map (p : Perm) (x : V) :
    completed (state p x) = (completed x).map p.toFun := by
  unfold completed
  rw [missing_map]
  simp [state]

def repr (a : K) : V := ⟨a.val,a.property.length_eq,a.property.nodup_iff.mpr (by decide)⟩

@[simp] theorem repr_spec (a : K) : cls (repr a) = a := by
  have n : (6 : Fin 7) ∉ (repr a).val := by
    change (6 : Fin 7) ∉ a.val
    rw [a.property.mem_iff]; decide
  apply Subtype.ext
  rw [cls_val,missing_unique _ 6 n,canonical_split _ [] [] n]
  rfl

def cell (p : Perm) (a : K) := cls (state p (repr a))

theorem cls_congr (p : Perm) (x y : V) (h : cls x = cls y) :
    cls (state p x) = cls (state p y) := by
  obtain ⟨l,r,hx,hy⟩ := (cls_eq_iff_turn x y).mp h
  apply (cls_eq_iff_turn ..).mpr
  change ∃ a b,completed (state p x) = a ++ b ∧ completed (state p y) = b ++ a
  rw [completed_map,completed_map]
  exact ⟨l.map p.toFun,r.map p.toFun,by simp [completed,hx],by simp [completed,hy]⟩

@[simp] theorem cls_map (p : Perm) (x : V) : cls (state p x) = cell p (cls x) :=
  cls_congr p _ _ (repr_spec _).symm

@[simp] theorem cell_left (p : Perm) (a : K) : cell p.symm (cell p a) = a := by
  obtain ⟨x,rfl⟩ := cls_surjective a
  rw [← cls_map,← cls_map,state_left]

@[simp] theorem cell_right (p : Perm) (a : K) : cell p (cell p.symm a) = a :=
  cell_left p.symm a

theorem cell_inj (p : Perm) : Function.Injective (cell p) := injective _ _ (cell_left p)
theorem cell_surj (p : Perm) : Function.Surjective (cell p) := surjective _ _ (cell_right p)

theorem rotate_map (p : Perm) (v : V) (i : Nat) :
    state p (Prefix.rotate v i) = Prefix.rotate (state p v) i := by
  apply Subtype.ext
  simp [Prefix.rotate,state,List.rotateLeft,v.property.1,List.map_take,List.map_drop]

private theorem delta_le (p : Perm) (x y : V) : delta (state p x) (state p y) ≤ delta x y := by
  apply dist_le
  apply (fits_iff ..).mpr
  have h := (fits_iff x y (delta x y)).mp (search_ok x.val y.val 6)
  simp [state,← List.map_take,← List.map_drop,h]

@[simp] theorem delta_map (p : Perm) (x y : V) : delta (state p x) (state p y) = delta x y := by
  have h := delta_le p.symm (state p x) (state p y)
  rw [state_left,state_left] at h
  exact Nat.le_antisymm (delta_le ..) h

theorem classes_map (p : Perm) (xs : List V) :
    (xs.map (state p)).map cls = (xs.map cls).map (cell p) := by
  simp [List.map_map,Function.comp_def]

@[simp] theorem simple_map (p : Perm) (xs : List V) :
    simple cls (xs.map (state p)) ↔ simple cls xs := by
  unfold simple
  rw [classes_map,nodup (cell_inj p)]

@[simp] theorem cheap_map (p : Perm) (xs : List V) :
    cheap (xs.map (state p)) ↔ cheap xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp_all [cheap]

@[simp] theorem path_map (p : Perm) (xs : List V) :
    path delta (xs.map (state p)) = path delta xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp_all [path]

@[simp] theorem via_map (p : Perm) (a b : V) (xs : List V) :
    via delta (state p a) (xs.map (state p)) (state p b) = via delta a xs b := by
  induction xs generalizing a <;> simp_all [via]

@[simp] theorem tour_map (p : Perm) (xs : List V) :
    tour delta (xs.map (state p)) = tour delta xs := by
  cases xs <;> simp [tour]

@[simp] theorem openCost_map (p : Perm) (xs : List V) :
    openCost (xs.map (state p)) = openCost xs := by simp [openCost]

@[simp] theorem cycleCost_map (p : Perm) (xs : List V) :
    cycleCost (xs.map (state p)) = cycleCost xs := by simp [cycleCost]

theorem univ_perm (p : Perm) : (catalogue.univ.map (cell p)).Perm catalogue.univ := by
  apply List.perm_iff_count.mpr
  intro a
  have nd := catalogue.nodup
  have m := catalogue.full a
  have n := (nodup (cell_inj p) _).mpr nd
  have x : a ∈ catalogue.univ.map (cell p) :=
    List.mem_map.mpr ⟨cell p.symm a,catalogue.full _,cell_right ..⟩
  grind

def pull (p : Perm) (price : K → Nat) (a : K) := price (cell p a)

theorem full_map (p : Perm) (price : K → Nat) :
    Payment.full (pull p price) = Payment.full price := by
  have := Payment.permSum (Payment.weight price) (univ_perm p)
  simp only [Payment.sum,List.map_map,Function.comp_def] at this
  exact this

theorem value_map (p : Perm) (price : K → Nat) (xs : List V) :
    Payment.value (pull p price) xs = Payment.value price (xs.map (state p)) := by
  simp [Payment.value,Payment.sum,Payment.weight,pull,List.map_map,Function.comp_def]

theorem least_map (p : Perm) (price : K → Nat) (xs : List K) :
    Payment.least (pull p price) xs = Payment.least price (xs.map (cell p)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases xs <;> simp_all [Payment.least,pull]

theorem newValue_map (p : Perm) (price : K → Nat) (xs : List V) :
    Payment.newValue (pull p price) xs = Payment.newValue price (xs.map (state p)) := by
  rw [Payment.newValue,Payment.newValue,value_map,least_map,classes_map]

private theorem len (v : V) : (completed v).length = 7 := by simp [completed,v.property.1]

private theorem nd (v : V) : (completed v).Nodup := by
  simp [completed,List.nodup_append,v.property.2]
  have := missing_spec v
  grind

private theorem loc (v : V) (a : Fin 7) : (completed v).idxOf a < (completed v).length := by
  apply List.idxOf_lt_length_iff.mpr
  by_cases h : a ∈ v.val
  · simp [completed,h]
  · simp [completed,missing_unique v a h]

private theorem numbered (l : W) (h : l.Nodup) :
    l.map (fun a => l.idxOf a) = List.range l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp h
    rw [List.length_cons,List.range_succ_eq_map,← ih k,List.map_map,List.map_cons]
    simp only [List.idxOf_cons_self,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro b hb
    have ne : a ≠ b := by grind
    simp [List.idxOf_cons,ne]

def normalize (v : V) : Perm where
  toFun a := ⟨(completed v).idxOf a, by simpa [len] using loc v a⟩
  inv i := (completed v)[i.val]'(by simp [len])
  left a := List.getElem_idxOf (loc v a)
  right i := by
    apply Fin.ext
    have e := congrArg (fun xs : List Nat => xs[i.val]?) (numbered _ (nd v))
    simpa [len] using e

theorem normalized (v : V) :
    completed (state (normalize v) v) = [0,1,2,3,4,5,6] := by
  rw [completed_map]
  have h := numbered _ (nd v)
  rw [len] at h
  change (completed v).map _ = [0,1,2,3,4,5,6] at h
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  apply Fin.ext
  have e := congrArg (fun xs : List Nat => xs[i]?) h
  have lt : i < 7 := by simpa using hj
  have id : ([0,1,2,3,4,5,6] : W).map Fin.val = [0,1,2,3,4,5,6] := rfl
  rw [← id] at e
  simp only [List.getElem?_map] at e
  simpa [normalize,List.getElem_map,len,lt] using e

end Seven.Rename
