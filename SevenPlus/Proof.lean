import SevenPlus.Rows
namespace Beginnings

theorem permutations (n : Nat) (l t : Word) (h : l.length = n) :
    t ∈ orders n l ↔ t.Perm l := by
  induction n generalizing l t with
  | zero => simp_all [orders]
  | succ n ih =>
    simp only [orders, List.mem_flatMap, List.mem_map]
    have len (a : Nat) (ha : a ∈ l) : (l.erase a).length = n := by
      rw [List.length_erase_of_mem ha, h]; omega
    constructor
    · rintro ⟨a,ha,u,hu,rfl⟩
      exact ((ih _ _ (len a ha)).mp hu |>.cons a).trans (List.perm_cons_erase ha).symm
    · intro hp
      cases t with
      | nil => have := hp.length_eq; simp_all
      | cons a u =>
        have ha := hp.mem_iff.mp (List.mem_cons_self (a := a) (l := u))
        have hu := (hp.trans (List.perm_cons_erase ha)).cons_inv
        exact ⟨a,ha,u,(ih _ _ (len a ha)).mpr hu,rfl⟩

def Legal (s : State) (d : Nat) (r : Row) : Prop :=
  (d = 2 ∨ d = 3 ∧ s.score > 26 ∧ s.heavy < 12) ∧
  (∃ t, t.Perm (free s d) ∧ keep s d ++ t = r.1) ∧
  1 ≤ r.2 ∧ r.2 ≤ 6 ∧ permitted s d r.1 ∧ fits s d r

theorem steps (s : State) (d : Nat) (r : Row) :
    (d,r) ∈ children s ↔ Legal s d r := by
  have hd (i : Nat) : i ∈ seams s ↔ i = 2 ∨ i = 3 ∧ s.score > 26 ∧ s.heavy < 12 := by
    unfold seams; split <;> simp_all
  unfold children Legal
  simp only [List.mem_flatMap, hd, permutations _ _ _ rfl]
  constructor
  · rintro ⟨j,hj,t,ht,h⟩
    split at h
    · simp only [List.mem_filter, List.mem_map,List.mem_range] at h
      obtain ⟨⟨i,hi,e⟩,hf⟩ := h
      cases e
      exact ⟨hj, ⟨t,ht,rfl⟩,by simp,by simp; omega,by assumption,hf⟩
    · simp at h
  · rintro ⟨hj,⟨t,ht,e⟩,lo,hi,hp,hf⟩
    refine ⟨d,hj,t,ht,?_⟩
    rw [e,ite_eq_left hp,List.mem_filter,List.mem_map]
    refine ⟨⟨r.2-1,List.mem_range.mpr (by omega),?_⟩,hf⟩
    simp [Nat.sub_add_cancel lo]

def Valid : State → List Row → Prop
  | _, [] => True
  | s, r::rs => ∃ d, Legal s d r ∧ Valid (advance s d r) rs

def paths : Nat → State → List (List Row)
  | 0,_ => [[]]
  | n+1,s => (children s).flatMap fun e =>
    (paths n (advance s e.1 e.2)).map (e.2 :: ·)

theorem generated (n : Nat) (s : State) (rs : List Row) :
    rs ∈ paths n s ↔ rs.length = n ∧ Valid s rs := by
  induction n generalizing s rs with
  | zero => cases rs <;> simp [paths,Valid]
  | succ n ih =>
    simp only [paths,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨⟨d,r⟩,he,us,⟨hl,hv⟩,rfl⟩
      exact ⟨by simp [hl],d,(steps ..).mp he,hv⟩
    · rintro ⟨hl,hv⟩
      cases rs with
      | nil => simp at hl
      | cons r us =>
        obtain ⟨d,he,hu⟩ := hv
        exact ⟨(d,r),(steps ..).mpr he,us,⟨by simpa using hl,hu⟩,rfl⟩

theorem size (n : Nat) (s : State) : (paths n s).length = (tally n s).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [paths,List.length_flatMap, ih,tally,List.map_map,Function.comp_def]

private theorem prepend (x : Row) (ps : List (List Row)) (h : ps.Nodup) :
    (ps.map (x :: ·)).Nodup := by
  induction ps with
  | nil => simp
  | cons a ps ih => simp_all

private theorem branches (es : List Edge) (f : Edge → List (List Row))
    (h : (es.map Prod.snd).Nodup) (hf : ∀ e ∈ es, (f e).Nodup) :
    (es.flatMap fun e => (f e).map (e.2 :: ·)).Nodup := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨prepend _ _ (hf _ (by simp)),ih h.2 (by grind),?_⟩
    simp only [List.mem_flatMap,List.mem_map]
    rintro _ ⟨u,_,rfl⟩ _ ⟨e,he,v,_,rfl⟩ eq
    exact h.1 (List.mem_map.mpr ⟨e,he,(List.cons.inj eq).1.symm⟩)

theorem distinct (n : Nat) (s : State) (h : (tally n s).2 = true) :
    (paths n s).Nodup := by
  induction n generalizing s with
  | zero => simp [paths]
  | succ n ih =>
    simp only [tally,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    apply branches _ _ h.1
    intro e he
    exact ih _ (h.2 _ (List.mem_map.mpr ⟨e,he,rfl⟩))

def catalogue (_defer : Unit := ()) := (paths 19 root).map (fixed :: ·)

theorem coverage (rs : List Row) :
    rs ∈ catalogue ↔ ∃ t, rs = fixed :: t ∧ t.length = 19 ∧ Valid root t := by
  simp only [catalogue,List.mem_map,generated]
  grind

theorem accounting (n : Nat) (h : tally 19 root = (n,true)) :
    catalogue.length = n ∧ catalogue.Nodup := by
  refine ⟨by rw [catalogue,List.length_map,size,h], prepend _ _ (distinct _ _ ?_)⟩
  rw [h]


def Eligible : Word → Bool → Nat → Nat → List Word → List Row → Prop
  | _,_,_,_,_,[] => True
  | v,b,w,q,seen,r::rs => ∃ d,
    (d = 2 ∨ d = 3 ∧ w > 26 ∧ q < 12) ∧
    ((v.take 6).drop d).IsPrefix r.1 ∧ r.1.Perm v ∧
    1 ≤ r.2 ∧ r.2 ≤ 6 ∧
    (b = true → r.1.getD (6-d) 7 ∈ (v.drop 1).take 5) ∧
    (r.2 = 6 → v.getD (d-1) 7 ∈ r.1.take 5) ∧
    26*(d-1) < w+5*r.2 ∧
    (∀ c ∈ claims r, c ∉ seen) ∧
    Eligible (turn r.1 (r.2-1)) (r.2 == 6) (w+5*r.2-26*(d-1))
      (q+(d-2)) (seen ++ claims r) rs

theorem split_perm (s : State) (d : Nat) (hd : d ≤ 6) :
    (keep s d ++ free s d).Perm s.last := by
  unfold keep free
  have e : (s.last.take 6).take d = s.last.take d := by simp [List.take_take,hd]
  rw [← e,← List.append_assoc]
  apply List.Perm.trans (List.Perm.append_right _ List.perm_append_comm)
  simp

private theorem first (r : Row) (hr : 1 ≤ r.2) : key r.1 ∈ claims r := by
  apply List.mem_map.mpr
  refine ⟨0,List.mem_range.mpr ?_,?_⟩
  · split <;> omega
  · simp [turn]

theorem semantic (rs : List Row) (s : State) (seen : List Word)
    (inv : ∀ c, c ∈ s.taken ↔ c ∈ seen) :
    Valid s rs ↔ Eligible s.last s.full s.score s.heavy seen rs := by
  induction rs generalizing s seen with
  | nil => simp [Valid,Eligible]
  | cons r rs ih =>
    simp only [Valid,Eligible,Legal]
    apply exists_congr
    intro d
    have nxt : ∀ c, c ∈ (advance s d r).taken ↔ c ∈ seen ++ claims r := by
      simp [advance,Std.HashSet.mem_insertMany_list,inv]
    rw [ih _ _ nxt]
    by_cases hd : d ≤ 6
    · have sp := split_perm s d hd
      have seam : (∃ t, t.Perm (free s d) ∧ keep s d ++ t = r.1) ↔
          (keep s d).IsPrefix r.1 ∧ r.1.Perm s.last := by
        constructor
        · rintro ⟨t,ht,e⟩
          exact ⟨⟨t,e⟩,e ▸ (ht.append_left _).trans sp⟩
        · rintro ⟨⟨t,e⟩,hp⟩
          rw [← e] at hp
          exact ⟨t,(List.perm_append_left_iff _).mp (hp.trans sp.symm),e⟩
      rw [seam]
      have member (c : Word) : s.taken.contains c = false ↔ c ∉ seen := by
        rw [← inv,← Std.HashSet.contains_iff_mem]; cases s.taken.contains c <;> simp
      simp [advance,keep,permitted,fits,member]
      grind [first]
    · have h : ¬(d=2 ∨ d=3 ∧ s.score > 26 ∧ s.heavy < 12) := by omega
      simp [h]

def Normalized (rs : List Row) : Prop :=
  ∃ t, rs = fixed :: t ∧ t.length = 19 ∧
    Eligible (turn fixed.1 5) true 4 0 (claims fixed) t

theorem exact_members (rs : List Row) : rs ∈ catalogue ↔ Normalized rs := by
  have inv : ∀ c, c ∈ root.taken ↔ c ∈ claims fixed := by
    simp [root,Std.HashSet.mem_ofList]
  rw [coverage]
  simp only [Normalized,semantic _ root _ inv]
  rfl

end Beginnings
