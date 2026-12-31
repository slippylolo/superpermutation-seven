import SevenPlus.RequiredData
namespace Seven.Required
open ClassTree
open ShortHoles (Word Step trace relabel labels unit row)

private theorem row_map (f : Nat → Nat) (k : Nat) (x : Word) :
    row k (relabel f x) = (row k x).map (relabel f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [row,List.map_cons,
      show ShortHoles.tau (relabel f x) = relabel f (ShortHoles.tau x) from rfl, ih]

theorem expand_map (f : Nat → Nat) (pat : Pattern) :
    expand (pat.map (Micro.rename f)) = (expand pat).map (relabel f) := by
  induction pat with
  | nil => rfl
  | cons a xs ih =>
    simp only [expand,List.map_cons,List.flatMap_cons,List.map_append,Micro.rename,row_map] at *
    rw [ih]

theorem expand_tokens (w : Word) (ps : List Step) : expand (Micro.tokens w ps) = trace w ps := by
  induction ps generalizing w with
  | nil => rfl
  | cons a xs ih =>
    simp only [Micro.tokens,expand, List.flatMap_cons,trace,Nat.add_sub_cancel] at *
    rw [ih]

theorem maskOf_eq (vs : List V) (i : Nat) :
    (maskOf (vs.map asWord)).testBit i = true ↔ ∃ a, hits cls vs a ∧ Index.cId a = i := by
  induction vs with
  | nil => simp [hits,maskOf]
  | cons v vs ih =>
    have e : Index.rank (Index.centered (asWord v)) = Index.cId (cls v) := by
      rw [←Index.center_word]; rfl
    simp only [List.map_cons,maskOf,e,Nat.testBit_or,Bool.or_eq_true,ih]
    have h : (1 <<< Index.cId (cls v)).testBit i = decide (Index.cId (cls v) = i) := by
      simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
    rw [h,decide_eq_true_eq]
    simp only [hits,List.map_cons,List.mem_cons]
    grind

def Matches (s : Shape) (p : Rename.Perm) (u : List V) :=
  s.pieces = 1 ∧ (s.rows : Int) = openCost u ∧ (s.score : Int) = Cuts.score u ∧
  ∀ i, s.mask.testBit i = true ↔ ∃ c, hits cls (u.map (Rename.state p)) c ∧ Index.cId c = i

private theorem tokens_length (w : Word) (ps : List Step) : (Micro.tokens w ps).length = ps.length := by
  induction ps generalizing w <;> simp_all [Micro.tokens]

private theorem matchTokens (p : Rename.Perm) (x : V) (xs : List V) (ps : List Step)
    (cost : openCost (x::xs) = ps.length) (pos : 0 < Cuts.score (x::xs))
    (tr : trace (asWord x) ps = (x::xs).map asWord) :
    Matches (shape (Micro.tokens (asWord (Rename.state p x)) ps)) p (x::xs) := by
  have e : expand (Micro.tokens (asWord (Rename.state p x)) ps) =
      ((x::xs).map (Rename.state p)).map asWord := by
    rw [Rename.asWord_map, Micro.tokens_name,expand_map,expand_tokens,tr,List.map_map,List.map_map]
    exact List.map_congr_left (fun v _ => (Rename.asWord_map p v).symm)
  simp only [Matches,shape,e,List.length_map,tokens_length,true_and]
  refine ⟨cost.symm,?_,fun i => maskOf_eq _ i⟩
  unfold Cuts.score Cuts.earning Cuts.charge at pos ⊢
  omega

private theorem atClass (s : Shape) (p : Rename.Perm) (u : List V) (h : Matches s p u) (c : K) :
    s.mask.testBit (Index.cId c) = true ↔ hits cls (u.map (Rename.state p)) c := by
  rw [h.2.2.2]
  constructor
  · rintro ⟨a,ha,e⟩
    rw [Index.cId_inj e] at ha
    exact ha
  · exact fun hc => ⟨c,hc,rfl⟩

theorem medium (u : List V) (good : Cuts.good u)
    (lo : 18 ≤ openCost u) (hi : openCost u ≤ 28) (pos : 0 < Cuts.score u) :
    ∃ P : Rename.Perm, ∃ s ∈ singles, s.pieces = 1 ∧
      (s.rows : Int) = openCost u ∧ (s.score : Int) = Cuts.score u ∧
      ∀ c, s.mask.testBit (Index.cId c) = true ↔ hits cls (u.map (Rename.state P)) c := by
  cases u with
  | nil => exact False.elim (good.1 rfl)
  | cons x xs =>
    obtain ⟨ps,n,tr,mem⟩ := OpenSearch.classified x xs good (by unfold OpenSearch.admissible;omega)
    rw [←Micro.tokens_name,Micro.name_unit] at mem
    have both : Micro.tokens unit ps ∈ OpenSearch.short ++ OpenSearch.long := by
      unfold OpenSearch.catalogue at mem
      split at mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem
    have m := matchTokens (Rename.normalize x) x xs ps n pos tr
    rw [Rename.normalized_word] at m
    refine ⟨_,_,?_,m.1,m.2.1,m.2.2.1,atClass _ _ _ m⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_,both,rfl⟩,?_⟩
    simp only [decide_eq_true_eq]
    have := m.2.1; have := m.2.2.1
    omega


private theorem tinyPattern (u : List V) (hg : Cuts.good u) (tiny : Cuts.Early.tiny u) :
    ∃ (x : V) (ps : List Step), Micro.tokens unit ps ∈ ShortMotifs.prototypes ∧
      ∀ p : Rename.Perm, Matches (shape (Micro.tokens (asWord (Rename.state p x)) ps)) p u := by
  cases u with
  | nil => exact False.elim (hg.1 rfl)
  | cons x xs =>
    unfold Cuts.Early.tiny at tiny
    obtain ⟨ps,n,tr,mem⟩ := ShortMotifs.classified x xs hg (by omega) (by omega)
    rw [←Micro.tokens_name,Micro.name_unit] at mem
    exact ⟨x,ps,mem,fun p => matchTokens p x xs ps n (by omega) tr⟩

private theorem placed (ps : List Step) (h : Micro.tokens unit ps ∈ ShortMotifs.prototypes)
    (v : V) : shape (Micro.tokens (asWord v) ps) ∈ placements := by
  refine List.mem_flatMap.mpr ⟨Index.vId v,List.mem_range.mpr (Index.vId_lt v),?_⟩
  refine List.mem_map.mpr ⟨Micro.tokens unit ps,h,?_⟩
  simp only [restore,Index.word_eq,←Micro.tokens_name]
  rfl

private theorem disjoint (a b : Shape) (p : Rename.Perm) (u v : List V)
    (ha : Matches a p u) (hb : Matches b p v) (sp : simple cls (u++v)) :
    a.mask &&& b.mask = 0 := by
  have dist := (Rename.simple_map p (u++v)).mpr sp
  rw [simple,List.map_append,List.map_append,List.nodup_append] at dist
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases x : a.mask.testBit i <;> cases y : b.mask.testBit i <;> try rfl
  obtain ⟨k,hk,eq⟩ := (ha.2.2.2 i).mp x
  obtain ⟨l,hl,el⟩ := (hb.2.2.2 i).mp y
  exact False.elim (dist.2.2 k hk l hl (Index.cId_inj (eq.trans el.symm)))

theorem pair (u v : List V) (hu : Cuts.good u) (hv : Cuts.good v)
    (sp : simple cls (u++v)) (tu : Cuts.Early.tiny u) (tv : Cuts.Early.tiny v) :
    ∃ P : Rename.Perm, ∃ s ∈ pairs, s.pieces = 2 ∧
      (s.rows : Int) = openCost u + openCost v ∧ (s.score : Int) = Cuts.score u + Cuts.score v ∧
      ∀ c, s.mask.testBit (Index.cId c) = true ↔ hits cls ((u++v).map (Rename.state P)) c := by
  obtain ⟨x,ps,mp,ma⟩ := tinyPattern u hu tu
  obtain ⟨y,qs,mq,mb⟩ := tinyPattern v hv tv
  let p := Rename.normalize x
  let a := shape (Micro.tokens unit ps)
  let b := shape (Micro.tokens (asWord (Rename.state p y)) qs)
  have ha : Matches a p u := by
    have h := ma (Rename.normalize x)
    rw [Rename.normalized_word] at h
    exact h
  have hb : Matches b p v := mb p
  have me : combine a b ∈ pairs := by
    refine List.mem_flatMap.mpr ⟨b,placed qs mq _,List.mem_map.mpr ⟨a,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mp,rfl⟩,beq_iff_eq.mpr (disjoint a b p u v ha hb sp)⟩
  refine ⟨p,combine a b,me,rfl,?_,?_,?_⟩
  · simp only [combine,Int.natCast_add,ha.2.1,hb.2.1]
  · simp only [combine,Int.natCast_add,ha.2.2.1,hb.2.2.1]
  · intro c
    simp only [combine,Nat.testBit_or,Bool.or_eq_true,atClass _ _ _ ha,atClass _ _ _ hb,
      hits,List.map_append,List.mem_append]

end Seven.Required
