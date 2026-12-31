import SevenPlus.RowSpec
import SevenPlus.Proof

namespace Seven.Prefix
open ClassTree

abbrev Naming := Fin 7 → Nat
def whole (v : V) := v.val ++ [missing v]
def code (f : Naming) (v : V) := (whole v).map f
def token (f : Naming) (r : Row) : Beginnings.Row := (code f r.1,r.2)

theorem whole_len (v : V) : (whole v).length = 7 := by simp [whole,v.property.1]
theorem whole_all (v : V) (a : Fin 7) : a ∈ whole v := by
  by_cases h : a ∈ v.val
  · simp [whole,h]
  · simp [whole,missing_unique v a h]

theorem whole_nd (v : V) : (whole v).Nodup := by
  simp [whole,List.nodup_append,v.property.2]
  have := missing_spec v
  grind

private theorem same (u v : V) : (whole u).Perm (whole v) := by
  apply List.perm_iff_count.mpr
  intro a
  have x := whole_all u a
  have y := whole_all v a
  have z := whole_nd u
  have t := whole_nd v
  grind

private theorem numbered (l : W) (nd : l.Nodup) :
    l.map (fun a => l.idxOf a) = List.range l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,List.range_succ_eq_map,← ih k,List.map_map,List.map_cons]
    simp only [List.idxOf_cons_self,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro b hb
    have ne : a ≠ b := by grind
    simp [List.idxOf_cons,ne]

def rank (v : V) (a : Fin 7) := (whole v).idxOf a

theorem rank_spec (v : V) :
    Function.Injective (rank v) ∧ (∀ a,rank v a < 7) ∧
    code (rank v) v = Beginnings.fixed.1 := by
  have lt (a : Fin 7) : (whole v).idxOf a < (whole v).length :=
    List.idxOf_lt_length_iff.mpr (whole_all v a)
  refine ⟨?_,by simpa [rank,whole_len] using lt,?_⟩
  · intro a b eq
    have x := List.getElem_idxOf (lt a)
    have y := List.getElem_idxOf (lt b)
    unfold rank at eq
    grind
  · unfold code rank
    rw [numbered _ (whole_nd v),whole_len]
    decide

private theorem map_inj {f : Naming} (inj : Function.Injective f)
    (a b : W) (h : a.map f = b.map f) : a = b := by
  induction a generalizing b with
  | nil => simpa using h.symm
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨e,g⟩ := List.cons.inj h
      rw [inj e,ih b g]

private theorem key_split (f : Naming) (v : V) :
    ∃ a b, whole v = a ++ b ∧ Beginnings.key (code f v) = (b ++ a).map f := by
  let i := (code f v).idxOf 0 % 7
  refine ⟨(whole v).take i,(whole v).drop i,by simp,?_⟩
  simp [Beginnings.key,code,List.rotateLeft,whole_len,i,List.map_take,List.map_drop]

theorem key_sound (f : Naming) (inj : Function.Injective f) (u v : V)
    (eq : Beginnings.key (code f u) = Beginnings.key (code f v)) : cls u = cls v := by
  obtain ⟨a,b,x,h⟩ := key_split f u
  obtain ⟨c,d,y,j⟩ := key_split f v
  have z := map_inj inj _ _ (h.symm.trans (eq.trans j))
  apply (cls_eq_iff_turn u v).mpr
  change ∃ l r,whole u = l ++ r ∧ whole v = r ++ l
  rcases List.append_eq_append_iff.mp z with ⟨t,e,g⟩ | ⟨t,e,g⟩
  · exact ⟨t,c ++ b,by simp [x,g,List.append_assoc],by simp [y,e,List.append_assoc]⟩
  · exact ⟨a ++ d,t,by simp [x,e,List.append_assoc],by simp [y,g,List.append_assoc]⟩

private theorem head_code (f : Naming) (v : V) (i : Nat) (hi : i ≤ 6) :
    (code f v).take i = (v.val.take i).map f := by
  simp [code,whole,List.map_take,List.take_append,v.property.1,Nat.sub_eq_zero_of_le hi]

theorem rotates (f : Naming) (v : V) (i : Nat) :
    Beginnings.turn (code f v) i = code f (rotate v i) := by
  have h : missing (rotate v i) = missing v := by
    apply missing_unique
    have := missing_spec v
    simp [rotate,List.rotateLeft,v.property.1]
    grind
  unfold Beginnings.turn code whole
  rw [h]
  simp [rotate,List.rotateLeft,v.property.1,
        List.map_take,List.map_drop]

theorem claims_code (f : Naming) (r : Row) :
    Beginnings.claims (token f r) = (claims r).map (fun a => Beginnings.key (code f a)) := by
  simp [Beginnings.claims,token,rotates,claims,visits,List.map_map,Function.comp_def]
  rfl

private theorem claims_apart (f : Naming) (inj : Function.Injective f) (r t : Row)
    (h : apart r t) (c : Beginnings.Word) (hc : c ∈ Beginnings.claims (token f t)) :
    c ∉ Beginnings.claims (token f r) := by
  intro hr
  rw [claims_code,List.mem_map] at hc hr
  obtain ⟨a,ha,ea⟩ := hr
  obtain ⟨b,hb,eb⟩ := hc
  exact h (cls b) (List.mem_map.mpr ⟨a,ha,key_sound f inj a b (ea.trans eb.symm)⟩)
    (List.mem_map.mpr ⟨b,hb,rfl⟩)

private theorem symbol (f : Naming) (v : V) (i : Nat) (hi : i < 6) :
    (code f v).getD i 7 = f (v.val.getD i 0) := by
  have h : i < v.val.length := by simpa [v.property.1]
  simp [code,whole,List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem leaving (f : Naming) (v : V) :
    ((code f v).drop 1).take 5 = (v.val.drop 1).map f := by
  simp [code,whole,List.drop_append,v.property.1]

private theorem shifted (f : Naming) (u v : V) :
    (((code f u).take 6).drop (delta u v)).IsPrefix (code f v) := by
  have eq := (fits_iff u v (delta u v)).mp (search_ok u.val v.val 6)
  rw [head_code _ _ _ (by decide), ← List.map_drop,
    List.take_of_length_le (by simp [u.property.1]), eq,
    ← head_code _ _ _ (by omega)]
  exact List.take_prefix ..

theorem bridge (f : Naming) (inj : Function.Injective f) (ts : List Row)
    (r : Row) (w q : Nat) (seen : List Beginnings.Word)
    (hp : ts.Pairwise apart) (hr : rises r w q ts)
    (free : ∀ t ∈ ts, ∀ c ∈ Beginnings.claims (token f t), c ∉ seen) :
    Beginnings.Eligible (code f (last r)) (r.2 == 6) w q seen (ts.map (token f)) := by
  induction ts generalizing r w q seen with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨prev,rest⟩ := List.pairwise_cons.mp hp
    obtain ⟨⟨ds,ext,ent⟩,lo,hi,cap,positive,next⟩ := hr
    simp only [List.map_cons,Beginnings.Eligible,token]
    refine ⟨seam r t, by grind, shifted .., (same _ _).map f,lo,hi,?_,?_,positive,
      free t (by simp),?_⟩
    · intro h
      rw [leaving,symbol _ _ _ (by omega)]
      exact List.mem_map.mpr ⟨_,ext (by simpa using h),rfl⟩
    · intro h
      rw [head_code _ _ _ (by decide),symbol _ _ _ (by omega)]
      exact List.mem_map.mpr ⟨_,ent h,rfl⟩
    · rw [rotates]
      apply ih t _ _ _ rest next
      intro u hu c hc
      rw [List.mem_append,not_or]
      exact ⟨free u (by simp [hu]) c hc,claims_apart f inj t u (prev _ hu) c hc⟩

theorem normalized_prefix (r : Row) (ts : List Row) (h : beginning (r :: ts)) :
    Beginnings.Normalized ((r :: ts).map (token (rank r.1))) := by
  obtain ⟨pw,a,us,e,sz,ln,rise⟩ := h
  cases e
  obtain ⟨inj,_,start⟩ := rank_spec r.1
  have first : token (rank r.1) r = Beginnings.fixed := Prod.ext start sz
  obtain ⟨sep,pw⟩ := List.pairwise_cons.mp pw
  have ok := bridge _ inj ts r 4 0 (Beginnings.claims (token (rank r.1) r)) pw rise
    (fun t ht c hc => claims_apart _ inj r t (sep t ht) c hc)
  refine ⟨ts.map (token (rank r.1)),by simp [first],by simp [ln],?_⟩
  simpa [first,last,← rotates,start,sz] using ok

theorem beginning_in_catalogue (rs : List Row) (h : beginning rs) :
    ∃ f : Naming, Function.Injective f ∧ (∀ a,f a < 7) ∧
      rs.map (token f) ∈ Beginnings.catalogue := by
  obtain ⟨r,ts,e,_⟩ := h.2
  subst rs
  exact ⟨rank r.1,(rank_spec _).1,(rank_spec _).2.1,
    (Beginnings.exact_members _).mpr (normalized_prefix r ts h)⟩

end Seven.Prefix
