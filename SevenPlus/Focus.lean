import SevenPlus.Groups
namespace Seven.Cuts.Early.Whole
open ClassTree

structure Focus (q : Config) (all ps : Strings) (w : List V) (ts other : Strings) : Prop where
  mem : w ∈ q.p::q.ws
  order : all.Perm (ts++other)
  perm : ts.flatten.Perm w
  simpleW : simple cls w
  apart : ∀ s ∈ other++ps, atMostOne cls w s

theorem focus (q : Config) (h : Ledger q.p q.ws ks ss ps as) (m : u ∈ ks++ss) :
    ∃ w ts oth, Focus q (ks++ss) ps w ts oth ∧ u ∈ ts := by
  obtain ⟨gs,perm,eq,cover⟩ := grouped q h
  rw [←eq] at m
  obtain ⟨g,mg,mu⟩ := List.mem_flatMap.mp m
  obtain ⟨l,r,k⟩ := List.append_of_mem mg
  let os := l++r
  have re : gs.Perm (g::os) := by rw [k]; exact List.perm_middle
  have psplit : (q.p::q.ws).Perm (g.1::(parts os++ps)) :=
    perm.trans (List.Perm.append_right ps (re.map Prod.fst))
  have ing := psplit.mem_iff.mpr (List.mem_cons_self ..)
  have one := (Payment.rerootBound (fun _ => 0) q.p q.ws q.tree g.1 _ psplit).2
  refine ⟨g.1,g.2,strings os,⟨ing,?_,cover g mg,?_,?_⟩,mu⟩
  · rw [←eq]; exact (re.map Prod.snd).flatten
  · rcases List.mem_cons.mp ing with e|a
    · rw [e]; exact q.distinct
    · exact (Payment.cycleInfo _ _ q.tree _ a).1
  · intro s hit
    rcases List.mem_append.mp hit with b|b
    · obtain ⟨v,mv,ms⟩ := List.mem_flatMap.mp b
      exact Payment.pieceOne g.1 v.1 v.2 (cover v (re.mem_iff.mpr (.tail _ mv)))
        (one _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,mv,rfl⟩))) _ ms
    · exact one _ (List.mem_append_right _ b)

def selection (all ps fix : Strings) :=
  ∃ rest, all.Perm (fix++rest) ∧ ∀ s ∈ rest++ps, atMostOne cls fix.flatten s

theorem Focus.select (f : Focus q all ps w ts oth) (re : ts.Perm (fix++left)) :
    selection all ps fix := by
  have perm : (fix.flatten ++ left.flatten).Perm w := by
    simpa using re.flatten.symm.trans f.perm
  have nd : simple cls (fix.flatten ++ left.flatten) := (perm.map cls).nodup_iff.mpr f.simpleW
  have sub : within fix.flatten w := by
    intro i hi; exact (perm.map cls).mem_iff.mp (by simp only [List.map_append,List.mem_append];left;exact hi)
  refine ⟨left++oth,by simpa [List.append_assoc] using f.order.trans (List.Perm.append_right _ re),?_⟩
  intro s m i j hi si hj sj
  rw [List.append_assoc,List.mem_append] at m
  rcases m with h|h
  · have hit := inside (List.Perm.refl left.flatten) h i si
    unfold simple at nd
    rw [List.map_append] at nd
    exact False.elim ((List.pairwise_append.mp nd).2.2 i hi i hit rfl)
  · exact f.apart s h i j (sub _ hi) si (sub _ hj) sj

private theorem extract (m : u ∈ (xs : Strings)) : ∃ ys, xs.Perm (u::ys) := by
  obtain ⟨a,b,e⟩ := List.append_of_mem m
  exact ⟨a++b,by rw [e];exact List.perm_middle⟩

theorem singleSelect (q : Config) (h : Ledger q.p q.ws ks ss ps as) (m : u ∈ ks++ss) :
    selection (ks++ss) ps [u] := by
  obtain ⟨w,ts,oth,f,here⟩ := focus q h m
  obtain ⟨left,re⟩ := extract here
  exact f.select (left := left) re

theorem pairSelect (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (pair : samePart ks ss q.ws u v) : selection (ks++ss) ps [u,v] := by
  obtain ⟨pu,pv,sp,rest,re⟩ := joint h q.distinct q.tree pair
  have mu : u ∈ ks++ss := re.mem_iff.mpr (by simp)
  have mv : v ∈ ks++ss := re.mem_iff.mpr (by simp)
  obtain ⟨w,ts,oth,f,here⟩ := focus q h mu
  obtain ⟨z,mz,a,b⟩ := sameRoot q h pair
  have eq := uniqueRoot q w z f.mem mz (inside f.perm here) a (many _ (h.allGood _ mu) pu)
  subst z
  have there : v ∈ ts := by
    rcases List.mem_append.mp (f.order.mem_iff.mp mv) with yes|no
    · exact yes
    have one := f.apart v (List.mem_append_left _ no)
    exact False.elim (many _ (h.allGood _ mv) pv (fun i j ia ib ja jb =>
      one i j (b i ia) ib (b j ja) jb))
  have ne : v ≠ u := by
    intro eq; subst v
    unfold simple at sp
    rw [List.map_append] at sp
    obtain ⟨a,us,e⟩ := List.exists_cons_of_ne_nil (h.allGood _ mu).1
    have hit : cls a ∈ u.map cls := by simp [e]
    exact (List.pairwise_append.mp sp).2.2 _ hit _ hit rfl
  obtain ⟨ys,k⟩ := extract here
  obtain ⟨left,j⟩ := extract ((List.mem_cons.mp (k.mem_iff.mp there)).resolve_left ne)
  exact f.select (left := left) (k.trans (j.cons _))
end Seven.Cuts.Early.Whole
