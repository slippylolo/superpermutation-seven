import SevenPlus.Effective
import SevenPlus.Normal
namespace Seven.Cuts.Early.Whole
open ClassTree
abbrev Group := List V × Strings
def parts (gs : List Group) := gs.map Prod.fst
def strings (gs : List Group) := gs.flatMap Prod.snd

theorem groups (h : Forest ws ss ps as) :
    ∃ gs, parts gs = as ∧ strings gs = ss ∧ ∀ g ∈ gs, g.2.flatten.Perm g.1 := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | skip _ _ _ ih => exact ih
  | @take w ts ws ss ps as _ cp _ ih =>
    obtain ⟨gs,a,b,c⟩ := ih
    refine ⟨(w,ts)::gs,by simpa [parts] using a,?_,?_⟩
    · change ts ++ strings gs = ts ++ ss; rw [b]
    · intro g m; rcases List.mem_cons.mp m with rfl|m
      · exact cp.perm
      · exact c g m

theorem grouped (q : Config) (h : Ledger q.p q.ws ks ss ps as) :
    ∃ gs, (q.p::q.ws).Perm (parts gs ++ ps) ∧ strings gs = ks++ss ∧
      ∀ g ∈ gs, g.2.flatten.Perm g.1 := by
  obtain ⟨gs,a,b,c⟩ := groups h.cycles
  refine ⟨(q.p,ks)::gs,?_,?_,?_⟩
  · change (q.p::q.ws).Perm (q.p::(parts gs ++ ps))
    rw [a]
    exact (h.cycles.perm.1.symm.trans List.perm_append_comm).cons _
  · change ks ++ strings gs = ks ++ ss; rw [b]
  · intro g m; rcases List.mem_cons.mp m with rfl|m
    · rw [h.kernel.flatten]
    · exact c g m

def within (a b : List V) := ∀ i, hits cls a i → hits cls b i

theorem inside (perm : ts.flatten.Perm w) (m : u ∈ (ts : Strings)) : within u w := by
  intro i hi
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hi
  exact List.mem_map.mpr ⟨v,perm.mem_iff.mp (List.mem_flatten.mpr ⟨u,m,hv⟩),eq⟩

theorem many (u : List V) (ok : good u) (pos : 0 < score u) :
    ¬ atMostOne cls u u := by
  have hi := good_charge ok
  unfold score earning at pos
  have len : 2 ≤ u.length := by omega
  cases u with
  | nil => simp at len
  | cons a us =>
    cases us with
    | nil => simp at len
    | cons b us =>
      intro one
      have eq := one (cls a) (cls b) (by simp [hits]) (by simp [hits])
        (by simp [hits]) (by simp [hits])
      exact (List.nodup_cons.mp ok.2.1).1 (by simp [eq])

theorem sameRoot (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (pair : samePart ks ss q.ws u v) :
    ∃ w ∈ q.p::q.ws, within u w ∧ within v w := by
  rcases pair with ⟨_,_,rest,perm⟩|⟨w,m,ts,cp,_,_,_,rest,perm⟩
  · have k : ks.flatten.Perm q.p := by rw [h.kernel.flatten]
    exact ⟨q.p,by simp,inside k (perm.mem_iff.mpr (by simp)),inside k (perm.mem_iff.mpr (by simp))⟩
  · exact ⟨w,by simp [m],inside cp.perm (perm.mem_iff.mpr (by simp)),
      inside cp.perm (perm.mem_iff.mpr (by simp))⟩

theorem uniqueRoot (q : Config) (w z : List V) (mw : w ∈ q.p::q.ws) (mz : z ∈ q.p::q.ws)
    (a : within u w) (b : within u z) (many : ¬ atMostOne cls u u) : w = z := by
  obtain ⟨rest,perm,_,_,one⟩ := reroot cls q.p q.ws q.tree w mw
  rcases List.mem_cons.mp (perm.mem_iff.mp mz) with eq|m
  · exact eq.symm
  · exact False.elim (many (fun i j ia ib ja jb => one z m i j (a i ia) (b i ib) (a j ja) (b j jb)))

end Seven.Cuts.Early.Whole
