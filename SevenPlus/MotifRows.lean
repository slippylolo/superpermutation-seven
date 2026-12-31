import SevenPlus.ShortMotifs

namespace Seven.ShortMotifs
open ShortHoles Prefix ClassTree

private theorem rotate_word (x : V) (k : Nat) (h : k < 6) :
    asWord (rotate x k) = iter tau k (asWord x) := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters x
  unfold asWord
  rw [rotateMarker]
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rotate,List.rotateLeft,eq,tau,iter]

private theorem row_snoc (n : Nat) (x : Word) :
    row (n+1) x = row n x ++ [iter tau (n+1) x] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg (x::·) (ih (tau x))

private theorem row_word (x : V) (k : Nat) (h : k < 6) :
    (visits (x,k+1)).map asWord = row k (asWord x) := by
  induction k with
  | zero => simp [visits,rotate_zero,row]
  | succ k ih =>
    have eq : visits (x,k+1+1) = visits (x,k+1) ++ [rotate x (k+1)] := by
      simp [visits,List.range_succ]
    rw [eq,List.map_append,ih (by omega),row_snoc]
    simp [rotate_word x (k+1) h]

def edges (rs : List Row) := ∀ l r t z, rs = l++r::t::z → seam r t = 2

theorem encodeRows (r : Row) (rs : List Row)
    (sizes : ∀ t ∈ r::rs, sized t) (links : edges (r::rs))
    (sp : simple cls (states (r::rs))) :
    ∃ ps : List Step, ps.length = (r::rs).length ∧
      trace (asWord r.1) ps = (states (r::rs)).map asWord ∧
      Micro.tokens (asWord r.1) ps = (r::rs).map Micro.token := by
  induction rs generalizing r with
  | nil =>
    obtain ⟨x,k⟩ := r
    have sz := sizes (x,k) (by simp)
    change 1 ≤ k ∧ k ≤ 6 at sz
    let i : Fin 6 := ⟨k-1,by omega⟩
    have e : i.val+1=k := by dsimp [i]; omega
    refine ⟨[(i,0)],rfl,?_,?_⟩
    · simp [trace,← row_word _ _ i.isLt,e,states]
    · simp [Micro.tokens,Micro.token,e]
  | cons t rs ih =>
    have sizes' : ∀ s ∈ t::rs, sized s := fun s hs => sizes s (by simp [hs])
    have links' : edges (t::rs) := fun l a b z h => links (r::l) a b z (by simp [h])
    rw [states_cons] at sp
    change ((visits r ++ states (t::rs)).map cls).Pairwise (· ≠ ·) at sp
    rw [List.map_append,List.pairwise_append] at sp
    obtain ⟨ps,l,tr,tk⟩ := ih t sizes' links' sp.2.1
    have sr := sizes r (by simp)
    have st := sizes' t (by simp)
    have rmem : last r ∈ visits r :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr (by unfold sized at sr; omega),rfl⟩
    have tmem : t.1 ∈ states (t::rs) := by
      rw [states_cons]
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨0,List.mem_range.mpr (by unfold sized at st; omega),rotate_zero _⟩)
    have ne := sp.2.2 _ (List.mem_map.mpr ⟨_,rmem,rfl⟩) _ (List.mem_map.mpr ⟨_,tmem,rfl⟩)
    have join := asWord_move _ _ ne
    have d := links [] r t rs rfl
    unfold seam at d
    rw [d] at join
    obtain ⟨j,hj⟩ := (distance_two _ _ (asWord_nd _)).mp join
    obtain ⟨x,k⟩ := r
    change 1 ≤ k ∧ k ≤ 6 at sr
    let i : Fin 6 := ⟨k-1,by omega⟩
    have e : i.val+1=k := by dsimp [i]; omega
    have step : advance (asWord x) (i,j) = asWord t.1 := by
      rw [hj,advance,← rotate_word _ _ i.isLt]
      rfl
    refine ⟨(i,j)::ps, by simp [l],?_,?_⟩
    · rw [trace,step,tr,states_cons ((x,k):Row),List.map_append,← row_word _ _ i.isLt,e]
    · simp [Micro.tokens,step,tk,Micro.token,e]

theorem classifiedRows (r : Row) (rs : List Row)
    (sizes : ∀ t ∈ r::rs, sized t) (links : edges (r::rs))
    (sp : simple cls (states (r::rs))) (small : (r::rs).length ≤ 17)
    (pos : 21*((r::rs).length+1) < 4*(states (r::rs)).length) :
    Micro.normalized r.1 (r::rs) ∈ prototypes := by
  obtain ⟨ps,l,tr,tk⟩ := encodeRows r rs sizes links sp
  rw [Micro.normalized,← tk,← Micro.tokens_name,Micro.name_unit]
  refine steps ps (asWord r.1) (by omega) ?_ ?_
  · rw [tr]; exact asWord_simple _ sp
  · rwa [l,tr,List.length_map]

theorem catalogueSize : prototypes.Nodup ∧ prototypes.map List.length = [13,16,16,16,16] := by
  decide +kernel

end Seven.ShortMotifs
