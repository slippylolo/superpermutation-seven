import PairSides
namespace Seven.PositiveBridge.PairPay
open ClassTree Prefix Dense Cuts.Early.Interval

private def ends (g : Group) (rev : Bool) := if rev then g.left else g.right

private theorem gate (d : Triple) (ok : check d = true) (cheap : d.allow < d.limit)
    (rev : Bool) (mem : e ∈ ends d.g rev) (lt : u < 5) :
    go d.c trial.mask d.g.mask rev 721 6 (Index.next e u) (Slab.pack 0)
      (overlapSeed trial.mask d.g.mask) 1 (d.limit-d.allow) = true := by
  have p := (Bool.and_eq_true_iff.mp ok).2
  obtain h|h := Bool.or_eq_true_iff.mp p
  · have hi : d.limit ≤ d.allow := of_decide_eq_true h
    omega
  have both := Bool.and_eq_true_iff.mp h
  cases rev
  · exact Fast.all5_ok (List.all_eq_true.mp both.2 _ mem) u lt
  · exact Fast.all5_ok (List.all_eq_true.mp both.1 _ mem) u lt

theorem side (d : Triple) (ok : check d = true) (fixed : trial.fixed j) (desc : Describes d.g mid)
    (rev : Bool) (v : Valid rs) (one : atMostOne cls j all)
    (mem : ∀ i, hits cls (states rs) i → hits cls all i)
    (sub : ∀ i, hits cls (states mid) i → hits cls all i)
    (dis : ∀ i, hits cls (states rs) i → ¬hits cls (states mid) i)
    (enter : ∀ r tail, ids rev rs = r::tail →
      ∃ e ∈ ends d.g rev, ∃ u, u < 5 ∧ Index.next e u = r.1) :
    surplus d.price d.unit rs ≤ d.allow := by
  have localOne := narrow mem one
  have clean : atMostOne cls (states mid) (states rs) :=
    fun i _ a b _ _ => (dis i b a).elim
  by_cases loose : d.limit ≤ d.allow
  · have := basic d ok fixed desc v localOne clean
    omega
  have va := validPlain v rev
  have ahead := seeded trial.mask d.g.mask fixed desc.mask one mem sub dis v rev
  have avoid := untouched v rev desc.mask dis
  have later := allLater d ok fixed desc v localOne clean rev
  cases rr : ids rev rs with
  | nil =>
    have zero := congrArg List.length rr
    have empty : rs = [] := by simpa using zero
    simp [empty,surplus,states,Payment.value,Payment.sum]
  | cons r tail =>
    obtain ⟨e,m,u,lt,time⟩ := enter _ _ rr
    have go := gate d ok (by omega) rev m lt
    rw [time] at go
    rw [rr] at va ahead avoid later
    have h := arm d.c trial.mask d.g.mask rev 721 6 0 _ 1 _ r tail go
      (va.1 r (.head _)).2.2.1 (by omega) va ahead (by omega)
      (by simp) (fun a b e => later (r::a) b (by simp [e]))
    rw [←rr,length] at h
    change d.limit-d.allow+Fast.payments (paid d.c rev) (ids rev rs) ≤ rs.length*d.unit+d.limit at h
    unfold surplus
    rw [←payment d rev v,Int.mul_comm,←Int.natCast_mul]
    omega

theorem armsOK (d : Triple) (ok : check d = true) (fixed : trial.fixed j) (desc : Describes d.g mid)
    (valid : Valid (l++mid++r)) (one : atMostOne cls j (states (l++mid++r))) :
    surplus d.price d.unit l + surplus d.price d.unit r ≤ 2*(d.allow:Int) := by
  have inside := insideRows l mid r
  have leftMem : ∀ i, hits cls (states l) i → hits cls (states (l++mid++r)) i := by
    simp only [hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ h => .inl (.inl h)
  have rightMem : ∀ i, hits cls (states r) i → hits cls (states (l++mid++r)) i := by
    simp only [hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ h => .inr h
  have sp := valid.simple
  simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at sp
  have left : surplus d.price d.unit l ≤ d.allow := by
    apply side d ok fixed desc true valid.parts.1.parts.1 one leftMem inside
    · exact fun i x y => sp.1.2.2 i x i y rfl
    intro a tail e
    obtain ⟨z,zs,eq,k⟩ := desc.left
    have size := valid.parts.1.parts.2.sizes z (by simp [eq])
    have t : Valid (back zs++[revRow z]++back l) := by simpa [eq] using valid.parts.1.mirror
    obtain ⟨u,h,b⟩ := edge t _ _ e
    rw [rev_last _ size] at b
    exact ⟨_,k,u,h,b⟩
  have right : surplus d.price d.unit r ≤ d.allow := by
    apply side d ok fixed desc false valid.parts.2 one rightMem inside
    · exact fun i x y => sp.2.2 i (List.mem_append_right _ y) i x rfl
    intro a tail e
    obtain ⟨zs,z,eq,k⟩ := desc.right
    have t : Valid ((l++zs)++[z]++r) := by simpa [eq] using valid
    obtain ⟨u,h,b⟩ := edge t _ _ e
    exact ⟨_,k,u,h,b⟩
  omega
end Seven.PositiveBridge.PairPay
