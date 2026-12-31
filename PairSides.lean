import PairWords
namespace Seven.PositiveBridge.PairPay
open ClassTree Prefix Dense Cuts.Early.Interval

theorem narrow (s : ∀ i, hits cls a i → hits cls b i) (h : atMostOne cls k b) :
    atMostOne cls k a := fun i j ha hb hc hd => h i j ha (s i hb) hc (s j hd)

theorem splitIds (rev rs a b) (e : ids rev rs = a++b) :
    ∃ l u r, rs = l++u++r ∧ ids rev u = b := by
  cases rev
  · obtain ⟨l,u,eq,_,t⟩ := List.map_eq_append_iff.mp e
    exact ⟨l,u,[],by simpa using eq,t⟩
  · let u := rs.take b.length
    let r := rs.drop b.length
    have eq : rs = u++r := (List.take_append_drop ..).symm
    have h : ids true r ++ ids true u = a++b := by simpa [eq,ids] using e
    have z := congrArg List.length e
    have lim : (ids true r).length = a.length := by simp [length,r] at *; omega
    exact ⟨[],u,r,eq,(List.append_inj h lim).2⟩

theorem allLater (d : Triple) (ok : check d = true) (fixed : trial.fixed j) (desc : Describes d.g mid)
    (v : Valid rs) (one : atMostOne cls j (states rs)) (two : atMostOne cls (states mid) (states rs))
    (rev : Bool) : Fast.suffixes (paid d.c rev) (ids rev rs) := by
  intro a b eq
  obtain ⟨l,u,r,s,rfl⟩ := splitIds rev rs a b eq
  rw [s] at v one two
  have narrowU := insideRows l u r
  have vu := v.parts.1.parts.2
  have bound := basic d ok fixed desc vu (narrow narrowU one) (narrow narrowU two)
  unfold surplus at bound
  rw [←payment d rev vu,Int.mul_comm,←Int.natCast_mul] at bound
  change Fast.payments (paid d.c rev) (ids rev u) ≤ (ids rev u).length*d.unit+d.limit
  rw [length]
  omega

theorem seeded (a b : Nat) (f : Record a j) (g : Record b (states mid))
    (one : atMostOne cls j all)
    (mem : ∀ i, hits cls (states rs) i → hits cls all i)
    (sub : ∀ i, hits cls (states mid) i → hits cls all i)
    (dis : ∀ i, hits cls (states rs) i → ¬hits cls (states mid) i)
    (v : Valid rs) (rev : Bool) :
    overlapSeed a b + used a (index rev) (ids rev rs) ≤ 1 := by
  unfold overlapSeed
  cases e : (List.range 720).any (fun i => a.testBit i && b.testBit i) with
  | false => simpa using single v rev f (narrow mem one)
  | true =>
    obtain ⟨i,m,p⟩ := List.any_eq_true.mp e
    obtain ⟨k,rfl⟩ := Index.cId_surj i (List.mem_range.mp m)
    have left := (f _).mp (Bool.and_eq_true_iff.mp p).1
    have right := (g _).mp (Bool.and_eq_true_iff.mp p).2
    have zero := untouched v rev f (by
      intro w h inJ
      have same := one w k inJ (mem w h) left (sub k right)
      exact dis w h (by simpa [same] using right))
    simp [zero]

theorem edge (v : Valid (pre++[x]++post)) (r : Fast.Row) (rs : List Fast.Row)
    (h : post.map liftRow = r::rs) :
    ∃ i, i < 5 ∧ Index.next (Index.vId (last x)) i = r.1 := by
  have t := validPlain v false
  have e : ids false (pre++[x]++post) = pre.map liftRow ++ liftRow x :: r :: rs := by simp [ids,h]
  obtain ⟨i,lt,ok⟩ := t.2.2 _ _ _ _ e
  have z := (rowInfoF 0 0 (fun _=>1) x (v.sizes _ (by simp))).2.2.1
  change Index.next (Fast.info (fwd 0 0 (fun _=>1)) (liftRow x)).last _ = _ at ok
  exact ⟨i,lt,by rw [z] at ok;exact ok⟩
end Seven.PositiveBridge.PairPay
