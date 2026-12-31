import SevenPlus.ABounds
namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

structure MarginOK (c : WholeGate.Code) (b e : List Row) : Prop where
  front : free c.mask (ids false e)
  rear : ∀ U, covered U c.mask (ids false e) → free U (ids true (back b))
  capF : capped c false e
  capB : capped c true (back b)

theorem backAny (ready : Lead.Ready rec b a e) (v : Case k z l f b (a++e))
    (mg : MarginOK c b e)
    (cv : covered U c.mask (ids false e))
    (A : Rule) (teq : A.t=table c true) (heq : A.high=ceiling A.t c.mask steps)
    (accept : allowed A.allow 0 (back b))
    (fuel : b.length ≤ depth) (gt : A.need ≤ s+cash c false b)
    (chk : scan A stop depth (Index.reverse 0) U s 0 n 0=true) :
    ∃ B Y, lower 0 0 Y (back b) ∧ stop B (s+cash c false b) (Ends.D b) (n+b.length) Y=true := by
  have vv := v.cuts.right ▸ v.valid
  have vb := vv.parts.1
  obtain ⟨p,hp,eq⟩ := (ends ready vv).2
  have ext := mg.rear
  have nd : (ids true (back b)).Nodup := by
    rw [idsB vb.sizes]; exact (List.reverse_perm _).nodup_iff.mpr (idsND vb)
  have af := ext _ (show covered c.mask c.mask (ids false e) from fun _ h=>.inl h)
  have cap := mg.capB
  obtain ⟨B,Y,_,low,path⟩ := makePath c true _ hp nd (ext U cv) af accept cap 0
  rw [eq,back_length,cashB c vb.sizes,Ends.D_back,Int.zero_add,←teq] at path
  exact ⟨B,Y,low,path.checked (teq ▸ payMono c true) heq fuel gt chk⟩

theorem frontAny (ready : Lead.Ready rec b a e) (v : Case k z l f b (a++e))
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (paid : target c k ≤ cash c false b + cash c false e)
    (maxB : rec.mode=1 → cash c false b ≤ best)
    (chk : test c (task rec H) best (table c true) (table c false) hb
      (ceiling (table c false) c.mask steps) (menus (table c false) c.mask
        (ceiling (table c false) c.mask steps)) k=true) :
    ∃ U Y, covered U c.mask (ids false e) ∧
      rightStop c (task rec H) k (leftRule (table c true) hb (task rec H) k (target c k))
        U (cash c false e) (rec.drift+Ends.D e) (c.rows+e.length) Y=true := by
  unfold test at chk
  by_cases md : rec.mode=1
  · simp only [show (task rec H).mode=1 from md,↓reduceIte] at chk
    have vv := v.cuts.right ▸ v.valid
    have ve := vv.parts.2.parts.2
    obtain ⟨p,hp,eq⟩ := (ends ready vv).1
    have fe := mg.front
    let A := rightRule c k best steps
    have ac : allowed A.allow rec.drift e := by
      intro l r eq ne
      exact decide_eq_true ((signs ready v high).1 l r eq ne)
    obtain ⟨U,Y,seen,_,path⟩ := makePath c false _ hp (idsND ve) fe fe ac
      mg.capF 0
    rw [eq] at path
    have hi := v.hi
    rw [v.cuts.right,List.length_append,List.length_append,ready.rows,←len] at hi
    have bound := maxB md
    have fuel : e.length ≤ 136-c.rows := by omega
    have payment : A.need ≤ 0+cash c false e := by change target c k-best ≤ _;omega
    have ok := Path.searched (a:=A) (k:=steps) path fuel payment chk
    rw [Int.zero_add] at ok
    exact ⟨U,Y,seen,ok⟩
  · have em : e=[] := by rcases ready.scope with a|a; contradiction;exact a.1
    refine ⟨c.mask,0,fun _ h => .inl h,?_⟩
    simpa [task,md,em,cash,Ends.D,states] using chk
theorem gateAny {H : Int} (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (comp : gate c (task rec H) best steps=true) :
    cash c false b + cash c false e < LongScan.target c k := by
  apply Int.lt_of_not_ge
  intro paid
  let q := task rec H
  let B := table c true
  let F := table c false
  let hb := ceiling B c.mask steps
  let hf := ceiling F c.mask steps
  simp only [gate,prepared_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at comp
  obtain ⟨⟨backscan,one⟩,two⟩ := comp
  have hi := v.hi
  rw [v.cuts.right,List.length_append,List.length_append,ready.rows,←len] at hi
  have accept := (signs ready v high).2
  have maxB : rec.mode=1 → cash c false b ≤ best := by
    intro mode
    apply Int.le_of_not_gt
    intro gt
    rcases backscan with no|scan
    · exact no mode
    let A := estimate B hb best
    have yes : allowed A.allow 0 (back b) := by
      intro p u eq _
      have h := accept p u eq
      simp only [A,estimate,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
    have need : A.need ≤ 0+cash c false b := by change best+1 ≤ _;omega
    have cv : covered c.mask c.mask (ids false e) := fun _ h=>.inl h
    obtain ⟨_,_,_,bad⟩ := backAny ready v mg cv A rfl (steps:=steps) rfl yes
      (show b.length ≤ 136-c.rows by omega) need scan
    exact Bool.noConfusion bad
  have check : test c q best B F hb hf (menus F c.mask hf) k=true := by
    rcases (bounds v).1 with hk|hk <;> rw [hk]
    · exact one
    · exact two
  obtain ⟨U,Y,cv,st⟩ := frontAny ready v len mg high paid maxB check
  let A := leftRule B hb q k (LongScan.target c k)
  have yes : allowed A.allow 0 (back b) := by
    intro p u eq _
    have h := accept p u eq
    simp only [A,leftRule,q,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
  let D := rec.drift+Ends.D e
  let n := c.rows+e.length
  have need : A.need ≤ cash c false e+cash c false b := by change LongScan.target c k ≤ _;omega
  have no : ¬(n<21 ∨ D<minD k ∨ k=1 ∧ D+136<160) := by
    obtain ⟨_,floor,gain⟩ := bounds v
    have neg := v.cuts.before [] b rfl
    rw [v.cuts.right] at floor gain
    simp only [Ends.D_append,List.length_append,ready.rows,ready.drift,←len] at floor gain large
    dsimp only [D,n]
    by_cases solo : k=1 <;> omega
  have scan : scan A (leftStop c q k D) (136-n) (Index.reverse 0) U (cash c false e) 0 n 0=true := by
    exact (Bool.or_eq_true_iff.mp st).resolve_left (fun bad=>no (of_decide_eq_true bad))
  obtain ⟨u,y,low,bad⟩ := backAny ready v mg cv A rfl (steps:=steps) rfl yes
    (show b.length ≤ 136-n by dsimp [n];omega) need scan
  exact (stopRegion ready len v large low).2 bad

theorem validWithAny (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (ok : validWith c rec best steps=true) :
    cash c false b + cash c false e < LongScan.target c k := by
  apply gateAny c ready v large len mg _ ok
  intro md
  have em : e=[] := by rcases ready.scope with a|a <;> grind
  have le := v.longer
  rw [em,List.append_nil,ready.rows] at le
  exact height_bound (v.cuts.left ▸ v.valid).parts.1 le

theorem validAny (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (ok : valid c rec=true) :
    cash c false b + cash c false e < LongScan.target c k :=
  validWithAny c ready v large len mg (steps:=4)
    (best:=propose c (task rec (height rec.size)) (prepared c true)
      (ceilings (prepared c true) c.mask 4).read) ok
end Seven.LongScan
