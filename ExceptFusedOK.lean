import BoundSound
import ExceptFused
namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

private theorem advanceSwap (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (extent : z.length ≤ 133) (len : c.rows=rec.size)
    (mg : MarginOK c b e) (high : rec.mode=3 → Ends.D l ≤ H)
    (paid : min one two ≤ cash c false b + cash c false e)
    (chk : swapGate c (task rec H) best0 steps one two = true) :
    ∃ best U Y, cash c false b ≤ best ∧ covered U c.mask (ids false e) ∧
      swapNext c (task rec H) one two best (table c true) (ceiling (table c true) c.mask steps)
        U (cash c false e) (rec.drift+Ends.D e) (c.rows+e.length) Y=true := by
  let q := task rec H
  let B := table c true
  let hb := ceiling B c.mask steps
  rw [v.cuts.right,List.length_append,List.length_append,ready.rows,←len] at extent
  have cap := mg.capB [] (back b) rfl
  rw [cashB c (v.cuts.right ▸ v.valid).parts.1.sizes] at cap
  simp only [swapGate,prepared_eq] at chk
  by_cases md : rec.mode=1
  · simp only [show (task rec H).mode=1 from md,↓reduceIte,Bool.and_eq_true] at chk
    obtain ⟨backscan,run⟩ := chk
    let best := match best0 with | some t => (t:Int) | none => propose c q B hb
    have maxB : cash c false b ≤ best := by
      apply Int.le_of_not_gt
      intro gt
      rcases Bool.or_eq_true_iff.mp backscan with no|scan
      · have le : (c.cap:Int) ≤ best := of_decide_eq_true no
        omega
      let A := estimate B hb best
      have yes : allowed A.allow 0 (back b) := by
        intro p u eq _
        have h := (signs ready v high).2 p u eq
        simp only [A,estimate,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
      have need : A.need ≤ 0+cash c false b := by change best+1 ≤ _;omega
      have cv : covered c.mask c.mask (ids false e) := fun _ h=>.inl h
      obtain ⟨_,_,_,bad⟩ := backAny ready v mg cv A rfl (steps:=steps) rfl yes
        (show b.length ≤ 133-c.rows by omega) need scan
      exact Bool.noConfusion bad
    simp only [swapRun,show (task rec H).mode=1 from md,↓reduceIte] at run
    have vv := v.cuts.right ▸ v.valid
    have ve := vv.parts.2.parts.2
    obtain ⟨p,hp,eq⟩ := (ends ready vv).1
    have fe := mg.front
    let A : Rule := ⟨table c false,ceiling (table c false) c.mask steps,min one two-best,false,0⟩
    have ac : allowed A.allow rec.drift e := by
      intro l r eq ne
      exact decide_eq_true ((signs ready v high).1 l r eq ne)
    obtain ⟨U,Y,seen,_,path⟩ := makePath c false _ hp (idsND ve) fe fe ac mg.capF 0
    rw [eq] at path
    have fuel : e.length ≤ 133-c.rows := by omega
    have payment : A.need ≤ 0+cash c false e := by change min one two-best ≤ _;omega
    have ok := Path.searched (a:=A) (k:=steps) path fuel payment run
    rw [Int.zero_add] at ok
    exact ⟨best,U,Y,maxB,seen,ok⟩
  · have em : e=[] := by rcases ready.scope with a|a; contradiction;exact a.1
    refine ⟨c.cap,c.mask,0,cap,fun _ h => .inl h,?_⟩
    simpa [task,md,em,cash,Ends.D,states,ceiling] using chk

private theorem required (c : WholeGate.Code) (debt : Nat)
    (scope : swapScope k x n R) (le : x ≤ y) :
    let one := target c 1 - debt
    let two := target c 2 - debt
    min one two ≤ target c k - debt ∧ swing one two y R ≤ target c k - debt := by
  rcases scope with ⟨rfl,_,_,_,_⟩|⟨rfl,_⟩ <;> simp only [swing] <;> split <;> omega

theorem swap_OK (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size) (mg : MarginOK c b e)
    (floor : swapScope k (Ends.D z) z.length (a++e).length)
    (comp : swapValid c rec debt best0 steps=true) :
    cash c false b + cash c false e < LongScan.target c k - debt := by
  let H := height rec.size
  have high : rec.mode=3 → Ends.D l ≤ H := by
    intro md
    have em : e=[] := by rcases ready.scope with a|a <;> grind
    have le := v.longer
    rw [em,List.append_nil,ready.rows] at le
    exact height_bound (v.cuts.left ▸ v.valid).parts.1 le
  let q := task rec H
  let B := table c true
  let hb := ceiling B c.mask steps
  let one := LongScan.target c 1 - debt
  let two := LongScan.target c 2 - debt
  let D := rec.drift + Ends.D e
  let n := c.rows+e.length
  have drift : Ends.D z = D+Ends.D b := by
    rw [v.cuts.right,Ends.D_append,Ends.D_append,ready.drift];unfold D;omega
  have nright : (a++e).length = n := by simp [n,ready.rows,len]
  have ent : z.length = n+b.length := by rw [v.cuts.right,List.length_append,nright];omega
  have neg := v.cuts.before [] b rfl
  have sz : z.length ≤ 133 ∧ 28 ≤ Ends.D z ∧ (k=1 ∨ k=2) := by
    unfold swapScope at floor;omega
  have cost : min one two ≤ LongScan.target c k - debt ∧
      swing one two D n ≤ LongScan.target c k - debt := by
    rw [←nright]
    exact required c debt floor (by omega)
  apply Int.lt_of_not_ge
  intro paid
  rcases Bool.or_eq_true_iff.mp comp with no|comp
  · have ca := mg.capF [] e rfl
    have cb := mg.capB [] (back b) rfl
    rw [cashB c (v.cuts.right ▸ v.valid).parts.1.sizes] at cb
    have pri : 2*(c.cap:Int) < min one two ∨
        (rec.mode≠1 ∧ (rec.drift<28 ∨ (c.cap:Int)<swing one two rec.drift rec.size)) :=
      of_decide_eq_true no
    rcases pri with over|⟨md,skip⟩
    · omega
    have em : e=[] := by rcases ready.scope with a|a;contradiction;exact a.1
    have empty : cash c false e = 0 := by simp [em,cash]
    rw [show rec.drift = D by simp [D,em,Ends.D,states],
      show rec.size = n by simp [n,em,len]] at skip
    omega
  obtain ⟨best,U,Y,cap,cv,st⟩ := advanceSwap c ready v sz.1 len mg high
    (one:=one) (two:=two) (by omega) comp
  let g := swing one two D n
  let A := leftRule B hb q 2 g
  have yes : allowed A.allow 0 (back b) := by
    intro p u eq _
    have h := (signs ready v high).2 p u eq
    simp only [A,leftRule,q,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
  have need : A.need ≤ cash c false e+cash c false b := by
    change swing one two D n ≤ _;omega
  have no : ¬(n<21 ∨ D<28 ∨ 133<n ∨ cash c false e+best<g) := by unfold g;omega
  have scan : scan A (swapStop c q one two D n) (133-n) (Index.reverse 0) U (cash c false e) 0 n 0=true :=
    (Bool.or_eq_true_iff.mp st).resolve_left (fun bad=>no (of_decide_eq_true bad))
  obtain ⟨u,y,low,bad⟩ := backAny ready v mg cv A rfl (steps:=steps) rfl yes
    (show b.length ≤ 133-n by omega) need scan
  have pass := (stopRegion (H:=H) (U:=u) (s:=cash c false e+cash c false b) ready len v large low).2
  unfold swapStop at bad
  have stopped := of_decide_eq_true bad
  rcases stopped with miss|miss|both
  · apply pass;unfold leftStop;apply decide_eq_true;left;exact miss
  · apply pass;unfold leftStop;apply decide_eq_true;exact .inr (.inr (.inr miss))
  rw [drift,ent,nright] at floor
  rcases sz.2.2 with rfl|rfl
  · rcases both.1 with short|no
    · unfold one at short;omega
    · exact no floor
  · rcases both.2 with short|no
    · unfold two at short;omega
    · exact no floor

end Seven.LongScan
