import NearValid
import BoundScan
namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

open Seven.Except (Bounds)
def adequate (g : Bounds) (z t : List Row) :=
  g.drift ≤ Ends.D z ∧ 4*g.least ≤ Ends.D z + z.length ∧
    Ends.D z + z.length ≤ 4*g.most ∧ z.length ≤ g.extent ∧ g.start ≤ t.length

theorem frontBound {g : Bounds} (ready : Lead.Ready rec b a e) (v : Case 2 z l f b (a++e))
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (paid : target c g.k - g.debt ≤ cash c false b + cash c false e)
    (maxB : rec.mode=1 → cash c false b ≤ best)
    (chk : boundTest c (task rec H) best (table c true) (table c false) hb
      (ceiling (table c false) c.mask steps) (menus (table c false) c.mask
        (ceiling (table c false) c.mask steps)) g=true) :
    ∃ U Y, covered U c.mask (ids false e) ∧
      boundNext c (task rec H) g (leftRule (table c true) hb (task rec H) 2 (target c g.k - g.debt))
        U (cash c false e) (rec.drift+Ends.D e) (c.rows+e.length) Y=true := by
  unfold boundTest at chk
  by_cases md : rec.mode=1
  · simp only [show (task rec H).mode=1 from md,↓reduceIte] at chk
    have vv := v.cuts.right ▸ v.valid
    have ve := vv.parts.2.parts.2
    obtain ⟨p,hp,eq⟩ := (ends ready vv).1
    have fe := mg.front
    let A : Rule := ⟨table c false,ceiling (table c false) c.mask steps,target c g.k-g.debt-best,false,0⟩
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
    have payment : A.need ≤ 0+cash c false e := by change target c g.k - g.debt-best ≤ _;omega
    have ok := Path.searched (a:=A) (k:=steps) path fuel payment chk
    rw [Int.zero_add] at ok
    exact ⟨U,Y,seen,ok⟩
  · have em : e=[] := by rcases ready.scope with a|a; contradiction;exact a.1
    refine ⟨c.mask,0,fun _ h => .inl h,?_⟩
    simpa [task,md,em,cash,Ends.D,states] using chk
theorem boundGate_OK (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (floor : adequate g z (a++e)) (high : rec.mode=3 → Ends.D l ≤ H)
    (comp : boundGate c (task rec H) best steps g=true) :
    cash c false b + cash c false e < (LongScan.target c g.k - g.debt) := by
  apply Int.lt_of_not_ge
  intro paid
  let q := task rec H
  let B := table c true
  let F := table c false
  let hb := ceiling B c.mask steps
  let hf := ceiling F c.mask steps
  simp only [boundGate,prepared_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at comp
  obtain ⟨backscan,two⟩ := comp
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
  have check : boundTest c q best B F hb hf (menus F c.mask hf) g=true := two
  obtain ⟨U,Y,cv,st⟩ := frontBound ready v len mg high paid maxB check
  let A := leftRule B hb q 2 ((LongScan.target c g.k - g.debt))
  have yes : allowed A.allow 0 (back b) := by
    intro p u eq _
    have h := accept p u eq
    simp only [A,leftRule,q,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
  let D := rec.drift+Ends.D e
  let n := c.rows+e.length
  have need : A.need ≤ cash c false e+cash c false b := by change (LongScan.target c g.k - g.debt) ≤ _;omega
  have neg := v.cuts.before [] b rfl
  unfold adequate at floor
  rw [v.cuts.right,Ends.D_append,Ends.D_append,ready.drift] at floor
  simp only [List.length_append,ready.rows,←len] at floor
  have no : ¬(n<g.start ∨ D<g.drift ∨ D+g.extent<4*g.least ∨ g.extent<n) := by
    simp only [List.length_append,ready.rows,←len] at large
    dsimp only [D,n]
    omega
  have scan : scan A (boundStop c q g D) (136-n) (Index.reverse 0) U (cash c false e) 0 n 0=true := by
    exact (Bool.or_eq_true_iff.mp st).resolve_left (fun bad=>no (of_decide_eq_true bad))
  obtain ⟨u,y,low,bad⟩ := backAny ready v mg cv A rfl (steps:=steps) rfl yes
    (show b.length ≤ 136-n by dsimp [n];omega) need scan
  have pass := (stopRegion (H:=H) (U:=u) (s:=cash c false e+cash c false b) ready len v large low).2
  unfold boundStop at bad
  have := of_decide_eq_true bad
  apply pass
  unfold leftStop
  apply decide_eq_true
  dsimp only [D,n,q] at this
  omega

theorem bound_OK (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (floor : adequate g z (a++e)) (comp : boundValid c rec g=true) :
    cash c false b + cash c false e < (LongScan.target c g.k - g.debt) := by
  let H := height rec.size
  have high : rec.mode=3 → Ends.D l ≤ H := by
    intro md
    have em : e=[] := by rcases ready.scope with a|a <;> grind
    have le := v.longer
    rw [em,List.append_nil,ready.rows] at le
    exact height_bound (v.cuts.left ▸ v.valid).parts.1 le
  rcases Bool.or_eq_true_iff.mp comp with no|comp
  · rcases of_decide_eq_true no with short|⟨md,st⟩
    · have a := mg.capF [] e rfl
      have d := mg.capB [] (back b) rfl
      rw [cashB c (v.cuts.right ▸ v.valid).parts.1.sizes] at d
      omega
    · have em : e=[] := by rcases ready.scope with a|a;contradiction;exact a.1
      have neg := v.cuts.before [] b rfl
      unfold adequate at floor
      rw [v.cuts.right,em,List.append_nil,Ends.D_append,ready.rows,ready.drift] at floor
      omega
  exact boundGate_OK c ready v large len mg floor high
    (best:=propose c (task rec H) (prepared c true) (ceilings (prepared c true) c.mask 4).read)
    (steps:=4) comp
end Seven.LongScan
