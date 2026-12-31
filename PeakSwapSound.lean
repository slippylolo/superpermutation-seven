import NearValid
import HighScan
namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem frontHigh (ready : Lead.Ready rec b a e) (v : Case k z l f b (a++e))
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (paid : target c k ≤ cash c false b + cash c false e)
    (maxB : rec.mode=1 → cash c false b ≤ best)
    (chk : highTest c (task rec H) best (table c true) (table c false) hb
      (ceiling (table c false) c.mask steps) (menus (table c false) c.mask
        (ceiling (table c false) c.mask steps)) k=true) :
    ∃ U Y, covered U c.mask (ids false e) ∧
      highNext c (task rec H) k (leftRule (table c true) hb (task rec H) k (target c k))
        U (cash c false e) (rec.drift+Ends.D e) (c.rows+e.length) Y=true := by
  unfold highTest at chk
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
theorem highGate_OK (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (floor : 28 ≤ Ends.D z) (high : rec.mode=3 → Ends.D l ≤ H)
    (comp : highGate c (task rec H) best steps=true) :
    cash c false b + cash c false e < LongScan.target c 2 := by
  apply Int.lt_of_not_ge
  intro paid
  let q := task rec H
  let B := table c true
  let F := table c false
  let hb := ceiling B c.mask steps
  let hf := ceiling F c.mask steps
  simp only [highGate,prepared_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at comp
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
  have check : highTest c q best B F hb hf (menus F c.mask hf) 2=true := two
  obtain ⟨U,Y,cv,st⟩ := frontHigh ready v len mg high paid maxB check
  let A := leftRule B hb q 2 (LongScan.target c 2)
  have yes : allowed A.allow 0 (back b) := by
    intro p u eq _
    have h := accept p u eq
    simp only [A,leftRule,q,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
  let D := rec.drift+Ends.D e
  let n := c.rows+e.length
  have need : A.need ≤ cash c false e+cash c false b := by change LongScan.target c 2 ≤ _;omega
  have neg := v.cuts.before [] b rfl
  rw [v.cuts.right,Ends.D_append,Ends.D_append,ready.drift] at floor
  have no : ¬(n<21 ∨ D<28 ∨ (2:Nat)=1 ∧ D+136<160) := by
    simp only [List.length_append,ready.rows,←len] at large
    dsimp only [D,n]
    omega
  have scan : scan A (highStop c q 2 D) (136-n) (Index.reverse 0) U (cash c false e) 0 n 0=true := by
    exact (Bool.or_eq_true_iff.mp st).resolve_left (fun bad=>no (of_decide_eq_true bad))
  obtain ⟨u,y,low,bad⟩ := backAny ready v mg cv A rfl (steps:=steps) rfl yes
    (show b.length ≤ 136-n by dsimp [n];omega) need scan
  have pass := (stopRegion (H:=H) (U:=u) (s:=cash c false e+cash c false b) ready len v large low).2
  unfold highStop at bad
  have := of_decide_eq_true bad
  apply pass
  unfold leftStop
  apply decide_eq_true
  dsimp only [D,n,q] at this
  omega

theorem high_OK (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (len : c.rows=rec.size)
    (mg : MarginOK c b e)
    (floor : 28 ≤ Ends.D z) (comp : highValid c rec=true) :
    cash c false b + cash c false e < LongScan.target c 2 := by
  let H := height rec.size
  have high : rec.mode=3 → Ends.D l ≤ H := by
    intro md
    have em : e=[] := by rcases ready.scope with a|a <;> grind
    have le := v.longer
    rw [em,List.append_nil,ready.rows] at le
    exact height_bound (v.cuts.left ▸ v.valid).parts.1 le
  exact highGate_OK c ready v large len mg floor high
    (best:=propose c (task rec H) (prepared c true) (ceilings (prepared c true) c.mask 4).read)
    (steps:=4) comp
end Seven.LongScan
