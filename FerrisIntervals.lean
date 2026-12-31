import SevenPlus.LongGood

namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem gateValue (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (prices : Prices (price c.p) (states a) c.unit c.cap)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (comp : gate c (task rec H) best steps=true) :
    surplus (price c.p) c.unit b + surplus (price c.p) c.unit e <
      Cuts.Early.Interval.target (price c.p) c.unit c.cap k a.length := by
  rw [←cashF,←cashF,Cuts.Early.Interval.target,c.full,ready.rows,←len]
  change cash c false b+cash c false e < LongScan.target c k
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
    obtain ⟨_,_,_,bad⟩ := backChecked ready v m prices cv A rfl (steps:=steps) rfl yes
      (show b.length ≤ 136-c.rows by omega) need scan
    exact Bool.noConfusion bad
  have check : test c q best B F hb hf (menus F c.mask hf) k=true := by
    rcases (bounds v).1 with hk|hk <;> rw [hk]
    · exact one
    · exact two
  obtain ⟨U,Y,cv,st⟩ := frontChecked ready v m len prices high paid maxB check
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
  obtain ⟨u,y,low,bad⟩ := backChecked ready v m prices cv A rfl (steps:=steps) rfl yes
    (show b.length ≤ 136-n by dsimp [n];omega) need scan
  exact (stopRegion ready len v large low).2 bad

theorem validWithValue (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (pay : c.payable=true) (zero : c.excess=0)
    (ok : validWith c rec best steps=true) :
    surplus (price c.p) c.unit b + surplus (price c.p) c.unit e <
      Cuts.Early.Interval.target (price c.p) c.unit c.cap k a.length := by
  obtain ⟨lim,test⟩ := c.paid pay (fix_of_ready c ready m)
  rw [zero] at test
  apply gateValue c ready v large m len ⟨by omega,by omega,test⟩ _ ok
  intro md
  have em : e=[] := by rcases ready.scope with a|a <;> grind
  have le := v.longer
  rw [em,List.append_nil,ready.rows] at le
  exact height_bound (v.cuts.left ▸ v.valid).parts.1 le

theorem validValue (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (pay : c.payable=true) (zero : c.excess=0)
    (ok : valid c rec=true) :
    surplus (price c.p) c.unit b + surplus (price c.p) c.unit e <
      Cuts.Early.Interval.target (price c.p) c.unit c.cap k a.length :=
  validWithValue c ready v large m len pay zero (steps:=4)
    (best:=propose c (task rec (height rec.size)) (prepared c true)
      (ceilings (prepared c true) c.mask 4).read) ok
end Seven.LongScan
