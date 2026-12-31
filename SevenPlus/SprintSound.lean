import SevenPlus.SprintStep
namespace Seven.Sprint
open WholeGate Quick

theorem newZeros (c : Code) (z used : Nat)
    (before : z ≤ 1) (marked : 0 < z → used.testBit 720 = true)
    (v i : Nat) (nd : (info c v i).distinct = true) (dis : used &&& (info c v i).mask = 0) :
    z+(costs c v i).zeros ≤ 1 ∧
      (0 < z+(costs c v i).zeros → (used ||| (info c v i).mask).testBit 720 = true) := by
  obtain ⟨_,_,_,mh,bh⟩ := priceInfo c v i
  have lim := bh nd
  by_cases pos : 0 < z
  · have mark := marked pos
    have h := congrArg (fun a : Nat => a.testBit 720) dis
    simp [Nat.testBit_and,mark] at h
    have zero : (costs c v i).zeros = 0 := by
      by_cases add : 0 < (costs c v i).zeros
      · simp [mh add] at h
      · omega
    exact ⟨by omega,fun _ => by simp [Nat.testBit_or,mark]⟩
  · refine ⟨by omega,fun h => ?_⟩
    simp [Nat.testBit_or,mh (by omega)]

theorem rowInfo (c : Code) (v k : Nat) : (Slab.mk c v k).info = info c v k := by
  rw [info_eq];rfl

theorem walk_sound (c : Code) (n f v k u used z gas i : Nat) (le : n ≤ f+1)
    (lo : 1 ≤ i) (ik : i ≤ k) (hi : k ≤ 6)
    (cv : covered c u used) (before : z ≤ 1) (marked : 0 < z → used.testBit 720 = true)
    (ok : run c n (key v k) (Slab.pack u) z gas = true)
    (valid : Slab.live c used gas (Slab.mk c v i)) :
    Slab.Passed c f used gas (Slab.mk c v i) := by
  induction n generalizing f v k u used z gas i with
  | zero => cases ok
  | succ n ih =>
    have live := valid
    simp only [Slab.live,rowInfo] at live
    have data := priceInfo c v i
    have high : c.unit < gas+(costs c v k).pay := by
      have p := pay_mono c v i k ik
      rw [data.2.1] at p
      omega
    obtain ⟨rest,current⟩ := descend c n v k u z gas (by omega) hi high ok
    by_cases equal : i = k
    · subst k
      have zeros := newZeros c z used before marked v i live.1 live.2.1
      have dis := cv.apart data.2.2.1 live.2.1
      obtain ⟨cap,down⟩ := current zeros.1 dis
      simp only [Slab.Passed,rowInfo,←data.2.1,←data.1]
      refine ⟨cap,?_⟩
      intro w hw
      have child := down w hw
      cases f with
      | zero =>
        have nn : n=0 := by omega
        rw [nn] at child
        cases child
      | succ f =>
        apply Slab.sizes_ok
        intro a al ah av
        have fresh := Slab.conflict av.2.1
        rw [rowInfo] at fresh
        have rawClear := data.2.2.1.apart (priceInfo c w a).2.2.1 fresh
        exact ih f w (limit (raw v i).mask w 6) _ _ _ _ a (by omega) al
          (limit_low _ _ _ _ ah rawClear) (limit_high ..)
          (cv.union data.2.2.1) zeros.1 zeros.2 child av
    · exact ih f v (k-1) u used z gas i (by omega) lo (by omega) (by omega)
        cv before marked rest valid

theorem classic_sound (c : Code) (ok : classic c = true) : c.payable = true := by
  simp only [classic,Code.payable,Sole.stored_eq,klass_eq,Bool.and_eq_true,List.all_eq_true] at *
  refine ⟨ok.1,fun v hv => ?_⟩
  apply Slab.sizes_ok
  intro k lo hi valid
  exact walk_sound c 720 719 v 6 0 0 0 0 k (by omega) lo hi (by omega)
      (by simp [covered]) (by omega) (by omega) (ok.2 v hv) valid

end Seven.Sprint

namespace Seven.Ridge
open WholeGate Sprint

theorem inject (i j : Ix) (h : nat i = nat j) : i=j :=
  Subtype.ext (UInt16.toNat_inj.mp (by simpa only [nat,UInt16.toNat_toUSize] using h))

theorem bits (s : Mask) (j : Spot) (b : Bool) (l : Nat) (h : l < 722) :
    (set s j b)[l] = if idx j = l then b else s[l] := by
  unfold set
  change (s.toArray.uset j.val.toUSize b (by simp only [Vector.size_toArray]; have := j.property;omega))[l]'(by simp only [Array.size_uset,Vector.size_toArray];exact h) = _
  simp only [Array.uset_eq_set,Array.getElem_set,idx]
  rfl

theorem patch (s : Mask) (t : Edge) (b : Bool) (l : Nat) (h : l < 722) :
    (change s t b)[l] = if l ∈ (spots t).map idx then b else s[l] := by
  simp only [change,bits,spots,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false]
  grind

theorem get_eq (s : Mask) (j : Spot) : get s j = s[idx j]'(by have := j.property;unfold idx;omega) := rfl

theorem safeMark (s : Mask) (t : Edge) (b : Bool) : (change s t b)[721] = s[721] := by
  rw [patch,ite_eq_right]
  intro e
  obtain ⟨j,_,h⟩ := List.mem_map.mp e
  have := j.property
  unfold idx at h
  omega

theorem undo (s : Mask) (t : Edge) (h : meet s t = false) :
    change (change s t true) t false = s := by
  apply Vector.ext
  intro l hi
  rw [patch,patch]
  split
  next hl =>
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    simp only [meet,Bool.or_eq_false_iff,get_eq] at h
    simp only [spots,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with e|e|e|e|e|e <;> subst j <;> grind
  next => rfl

def pass (u m : UInt32) (g : Vector Edge 35280) (p : Grid) :
    List Unit → Ix → Mask → UInt32 → UInt32 → Prop
  | [],_,_,_,_ => False
  | _::ns,i,s,z,x =>
    let r := read p i
    let t := read g i
    let w := z+r%8
    let q := x+r/8-u
    x+r/8 > u → get s t.j0 = false →
      pass u m g p ns t.prev s z x ∧
      (w ≤ 1 → meet s t = false → q ≤ m ∧
        ∀ j ∈ kids t, pass u m g p ns j (change s t true) w q)

theorem out (u m : UInt32) (g : Vector Edge 35280) (p : Grid)
    (ns : List Unit) (i : Ix) (s : Mask) (z x : UInt32)
    (h : (walk u m g p ns i s z x)[721] = false) :
    s[721]=false ∧ walk u m g p ns i s z x = s ∧ pass u m g p ns i s z x := by
  induction ns generalizing i s z x with
  | nil => simp [walk] at h
  | cons a ns ih =>
    rw [walk] at h ⊢
    rw [pass]
    dsimp only at h ⊢
    split at h <;> rename_i price
    · rw [ite_eq_left price]; exact ⟨h,rfl,fun e => by grind⟩
    rw [ite_eq_right price]
    split at h <;> rename_i first
    · rw [ite_eq_left first];exact ⟨h,rfl,fun _ e => by rw [first] at e; cases e⟩
    rw [ite_eq_right first]
    obtain ⟨flag,eq,rest⟩ := ih _ _ _ _ h
    rw [eq]
    split at flag <;> rename_i zeros
    · rw [ite_eq_left zeros] at rest ⊢
      exact ⟨flag,rfl,fun _ _ => ⟨rest,fun e => by grind⟩⟩
    rw [ite_eq_right zeros] at rest ⊢
    split at flag <;> rename_i overlap
    · rw [ite_eq_left overlap] at rest ⊢
      exact ⟨flag,rfl,fun _ _ => ⟨rest,fun _ e => by rw [overlap] at e; cases e⟩⟩
    rw [ite_eq_right overlap] at rest ⊢
    split at flag <;> rename_i excess
    · simp at flag
    rw [ite_eq_right excess] at rest ⊢
    rw [safeMark] at flag
    obtain ⟨fd,ee,pe⟩ := ih _ _ _ _ flag
    obtain ⟨fc,ed,pd⟩ := ih _ _ _ _ fd
    obtain ⟨fb,ec,pc⟩ := ih _ _ _ _ fc
    obtain ⟨fa,eb,pb⟩ := ih _ _ _ _ fb
    obtain ⟨f,ea,pa⟩ := ih _ _ _ _ fa
    rw [safeMark] at f
    have un := undo _ _ (Bool.eq_false_iff.mpr overlap)
    rw [ee,ed,ec,eb,ea,un] at rest ⊢
    rw [ed,ec,eb,ea] at pe
    rw [ec,eb,ea] at pd
    rw [eb,ea] at pc
    rw [ea] at pb
    refine ⟨f,rfl,fun _ _ => ⟨rest,fun _ _ => ⟨by grind,?_⟩⟩⟩
    intro j hj
    simp only [kids,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with e|e|e|e|e <;> subst j <;> assumption
end Seven.Ridge

namespace Seven.Ridge
open Sprint WholeGate

theorem check (h : checked = true) (v k : Nat) (vl : v<5040) (kl : k≤6) :
    nat (ix (key v k)) = key v k ∧
      (0<k →
      let t := read board (ix (key v k))
      let r := raw v k
      nat t.prev = key v (k-1) ∧
      (kids t).map nat = (Slab.starts r.last).map (address r.mask) ∧
      (∀ j ∈ spots t, r.mask.testBit (idx j) = true) ∧
      ∀ a, 1≤a → a≤k → (raw v a).mask.testBit (idx t.j0) = true) := by
  simp only [checked,List.all_eq_true,List.mem_range] at h
  have ok := h v vl k (by omega)
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,original_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨ok.1,fun pos => ?_⟩
  rcases ok.2 with e|e
  · omega
  refine ⟨e.1.1.1,e.1.1.2,e.1.2,?_⟩
  intro a al ah
  simpa only [show a-1+1=a by omega] using e.2 (a-1) (by omega)

theorem price (c : Code) (i : Ix) (v k : Nat) (addr : nat i=key v k) (kl : k≤6) :
    (read (rows c) i).toNat =
      min 400000000 (costs c v k).pay * 8 + min 7 (costs c v k).zeros := by
  change ((rows c)[nat i]'i.property).toNat = _
  simp only [rows,Vector.getElem_ofFn,addr,UInt32.toNat_ofNat']
  have e : key v k/7=v ∧ key v k%7=k := by unfold key;omega
  rw [e.1,e.2]
  omega

def within (s : Mask) (u : Nat) := ∀ j, get s j = true → u.testBit (idx j) = true

theorem avoid (a : within s u) (h : u &&& w = 0) (bit : w.testBit (idx j) = true) : get s j=false := by
  cases e : get s j
  · rfl
  have p := a j e
  have q := congrArg (fun y : Nat => y.testBit (idx j)) h
  simp [Nat.testBit_and,p,bit] at q

theorem handle (a : within s u) (h : u &&& w = 0)
    (bits : ∀ j ∈ spots t, w.testBit (idx j) = true) :
    meet s t=false ∧ within (change s t true) (u ||| w) := by
  constructor
  · simp only [meet,Bool.or_eq_false_iff]
    repeat' constructor
    all_goals apply avoid a h;apply bits;simp [spots]
  intro j ok
  rw [get_eq,patch] at ok
  rw [Nat.testBit_or,Bool.or_eq_true]
  split at ok
  next hit =>
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
    exact Or.inr (eq ▸ bits l hl)
  next => exact Or.inl (a j ok)

theorem amount (u m r x z : UInt32) (pay zeros : Nat)
    (mx : x.toNat ≤ 100000000) (mu : u.toNat ≤ 100000000) (mm : m.toNat ≤ 100000000)
    (val : r.toNat=min 400000000 pay * 8 + min 7 zeros)
    (more : u.toNat < x.toNat+pay) :
    u < x+r/8 ∧ (z.toNat+zeros ≤ 1 →
      (z+r%8) ≤ 1 ∧ (z+r%8).toNat=z.toNat+zeros) ∧
      (x+r/8-u ≤ m → (x+r/8-u).toNat=x.toNat+pay-u.toNat) := by
  have sum : (x+r/8).toNat = x.toNat+min 400000000 pay := by
    simp only [UInt32.toNat_add,UInt32.toNat_div,show (8:UInt32).toNat=8 by decide,val]
    omega
  have excess : u < x+r/8 := UInt32.lt_iff_toNat_lt.mpr (by rw [sum];omega)
  refine ⟨excess,?_,?_⟩
  · intro h
    have eq : (z+r%8).toNat=z.toNat+zeros := by
      simp only [UInt32.toNat_add,UInt32.toNat_mod,show (8:UInt32).toNat=8 by decide,val]
      omega
    exact ⟨UInt32.le_iff_toNat_le.mpr (by rw [eq];exact h),eq⟩
  intro h
  have le := UInt32.le_iff_toNat_le.mp h
  have ok : u ≤ x+r/8 := UInt32.le_iff_toNat_le.mpr (by rw [sum];omega)
  rw [UInt32.toNat_sub_of_le _ _ ok,sum] at le ⊢
  omega
end Seven.Ridge

namespace Seven.Ridge
open Sprint WholeGate

theorem rise (c : Code) (U M : UInt32) (eU : U.toNat=c.unit) (eM : M.toNat=c.cap)
    (uMax : U.toNat ≤ 100000000) (mMax : M.toNat ≤ 100000000) (checkOK : checked=true)
    (ns : List Unit) (f v k u used i : Nat) (j : Ix) (s : Mask) (z x : UInt32)
    (le : ns.length ≤ f+1) (lo : 1≤i) (ik : i≤k) (hi : k≤6) (addr : nat j=key v k)
    (cv : covered c u used) (sub : within s u) (before : z.toNat≤1)
    (marked : 0 < z.toNat → used.testBit 720 = true)
    (xMax : x.toNat ≤ 100000000)
    (ok : pass U M board (rows c) ns j s z x)
    (live : Slab.live c used x.toNat (Slab.mk c v i)) :
    Slab.Passed c f used x.toNat (Slab.mk c v i) := by
  induction ns generalizing f v k u used i j s z x with
  | nil => cases ok
  | cons a ns ih =>
    simp only [List.length_cons] at le
    have src := live
    simp only [Slab.live,rowInfo] at src
    have data := priceInfo c v i
    have high : U.toNat < x.toNat+(costs c v k).pay := by
      have p := pay_mono c v i k ik
      rw [data.2.1] at p
      omega
    have vl : v<5040 := by have := j.property;unfold nat key at addr;omega
    obtain ⟨h,h'⟩ := check checkOK v k vl hi
    have eq := inject _ _ (h.trans addr.symm)
    rw [eq] at h'
    obtain ⟨prev,list,spots,head⟩ := h' (by omega)
    have dis := cv.apart data.2.2.1 src.2.1
    have first := avoid sub dis (head i lo ik)
    obtain ⟨big,zero,fee⟩ := amount U M _ x z _ _ xMax uMax mMax (price c j v k addr hi) high
    obtain ⟨rest,more⟩ := ok big first
    by_cases equal : i=k
    · subst k
      have zs := newZeros c z.toNat used before marked v i src.1 src.2.1
      obtain ⟨small,zeroEq⟩ := zero zs.1
      obtain ⟨clear,newSub⟩ := handle sub dis spots
      obtain ⟨bound,down⟩ := more small clear
      have bill := fee bound
      rw [eU] at bill
      have cap := UInt32.le_iff_toNat_le.mp bound
      have upper := Nat.le_trans cap mMax
      rw [bill,eM] at cap
      simp only [Slab.Passed,rowInfo,←data.2.1,←data.1]
      refine ⟨cap,?_⟩
      intro w hw
      have existsKid : address (raw v i).mask w ∈ (kids (read board j)).map nat :=
        list.symm ▸ List.mem_map.mpr ⟨w,hw,rfl⟩
      obtain ⟨kid,hk,ad⟩ := List.mem_map.mp existsKid
      have child := down _ hk
      cases f with
      | zero =>
        have nn : ns=[] := List.eq_nil_of_length_eq_zero (by omega)
        rw [nn] at child
        cases child
      | succ f =>
        rw [←bill]
        apply Slab.sizes_ok
        intro l al ah av
        have fresh := Slab.conflict av.2.1
        rw [rowInfo] at fresh
        have rawClear := data.2.2.1.apart (priceInfo c w l).2.2.1 fresh
        rw [←zeroEq] at zs
        exact ih f w (Sprint.limit (raw v i).mask w 6) _ _ l _ _ _ _ (by omega) al
          (limit_low _ _ _ _ ah rawClear) (limit_high ..) ad
          (cv.union data.2.2.1) newSub zs.1 zs.2 upper child av
    · exact ih f v (k-1) u used i _ s z x (by omega) lo (by omega) (by omega)
        prev cv sub before marked xMax rest live

end Seven.Ridge

namespace Seven.Ridge
open Sprint WholeGate

theorem each (u m : UInt32) (g : Vector Edge 35280) (p : Grid)
    (ns : List Unit) (is : List Ix) (s : Mask)
    (h : (is.foldl (fun b i => walk u m g p ns i b 0 0) s)[721]=false) :
    s[721]=false ∧ ∀ i ∈ is, pass u m g p ns i s 0 0 := by
  induction is generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons j js ih =>
    rw [List.foldl_cons] at h
    obtain ⟨clean,all⟩ := ih _ h
    obtain ⟨init,eq,one⟩ := out _ _ _ _ _ _ _ _ _ clean
    rw [eq] at all
    exact ⟨init,fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ one) (all i)⟩

theorem cheap (c : Code) (i : Nat) (ok : prices c i=true) : c.lineTest c.ordinary i=true := by
  have p := priceInfo c (6*i) 6
  simp only [info_eq] at p
  unfold Code.lineTest
  simp only [Bool.or_eq_true]
  by_cases eq : (c.ordinary.get (6*i) 6).distinct=true
  · right
    have z := p.2.2.2.2 eq
    simp only [prices,Bool.or_eq_true,decide_eq_true_eq,Quick.klass_eq,p.2.1] at ok
    rcases ok with o|o
    · omega
    exact o
  · exact Or.inl (by simp [Bool.eq_false_iff.mpr eq])

theorem makeSpot_ok (i : Nat) (h : i < 720) : idx (makeSpot i)=i := by
  have n : i.toUInt16.toUSize.toNat=i := by
    rw [UInt16.toNat_toUSize]
    change (UInt16.ofNat i).toNat=i
    rw [UInt16.toNat_ofNat']; omega
  unfold makeSpot
  split
  · exact n
  · omega

theorem add_head (c : Code) (j : Spot) (js : List Spot) (a : UInt32) :
    add (packed c) (j::js) a = add (packed c) js (a+enc c (idx j)) := by
  change add (packed c) js (a+(packed c)[idx j]'j.property) = _
  simp only [packed,Vector.getElem_ofFn]

theorem sumPay (c : Code) (sm : small=true) (sa : safe c=true)
    (v k : Nat) (h : v < 5040) (a : UInt32) :
    let y := costs c v k
    y.pay ≤ 50000000*k ∧ y.zeros ≤ k ∧
    (Seven.Ridge.add (packed c) (fill v k) a).toNat=(a.toNat+8*y.pay+y.zeros)%4294967296 := by
  simp only [small,safe,List.all_eq_true,List.mem_range,decide_eq_true_eq] at sm sa
  induction k generalizing v a with
  | zero =>
    have := a.toNat_lt
    simp only [costs,fill,add];omega
  | succ k ih =>
    have lt := sm v h
    have bd := sa _ lt
    have ok := makeSpot_ok _ lt
    have next : Index.turn v < 5040 := by unfold Index.turn;omega
    have z : (c.p (Quick.klass v) == 0).toNat ≤ 1 := by cases (c.p (Quick.klass v) == 0) <;> decide
    have hh := ih (Index.turn v) next (a+enc c (Quick.klass v))
    simp only [costs,fill,add_head,ok]
    generalize Quick.klass v = i at z bd hh ⊢
    have val : (enc c i).toNat = 8*c.p i+(c.p i==0).toNat := by
      change (UInt32.ofNat _).toNat=_
      rw [UInt32.toNat_ofNat'];omega
    dsimp only at hh
    rw [UInt32.toNat_add,val] at hh
    omega

theorem equal (c : Code) (s : small=true) (a : safe c=true) : fastRows c = rows c := by
  apply Vector.ext
  intro i h
  simp only [fastRows,rows,cache,Vector.getElem_map,Vector.getElem_ofFn]
  apply UInt32.toNat_inj.mp
  have t := sumPay c s a (i/7) (i%7) (by omega) 0
  rw [UInt32.toNat_ofNat']
  dsimp only at t
  rw [show (0:UInt32).toNat=0 by decide] at t
  omega
theorem quickRows_eq (c : Code) : quickRows c = rows c := by
  unfold quickRows
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    exact equal c h.1 h.2
  next => rfl

theorem sound (c : Code) (ok : payable c = true) : c.payable = true := by
  simp only [payable,Code.payable,Sole.stored_eq,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at *
  obtain ⟨⟨⟨⟨ck,bd,maxu⟩,zeros⟩,ln⟩,roots⟩ := ok
  refine ⟨⟨⟨bd,zeros⟩,fun v hv => cheap c v (ln v hv)⟩,fun v hv => ?_⟩
  have eu : c.unit.toUInt32.toNat=c.unit := by
    change (UInt32.ofNat c.unit).toNat=c.unit
    rw [UInt32.toNat_ofNat'];omega
  have em : c.cap.toUInt32.toNat=c.cap := by
    change (UInt32.ofNat c.cap).toNat=c.cap
    rw [UInt32.toNat_ofNat'];omega
  have keyValid := (check ck v 6 (List.mem_range.mp hv) (by omega)).1
  simp only [quickRows_eq,search,Bool.not_eq_true'] at roots
  have first := (each _ _ _ _ _ _ _ roots).2 (ix (key v 6)) (List.mem_map.mpr ⟨v,hv,rfl⟩)
  apply Slab.sizes_ok
  intro k lo hi live
  exact rise c _ _ eu em (by omega) (by omega) ck limit 719 v 6 0 0 k _ _ 0 0
    (by rw [limit,List.length_replicate];omega) lo hi (by omega) keyValid (by simp [covered])
    (by intro j hj; rw [get_eq,Vector.getElem_replicate] at hj;cases hj) (by decide) (by simp) (by decide) first live
end Seven.Ridge

namespace Seven.Sprint
theorem sound (c : WholeGate.Code) (ok : payable c = true) : c.payable = true := by
  simp only [payable,Bool.or_eq_true] at ok
  exact ok.elim (Ridge.sound c) (classic_sound c)
end Seven.Sprint
