import ZipFloorNext
namespace Seven.PositiveBridge.High.Floor
open Sprint Ridge WholeGate
attribute [local irreducible] board graph

theorem price (c : Code) (i : Ix) (v k : Nat) (addr : nat i=key v k) (kl : k≤6) :
    (read (rows c) i).toNat =
      min 400000000 (cash c v k).pay * 8 + min 7 (cash c v k).zeros := by
  change ((rows c)[nat i]'i.property).toNat = _
  simp only [rows,Vector.getElem_ofFn,addr,UInt32.toNat_ofNat']
  have e : key v k/7=v ∧ key v k%7=k := by unfold key;omega
  rw [e.1,e.2]
  omega


theorem rise (c : Code) (U M : UInt32) (eU : U.toNat=c.unit) (eM : M.toNat=c.cap)
    (uMax : U.toNat ≤ 100000000) (mMax : M.toNat ≤ 100000000) (checkOK : checked=true)
    (ns : List Unit) (f v k u used i : Nat) (j : Ix) (s : Mask) (z x : UInt32)
    (le : ns.length ≤ f+1) (lo : 1≤i) (ik : i≤k) (hi : k≤6) (addr : nat j=key v k)
    (cv : Sprint.covered c u used) (sub : within s u) (before : z.toNat≤1)
    (marked : 0 < z.toNat → used.testBit 720 = true)
    (xMax : x.toNat ≤ 100000000)
    (ok : pass U M board (rows c) ns j s z x)
    (live : Slab.live c used x.toNat (mk c v i)) :
    Passed c f used x.toNat (mk c v i) := by
  induction ns generalizing f v k u used i j s z x with
  | nil => cases ok
  | cons a ns ih =>
    simp only [List.length_cons] at le
    have src := live
    simp only [Slab.live,rowInfo] at src
    have data := priceInfo c v i
    have high : U.toNat < x.toNat+(cash c v k).pay := by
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
      simp only [Passed,rowInfo,←data.2.1,←data.1]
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
        apply sizes_ok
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


theorem valid (c : Code) (ok : verify c=true) :
    ((List.range 5040).all fun v => Fast.scan (raised c) 0 720 v 0 0 0)=true := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ck,bd,maxu⟩,roots⟩ := ok
  apply List.all_eq_true.mpr
  intro v hv
  have eu : c.unit.toUInt32.toNat=c.unit := by
    change (UInt32.ofNat c.unit).toNat=c.unit
    rw [UInt32.toNat_ofNat'];omega
  have em : c.cap.toUInt32.toNat=c.cap := by
    change (UInt32.ofNat c.cap).toNat=c.cap
    rw [UInt32.toNat_ofNat'];omega
  have keyValid := (check ck v 6 (List.mem_range.mp hv) (by omega)).1
  simp only [Ridge.search,Bool.not_eq_true'] at roots
  have first := (each _ _ _ _ _ _ _ roots).2 (ix (key v 6)) (List.mem_map.mpr ⟨v,hv,rfl⟩)
  apply sizes_ok
  intro k lo hi live
  exact rise c _ _ eu em (by omega) (by omega) ck Ridge.limit 719 v 6 0 0 k _ _ 0 0
    (by rw [Ridge.limit,List.length_replicate];omega) lo hi (by omega) keyValid (by simp [Sprint.covered])
    (by intro j hj; rw [get_eq,Vector.getElem_replicate] at hj;cases hj) (by decide) (by simp) (by decide) first live
end Seven.PositiveBridge.High.Floor
