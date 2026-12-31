import SevenPlus.SprintSound
import SlabCross
import CrossWalk
import SevenPlus.SlabProof

namespace Seven.PositiveBridge.SlabCross
private theorem fetch (t : Fast.Table) :
    grab (Sole.grid 7 (cell t)) t = cell t :=
  Sole.read_eq 7 _

theorem covers (t : Fast.Table) (p : Offer) (h : Nat) :
    ∀ n k v m s low acc, h ≤ n+1 →
    scan (Sole.grid 7 (cell t)) t p h k v (Slab.pack m) s low acc = true →
    Walk.widths t p (Walk.walk t p n) v m s low acc k = true := by
  induction h with
  | zero => simp [scan]
  | succ h ih =>
    intro n k v m s low acc cap ok
    cases k with
    | zero => rfl
    | succ k =>
      rw [scan,fetch] at ok
      simp only [cell,←Int.add_sub_assoc] at ok
      rw [Walk.widths]
      by_cases drop : s+(t.get v (k+1)).pay ≤ (t.unit:Int)
      · simp [drop]
      rw [ite_eq_right drop]
      have live : ¬ s+(t.get v (k+1)).pay-(t.unit:Int) ≤ 0 := by omega
      rw [ite_eq_right live,Bool.and_eq_true] at ok
      refine Bool.and_eq_true_iff.mpr ⟨?_,ih _ _ _ _ _ _ _ (by omega) ok.2⟩
      have a := ok.1
      unfold Walk.step
      dsimp only
      split <;> rename_i bad
      · rfl
      have maskClear : m &&& (t.get v (k+1)).mask = 0 := by
        by_cases e : m &&& (t.get v (k+1)).mask = 0
        · exact e
        · simp [e] at bad
      rw [Slab.overlap_false maskClear,Slab.join_ok] at a
      rw [maskClear] at bad
      change ¬ (!(t.get v (k+1)).distinct || false) = true at bad
      rw [ite_eq_right bad] at a
      split <;> rename_i hit
      · rw [ite_eq_left hit] at a
        exact a
      rw [ite_eq_right hit] at a
      have go (z : Nat) (mask : Nat) (val floor : Int) (rows : Walk.Path)
          (sub : scan (Sole.grid 7 (cell t)) t p h 6 z (Slab.pack mask) val floor rows = true) :
          Walk.walk t p n z mask val floor rows = true := by
        cases n with
        | zero =>
          have e : h = 0 := by omega
          simp [e,scan] at sub
        | succ n => exact ih _ _ _ _ _ _ _ (by omega) sub
      simp only [Fast.all5,Bool.and_eq_true] at a ⊢
      exact ⟨⟨⟨⟨go _ _ _ _ _ a.1.1.1.1,go _ _ _ _ _ a.1.1.1.2⟩,go _ _ _ _ _ a.1.1.2⟩,
        go _ _ _ _ _ a.1.2⟩,go _ _ _ _ _ a.2⟩

theorem previous_ok (ok : previous t p ids = true) : ids.all (Walk.checkAt t p 721) = true := by
  apply List.all_eq_true.mpr
  intro i m
  exact covers t p 721 720 6 i 0 0 0 [] (by decide) (List.all_eq_true.mp ok _ m)
end Seven.PositiveBridge.SlabCross

namespace Seven.PositiveBridge.SlabCross.Compact
open Ridge
set_option maxHeartbeats 1000000
def test (g : Vector Edge 35280) (p : Ridge.Grid) (offer : Offer) (u : UInt32) :
    List Unit → Ix → Mask → UInt32 → UInt32 → UInt32 → List Fast.Row → Prop
  | [],_,_,_,_,_,_ => False
  | _::ns,i,s,x,l,z,acc =>
    let r := read p i
    let t := read g i
    let w := z+r%8
    let q := x+r/8-u
    let rows := read seq i :: acc
    x+r/8 > u → get s t.j0 = false →
      test g p offer u ns t.prev s x l z acc ∧
      (w ≤ 1 → meet s t = false →
        if q>u then ((!acc.isEmpty && q > u+l) || offer rows.reverse)=true
        else ∀ j ∈ kids t, test g p offer u ns j (change s t true) q (if acc.isEmpty then q else min q l) w rows)
theorem out (u : UInt32) (offer : Offer) (g : Vector Edge 35280) (p : Ridge.Grid)
    (ns : List Unit) (i : Ix) (s : Mask) (x l z : UInt32) (acc : List Fast.Row)
    (h : (trail g p offer u ns i s x l z acc)[721] = false) :
    s[721]=false ∧ trail g p offer u ns i s x l z acc = s ∧ test g p offer u ns i s x l z acc := by
  induction ns generalizing i s x l z acc with
  | nil => simp [trail] at h
  | cons a ns ih =>
    rw [trail] at h ⊢
    rw [test]
    dsimp only at h ⊢
    split at h <;> rename_i price
    · rw [ite_eq_left price]; exact ⟨h,rfl,fun e => by grind⟩
    rw [ite_eq_right price]
    split at h <;> rename_i first
    · rw [ite_eq_left first];exact ⟨h,rfl,fun _ e => by rw [first] at e; cases e⟩
    rw [ite_eq_right first]
    obtain ⟨flag,eq,rest⟩ := ih _ _ _ _ _ _ h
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
    · rw [ite_eq_left excess] at rest ⊢
      split at flag <;> rename_i accepted
      · rw [ite_eq_left accepted] at rest ⊢
        exact ⟨flag,rfl,fun _ _ => ⟨rest,fun _ _ => by rw [ite_eq_left excess];exact accepted⟩⟩
      · simp at flag
    rw [ite_eq_right excess] at rest ⊢
    rw [safeMark] at flag
    obtain ⟨fd,ee,pe⟩ := ih _ _ _ _ _ _ flag
    obtain ⟨fc,ed,pd⟩ := ih _ _ _ _ _ _ fd
    obtain ⟨fb,ec,pc⟩ := ih _ _ _ _ _ _ fc
    obtain ⟨fa,eb,pb⟩ := ih _ _ _ _ _ _ fb
    obtain ⟨f,ea,pa⟩ := ih _ _ _ _ _ _ fa
    rw [safeMark] at f
    have un := undo _ _ (Bool.eq_false_iff.mpr overlap)
    rw [ee,ed,ec,eb,ea,un] at rest ⊢
    rw [ed,ec,eb,ea] at pe
    rw [ec,eb,ea] at pd
    rw [eb,ea] at pc
    rw [ea] at pb
    refine ⟨f,rfl,fun _ _ => ⟨rest,fun _ _ => ?_⟩⟩
    rw [ite_eq_right excess]
    intro j hj
    simp only [kids,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with e|e|e|e|e <;> subst j <;> assumption
end Seven.PositiveBridge.SlabCross.Compact

namespace Seven.PositiveBridge.SlabCross.Compact
open Ridge WholeGate Sprint
set_option maxHeartbeats 1200000

def want (c : Code) (v k used : Nat) (s : Int) :=
  let t := c.ordinary.get v k
  (c.unit:Int) < s+t.pay ∧ t.distinct=true ∧ used &&& t.mask=0

theorem pick (c : Code) (offer : Offer) (more : Walk.Search) (v k used : Nat) (s lo : Int)
    (rows : Walk.Path)
    (go : ∀ j, 1≤j → j≤k → want c v j used s →
      Walk.step c.ordinary offer more v j used s lo rows (c.ordinary.get v j) = true) :
    Walk.widths c.ordinary offer more v used s lo rows k=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Walk.widths]
    split
    · rfl
    next live =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,ih (fun j low high=>go j low (by omega))⟩
      let t := c.ordinary.get v (k+1)
      by_cases ok : t.distinct=true ∧ used &&& t.mask=0
      · exact go _ (by omega) (by omega) ⟨by change ¬ s+t.pay ≤ (c.unit:Int) at live;exact Int.lt_of_not_ge live,ok⟩
      unfold Walk.step
      rw [ite_eq_left (by
        change (!t.distinct || used &&& t.mask != 0)=true
        simp only [Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne]
        grind)]

theorem seqRow (i : Ix) (h : nat i=key v k) (le : k≤6) : read seq i = (v,k) := by
  change seq[nat i]'i.property=_
  simp only [seq,Vector.getElem_ofFn,h,key]
  congr 1 <;> omega

theorem crossAmount (c : Code) (U X L Z : UInt32) (r : UInt32)
    (mx : X.toNat ≤ 100000000) (ml : L.toNat ≤ 100000000)
    (mu : U.toNat ≤ 100000000) (v k : Nat) (hi : k≤6) (vl:v<5040)
    (sm : small=true) (sa : safe c=true)
    (pay : r.toNat=min 400000000 (costs c v k).pay*8+min 7 (costs c v k).zeros)
    (high : U.toNat < X.toNat+(costs c v k).pay)
    (one : Z.toNat+(costs c v k).zeros ≤ 1) :
    let Y := X+r/8-U
    (Z+r%8).toNat=Z.toNat+(costs c v k).zeros ∧ Z+r%8≤1 ∧
    (Y.toNat:Int)=X.toNat+(costs c v k).pay-(U.toNat:Int) ∧
    (Y>U+L ↔ (Y.toNat:Int)-L.toNat > U.toNat) := by
  dsimp only
  obtain ⟨live,zero,_⟩ := Ridge.amount U 100000000 r X Z _ _ mx mu (by decide) pay high
  obtain ⟨sm0,eq0⟩ := zero one
  have cap := (Ridge.sumPay c sm sa v k vl 0).1
  have ok := UInt32.lt_iff_toNat_lt.mp live
  have le : U≤X+r/8 := UInt32.le_iff_toNat_le.mpr (by omega)
  refine ⟨eq0,sm0,?_,?_⟩
  · simp only [UInt32.toNat_sub_of_le _ _ le,UInt32.toNat_add,UInt32.toNat_div,show (8:UInt32).toNat=8 by decide,pay]
    omega
  change U+L < X+r/8-U ↔ _
  rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_add]
  omega

end Seven.PositiveBridge.SlabCross.Compact

namespace Seven.PositiveBridge.SlabCross.Compact
open Ridge WholeGate Sprint
set_option maxHeartbeats 1600000

private theorem minCast (y l : UInt32) :
    ((min y l).toNat:Int)=min (y.toNat:Int) (l.toNat:Int) := by
  by_cases h : y≤l
  · rw [UInt32.min_def,ite_eq_left h]
    have := UInt32.le_iff_toNat_le.mp h;omega
  · rw [UInt32.min_def,ite_eq_right h]
    have := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp h);omega

theorem rise (c : Code) (offer : Offer) (U : UInt32) (eu : U.toNat=c.unit)
    (um : U.toNat≤100000000) (ck : Ridge.checked=true) (sm : small=true) (sa : safe c=true)
    (ns : List Unit) (n v k u used j : Nat) (i : Ix) (s : Mask) (x l z : UInt32) (acc : Walk.Path)
    (fuel : ns.length≤n+1) (low : 1≤j) (le:j≤k) (hi:k≤6) (addr:nat i=key v k)
    (cv : covered c u used) (sub : within s u) (before : z.toNat≤1)
    (marked : 0<z.toNat → used.testBit 720=true)
    (mx : x.toNat≤100000000) (ml : l.toNat≤100000000)
    (ok : test board (rows c) offer U ns i s x l z acc)
    (live : want c v j used x.toNat) :
    Walk.step c.ordinary offer (Walk.walk c.ordinary offer n) v j used x.toNat l.toNat acc (c.ordinary.get v j)=true := by
  induction ns generalizing n v k u used j i s x l z acc with
  | nil => cases ok
  | cons e ns ih =>
    have vl : v<5040 := by have := i.property;unfold nat key at addr;omega
    obtain ⟨eq,g⟩ := check ck v k vl hi
    rw [inject _ _ (eq.trans addr.symm)] at g
    obtain ⟨prev,list,spots,head⟩ := g (by omega)
    have data := priceInfo c v j
    have src := live
    simp only [want,←info_eq] at src
    have dis := cv.apart data.2.2.1 src.2.2
    have high : U.toNat < x.toNat+(costs c v k).pay := by
      have p := pay_mono c v j k le
      rw [data.2.1] at p
      omega
    have eqP := price c i v k addr hi
    have large := (amount U 100000000 _ x z _ _ mx um (by decide) eqP high).1
    obtain ⟨rest,more⟩ := ok large (avoid sub dis (head j low le))
    simp only [List.length_cons] at fuel
    by_cases use : j=k
    rotate_left
    · exact ih n v (k-1) u used j _ s x l z acc (by omega) low (by omega) (by omega) prev
        cv sub before marked mx ml rest live
    subst k
    let t := read board i
    let w := z+read (rows c) i % 8
    let y := x+read (rows c) i / 8-U
    let b := if acc.isEmpty then y else min y l
    obtain ⟨zs,newMark⟩ := newZeros c z.toNat used before marked v j src.2.1 src.2.2
    obtain ⟨we,ws,ye,ly⟩ := crossAmount c U x l z _ mx ml um v j hi vl sm sa eqP high zs
    change w.toNat = _ at we
    change (y.toNat:Int) = _ at ye
    change y>U+l ↔ _ at ly
    obtain ⟨clear,newSub⟩ := handle sub dis spots
    have down := more ws clear
    rw [seqRow i addr hi] at down
    let a := info c v j
    have net : (x.toNat:Int)+(a.pay:Int)-c.unit=y.toNat := by
      have h1 := data.2.1
      change _=a.pay at h1
      omega
    have richer : y>U ↔ (c.unit:Int)<y.toNat := by
      change U<y ↔ _
      rw [UInt32.lt_iff_toNat_lt,eu];omega
    unfold Walk.step
    rw [←info_eq]
    have allow : (!a.distinct || used &&& a.mask != 0)=false := by simp [a,src.2.1,src.2.2]
    change (if !a.distinct || used &&& a.mask != 0 then true else _) = true
    rw [allow,ite_eq_right (by decide)]
    dsimp only
    rw [show c.ordinary.unit=c.unit from rfl,net]
    by_cases pass : y>U
    · rw [ite_eq_left pass] at down
      rw [ite_eq_left (richer.mp pass)]
      rcases Bool.or_eq_true_iff.mp down with cut|accept
      · obtain ⟨ne,hp⟩ := Bool.and_eq_true_iff.mp cut
        have a1 := ly.mp (of_decide_eq_true hp)
        change (y.toNat:Int)-l.toNat>U.toNat at a1
        rw [eu] at a1
        rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨ne,decide_eq_true a1⟩)]
      · split <;> first | rfl | exact accept
    rw [ite_eq_right pass] at down
    rw [ite_eq_right (fun e=>pass (richer.mpr e))]
    have ym : y.toNat≤100000000 := Nat.le_trans (UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp pass)) um
    have be : (b.toNat:Int)=if acc.isEmpty then (y.toNat:Int) else min (y.toNat:Int) (l.toNat:Int) := by
      unfold b
      split
      · rfl
      · exact minCast y l
    have bm : b.toNat≤100000000 := by
      clear_value b y
      split at be <;> omega
    have go (dst : Nat) (hit : dst ∈ Slab.starts (raw v j).last) :
        Walk.walk c.ordinary offer n dst (used ||| a.mask) y.toNat b.toNat ((v,j)::acc)=true := by
      have ee : address (raw v j).mask dst ∈ (Slab.starts (raw v j).last).map (address (raw v j).mask) :=
        List.mem_map.mpr ⟨dst,hit,rfl⟩
      rw [←list] at ee
      obtain ⟨step,m,where0⟩ := List.mem_map.mp ee
      have next := down step m
      cases n with
      | zero =>
        have nil : ns=[] := List.length_eq_zero_iff.mp (by omega)
        rw [nil] at next
        cases next
      | succ n =>
        apply pick
        intro width smallWidth bigWidth wanted
        have avail := wanted.2.2
        rw [←info_eq] at avail
        have h1 := (cv.union data.2.2.1).apart (priceInfo c dst width).2.2.1 avail
        have dis0 : (raw v j).mask &&& (raw dst width).mask=0 := by
          rw [Nat.and_or_distrib_right] at h1
          exact (Nat.or_eq_zero_iff.mp h1).2
        have under := limit_low _ _ _ _ bigWidth dis0
        refine ih n dst _ _ _ width step _ y b w _ (by omega) smallWidth under
          (limit_high _ _ _) where0 (cv.union data.2.2.1) newSub (by omega) ?_ ym bm next wanted
        rw [we]
        exact newMark
    rw [←be]
    simp only [Fast.all5,Bool.and_eq_true]
    have move (l : Nat) (hl:l<5) : c.ordinary.next (info c v j).last l ∈ Slab.starts (raw v j).last := by
      rw [data.1]
      change Index.next _ _ ∈ _
      simp only [Slab.starts,Quick.targets_eq,Quick.five,List.mem_cons,List.mem_nil_iff,or_false]
      have : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp
    exact ⟨⟨⟨⟨go _ (move 0 (by decide)),go _ (move 1 (by decide))⟩,
      go _ (move 2 (by decide))⟩,go _ (move 3 (by decide))⟩,go _ (move 4 (by decide))⟩
end Seven.PositiveBridge.SlabCross.Compact

namespace Seven.PositiveBridge.SlabCross.Compact
open Ridge WholeGate Sprint

theorem startOK (c : Code) (ok : starts c offer vs=true) :
    vs.all (Walk.checkAt c.ordinary offer 721) = true := by
  unfold starts at ok
  dsimp only at ok
  apply List.all_eq_true.mpr
  intro v hit
  have yes := List.all_eq_true.mp ok v hit
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at yes
  obtain ⟨⟨⟨⟨⟨ck,um⟩,sm⟩,sa⟩,vl⟩,hh⟩ := yes
  have eq0 := (Ridge.check ck v 6 vl (by decide)).1
  obtain ⟨_,_,test⟩ := out _ _ _ _ _ _ _ _ _ _ _ hh
  have eu : c.unit.toUInt32.toNat=c.unit := by
    simp only [UInt32.toNat_ofNat'];omega
  apply pick
  intro j lo hi live
  refine rise c offer _ eu (by omega) ck sm sa horizon 720 v 6 0 0 j _ _ 0 0 0 []
    (by unfold horizon;rw [List.length_replicate];omega) lo hi (by decide) eq0 (by simp [covered]) ?_ (by decide) ?_
    (by decide) (by decide) test live
  · intro l hx
    rw [get_eq] at hx
    simp at hx
  · simp
end Seven.PositiveBridge.SlabCross.Compact

namespace Seven.PositiveBridge.SlabCross
theorem starts_ok (ok : starts c p ids = true) : ids.all (Walk.checkAt c.ordinary p 721) = true :=
  Compact.startOK c ok
end Seven.PositiveBridge.SlabCross
