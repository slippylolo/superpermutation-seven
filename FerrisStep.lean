import Ferris
import SevenPlus.SprintSound
import SevenPlus.RowInfo
namespace Seven.PositiveBridge.Ferris
open Slab Sprint WholeGate

def rate (c : Code) (f d : Nat) (i : Nat) := max (c.p i) f - d

theorem bill (c : Code) (floor drop v k : Nat) :
    (cost c floor drop v k).pay = (Fast.reference Index.cls (rate c floor drop) v k).pay ∧
    (cost c floor drop v k).zeros = (costs c v k).zeros ∧ (cost c floor drop v k).zeros ≤ k := by
  induction k generalizing v with
  | zero => exact ⟨rfl,rfl,by simp [cost]⟩
  | succ k ih =>
    have b := ih (Index.turn v)
    simp only [cost,costs,Fast.reference,rate,Quick.klass_eq]
    cases e : c.p (Index.cls v) == 0 <;> simp [e] at * <;> omega

theorem affordable (c : Code) (f d v i k : Nat) (le : i≤k) :
    (cost c f d v i).pay ≤ (cost c f d v k).pay := by
  rw [(bill c f d v i).1,(bill c f d v k).1]
  exact Dense.Encoding.monotone _ _ _ _ _ le

theorem there (v j : Nat) (small : j < 5) : Index.next v j ∈ starts v := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases this with e|e|e|e|e <;> simp [starts,Quick.targets_eq,Quick.five,e]

theorem home (u v : Nat) : back (key v 0) (address u v) = true := by
  have := limit_high u v 6
  unfold back address key
  simp only [Bool.and_eq_true,decide_eq_true_eq];omega

def fare (a : Search) (n : Nat) := if n < 28 then a.early else a.unit

theorem proceed (a : Search) (c : Code) (f d first fuel n v u z g j k next : Nat)
    (gridOK : a.pay = grid (entry c f d))
    (checked : walk a (key first 0) fuel n (key v k) (pack u) z g = true)
    (lo : 1 ≤ j) (le : j ≤ k) (hi : k ≤ 6)
    (live : fare a n < g+(cost c f d v j).pay)
    (sm : z+(cost c f d v j).zeros ≤ 1)
    (fresh : u &&& (raw v j).mask = 0)
    (edge : next ∈ starts (raw v j).last) :
    let s := pack (u ||| (raw v j).mask)
    (28 ≤ n+1 → next=first → a.final s (n+1) = true) ∧
    (n+1 < 118 → ∃ m, walk a (key first 0) m (n+1) (address (raw v j).mask next)
      s (z+(cost c f d v j).zeros) (g+(cost c f d v j).pay-fare a n) = true) := by
  induction fuel generalizing k with
  | zero => cases checked
  | succ fuel ih =>
    have high := affordable c f d v j k le
    have nz := (bill c f d v k).2.2
    have test : (decide (g+(cost c f d v k).pay ≤ fare a n) || (cost c f d v k).zeros == 7) = false := by
      simp;omega
    rw [walk,gridOK] at checked
    split at checked
    next w =>
      have r := read_key (entry c f d) v k hi w
      rw [entry,ite_eq_right (show k ≠ 0 by omega)] at r
      unfold fare at test
      simp only [r,test,Bool.false_eq_true,↓reduceIte] at checked
      split at checked
      next h =>
        have box : graph[key v k] = node v k := read_key _ _ _ hi h
        simp only [box,Bool.and_eq_true] at checked
        by_cases top : j=k
        · subst k
          have hit := checked.1
          simp only [node,original_eq,Slab.overlap_false fresh,Bool.false_eq_true,
            ite_false,ite_eq_right (Nat.not_lt.mpr sm),Slab.join_ok,Bool.and_eq_true,Bool.or_eq_true] at hit
          simp only [starts,List.mem_cons,List.mem_nil_iff,or_false] at edge
          constructor
          · intro large close
            have early := hit.1
            have eq := home (raw v j).mask first
            rcases edge with e|e|e|e|e <;>
              simp only [returns,←e,close,eq,Bool.or_true,Bool.true_or,Bool.not_true,
                Bool.false_eq_true,decide_eq_true_eq,show ¬ n+1 < 28 by omega,or_false,false_or] at early <;> exact early
          · intro room
            refine ⟨fuel,?_⟩
            have more := hit.2
            simp only [beq_iff_eq,show n+1 ≠ 118 by omega,false_or] at more
            rcases edge with e|e|e|e|e <;> rw [e]
            · exact more.1.1.1.1
            · exact more.1.1.1.2
            · exact more.1.1.2
            · exact more.1.2
            · exact more.2
        · have eq : key v k - 1 = key v (k-1) := by unfold key;omega
          rw [eq] at checked
          exact ih _ checked.2 (by omega) (by omega)
      next => cases checked
    next => cases checked
end Seven.PositiveBridge.Ferris

namespace Seven.PositiveBridge.Ferris.FastSweep
open Sprint Slab Ridge
set_option maxHeartbeats 1000000
def test (g : Vector Edge 35280) (p : Ridge.Grid) (first : Nat) (u v : UInt32) :
    List Unit → Ix → Mask → UInt32 → UInt32 → UInt32 → Prop
  | [],_,_,_,_,_ => False
  | _::ns,i,s,d,z,x =>
    let r := read p i
    let t := read g i
    let w := z+r%8
    let q := x+r/8-u
    let e := d+1
    (x+r/8≤u || r==7)=false → get s t.j0 = false →
      test g p first u v ns t.prev s d z x ∧
      (w ≤ 1 → meet s t = false →
        (q>100000000 || (e≥28 && returnsFast first t))=false ∧
        ((e==118)=false → ∀ j ∈ kids t, test g p first (if e<28 then u else v) v ns j (change s t true) e w q))
theorem out (first : Nat) (u v : UInt32) (g : Vector Edge 35280) (p : Ridge.Grid)
    (ns : List Unit) (i : Ix) (s : Mask) (d z x : UInt32)
    (h : (fly g p first u v ns i s d z x)[721] = false) :
    s[721]=false ∧ fly g p first u v ns i s d z x = s ∧ test g p first u v ns i s d z x := by
  induction ns generalizing i s d z x u with
  | nil => simp [fly] at h
  | cons a ns ih =>
    rw [fly] at h ⊢
    rw [test]
    dsimp only at h ⊢
    split at h <;> rename_i price
    · rw [ite_eq_left price]; exact ⟨h,rfl,fun e => by grind⟩
    rw [ite_eq_right price]
    split at h <;> rename_i start
    · rw [ite_eq_left start];exact ⟨h,rfl,fun _ e => by rw [start] at e; cases e⟩
    rw [ite_eq_right start]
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
    · simp at flag
    rw [ite_eq_right excess] at rest ⊢
    split at flag <;> rename_i top
    · rw [ite_eq_left top] at rest ⊢
      have un := undo _ _ (Bool.eq_false_iff.mpr overlap)
      rw [un] at flag rest ⊢
      exact ⟨flag,rfl,fun _ _ => ⟨rest,fun _ _ => ⟨Bool.eq_false_iff.mpr excess,fun e=>by rw [top] at e;cases e⟩⟩⟩
    rw [ite_eq_right top] at rest ⊢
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
    refine ⟨f,rfl,fun _ _ => ⟨rest,fun _ _ => ⟨Bool.eq_false_iff.mpr excess,?_⟩⟩⟩
    intro _ j hj
    simp only [kids,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with e|e|e|e|e <;> subst j <;> assumption
end Seven.PositiveBridge.Ferris.FastSweep

namespace Seven.PositiveBridge.Ferris.FastSweep
open Sprint Slab Ridge WholeGate
set_option maxHeartbeats 900000

def fast (a : Search) (first depth v mask z gas : Nat) : Prop :=
  Ridge.checked=true ∧ a.early ≤ 100000000 ∧ a.unit ≤ 100000000 ∧
  depth < 118 ∧ gas ≤ 100000000 ∧ z ≤ 1 ∧
  ∃ i ns s, nat i=v ∧ within s mask ∧ test board (priceGrid a) first
    (fare a depth).toUInt32 a.unit.toUInt32 ns i s depth.toUInt32 z.toUInt32 gas.toUInt32

def Permit (a : Search) (first fuel depth v mask z gas : Nat) :=
  walk a first fuel depth v (pack mask) z gas = true ∨ fast a first depth v mask z gas

private theorem getPrice (a : Search) (i : Ix) :
    read (priceGrid a) i = zipCharge (a.pay[nat i]?.getD ⟨0,7⟩) := by
  change (priceGrid a)[nat i]'i.property = _
  simp only [priceGrid,Vector.getElem_ofFn]

private theorem price (a : Search) (c : Code) (f d : Nat) (pay : a.pay=grid (entry c f d))
    (i : Ix) (v k : Nat) (addr : nat i=key v k) (kl : 1≤k) (kh:k≤6) :
    (read (priceGrid a) i).toNat =
      min 400000000 (cost c f d v k).pay * 8 + min 7 (cost c f d v k).zeros := by
  have small : key v k < (grid (entry c f d)).size := by
    have h := i.property
    simp only [grid,Array.size_ofFn,←addr];exact h
  rw [getPrice,addr,pay]
  rw [Array.getElem?_eq_getElem small,
    Option.getD_some, read_key _ _ _ kh small, entry, ite_eq_right (show k ≠ 0 by omega),
    zipCharge,UInt32.toNat_ofNat']
  omega

private theorem getsBack (first : Nat) (t : Edge) (i : Ix)
    (mem : i∈kids t) (ok : back first (nat i)=true) : returnsFast first t=true := by
  simp only [nat,UInt16.toNat_toUSize] at ok
  simp only [kids,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with e|e|e|e|e <;> subst i <;> simp [returnsFast,ok]

private theorem small32 (n:Nat) (h:n≤100000000) : n.toUInt32.toNat=n := by
  simp only [UInt32.toNat_ofNat']
  omega

theorem fastStep (a : Search) (c : Code) (f d first n v u z g j k next : Nat)
    (gridOK : a.pay = grid (entry c f d))
    (checked : fast a (key first 0) n (key v k) u z g)
    (lo : 1 ≤ j) (le : j ≤ k) (hi : k ≤ 6)
    (live : fare a n < g+(cost c f d v j).pay)
    (sm : z+(cost c f d v j).zeros ≤ 1)
    (fresh : u &&& (raw v j).mask = 0)
    (edge : next ∈ starts (raw v j).last) :
    (28 ≤ n+1 → next=first → False) ∧
    (n+1 < 118 → fast a (key first 0) (n+1) (address (raw v j).mask next)
      (u ||| (raw v j).mask) (z+(cost c f d v j).zeros) (g+(cost c f d v j).pay-fare a n)) := by
  obtain ⟨ck,ae,au,nd,gm,zm,i,ns,s,hx,sub,ok⟩ := checked
  have fm : fare a n ≤ 100000000 := by unfold fare;split <;> omega
  have gc := small32 g gm
  have fc := small32 _ fm
  have zc := small32 z (by omega)
  induction ns generalizing i k with
  | nil => cases ok
  | cons h ns ih =>
    have vl : v<5040 := by have := i.property;unfold nat key at hx;omega
    obtain ⟨hi',geom⟩ := Ridge.check ck v k vl hi
    rw [Ridge.inject _ _ (hi'.trans hx.symm)] at geom
    obtain ⟨prev,list,spots,head⟩ := geom (by omega)
    have no := Ridge.avoid sub fresh (head j lo le)
    have hP := price a c f d gridOK i v k hx (by omega) hi
    have mono := affordable c f d v j k le
    obtain ⟨big,zero,fee⟩ := Ridge.amount (fare a n).toUInt32 100000000
      _ g.toUInt32 z.toUInt32 _ _ (by omega) (by omega) (by decide) hP (by omega)
    have ne : read (priceGrid a) i ≠ 7 := by
      have t := (bill c f d v k).2.2
      intro bad
      rw [bad] at hP
      change 7 = _ at hP
      omega
    obtain ⟨rest,more⟩ := ok (by simp [ne,UInt32.not_le.mpr big]) no
    by_cases use : j=k
    · subst k
      obtain ⟨tiny,zeq⟩ := zero (by omega)
      obtain ⟨clear,newSub⟩ := Ridge.handle sub fresh spots
      obtain ⟨bound,go⟩ := more tiny clear
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at bound
      have qle := UInt32.not_lt.mp bound.1
      have qeq := fee qle
      have ex : address (raw v j).mask next ∈ (starts (raw v j).last).map (address (raw v j).mask) := List.mem_map.mpr ⟨next,edge,rfl⟩
      rw [←list] at ex
      obtain ⟨dst,mem,eq⟩ := List.mem_map.mp ex
      have ee : (n.toUInt32+1).toNat=n+1 := by
        rw [UInt32.toNat_add,small32 n (by omega)];change (n+1)%4294967296=_;omega
      constructor
      · intro top root
        have high : n.toUInt32+1 ≥ 28 := UInt32.le_iff_toNat_le.mpr (by rw [ee];exact top)
        have g0 := getsBack (key first 0) _ _ mem (by rw [eq,root];exact home _ _)
        simp [high,g0] at bound
      intro room
      have test0 : (n.toUInt32+1==118)=false := by
        apply beq_eq_false_iff_ne.mpr
        intro eq0
        rw [eq0] at ee
        change 118=_ at ee
        omega
      have gasMax : g+(cost c f d v j).pay-fare a n ≤ 100000000 := by
        have h1 := UInt32.le_iff_toNat_le.mp qle
        change _ ≤ 100000000 at h1
        omega
      refine ⟨ck,ae,au,room,gasMax,sm,dst,ns,_,eq,newSub,?_⟩
      have child := go test0 dst mem
      have e1 : n.toUInt32+1 = (n+1).toUInt32 :=
        UInt32.toNat_inj.mp (by rw [ee,small32 _ (by omega)])
      have e2 : z.toUInt32+ read (priceGrid a) i % 8 = (z+(cost c f d v j).zeros).toUInt32 :=
        UInt32.toNat_inj.mp (by rw [zeq,zc,small32 _ (by omega)])
      have e3 : g.toUInt32 + read (priceGrid a) i / 8 - (fare a n).toUInt32 =
          (g+(cost c f d v j).pay-fare a n).toUInt32 :=
        UInt32.toNat_inj.mp (by rw [qeq,gc,fc,small32 _ gasMax])
      have e4 : (if n.toUInt32+1<28 then (fare a n).toUInt32 else a.unit.toUInt32) =
          (fare a (n+1)).toUInt32 := by
        simp only [UInt32.lt_iff_toNat_lt,ee,show (28:UInt32).toNat=28 by decide,fare]
        by_cases h0 : n+1<28
        · simp [h0,show n<28 by omega]
        · simp [h0]
      rw [e4,e1,e2,e3] at child
      exact child
    · exact ih _ (by omega) (by omega) _ prev rest

end Seven.PositiveBridge.Ferris.FastSweep

namespace Seven.PositiveBridge.Ferris.FastSweep
open Sprint Slab Ridge WholeGate

theorem proceedFast (a : Search) (c : Code) (f d first fuel n v u z g j k next : Nat)
    (gridOK : a.pay = grid (entry c f d))
    (checked : Permit a (key first 0) fuel n (key v k) u z g)
    (lo : 1 ≤ j) (le : j ≤ k) (hi : k ≤ 6)
    (live : fare a n < g+(cost c f d v j).pay)
    (sm : z+(cost c f d v j).zeros ≤ 1)
    (fresh : u &&& (raw v j).mask = 0)
    (edge : next ∈ starts (raw v j).last) :
    (28 ≤ n+1 → next=first → a.final (pack (u ||| (raw v j).mask)) (n+1) = true) ∧
    (n+1 < 118 → ∃ m, Permit a (key first 0) m (n+1) (address (raw v j).mask next)
      (u ||| (raw v j).mask) (z+(cost c f d v j).zeros) (g+(cost c f d v j).pay-fare a n)) := by
  rcases checked with old | quick
  · obtain ⟨endOK,go⟩ := proceed a c f d first fuel n v u z g j k next gridOK old lo le hi live sm fresh edge
    refine ⟨endOK,fun h=>?_⟩
    obtain ⟨n,p⟩ := go h
    exact ⟨n,.inl p⟩
  obtain ⟨endOK,go⟩ := fastStep a c f d first n v u z g j k next gridOK quick lo le hi live sm fresh edge
  exact ⟨fun x y=>(endOK x y).elim,fun h=>⟨0,.inr (go h)⟩⟩

private theorem loop (a : Search) (ck : Ridge.checked=true) (ae : a.early ≤ 100000000)
    (au : a.unit ≤ 100000000) (is : List Ix) (s : Mask)
    (h : (is.foldl (runRoot a (priceGrid a)) s)[721]=false) :
    s[721]=false ∧ (s=Vector.replicate 722 false →
    ∀ i ∈ is, Permit a (nat i-6) 720 0 (nat i) 0 0 1) := by
  induction is generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons i is ih =>
    rw [List.foldl_cons] at h
    obtain ⟨flag,rest⟩ := ih _ h
    have clean : s[721]=false := by
      cases p : s[721]
      · rfl
      · simp only [runRoot,p,↓reduceIte] at flag
        cases flag
    refine ⟨clean,fun initial=>?_⟩
    suffices step : runRoot a (priceGrid a) s i = s ∧ Permit a (nat i-6) 720 0 (nat i) 0 0 1 by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | next
      · exact step.2
      · exact rest (step.1.trans initial) j next
    simp only [runRoot,clean,Bool.false_eq_true,↓reduceIte] at flag ⊢
    split at flag <;> rename_i fallback
    · rw [ite_eq_left fallback]
      exact ⟨initial.symm,.inl (Bool.and_eq_true_iff.mp fallback).2⟩
    rw [ite_eq_right fallback]
    obtain ⟨_,same,test⟩ := out _ _ _ _ _ _ _ _ _ _ _ flag
    refine ⟨same,.inr ⟨ck,ae,au,by decide,by decide,by decide,i,_,s,rfl,?_,test⟩⟩
    intro j hj
    rw [Ridge.get_eq,initial] at hj
    simp at hj

theorem start (a : Search) (good : quick a = true) (v : Nat) (small : v<5040) :
    Permit a (key v 0) 720 0 (key v 6) 0 0 1 := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at good
  obtain ⟨⟨ck,ae,au⟩,test⟩ := good
  have all := (loop a ck ae au _ _ test).2 rfl
  have yes := all (ix (key v 6)) (List.mem_map.mpr ⟨v,List.mem_range.mpr small,rfl⟩)
  rw [(Ridge.check ck v 6 small (by decide)).1, show key v 6-6 = key v 0 by unfold key;omega] at yes
  exact yes
end Seven.PositiveBridge.Ferris.FastSweep

namespace Seven.PositiveBridge.Ferris.FastSweep
open Ridge Sprint WholeGate
theorem add_head (c : Code) (f d : Nat) (j : Spot) (js : List Spot) (a : UInt32) :
    add (prices c f d) (j::js) a = add (prices c f d) js (a+encTilt c f d (idx j)) := by
  change add (prices c f d) js (a+(prices c f d)[idx j]'j.property) = _
  simp only [prices,Vector.getElem_ofFn]

theorem sumPay (c : Code) (f d : Nat) (sf:f≤50000000) (sm : small=true) (sa : safe c=true)
    (v k : Nat) (h : v < 5040) (a : UInt32) :
    let y := cost c f d v k
    y.pay ≤ 50000000*k ∧ y.zeros ≤ k ∧
    (Seven.Ridge.add (prices c f d) (fill v k) a).toNat=(a.toNat+8*y.pay+y.zeros)%4294967296 := by
  simp only [small,safe,List.all_eq_true,List.mem_range,decide_eq_true_eq] at sm sa
  induction k generalizing v a with
  | zero =>
    have := a.toNat_lt
    simp only [cost,fill,add];omega
  | succ k ih =>
    have lt := sm v h
    have bd := sa _ lt
    have ok := makeSpot_ok _ lt
    have next : Index.turn v < 5040 := by unfold Index.turn;omega
    have z : (c.p (Quick.klass v) == 0).toNat ≤ 1 := by cases (c.p (Quick.klass v) == 0) <;> decide
    have hh := ih (Index.turn v) next (a+encTilt c f d (Quick.klass v))
    simp only [cost,fill,add_head,ok]
    generalize Quick.klass v = i at z bd hh ⊢
    have val : (encTilt c f d i).toNat = 8*(max (c.p i) f - d)+(c.p i==0).toNat := by
      change (UInt32.ofNat _).toNat=_
      rw [UInt32.toNat_ofNat'];omega
    dsimp only at hh
    rw [UInt32.toNat_add,val] at hh
    omega

theorem sameGrid (c : Code) (f d : Nat) (sf:f≤50000000) (sm:small=true) (sa:safe c=true)
    (a : Search) (eq:a.pay=grid (entry c f d)) :
    fused c f d = priceGrid a := by
  apply Vector.ext
  intro i hi
  simp only [fused,priceGrid,cache,Vector.getElem_map,Vector.getElem_ofFn]
  have h : i < (grid (entry c f d)).size := by simp only [grid,Array.size_ofFn];exact hi
  have read : (grid (entry c f d))[i] = entry c f d (i/7) (i%7) := by simp only [grid,Array.getElem_ofFn]
  rw [eq,Array.getElem?_eq_getElem h,Option.getD_some,read]
  have bound := sumPay c f d sf sm sa (i/7) (i%7) (by omega) 0
  unfold entry
  by_cases blank : i%7=0
  · simp [blank,fill,zipCharge]
  have no : (fill (i/7) (i%7)).isEmpty=false := by
    generalize i%7=k at blank ⊢
    cases k <;> simp_all [fill]
  simp only [blank,no,Bool.false_eq_true,↓reduceIte]
  apply UInt32.toNat_inj.mp
  rw [zipCharge,UInt32.toNat_ofNat']
  dsimp only at bound
  rw [show (0:UInt32).toNat=0 by decide] at bound
  omega

theorem implication (c : Code) (h : checkCard c own w f d=true) :
    verifyFast c own w f d=true := by
  unfold checkCard at h
  dsimp only at h
  obtain ⟨ck,t⟩ := Bool.and_eq_true_iff.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ck
  have key := sameGrid c f (4*d) ck.2 ck.1.1 ck.1.2 (setup c own w f d) (by simp only [setup])
  rw [key] at t
  exact t
end Seven.PositiveBridge.Ferris.FastSweep
