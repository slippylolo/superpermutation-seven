import ThirdProof
import ThirdRun
import NarrowRun
import TinyDone
import PositiveCount
import StartRun
import SlackBalance
import Check26
import Check27
import Check28
import Check35
import PairCosts
import HitBill
import FluxGate
import FluxPrice

section

namespace Seven.PositiveBridge.High
open Cuts

theorem thirdBound (h : Candidate q) (mem : j∈q.ws) (pos : 0 < gain j)
    (lo : 22 ≤ cycleCost j) (hi : cycleCost j ≤ 136) :
    3*(gain j+6) ≤ cycleCost j-1 := thirdSound thirdPass h mem pos lo hi

def ThirdTests := ∀ xs, Survives stems xs → 32 ≤ xs.length → 16*xs.length < 3*size xs

theorem finishFromThird (no : ThirdTests) : DenseTests := by
  intro q h j mem pos lo hi d _ _ rs y o
  have start := (necessary h mem pos lo hi d o).2.2.2
  have c := o.cost
  have large := narrowSound narrowPass h mem pos lo hi d o
  have fail := no _ start (by rw [pathLength];omega)
  simp only [pathLength,pathSize,o.mass] at fail
  have cap := thirdBound h mem pos lo hi
  unfold gain mass at cap
  omega

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge

theorem positiveRange (q : Config) (h : Candidate q) (mem : j∈q.ws) (pos : 0 < Cuts.gain j) :
    High.InRange j :=
  High.rangeOfChecks High.startPass tinyVerified High.narrowPass High.thirdPass q h mem pos

theorem atMostTwo (q : Config) (h : Candidate q) : High.positives q.ws ≤ 2 :=
  High.countBound q (by rw [h.2.2.1];omega) (fun _ m p => positiveRange q h m p)

theorem finishFromRanges (dense : High.ThirdTests) (sparse : SparseTests) :
    Reflection.NoPositive := noPositiveOnLarger (High.finishFromThird dense) sparse

end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge.High.Elastic
open Cuts
set_option maxRecDepth 32768 in
private theorem cover : present pairs26 24 26 := by decide +kernel

theorem floor27 (h : Candidate q) (mem : j∈q.ws) (pos : 0<gain j) :
    27≤Early.slack j := by
  have s:=positiveRange q h mem pos
  have le:= improve ok26 h mem pos s (by decide) cover (slackMinimum s).1
  omega
end Seven.PositiveBridge.High.Elastic

end

section

namespace Seven.PositiveBridge.High.Elastic
open Cuts
set_option maxRecDepth 32768 in
private theorem cover27 : present pairs27 27 27 := by decide +kernel
set_option maxRecDepth 32768 in
private theorem cover28 : present pairs28 28 28 := by decide +kernel

theorem floor29 (h : Candidate q) (mem : j∈q.ws) (pos : 0<gain j) :
    29≤Early.slack j := by
  have s := positiveRange q h mem pos
  have b := improve ok27 h mem pos s (by decide) cover27 (floor27 h mem pos)
  have c := improve ok28 h mem pos s (by decide) cover28 (by omega)
  omega

theorem reserve (h : Candidate q) :
    29*(positives q.ws:Int) + total Early.slack (passive q.ws) ≤ 72 :=
  totalBound q (by rw [h.2.2.1];omega) (fun _ m p=>floor29 h m p)

theorem twoCost (h : Candidate q) (two : positives q.ws=2) :
    total cycleCost (passive q.ws) ≤ 14 := by
  have := reserve h
  have := passiveCost q.ws
  omega
end Seven.PositiveBridge.High.Elastic

end

section

namespace Seven.PositiveBridge.High.Elastic
open Cuts

def top (c : Nat) := min (thirdTop c) ((c-29)/2)
def profiles := ((List.range 101).map fun i => top (36+i)+1-bottom (36+i)).sum

set_option maxRecDepth 32768 in
theorem count : profiles = 670 := by decide +kernel

theorem narrowed (h : Candidate q) (mem : j∈q.ws) (pos : 0<gain j)
    (d : Early.deficit j≤24) :
    36≤cycleCost j ∧ cycleCost j≤136 ∧
      bottom (cycleCost j).toNat ≤ (gain j).toNat ∧ (gain j).toNat ≤ top (cycleCost j).toNat := by
  have s := positiveRange q h mem pos
  have bound := floor29 h mem pos
  have test := avoids ok35 h mem pos s d
  obtain ⟨_,hi,_,_,more⟩ := s
  obtain ⟨low,min,max,_⟩ := more d
  unfold Early.slack at bound
  unfold Early.deficit at d
  refine ⟨?_,hi,min,Nat.le_min.mpr ⟨max,by omega⟩⟩
  by_cases k : 36≤cycleCost j
  · exact k
  have eq : ((cycleCost j-1).toNat,(gain j+6).toNat)=(34,9) := by congr 1 <;> omega
  exact (test (by rw [eq]; exact List.Mem.head _)).elim

end Seven.PositiveBridge.High.Elastic

end

section

namespace Seven.PositiveBridge.High.Flux
open ClassTree Cuts Elastic

def Sharp (q : Config) := ∀ j∈q.ws, 0<gain j → 29≤Early.slack j ∧ 75≤debt j

theorem levels (h : Sharp q) (m : j∈q.ws) (p : 0<gain j) :
    29≤bill 1 2 j ∧ 75≤bill 3 8 j ∧ 52≤bill 2 5 j ∧ 81≤bill 3 7 j := by
  obtain ⟨a,b⟩:=h j m p
  unfold bill
  unfold Early.slack at a
  unfold debt at b
  omega

theorem pureShape (h : Candidate q) (vals : Sharp q) (two : positives q.ws=2) :
    ∀ j ∈ Elastic.passive q.ws, cycleCost j=1 ∧ j.length=6 := by
  have f:=factor q.ws (fun _ m p=>(vals _ m p).2)
  have tot:=wholeDebt q (by rw [h.2.2.1];omega)
  have budget : total debt (Elastic.passive q.ws)≤24 := by omega
  intro j m
  obtain ⟨mem,zero⟩:=List.mem_filter.mp m
  have ng:=of_decide_eq_true zero
  obtain ⟨sp,len⟩:=Micro.treeCycles q.tree j mem
  have z:=pureSize j sp len
  by_cases p:cycleCost j=1
  · exact ⟨p,z.2 p⟩
  have b:=(noMore (Elastic.passive q.ws) (by
    intro v hv
    obtain ⟨m,k⟩:=List.mem_filter.mp hv
    have := of_decide_eq_true k
    have := (Early.cycleCaps q.tree v m).1
    unfold debt
    omega)).2 j m
  change 3*cycleCost j-8*gain j ≤ total debt (Elastic.passive q.ws) at b
  have loss : Micro.loss j= -gain j := by unfold Micro.loss gain mass;omega
  obtain ⟨_,_,_,shape⟩:=SmallLoss.configClasses q (by rw [h.2.2.1];omega)
    (by rw [h.2.2.2];omega) mem p (Micro.loss j).toNat (by omega) (by unfold SmallLoss.inRange;omega)
  rcases shape with ⟨_,k,_⟩|⟨w,k,_⟩|⟨_,k,_⟩ <;>omega

def passiveCount (q : Config) := (Elastic.passive q.ws).length

private theorem purePay (w : Strings) (a b : Int) (ok : ∀ j∈w,cycleCost j=1 ∧ j.length=6) :
    total (bill a b) w = a*w.length := by
  induction w with
  | nil => simp [total]
  | cons j ws ih =>
    obtain ⟨c,n⟩:=ok j (.head _)
    rw [total_cons,ih (fun _ m=>ok _ (.tail _ m))]
    simp [bill,gain,mass,c,n,Int.mul_add,Int.add_comm]

structure Credit (k a : Nat) (j : List V) : Prop where
  slack : cycleCost j-2*gain j + a + 6*k ≤ 49
  eighth : 3*cycleCost j-8*gain j + 3*a ≤ 99
  fifth : 2*cycleCost j-5*gain j + 2*a + 4*k ≤ 74
  seventh : 3*cycleCost j-7*gain j + 3*a + 12*k ≤ 123

theorem credit (cfg : Candidate q) (h : Sharp q) (two : positives q.ws=2)
    (cut : Partition q.p ks) (m : j∈q.ws) (p : 0<gain j) : Credit ks.length (passiveCount q) j := by
  have b:=wholeBills q (by rw [cfg.2.2.1];omega) cut
  have o:=pureShape cfg h two
  have f := complement m p two (fun _ m p=>(levels h m p).1)
  have g := complement m p two (fun _ m p=>(levels h m p).2.1)
  have i := complement m p two (fun _ m p=>(levels h m p).2.2.1)
  have l := complement m p two (fun _ m p=>(levels h m p).2.2.2)
  rw [purePay _ _ _ o] at f g i l
  simp only [bill] at f g i l
  unfold passiveCount
  constructor <;> omega

theorem allowance (cfg : Candidate q) (h : Sharp q) (two : positives q.ws=2)
    (cut : Partition q.p ks) :
    ks.length≤3 ∧ passiveCount q≤8 ∧ passiveCount q+4*ks.length≤14 := by
  have b:=wholeBills q (by rw [cfg.2.2.1];omega) cut
  have o:=pureShape cfg h two
  have i:= factor q.ws (fun _ m p=>(levels h m p).2.1)
  have l:= factor q.ws (fun _ m p=>(levels h m p).2.2.2)
  rw [purePay _ _ _ o,two] at i l
  unfold passiveCount
  omega
end Seven.PositiveBridge.High.Flux

end

section

namespace Seven.PositiveBridge.High.Hits

def remaining (cs : List Plan) : List Path :=
  let blocked := Std.HashSet.ofList (cs.map Plan.lead)
  compatibleBeginnings.filter (fun p => !blocked.contains p)

theorem screened (cs : List Plan) (check : cs.all block)
    (s : Survives stems xs) (len : 32 ≤ xs.length) (cap : 3*size xs ≤ 16*xs.length) :
    xs.take 20 ∈ remaining cs := by
  apply List.mem_filter.mpr
  refine ⟨reverseStart s len,?_⟩
  have no : xs.take 20 ∉ cs.map Plan.lead := by
    intro e
    obtain ⟨c,m,f⟩ := List.mem_map.mp e
    exact notBlocked s len cap c (u:=xs.drop 20) (by simp [f]) (List.all_eq_true.mp check c m)
  simp [no]

theorem openings (cs : List Plan) (check : cs.all block)
    (s : InRange j) (d : Cuts.Early.deficit j ≤ 24) (o : Opening j rs y) :
    (pathOf (Rename.normalize y) rs).take 20 ∈ remaining cs := by
  have k := o.cost
  obtain ⟨_,_,hi,_,more⟩ := s
  obtain ⟨big,_,_,surv⟩ := more d
  apply screened cs check (surv _ _ o)
  · rw [pathLength];omega
  rw [pathLength,pathSize,o.mass]
  unfold Cuts.gain Cuts.mass at hi
  omega
end Seven.PositiveBridge.High.Hits

end

section

namespace Seven.PositiveBridge.High.Hits
def tracks (num den : Nat) (p : Path) : Bool :=
  (List.range 21).all (fun i=> decide ((5*den+num)*i ≤ den*size (p.take i)))

def rising (cs : List Plan) (num den : Nat) := (remaining cs).filter (tracks num den)

theorem risingOf (ok : cs.all block) (s : InRange j) (d : Cuts.Early.deficit j ≤ 24)
    (o : Opening j rs y) (mean : (5*den+num)*rs.length ≤ den*j.length) :
    (pathOf (Rename.normalize y) rs).take 20 ∈ rising cs num den := by
  let P := Rename.normalize y
  refine List.mem_filter.mpr ⟨openings cs ok s d o,?_⟩
  have c:=o.cost
  have n:=s.1
  have all:=fromMean _ _ o (by omega) mean
  simp only [tracks,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro i hi
  have z:=all (rs.take i) (rs.drop i) (List.take_append_drop ..).symm
  have t : ((pathOf P rs).take 20).take i = pathOf P (rs.take i) := by
    simp [pathOf,Lead.ids,List.take_take,Nat.min_eq_left (show i≤20 by omega)]
  rw [show (rs.take i).length=i by simp;omega] at z
  rw [t,pathSize]
  exact z
end Seven.PositiveBridge.High.Hits

end

section

namespace Seven.PositiveBridge.High.Flux

theorem ceiling_eq (n m : Nat) : ceiling n m=maxLength n m := by
  simp [ceiling,Sole.read,cache]

private theorem peak {xs : List Nat} (x : Nat) (mem : x∈xs) : x≤xs.foldr max 0 := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with e|e
    · subst y;exact Nat.le_max_left _ _
    exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def envelope (n m : Nat) (xs : Path) :=
  ∀ a b, xs=a++b →
    223*(n+a.length)≤42*(m+size a) ∧ n+xs.length≤ceiling (n+a.length) (m+size a)

theorem enclosed (s : Survives stems xs) (m : (xs.length,g)∈profiles)
    (e : size xs=5*xs.length+g) (lo : 223*xs.length≤42*size xs) :
    envelope 0 0 xs := by
  intro a b eq
  simp only [Nat.zero_add]
  have k:=Hits.point s eq
  have pos:=(of_decide_eq_true (Bool.and_eq_true_iff.mp s.possible).1).1
  constructor
  · have rate:=Nat.mul_le_mul_left a.length lo
    apply Nat.le_of_mul_le_mul_left (c:=xs.length) _ (by omega)
    grind
  rw [ceiling_eq]
  apply peak
  exact List.mem_map.mpr ⟨_,m,by simp [choose,←e,k]⟩

theorem sound (walked : walk plain offer fuel v b used n m limit pre = true)
    (path : journey num den xs v b n m) (cap : xs.length ≤ fuel)
    (lim : n+xs.length≤limit) (angle : envelope n m xs)
    (nd : xs.Pairwise (fun r t => claim r &&& claim t = 0))
    (avoid : ∀ t ∈ xs, used &&& claim t = 0) : offer (pre.reverse++xs) = true := by
  induction xs generalizing fuel v b used n m pre limit with
  | nil =>
    have paid : stop offer v b n m pre = true := by
      cases fuel with
      | zero => exact walked
      | succ _ => exact (Bool.and_eq_true_iff.mp walked).1
    simpa [stop,path.1,path.2.1,path.2.2.1,path.2.2.2] using paid
  | cons x xs ih =>
    obtain ⟨x,k⟩ := x
    obtain ⟨e,lo,hi,enter,_,j,hj,leave,tail⟩ := path
    subst x
    cases fuel with
    | zero => simp at cap
    | succ fuel =>
      simp only [List.length_cons] at lim cap
      have move := (Bool.and_eq_true_iff.mp walked).2
      simp only [show ¬limit≤n by omega, decide_false,Bool.false_or] at move
      have cut := List.all_eq_true.mp move (k-1) (List.mem_range.mpr (by omega))
      rw [show k-1+1=k by omega] at cut
      have rho:=angle [(v,k)] xs rfl
      simp only [size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
        List.length_nil,Nat.add_zero,Nat.zero_add] at rho
      have a : ¬ ((k=6 ∧ !b) ∨ 223*(n+1)>42*(m+k)) := by grind
      have d : reserved plain v k &&& used = 0 := by rw [Nat.and_comm];exact avoid _ (.head _)
      have z : ¬min limit (ceiling (n+1) (m+k))≤n := by omega
      simp only [advance,ite_eq_right a,ite_eq_right z,d,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at cut
      have next := Fast.all5_ok cut j hj
      have ok : ¬(k=6 ∧ !lock (plain.get v k).last j) := by grind
      simp only [ite_eq_right ok] at next
      have pair := List.pairwise_cons.mp nd
      have clear : ∀ t ∈ xs, (used ||| reserved plain v k) &&& claim t = 0 := by
        intro t mem
        change (used ||| claim (v,k)) &&& claim t = 0
        rw [Nat.and_or_distrib_right,avoid _ (.tail _ mem),pair.1 _ mem]
        rfl
      have ag : envelope (n+1) (m+k) xs := by
        intro a b e
        have h:=angle ((v,k)::a) b (by simp [e])
        simpa [size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
      have done := ih next tail (by omega) (by omega) ag pair.2 clear
      simpa [List.append_assoc] using done
end Seven.PositiveBridge.High.Flux

end

section

namespace Seven.PositiveBridge.High.Flux
open Cuts

private def exhaust := (List.range 71).all fun c =>
  (List.range 18).all fun g =>
    decide (¬(2*g+29≤c ∧ 3*g+19≤c ∧ 3*c≤74+8*g)) ||
      profiles.contains (c-1,g+6)

set_option maxRecDepth 65536 in
private theorem finite : exhaust := by decide +kernel

theorem hits (pos : 0<gain j) (small : 3*cycleCost j-8*gain j≤74)
    (a : 29≤Early.slack j) (b : 3*(gain j+6)≤cycleCost j-1) :
    ((cycleCost j-1).toNat,(gain j+6).toNat) ∈ profiles := by
  unfold Early.slack at a
  let c:=(cycleCost j).toNat
  let g:=(gain j).toNat
  have t : 2*g+29≤c ∧ 3*g+19≤c ∧ 3*c≤74+8*g := by dsimp only [c,g];omega
  have r:=List.all_eq_true.mp finite c (List.mem_range.mpr (by omega))
  have s:=List.all_eq_true.mp r g (List.mem_range.mpr (by omega))
  rw [show (cycleCost j-1).toNat=c-1 by unfold c;omega, show (gain j+6).toNat=g+6 by unfold g;omega]
  simpa [t.1,t.2.1,t.2.2] using s

theorem good {cs : List WholeGate.Code} (all : cs.all direct) : cs.all better := by
  apply List.all_eq_true.mpr
  intro c m
  have pay := List.all_eq_true.mp all c m
  simp only [direct,Bool.and_eq_true] at pay
  simp only [better,payable,Bool.and_eq_true]
  exact ⟨⟨⟨Sprint.sound c pay.1.1.1,pay.1.1.2⟩,pay.1.2⟩,pay.2⟩

theorem floor (cov : covered (keys cs)) (all : cs.all direct)
    (cfg : Candidate q) (mem : j∈q.ws) (pos : 0<gain j)
    (s : InRange j) (a : 29≤Early.slack j) : 75≤3*cycleCost j-8*gain j := by
  by_cases b : 75≤3*cycleCost j-8*gain j
  · exact b
  have entry:=hits pos (by omega) a s.2.2.1
  have d : Early.deficit j≤24 := by unfold Early.deficit Early.slack at *;omega
  have high : 13*(cycleCost j-1) ≤ 42*(gain j+6) := by
    unfold Early.slack at a
    by_cases small : gain j≤6 <;> by_cases same : gain j=7 <;> omega
  obtain ⟨_,_,cap,⟨rs,y,o⟩,more⟩:=s
  let P:=Rename.normalize y
  let xs:=pathOf P rs
  let g:=(gain j+6).toNat
  have k:=o.cost
  have n : xs.length=(cycleCost j-1).toNat := by simp [xs,pathLength];omega
  have e : size xs=5*xs.length+g := by
    unfold xs g gain mass at *
    simp only [pathSize,pathLength,o.mass]
    omega
  have live:=(more d).2.2.2 rs y o
  change Survives stems xs at live
  have m : (xs.length,g)∈profiles := by rw [n];exact entry
  have high' : 223*xs.length≤42*size xs := by unfold g at e;omega
  have lim : xs.length≤69 := by omega
  rw [covered,Sole.stored_eq] at cov
  have run:=sound cov live.journey lim (by omega) (enclosed live m e high') live.apart (by simp)
  change listed (keys cs) xs = true at run
  simp only [listed,live.possible,e,Nat.add_sub_cancel_left,
    show profiles.contains (xs.length,g) = true from List.contains_iff_mem.mpr m,
    Bool.not_true,Bool.false_or] at run
  have line : (xs.length,(Lead.mark xs).mask) ∈ cs.map (fun c=>(c.rows,c.mask)) := by
    simpa [keys] using run
  obtain ⟨c,hc,h⟩:=List.mem_map.mp line
  have hint : book cs xs := List.any_eq_true.mpr ⟨c,hc,by simpa using h⟩
  obtain ⟨u,v,eq⟩:=List.append_of_mem mem
  have choose : Chosen q j (u++v) :=
    ⟨cfg.1,cfg.2.1,by rw [eq];exact List.perm_middle,by omega,by unfold gain mass at pos;omega⟩
  exact (rejectBetter cs (good all) choose (by rw [cfg.2.2.1];omega) o P hint).elim
end Seven.PositiveBridge.High.Flux

end

section

namespace Seven.PositiveBridge.High.Flux
theorem sharpen (h : Candidate q) (a : certify idx price)
    (b : covered (Std.HashSet.ofList idx)) : Sharp q := by
  obtain ⟨all,eq⟩ := Bool.and_eq_true_iff.mp a
  have cov : covered (keys (package idx price)) := by
    unfold keys
    rw [eq_of_beq eq]
    exact b
  intro j m p
  have f := Elastic.floor29 h m p
  exact ⟨f, floor cov all h m p (positiveRange q h m p) f⟩
end Seven.PositiveBridge.High.Flux

end

section

namespace Seven.PositiveBridge.High.Flux
open Cuts
def tip (p : Path) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let j := tip p i
    if (i+1)*size (p.take j) < j*size (p.take (i+1)) then j else i+1

private theorem tips (i : Nat) (p : Path) : 0<tip p i ∧ tip p i ≤ max 1 i := by
  induction i with
  | zero => simp [tip]
  | succ i ih =>
    simp only [tip, Nat.max_eq_right (show 1 ≤ i+1 by omega)]
    split <;>omega

def angleCap (p : Path) (c : Nat) :=
  let n:=tip p 20
  size (p.take n)*(c-1)/n - 5*(c-1) - 6

theorem slopeCap (o : Opening j rs y) (s : Survives stems (pathOf (Rename.normalize y) rs))
    (big : 36 ≤ cycleCost j) (pos : 0<Cuts.gain j) :
    (Cuts.gain j).toNat ≤ angleCap ((pathOf (Rename.normalize y) rs).take 20) (cycleCost j).toNat := by
  let xs:=pathOf (Rename.normalize y) rs
  let n:=tip (xs.take 20) 20
  obtain ⟨lt,le⟩:=tips 20 (xs.take 20)
  have k:=o.cost
  have a:=Hits.point (xs:=xs) s (List.take_append_drop n xs).symm
  have m : size xs = j.length := by simp [xs,pathSize,o.mass]
  have l : xs.length = (cycleCost j).toNat-1 := by simp only [xs,pathLength];omega
  rw [show (xs.take n).length=n by simp;omega,l,m,Nat.mul_comm n,Nat.mul_comm ((cycleCost j).toNat-1)] at a
  have x : j.length ≤ size (xs.take n)*((cycleCost j).toNat-1)/n := (Nat.le_div_iff_mul_le lt).mpr a
  change (Cuts.gain j).toNat ≤ size ((xs.take 20).take n)*((cycleCost j).toNat-1)/n - 5*((cycleCost j).toNat-1)-6
  rw [List.take_take,Nat.min_eq_left (show n≤20 by omega)]
  unfold Cuts.gain Cuts.mass at *
  omega
def upper (c : Nat) := min (Elastic.top c) ((3*c-75)/8)
def base (k c : Nat) :=
  if k=0 then bottom c else
    max (bottom c) (max ((c+6*k-48)/2)
      (max ((3*c-92)/8) (max ((2*c+4*k-70)/5) ((3*c+12*k-117)/7))))

def count (k : Nat) := ((List.range 101).map fun i=>upper (36+i)+1-base k (36+i)).sum
set_option maxRecDepth 32768 in
theorem totals : count 0 = 650 ∧ count 1 = 133 ∧ count 2 = 63 ∧ count 3 = 12 := by decide +kernel
def band (extra : Nat) (p : Path) (c : Nat) : List Nat :=
  let low:=base extra c
  (List.range (min (upper c) (angleCap p c)+1-low)).map fun i=>low+i

theorem bands (p : Path) (extra : Nat) (c g : Nat)
    (lo : base extra c ≤ g) (a : g ≤ upper c) (b : g ≤ angleCap p c) :
    g∈band extra p c :=
  List.mem_map.mpr ⟨g-base extra c,List.mem_range.mpr (by omega),by omega⟩

def perStem (extra : Nat) (p : Path) :=
  let n:=tip p 20
  let m:=size (p.take n)
  ((List.range 101).map fun i=>
    let c:=36+i
    min (upper c) (m*(c-1)/n-5*(c-1)-6)+1-base extra c).sum

theorem cardinality (extra : Nat) (p : Path) :
    perStem extra p = ((List.range 101).map (fun i=>(band extra p (36+i)).length)).sum := by
  simp [perStem,band,angleCap]

def aggregate (cs : List Hits.Plan) (extra : Nat) :=
  ((Hits.remaining cs).map (perStem extra)).sum
def Allowed (k : Nat) (cs : List Hits.Plan) (j : List V) :=
  let c:=(cycleCost j).toNat
  let g:=(gain j).toNat
  36≤c ∧ c≤136 ∧ base k c≤g ∧ g≤upper c ∧
  ∀ rs y, Opening j rs y →
    let p:=(pathOf (Rename.normalize y) rs).take 20
    p∈Hits.remaining cs ∧ g∈band k p c

theorem allowed (cfg : Candidate q) (h : Sharp q) (s : cs.all Hits.block)
    (m : j∈q.ws) (p : 0<gain j) (d : Early.deficit j≤24)
    (cred : k≠0 → Credit k (passiveCount q) j) : Allowed k cs j := by
  obtain ⟨a,b,l,u⟩:=Elastic.narrowed cfg m p d
  have z:=(h j m p).2
  have hi : (gain j).toNat≤upper (cycleCost j).toNat := by
    unfold upper
    unfold Elastic.debt at z
    omega
  have lo : base k (cycleCost j).toNat≤(gain j).toNat := by
    unfold base
    split
    · exact l
    · rename_i n
      obtain ⟨w,x,y,v⟩:=cred n
      simp only [Nat.max_le]
      exact ⟨l,by omega,by omega,by omega,by omega⟩
  refine ⟨by omega,by omega,lo,hi,?_⟩
  intro rs y o
  have range:=positiveRange q cfg m p
  exact ⟨Hits.openings _ s range d o,bands _ _ _ _ lo hi
    (slopeCap o ((range.2.2.2.2 d).2.2.2 rs y o) a p)⟩
end Seven.PositiveBridge.High.Flux

end

section

namespace Seven.PositiveBridge.High.Flux
open Cuts ClassTree
def grade (s : List V) : Int := 11*openCost s + 5 - 2*s.length
def narrowGrade (n d : Int) : Prop :=
  n≤13+11*d ∧ ((n+d)%4=1 ∨ (d=2 ∧ n≤13))

def holes (n : Nat) := if n≤28 then ShortHoles.bound n else 14

private theorem grades (n d : Nat) (a : n<32) (b : d<3)
    (p : (n+d)%2=1) (z : 2*holes n + 5 ≤ n+d) : narrowGrade n d := by
  have check : ∀ i : Fin 32, ∀ k : Fin 3, (i.val+k.val)%2=1 →
      2*holes i.val+5≤i.val+k.val →
      i.val≤13+11*k.val ∧ ((i.val+k.val)%4=1 ∨ (k.val=2 ∧ i.val≤13)) := by decide +kernel
  have f:=check ⟨n,a⟩ ⟨d,b⟩ p z
  simp only at f
  unfold narrowGrade
  omega

theorem limits (h : Cuts.good s) : 0≤grade s ∧ (grade s≤2 → narrowGrade (openCost s) (grade s)) := by
  obtain ⟨n,e,v,small,lo,more⟩:=cheapBounds s h.1 h.2.1 h.2.2
  have gain:=(Losses137.single _ h).1
  unfold earning Cuts.charge at gain
  have g : grade s = 11*openCost s + 5 - 2*s.length := rfl
  refine ⟨by omega,?_⟩
  intro cap
  have hh : holes n ≤ 6*n-s.length := by
    unfold holes
    split
    · exact small (by assumption)
    · have cc:=ShortHoles.Capacity.split (.short 28 (by decide)) (.zero (n-28))
      rw [show 28+(n-28)=n by omega,show ShortHoles.bound 28+0=14 by decide +kernel] at cc
      exact more 14 cc
  have ok:=grades n (grade s).toNat (by omega) (by omega) (by omega) (by omega)
  rw [←e,Int.toNat_of_nonneg (show 0≤grade s by omega)] at ok
  exact ok

def active (ws : Strings) := ws.filter fun w=>decide (0<gain w)

theorem balances (ws : Strings) (h : ∀ j∈Elastic.passive ws, cycleCost j=1 ∧ j.length=6) :
    total cycleCost ws = total cycleCost (active ws)+(Elastic.passive ws).length ∧
    added ws=5*total cycleCost ws+total gain (active ws) := by
  induction ws with
  | nil => simp [active,Elastic.passive,added,total]
  | cons w ws ih =>
    by_cases p : 0<gain w
    · have a : active (w::ws)=w::active ws := by simp [active,p]
      have b : Elastic.passive (w::ws)=Elastic.passive ws := by simp [Elastic.passive,show ¬ gain w≤0 by omega]
      rw [b] at h
      have := ih h
      rw [a,b]
      simp only [added,total_cons]
      have : gain w=(w.length:Int)-1-5*cycleCost w:=rfl
      omega
    have a : active (w::ws)=active ws := by simp [active,p]
    have b : Elastic.passive (w::ws)=w::Elastic.passive ws := by simp [Elastic.passive,show gain w≤0 by omega]
    rw [b] at h
    have := ih (fun j m=>h j (.tail _ m))
    have := h w (.head _)
    rw [a,b]
    simp only [added,total_cons,List.length_cons]
    omega

def six (a p b q : Int) : Prop :=
  ((a,p),(b,q)) ∈
    [((33,2),(41,6)), ((37,4),(37,4)), ((37,4),(41,6)),
      ((39,5),(39,5)), ((41,6),(41,6)), ((41,6),(44,7))]
def Six (a b : List V) := six (cycleCost a) (gain a) (cycleCost b) (gain b)
def CandidateNumbers (a p : Int) :=
  32≤a ∧ 29≤a-2*p ∧ 75≤3*a-8*p ∧ (a-4*p≤24 → 36≤a)

theorem sixNumbers {a b p q d n t : Int}
    (ha : CandidateNumbers a p) (hb : CandidateNumbers b q)
    (tt : 0≤t) (nn : n=135-a-b-t) (dd : d=60-(a-2*p)-(b-2*q)-t)
    (mx : n≤39+11*d) (md : (n+d)%4=3) (order : a≤b) :
    t=0 ∧ six a p b q := by
  obtain ⟨_,_,_,low⟩:=ha
  obtain ⟨_,_,_,hi⟩:=hb
  have ab : a≠35 ∨ a-2*p≠29 := by omega
  have bb : b≠35 ∨ b-2*q≠29 := by omega
  have t0:t=0 := by omega
  refine ⟨t0,?_⟩
  by_cases one:d=1
  · have pair : a=41 ∧ p=6 ∧ b=44 ∧ q=7 := by
      clear low hi ab bb
      have a1 : a-2*p=29 ∨ a-2*p=30 := by omega
      rcases a1 with h|h <;> omega
    obtain ⟨rfl,rfl,rfl,rfl⟩:=pair
    simp [six]
  have aeq : a=29+2*p := by omega
  have beq : b=29+2*q := by omega
  have np : p≠3 := by omega
  have nq : q≠3 := by omega
  clear low hi ab bb
  have list : (p=2 ∧ q=6) ∨ (p=4 ∧ q=4) ∨ (p=4 ∧ q=6) ∨ (p=5 ∧ q=5) ∨ (p=6 ∧ q=6) := by omega
  rcases list with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [six,aeq,beq]
end Seven.PositiveBridge.High.Flux

end

section

namespace Seven.PositiveBridge.High.Flux
open Cuts ClassTree

theorem numbers (h : Candidate q) (f : Sharp q) (u : w ∈ active q.ws) :
    CandidateNumbers (cycleCost w) (gain w) := by
  obtain ⟨m,p⟩:=List.mem_filter.mp u
  have pos:=of_decide_eq_true p
  obtain ⟨a,b,_⟩:= levels f m pos
  unfold Elastic.bill at a b
  refine ⟨(positiveRange q h m pos).1,by omega,b,?_⟩
  intro d
  exact (Elastic.narrowed h m pos (by unfold Early.deficit;omega)).1

private theorem pooled {a b c u v w : Int}
    (aa : 0≤u ∧ (u≤2 → narrowGrade a u))
    (bb : 0≤v ∧ (v≤2 → narrowGrade b v))
    (cc : 0≤w ∧ (w≤2 → narrowGrade c w))
    (few : u+v+w≤2) (big : 39<a+b+c) :
    a+b+c≤39+11*(u+v+w) ∧ (a+b+c+(u+v+w))%4=3 := by
  obtain ⟨_,ax⟩:=aa.2 (by omega)
  obtain ⟨_,bx⟩:=bb.2 (by omega)
  obtain ⟨_,cx⟩:=cc.2 (by omega)
  omega

theorem threePieces (h : Candidate q) (f : Sharp q) (two : positives q.ws=2)
    (cut : Partition q.p ks) (three : ks.length=3) :
    passiveCount q=0 ∧ ∃ a b, active q.ws=[a,b] ∧ (Six a b ∨ Six b a) := by
  change (active q.ws).length=2 at two
  obtain ⟨a,b,e⟩ : ∃ a b, active q.ws=[a,b] := by
    generalize active q.ws=ws at two ⊢
    match ws with
    | [a,b]=>exact ⟨a,b,rfl⟩
    | []|[_]|_::_::_::_=>simp at two
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, ks=[x,y,z] := by
    match ks with
    | [x,y,z]=>exact ⟨x,y,z,rfl⟩
    | []|[_]|[_,_]|_::_::_::_::_=>simp at three
  have a' := numbers h f (w:=a) (by simp [e])
  have b' := numbers h f (w:=b) (by simp [e])
  let n:=openCost x+openCost y+openCost z
  let d:=grade x+grade y+grade z
  let t:=(passiveCount q:Int)
  have nn : n=135-cycleCost a-cycleCost b-t ∧
      d=60-(cycleCost a-2*gain a)-(cycleCost b-2*gain b)-t := by
    obtain ⟨a1,b1⟩:=balances q.ws (pureShape h f two)
    rw [e] at a1 b1
    have c1:=Payment.treeCost q.p q.ws
    change q.cost = openCost q.p+total cycleCost q.ws at c1
    rw [h.2.2.1] at c1
    have c2:=cut.cost
    rw [(Micro.noHeavy q (by rw [h.2.2.1];omega) (by rw [h.2.2.2];omega)).1] at c2
    have m:=countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
      (q.p.map cls) q.distinct q.tree
    simp only [List.length_map,catalogue.size] at m
    have sz:=congrArg List.length cut.flatten
    simp at sz
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Cuts.charge] at c1 c2 a1 b1
    unfold n d t grade passiveCount
    omega
  have x' := limits (cut.allGood x (by simp))
  have y' := limits (cut.allGood y (by simp))
  have z' := limits (cut.allGood z (by simp))
  have cap : d≤2 ∧ 39<n := by
    unfold CandidateNumbers at a' b'
    have dd : 0≤d := by unfold d;omega
    have tt : 0≤t := by unfold t;omega
    omega
  obtain ⟨mx,md⟩ : n≤39+11*d ∧ (n+d)%4=3 := pooled x' y' z' cap.1 cap.2
  by_cases order : cycleCost a≤cycleCost b
  · obtain ⟨o,p⟩:=sixNumbers a' b' (by unfold t;omega) nn.1 nn.2 mx md order
    exact ⟨by unfold t at o;omega,a,b,e,Or.inl p⟩
  obtain ⟨o,p⟩:=sixNumbers (t:=t) b' a' (by unfold t;omega) (by omega) (by omega) mx md (by omega)
  exact ⟨by unfold t at o;omega,a,b,e,Or.inr p⟩
end Seven.PositiveBridge.High.Flux

end
