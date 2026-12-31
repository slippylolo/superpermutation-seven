import SevenPlus.ParallelLists
import PeakProof
import SoloSwift
import MultiTollRule
import SevenPlus.NormalIntervals
namespace Seven.SoloSwift
open Lead Prefix Dense Cuts.Early.Interval

theorem normal (v : Valid t) (up : Ends.Rising t) (hli : 1 ≤ t.length) (ok : walk ps t.length 0 (mark []) []=true)
    (peak : 29 ≤ Ends.D t) (norm : ∀ x xs, t=x::xs → Index.vId x.1=0) :
    ids t ∈ ps := by
  rw [walkEq] at ok
  have vh := Rename.plain_valid Dense.encoding Rename.faithful _ v
  change Fast.valid plain (ids t) at vh
  have climb := climbs_rows t 0 (by simpa [Ends.Rising] using up) (by omega)
  have tall : 29 ≤ height (ids t) := by rw [height_rows];exact peak
  cases t with
  | nil => simp at hli
  | cons x xs =>
    have eq : ids (x::xs) = (0,x.2)::ids xs := by
      change (Index.vId x.1,x.2)::ids xs = _
      rw [norm _ _ rfl]
    rw [eq] at vh climb tall ⊢
    have count : (x::xs).length = (ids xs).length+1 := by simp [ids]
    rw [count] at ok
    exact SoloPeak.valid_walk _ [] (0,x.2) _ ok vh climb (by simpa [Lead.mark] using tall) (by simp [Lead.mark])

theorem placed (v : Valid t) (up : Ends.Rising t) (hli : 1 ≤ t.length) (ok : walk ps t.length 0 (mark []) []=true)
    (peak : 29 ≤ Ends.D t) : ∃ p, ids (permute p t) ∈ ps := by
  cases t with
  | nil => simp at hli
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys h
      rw [←(List.cons.inj h).1]
      exact Index.vId_zero _ (Rename.normalized x.1)
    have rise : Ends.Rising (permute P (x::xs)) := by
      intro a b split ne
      have eq := congrArg (List.map (Rename.row P.symm)) split
      have old : x::xs = permute P.symm a ++ permute P.symm b := by
        simpa only [permute,Rename.rows_left,List.map_append] using eq
      simpa only [driftRename] using up _ _ old (by simpa [permute] using ne)
    have v' : Valid (permute P (x::xs)) := Rename.valid_map P _ v
    have g := normal v' rise (by simp [permute]) (by simpa [permute] using ok)
      (by rw [driftRename];exact peak) start
    exact ⟨P,by simpa only [permute,List.length_map] using g⟩

private def splitWalk (ps : List Path) : Nat → Nat → Mark → Path → List (Task Bool)
  | 0,_,_,_ => [Task.pure false]
  | n+1,v,a,hist =>
    if n=0 ∨ 9 ≤ a.size then [Task.spawn (fun _ => walk ps (n+1) v a hist)]
    else [6,5,4,3,2,1].flatMap fun k =>
      let r := (v,k)
      let d := a.drift + change r
      if d ≤ 0 ∨ d+3*(n:Int)<29 then []
      else if a.mask &&& (get r).mask ≠ 0 then []
      else
        let m := add a r (get r)
        [0,1,2,3,4].flatMap fun j => splitWalk ps n (jump m.last j) m (r::hist)

private theorem partAll {xs : List Nat} {f : Nat → List (Task Bool)}
    (ok : (xs.flatMap f).all Task.get = true) (hit : i ∈ xs) :
    (f i).all Task.get = true := List.all_eq_true.mpr fun t h =>
  List.all_eq_true.mp ok t (List.mem_flatMap.mpr ⟨i,hit,h⟩)

private theorem splitOK (ps : List Path) (n v : Nat) (a : Mark) (hist : Path)
    (ok : (splitWalk ps n v a hist).all Task.get = true) :
    walk ps n v a hist = true := by
  induction n generalizing v a hist with
  | zero => simp [splitWalk] at ok
  | succ n ih =>
    rw [splitWalk] at ok
    by_cases h : n=0 ∨ 9 ≤ a.size
    · simpa [h,Task.spawn] using ok
    simp only [h,↓reduceIte] at ok
    have each (k : Nat) (mem : k ∈ [6,5,4,3,2,1]) :
        step ps (walk ps n) n v a hist k = true := by
      have tick := partAll ok mem
      unfold step
      dsimp only at tick ⊢
      split <;> rename_i rise
      · rfl
      split <;> rename_i meet
      · rfl
      simp only [rise,meet,show n≠0 by omega,↓reduceIte] at tick ⊢
      have go (j : Nat) (m : j ∈ [0,1,2,3,4]) := ih _ _ _ (partAll tick m)
      simp only [Fast.all5,go 0 (by simp),go 1 (by simp),go 2 (by simp),
        go 3 (by simp),go 4 (by simp),Bool.true_and]
    simp only [walk,all6,each 6 (by simp),each 5 (by simp),each 4 (by simp),
      each 3 (by simp),each 2 (by simp),each 1 (by simp),Bool.true_and]

private def bClass := Index.cls ∘ Index.reverse
private def bTable := Array.ofFn fun i : Fin 5040 => bClass i
private def bRead (i : Nat) := if h : i < bTable.size then bTable[i] else bClass i
private def tags := Array.ofFn fun i : Fin 721 => Fast.bit i
private def tagAt (i : Nat) := if h : i < tags.size then tags[i] else Fast.bit i

private def plusRow (p : Nat → Nat) (k : Nat) (before : Nat → Fast.Info) (v : Nat) : Fast.Info :=
  let c := bRead v
  let b := tagAt (Fast.tag p c)
  let rest := before (Index.turn v)
  ⟨b ||| rest.mask,p c + rest.pay,bif k == 0 then v else rest.last,
    (b &&& rest.mask == 0) && rest.distinct⟩

private def unpack (p : Nat → Nat) (a : Array (Array Fast.Info)) (v k : Nat) :=
  if h : k < a.size then
    if h' : v < a[k].size then a[k][v] else Fast.reference bClass p v k
  else Fast.reference bClass p v k

private def layers (p : Nat → Nat) : Nat → Array (Array Fast.Info)
  | 0 => #[#[]]
  | k+1 =>
    let a := layers p k
    a.push (Array.ofFn fun i : Fin 5040 => plusRow p k (fun v => unpack p a v k) i)

private def cached (m : Nat) (p : Nat → Nat) : Fast.Table :=
  ⟨100000,m,jump,unpack p (layers p 6)⟩

private theorem plus_ok (p : Nat → Nat) (k v : Nat) :
    plusRow p k (fun w => Fast.reference bClass p w k) v = Fast.reference bClass p v (k+1) := by
  have b : bRead = bClass := by funext i; simp [bRead,bTable]
  have t : tagAt = Fast.bit := by funext i; simp [tagAt,tags]
  simp only [plusRow,b,t,Fast.reference]

private theorem layerSize (p : Nat → Nat) (k : Nat) : (layers p k).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [layers,ih]

private theorem layerEq (p : Nat → Nat) (k : Nat) :
    unpack p (layers p k) = Fast.reference bClass p := by
  induction k with
  | zero =>
    funext v i
    simp [layers,unpack]
  | succ k ih =>
    simp only [layers,ih,plus_ok]
    funext v i
    by_cases h : i ≤ k
    · have ok := congrFun (congrFun ih v) i
      simpa [unpack,layerSize,show i<k+1 by omega,show i<k+1+1 by omega,
        Array.getElem_push] using ok
    by_cases e : i=k+1
    · subst i
      simp [unpack,layerSize,Array.getElem_push]
    · simp [unpack,layerSize,show ¬i<k+1+1 by omega]

private theorem cachedEq (m : Nat) (p : Nat → Nat) :
    cached m p = Sole.stored (Dense.bwd 100000 m p) := by
  unfold cached
  rw [Sole.stored_eq,layerEq,show jump = Index.next from Sole.read_eq _ _]
  rfl

open SoloPeak (Card)

private def armed (n : Nat) (R : Int) (g : Card) :=
  let c := g.code
  let gas := g.reserve
  let table := (cached c.cap c.p)
  decide (c.unit=100000 ∧ gas ≤ c.cap ∧ 100000*(136-(n:Int))+2*c.cap+R*c.excess < c.total+gas) &&
  Sprint.payable c &&
  Fast.all5 (fun j => Fast.scan table 1 720 (Index.next (Index.reverse 0) j) (Fast.bit 720) gas 0)

private def priceOK (n : Nat) (f : Path → SoloPeak.Card) (a : Path) :=
  let g := f a
  decide (g.code.mask = (Lead.mark a).mask ∧ (a.headD (0,0)).1=0)
    && armed n (Lead.height a - 29) g

def proofCheck (n : Nat) (ps : List Path) (f : Path → SoloPeak.Card) : Bool :=
  let trees := splitWalk ps n 0 (mark []) []
  Tables.parallelLists ps (priceOK n f) && trees.all Task.get && SoloMulti.margin ps f

theorem complete (lo : 1 ≤ n) (ok : proofCheck n ps f = true) : SoloMulti.Covered n := by
  simp only [proofCheck,Bool.and_eq_true] at ok
  have price := Tables.checkedLists ps _ ok.1.1
  have pay : SoloMulti.prices ps n f = true := by
    unfold priceOK armed at price
    simp only [cachedEq] at price
    exact price
  have cover := splitOK _ _ _ _ _ ok.1.2
  exact ⟨_,_,pay,ok.2,fun t v rise eq high => placed v rise (by omega) (eq ▸ cover) high⟩
end Seven.SoloSwift
