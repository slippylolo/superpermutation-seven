import SparseGate
import PositiveTests
import LongGuard
import TwinCovered
import OnceCovered
import MediumSound

section

namespace Seven.PositiveBridge
open ClassTree Prefix Cuts Cuts.Early Cuts.Early.Whole

structure SparseChecks : Prop where
  single : ∀ u (t : Nat) (s : Int), good u → 1 ≤ t → t ≤ 109 → 0 ≤ s →
    2 ≤ score u → 18 ≤ openCost u → openCost u ≤ 108 →
    s ≤ score u + ((t:Int)-1)*max 3 (score u)-7 → protects [u] t s
  pair : ∀ u v (t : Nat) (s : Int), good u → good v → simple cls (u++v) →
    tiny u → tiny v → 2 ≤ t → t ≤ 109 → 0 ≤ s →
    s ≤ score u + score v + ((t:Int)-2)*3-7 → protects [u,v] t s
  one : ∀ u (t : Nat) (s : Int), good u → 5 ≤ t → t ≤ 109 → 0 ≤ s →
    score u = 1 → (openCost u = 18 ∨ openCost u = 22) →
    s ≤ (t:Int)-5 → protects [u] t s

private theorem countBound (ks : Strings) (gd : ∀ u ∈ ks, good u) :
    (ks.length:Int) ≤ total charge ks := by
  induction ks with
  | nil => simp [total]
  | cons u vs ih =>
    have := openBound u (gd _ (.head _)).2.1
    have := ih (fun v m => gd v (.tail _ m))
    rw [List.length_cons,total_cons,charge,openCost]
    omega

private theorem nonneg (ws : Strings) (pos : ∀ v ∈ ws, 0 ≤ cycleCost v) :
    0 ≤ total reserve ws := by
  induction ws with
  | nil => simp [total]
  | cons a ws ih =>
    have := pos a (.head _)
    have := ih (fun v m => pos v (.tail _ m))
    rw [total_cons,reserve];split <;> omega

theorem sparseOfChecks (yes : SparseChecks) : SparseTests := by
  intro q cand low j mem pos lo hi sl lim rs y h ks part budget obstruction
  have pf : profile (cycleCost j) j.length := ⟨lo,hi,pos,low j mem pos,sl,lim⟩
  have lights := (Micro.noHeavy q (by have := cand.2.2.1;omega) (by have := cand.2.2.2;omega)).2 j mem
  have size := countBound ks part.allGood
  have passive := nonneg q.ws (fun v m => by have := (cycleCaps q.tree v m).1;omega)
  have one {u : List V} (m : u ∈ ks) (pay : protects [u] ks.length (total reserve q.ws)) :
      RootTests q j := by
    obtain ⟨a,b,e⟩ := List.append_of_mem m
    have order : ks.Perm ([u]++(a++b)) := by rw [e];exact List.perm_middle
    exact protect q part order mem h pf lights pay
  rcases obstruction with ⟨u,m,sc,h1,h2,lim⟩|⟨u,v,⟨_,_,rest,ord⟩,tu,tv,lim⟩|⟨u,m,sc,r,t,lim⟩
  · have n := List.length_pos_iff.mpr part.nonempty
    unfold charge at h2
    exact one m (yes.single u _ _ (part.allGood u m) (by omega) (by omega) passive sc h1 (by omega) lim)
  · have pair : ks.Perm ([u,v]++rest) := ord
    have n := ord.length_eq
    simp only [List.length_cons] at n
    have gd := part.allGood
    have nd : simple cls ((u++v)++rest.flatten) := by
      have := (ord.flatten.map cls).nodup_iff.mp (by rw [part.flatten]; exact q.distinct)
      simpa [simple,List.append_assoc] using this
    unfold simple at nd
    rw [List.map_append] at nd
    exact protect q part pair mem h pf lights (yes.pair u v _ _
      (gd _ (ord.mem_iff.mpr (.head _))) (gd _ (ord.mem_iff.mpr (.tail _ (.head _))))
      (List.pairwise_append.mp nd).1 tu tv (by omega) (by omega) passive lim)
  · exact one m (yes.one u _ _ (part.allGood u m) t (by omega) passive sc r lim)

end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge
open Cuts ClassTree Early

private theorem deficitSum (ws : Strings) :
    total deficit ws = 21*total cycleCost ws - 4*added ws := by
  induction ws with
  | nil => simp [total,added]
  | cons w ws ih =>
    simp only [total_cons,added,deficit,gain,mass] at *
    omega

theorem uniquePositive (q : Config) (budget : q.cost = 137) (small : score q.p < 32)
    (lo : sparse q) (mem : j ∈ q.ws) (pos : 0 < gain j) :
    total reserve q.ws = 137 - openCost q.p - cycleCost j ∧
    0 ≤ total reserve q.ws ∧ total reserve q.ws ≤ score q.p - 7 := by
  have eq := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at eq
  have num := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at num
  have ds := deficitSum q.ws
  have totalD : total deficit q.ws = 18 + score q.p := by
    unfold score earning charge
    omega
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have perm : q.ws.Perm (j::l++r) := by rw [e];exact List.perm_middle
  have sums (f : List V → Int) : total f q.ws = f j + total f (l++r) := by
    have := Payment.permSum f perm
    change total f q.ws = total f (j::(l++r)) at this
    rw [total_cons] at this
    exact this
  have rest (ws : Strings) (incl : ∀ x ∈ ws, x ∈ q.ws) :
      0 ≤ total reserve ws ∧ total reserve ws ≤ total deficit ws ∧
      (total deficit ws < 25 → total reserve ws = total cycleCost ws) := by
    induction ws with
    | nil => simp [total]
    | cons x xs ih =>
      obtain ⟨a,b,c⟩ := ih (fun v m => incl v (.tail _ m))
      have mx := incl x (.head _)
      have size := (cycleCaps q.tree x mx).1
      by_cases live : 0 < gain x
      · have high := lo x mx live
        have n : reserve x = 0 := by unfold reserve;split <;> omega
        simp only [total_cons,n]
        omega
      · have high : cycleCost x ≤ deficit x := by unfold deficit;omega
        have n : reserve x = cycleCost x := by unfold reserve;split <;> omega
        simp only [total_cons,n]
        omega
  have d := lo j mem pos
  have n : reserve j = 0 := by unfold reserve;split <;> omega
  have := rest (l++r) (fun v m => perm.mem_iff.mpr (.tail _ m))
  have := sums deficit
  have := sums cycleCost
  have := sums reserve
  omega
end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge
open Cuts

def HigherScore := ∀ u (t : Nat) (s : Int), good u → 1 ≤ t → t ≤ 109 → 0 ≤ s →
    2 ≤ score u → 18 ≤ openCost u → openCost u ≤ 108 →
    s ≤ score u + ((t:Int)-1)*max 3 (score u)-7 → protects [u] t s

theorem byHigherScore (h : HigherScore) : SparseTests :=
  sparseOfChecks ⟨h,pairCovered,oneCovered⟩
def MediumChecks := ∀ u (t : Nat) (s : Int), good u → 1 ≤ t → t ≤ 109 → 0 ≤ s →
    2 ≤ score u → 18 ≤ openCost u → openCost u ≤ 28 →
    s ≤ score u + ((t:Int)-1)*max 3 (score u)-7 → protects [u] t s

theorem sparseRange (medium : MediumChecks) (arms : sparseArms)
    (bridge : sparseBridges) : SparseTests := by
  apply byHigherScore
  intro u n s gd hn cap pos sc lo hi top
  by_cases short : openCost u ≤ 28
  · exact medium u n s gd hn cap pos sc lo short top
  apply longPay arms bridge gd (by omega) hi sc _ hn
  intro e
  simp [e] at top
  omega

end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge
open ClassTree Cuts WholeGate Required

theorem mediumCheck (ok : ready book) (cov : matched book pick)
    (valid : ∀ k ∈ own, Escape.ownOK k)
    (checks : ∀ (i : Nat) c, book[i]? = some c → guardMedium own c = true) : MediumChecks := by
  intro u t s gd lo hi pos sc small big top
  obtain ⟨P,k,m,num,rows,x,anchor⟩ := Required.medium u gd small big (by omega)
  obtain ⟨c,i,y,r,here,fits,pay,key⟩ := pickPrice ok cov k (List.mem_append_left _ m) P u anchor
  have n : c.pieces = 1 := fits.1.symm.trans num
  have mixed : c.mixed = true := fits.2.2.2
  rw [fits.2.1] at rows
  rw [fits.2.2.1] at x
  have yes := checks i c here
  have h : mediumTest own c = true := by
    simpa [guardMedium,mixed,n,show 18 ≤ c.rows by omega,show c.rows ≤ 28 by omega,
      show 2 ≤ c.score by omega] using yes
  exact mediumProtect c P n rows pay key lo hi pos (by rw [maxReserve,x];exact top) valid h

end Seven.PositiveBridge

end
