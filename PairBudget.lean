import SlackBalance
import RestrictedLosses
import SevenPlus.ZeroCycles
namespace Seven.PositiveBridge.High.Elastic
open Cuts ClassTree

def debt (j : List V) : Int := 3*cycleCost j - 8*gain j

private theorem sumDebt (ws : Strings) :
    total debt ws = 43*total cycleCost ws - 8*added ws := by
  induction ws with
  | nil => simp [total,added]
  | cons w ws ih =>
    simp only [total_cons,added,debt,gain,mass]
    omega

theorem wholeDebt (q : Config) (lim : q.cost≤137) : total debt q.ws≤174 := by
  have s := sumDebt q.ws
  have c := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at c
  have n := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at n
  obtain ⟨ks,cut⟩ := openPartition q.p q.nonempty q.distinct
  have := cut.cost
  have := total_scores ks
  have z := total_mass ks
  rw [cut.flatten] at z
  have := (Losses137.sums ks cut.allGood).1
  omega

theorem minDebt (s : 29≤Early.slack j) (mean : 3*(gain j+6) ≤ cycleCost j-1) :
    67≤debt j := by unfold Early.slack at s;unfold debt;omega

theorem paidPos (ws : Strings) (h : ∀ j∈ws,0<gain j → 67≤debt j) :
    67*(positives ws:Int) + total debt (passive ws) ≤ total debt ws := by
  induction ws with
  | nil => simp [passive,positives,total]
  | cons w ws ih =>
    have t := ih (fun j m=>h j (.tail _ m))
    rw [total_cons]
    by_cases p : 0<gain w
    · have b := h w (.head _) p
      have n : positives (w::ws)=positives ws+1 := by simp [positives,p]
      have r : passive (w::ws)=passive ws := by simp [passive,show ¬gain w≤0 by omega]
      rw [n,r];omega
    have n : positives (w::ws)=positives ws := by simp [positives,p]
    have r : passive (w::ws)=w::passive ws := by simp [passive,show gain w≤0 by omega]
    rw [n,r,total_cons];omega

theorem noMore (ws : Strings) (h : ∀ j∈ws,0≤debt j) :
    0≤total debt ws ∧ ∀ j∈ws,debt j ≤ total debt ws := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    have s := h w (.head _)
    obtain ⟨a,b⟩ := ih (fun j m=>h j (.tail _ m))
    rw [total_cons]
    refine ⟨by omega,?_⟩
    intro j m
    rcases List.mem_cons.mp m with eq|later
    · subst j;omega
    have := b _ later
    omega

def Five (w : List V) := cycleCost w=6 ∧ gain w= -1 ∧
  ∃ rs y, SmallLoss.Shape w 1 rs y Micro.five

theorem remainingCase (cfg : Candidate q) (bound : total debt (passive q.ws) ≤ 40)
    (m : j∈passive q.ws) : (cycleCost j=1 ∧ j.length=6) ∨ Five j := by
  obtain ⟨mem,ng⟩ := List.mem_filter.mp m
  have h := of_decide_eq_true ng
  obtain ⟨sp,two⟩:=Micro.treeCycles q.tree _ mem
  have cycle := pureSize j sp two
  by_cases pure : cycleCost j=1
  · exact .inl ⟨pure,cycle.2 pure⟩
  have d := (noMore (passive q.ws) (by
    intro w k
    obtain ⟨v,a⟩ := List.mem_filter.mp k
    have g := of_decide_eq_true a
    have u := (Early.cycleCaps q.tree w v).1
    unfold debt
    omega)).2 j m
  change 3*cycleCost j-8*gain j ≤ total debt (passive q.ws) at d
  have l : Micro.loss j = -(gain j) := by unfold Micro.loss gain mass;omega
  have low:=cfg.2.2.1
  have disc:=cfg.2.2.2
  obtain ⟨r,y,k,sh,p⟩ := ZeroLoss.configCycle q (by omega) (by omega) mem pure
    (Micro.loss j).toNat (by omega) (by unfold SmallLoss.inRange;omega)
  rcases p with ⟨d',c,e⟩|⟨d',c,_⟩
  · rw [d',e] at sh
    exact .inr ⟨c,by omega,r,y,sh⟩
  omega
end Seven.PositiveBridge.High.Elastic
