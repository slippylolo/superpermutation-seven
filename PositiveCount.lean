import ThirdProof
namespace Seven.PositiveBridge.High
open Cuts ClassTree

theorem slackMinimum (s : InRange j) :
    24 ≤ Early.slack j ∧ (Early.slack j=24 → cycleCost j=34 ∧ gain j=5) := by
  obtain ⟨lo,_,hi,_,d⟩ := s
  unfold Early.slack
  by_cases h : Early.deficit j ≤ 24
  · have large := (d h).1
    omega
  unfold Early.deficit at h
  omega

def positives (ws : Strings) := (ws.filter fun w => decide (0 < gain w)).length

private theorem sumBound (ws : Strings) (cost : ∀ j∈ws, 1 ≤ cycleCost j)
    (test : ∀ j∈ws, 0 < gain j → InRange j) :
    24*(positives ws:Int) ≤ 11*total cycleCost ws - 2*added ws ∧
    (24*(positives ws:Int) = 11*total cycleCost ws - 2*added ws →
       total cycleCost ws = 34*(positives ws:Int)) := by
  induction ws with
  | nil => simp [positives,total,added]
  | cons w ws ih =>
    have rest := ih (fun j m => cost j (.tail _ m)) (fun j m => test j (.tail _ m))
    have one := cost w (.head _)
    rw [total_cons,added]
    by_cases pos : 0 < gain w
    · have price := slackMinimum (test w (.head _) pos)
      have count : positives (w::ws) = positives ws + 1 := by simp [positives,pos]
      rw [count]
      unfold Early.slack gain mass at price
      omega
    · have count : positives (w::ws) = positives ws := by simp [positives,pos]
      rw [count]
      unfold gain mass at pos
      omega

theorem countBound (q : Config) (cost : q.cost ≤ 137)
    (test : ∀ j∈q.ws, 0 < gain j → InRange j) : positives q.ws ≤ 2 := by
  have cap := Early.cycleCaps q.tree
  have slack := sumBound q.ws (fun j m => (cap j m).1) test
  have c := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at c
  have n := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at n
  have p : 2*(q.p.length:Int) ≤ 11*openCost q.p + 5 := openDensity q.p q.distinct
  by_cases small : positives q.ws ≤ 2
  · exact small
  have sum := slack.2 (by omega)
  have bound := Prefix.pathScoreBound q.p q.nonempty q.distinct 35 (by omega)
  have low : Prefix.Q 35 < 65 := by decide +kernel
  omega

end Seven.PositiveBridge.High
