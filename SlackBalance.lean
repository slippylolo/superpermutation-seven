import SlackGate
import ThirdProof
import PositiveCount

section

namespace Seven.PositiveBridge.High.Elastic
open Cuts
theorem avoids (run : tables ps cs) (h : Candidate q) (mem : j∈q.ws)
    (pos : 0 < gain j) (s : InRange j) (d : Early.deficit j ≤ 24) :
    ((cycleCost j-1).toNat,(gain j+6).toNat) ∉ ps := by
  let n := (cycleCost j-1).toNat
  let g := (gain j+6).toNat
  let p := (n,g)
  intro same
  obtain ⟨all,list⟩ := Bool.and_eq_true_iff.mp run
  have cov := List.all_eq_true.mp list p same
  have good : cs.all better := by
    apply List.all_eq_true.mpr
    intro c m
    have pay := List.all_eq_true.mp all c m
    simp only [direct,Bool.and_eq_true] at pay
    simp only [better,payable,Bool.and_eq_true]
    exact ⟨⟨⟨Sprint.sound c pay.1.1.1,pay.1.1.2⟩,pay.1.2⟩,pay.2⟩
  obtain ⟨_,_,_,⟨rs,y,o⟩,more⟩ := s
  obtain ⟨large,_,_,cases⟩ := more d
  have c := o.cost
  have qty : rs.length=n := by unfold n;omega
  have visits : j.length=5*n+g := by unfold n g gain mass at *;omega
  have over : 0<g := by unfold g;omega
  let P := Rename.normalize y
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have choose : Chosen q j (a++b) :=
    ⟨h.1,h.2.1,by rw [eq];exact List.perm_middle,by omega,by omega⟩
  have hit := foundBy (5*n+g) n n (offer:=fun a=> !need p a || book cs a)
    (by omega) o choose (by omega) (by omega) (by unfold g at *;omega) (by rw [qty,visits,Nat.mul_comm]; exact Nat.le_refl _) cov
  have matched : need p (pathOf P rs) := by
    simp [need,p,qty,visits,pathLength,pathSize,o.mass,P,(cases rs y o).possible]
  change (!need p (pathOf P rs) || book cs (pathOf P rs)) = true at hit
  simp only [matched,Bool.not_true,Bool.false_or] at hit
  exact rejectBetter cs good choose (by rw [h.2.2.1];omega) o P hit
end Seven.PositiveBridge.High.Elastic

end

section

namespace Seven.PositiveBridge.High.Elastic
open Cuts

def present (ps : List Pair) (lo hi : Nat) : Bool :=
  (List.range 46).all fun n =>
    if n<32 then true else
      (List.range 16).all fun g =>
        decide (¬ (3*g≤n ∧ 2*g+lo≤n+13 ∧ n+13≤2*g+hi)) || ps.contains (n,g)

theorem improve (run : tables ps cs) (h : Candidate q) (mem : j∈q.ws)
    (pos : 0<gain j) (s : InRange j) (top : hi ≤ 28)
    (listed : present ps lo hi) (base : (lo:Int)≤Early.slack j) :
    (hi:Int)<Early.slack j := by
  by_cases yes : (hi:Int)<Early.slack j
  · exact yes
  have nn:=s.1
  have mean:=s.2.2.1
  unfold Early.slack at base yes
  have d : Early.deficit j ≤ 24 := by unfold Early.deficit;omega
  have low := (s.2.2.2.2 d).1
  let n := (cycleCost j-1).toNat
  let g := (gain j+6).toNat
  have range : 32≤n ∧ n<46 ∧ g<16 ∧ 3*g≤n ∧ 2*g+lo≤n+13 ∧ n+13≤2*g+hi := by
    unfold n g
    omega
  have a:=List.all_eq_true.mp listed n (List.mem_range.mpr range.2.1)
  rw [ite_eq_right (by omega)] at a
  have b:=List.all_eq_true.mp a g (List.mem_range.mpr range.2.2.1)
  simp only [range.2.2.2.1,range.2.2.2.2.1,range.2.2.2.2.2,and_self,not_true_eq_false,
    decide_false,Bool.false_or,List.contains_iff_mem] at b
  exact (avoids run h mem pos s d b).elim
end Seven.PositiveBridge.High.Elastic

end

section

namespace Seven.PositiveBridge.High.Elastic
open Cuts ClassTree

def passive (ws : Strings) := (ws.filter fun w => decide (gain w≤0))

private theorem balance (ws : Strings) (h : ∀ j∈ws,0<gain j → (k:Int)≤Early.slack j) :
    k*(positives ws:Int)+total Early.slack (passive ws) ≤ 11*total cycleCost ws - 2*added ws := by
  induction ws with
  | nil => simp [passive,positives,total,added]
  | cons w ws ih =>
    have t := ih (fun j m=>h j (.tail _ m))
    rw [total_cons,added]
    by_cases pos : 0<gain w
    · have b := h w (.head _) pos
      have n : positives (w::ws)=positives ws+1 := by simp [positives,pos]
      have r : passive (w::ws)=passive ws := by simp [passive,show ¬gain w≤0 by omega]
      rw [n,r,Int.natCast_add,Int.mul_add]
      unfold Early.slack gain mass at b
      omega
    · have n : positives (w::ws)=positives ws := by simp [positives,pos]
      have r : passive (w::ws)=w::passive ws := by simp [passive,show gain w≤0 by omega]
      rw [n,r,total_cons]
      have b : Early.slack w = 11*cycleCost w - 2*((w.length:Int)-1) := by
        unfold Early.slack gain mass
        omega
      rw [b]
      omega

theorem totalBound (q : Config) (cost : q.cost≤137)
    (h : ∀ j∈q.ws,0<gain j → (k:Int)≤Early.slack j) :
    k*(positives q.ws:Int)+total Early.slack (passive q.ws) ≤ 72 := by
  have slack := balance q.ws h
  have c := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at c
  have n := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at n
  have p : 2*(q.p.length:Int) ≤ 11*openCost q.p + 5 := openDensity q.p q.distinct
  omega

theorem passiveCost (ws : Strings) : total cycleCost (passive ws) ≤ total Early.slack (passive ws) := by
  induction ws with
  | nil => simp [passive,total]
  | cons w ws ih =>
    by_cases h : gain w ≤ 0
    · rw [show passive (w::ws)=w::passive ws by simp [passive,h],total_cons,total_cons]
      have g : cycleCost w ≤ Early.slack w := by unfold Early.slack;omega
      omega
    · simpa [passive,h] using ih
end Seven.PositiveBridge.High.Elastic

end
