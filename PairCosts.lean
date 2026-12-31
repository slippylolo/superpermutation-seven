import PairBudget
namespace Seven.PositiveBridge.High.Elastic
open Cuts ClassTree

def bill (a b : Int) (w : List V) := a*cycleCost w-b*gain w
def extraCount (ws : Strings) := ((passive ws).filter (fun w=>decide (cycleCost w ≠ 1))).length

theorem costs (ws : Strings) (cases : ∀ j∈passive ws,(cycleCost j=1 ∧ j.length=6) ∨ Five j)
    (a b : Int) :
    total (bill a b) (passive ws) = ((passive ws).length:Int)*a+(extraCount ws:Int)*(5*a+b) := by
  unfold extraCount
  generalize passive ws = s at *
  induction s with
  | nil => simp [total]
  | cons w ws ih =>
    have i:=ih (fun v m=>cases _ (.tail _ m))
    rw [total_cons,i]
    rcases cases _ (.head _) with ⟨eq,len⟩|z
    · have g : gain w=0 := by simp [gain,mass,len,eq]
      simp [bill,eq,g,Int.add_mul];omega
    · obtain ⟨e,g,_⟩:=z
      simp [bill,e,g,Int.add_mul];omega

theorem sumBill (a b : Int) (ws : Strings) :
    total (bill a b) ws = (a+5*b)*total cycleCost ws - b*added ws := by
  induction ws with
  | nil => simp [total,added]
  | cons w ws ih =>
    rw [total_cons,total_cons,added,ih]
    unfold bill gain mass
    grind

theorem wholeBills (q : Config) (lim : q.cost≤137) (cut : Partition q.p ks) :
    total (bill 1 2) q.ws + 6*ks.length ≤ 78 ∧ total (bill 3 8) q.ws ≤ 174 ∧
    total (bill 2 5) q.ws + 4*ks.length ≤ 126 ∧ total (bill 3 7) q.ws + 12*ks.length ≤ 204 := by
  have coarse (xs : Strings) (h : ∀ s∈xs,Cuts.good s) :
      2*total earning xs+6*(xs.length:Int) ≤ total charge xs := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      obtain ⟨n,e,z,_,low,_⟩ := cheapBounds x (h x (.head _)).1 (h x (.head _)).2.1 (h x (.head _)).2.2
      have := ih (fun s m=>h s (.tail _ m))
      simp only [total_cons,List.length_cons,earning,charge]
      omega
  have c := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at c
  have n := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at n
  have := cut.cost
  have := total_scores ks
  have z := total_mass ks
  rw [cut.flatten] at z
  have := Losses137.sums ks cut.allGood
  have := coarse ks cut.allGood
  simp only [sumBill]
  omega

theorem factor (ws : Strings) (h : ∀ v∈ws, 0<gain v → (z:Int)≤f v) :
    z*(positives ws:Int)+total f (passive ws) ≤ total f ws := by
  induction ws with
  | nil => simp [positives,passive,total]
  | cons w ws ih =>
    have t := ih (fun j m=>h j (.tail _ m))
    rw [total_cons]
    by_cases p : 0<gain w
    · have b := h w (.head _) p
      have n : positives (w::ws)=positives ws+1 := by simp [positives,p]
      have r : passive (w::ws)=passive ws := by simp [passive,show ¬gain w≤0 by omega]
      rw [n,r,Int.natCast_add,Int.mul_add];omega
    have n : positives (w::ws)=positives ws := by simp [positives,p]
    have r : passive (w::ws)=w::passive ws := by simp [passive,show gain w≤0 by omega]
    rw [n,r,total_cons];omega

theorem complement (mem : j∈ws) (pos : 0<gain j) (two : positives ws=2)
    (h : ∀ v∈ws,0<gain v → (z:Int)≤f v) : f j + z + total f (passive ws) ≤ total f ws := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  let rest := l++r
  have perm : ws.Perm (j::rest) := by rw [e];exact List.perm_middle
  have same : positives ws=positives rest+1 := by
    have k := (perm.filter (fun w=>decide (0<gain w))).length_eq
    simpa [positives,pos] using k
  have equal : (passive ws).Perm (passive rest) := by
    have k := perm.filter (fun w=>decide (gain w≤0))
    simpa [passive,show ¬gain j≤0 by omega] using k
  have pay := factor rest (fun v m=>h v (perm.mem_iff.mpr (.tail _ m)))
  rw [show positives rest=1 by omega] at pay
  have sums : total f ws=f j+total f rest := (Payment.permSum f perm).trans (total_cons f j rest)
  have q : total f (passive ws)=total f (passive rest) := Payment.permSum f equal
  omega
end Seven.PositiveBridge.High.Elastic
