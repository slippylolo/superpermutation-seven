import SevenPlus.Effective
import SevenPlus.Normal
namespace Seven.Cuts.Early
open ClassTree

def slack (w : List V) := cycleCost w - 2*gain w
def deficit (w : List V) := cycleCost w - 4*gain w
def reserve (w : List V) := if gain w ≤ 0 then cycleCost w else 0

private theorem sums (ws : Strings) :
    total gain ws = added ws - 5*total cycleCost ws ∧
    total slack ws = total cycleCost ws - 2*total gain ws ∧
    total deficit ws = total cycleCost ws - 4*total gain ws := by
  induction ws with
  | nil => simp [total,added]
  | cons w ws ih =>
    simp only [total_cons,added,slack,deficit,gain,mass] at *
    omega

theorem cycleCaps (tree : attaches cls R ws) :
    ∀ w ∈ ws, 1 ≤ cycleCost w ∧ 0 ≤ slack w ∧ gain w ≤ cycleCost w := by
  induction ws generalizing R with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨sp,one,fresh,more⟩ := tree
    have h := cycleDensity openBound openDensity _ sp _ one fresh
    have len := (Payment.cycleInfo _ _ (show attaches cls R (w::ws) from
      ⟨sp,one,fresh,more⟩) w (.head _)).2
    have k := (pureSize w sp len).1
    have all := ih more
    intro u m
    rcases List.mem_cons.mp m with rfl|tail
    · unfold slack gain mass;omega
    · exact all _ tail

private theorem sumNonneg (f : List V → Int) (xs : Strings) (h : ∀ w ∈ xs, 0 ≤ f w) :
    0 ≤ total f xs ∧ ∀ w ∈ xs, f w ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := h _ (.head _)
    obtain ⟨lo,cap⟩ := ih (fun u m => h u (.tail _ m))
    rw [total_cons]
    refine ⟨by omega,?_⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|tail
    · omega
    · have := cap w tail;omega

private theorem diff (f g : List V → Int) (ws : Strings) :
    total (fun w => f w - g w) ws = total f ws - total g ws := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih => simp only [total_cons,ih];omega

theorem range (q : Config) (budget : q.cost ≤ 137) (m : w ∈ q.ws) :
    slack w ≤ 72 ∧ 35 ≤ 137-cycleCost w+gain w := by
  have c := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at c
  have count := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at count
  have a : 2*(q.p.length:Int) ≤ 11*openCost q.p + 5 := openDensity q.p q.distinct
  have b : (q.p.length:Int) ≤ 6*openCost q.p := openBound q.p q.distinct
  have k := sums q.ws
  have caps := cycleCaps q.tree
  have maximum := (sumNonneg slack q.ws (fun u m => (caps u m).2.1)).2 _ m
  have rest := (sumNonneg (fun u => cycleCost u - gain u) q.ws
    (fun u m => by have := (caps u m).2.2;omega)).2 _ m
  rw [diff] at rest
  omega

def sparse (q : Config) :=
  ∀ w ∈ q.ws, 0 < gain w → 25 ≤ deficit w

theorem residual (q : Config) (budget : q.cost ≤ 137) (cut : Partition q.p ks)
    (low : sparse q) (mem : w ∈ q.ws) (pos : 0 < gain w) :
    29 ≤ cycleCost w ∧ cycleCost w ≤ 119 ∧
      total charge ks ≤ 109 ∧ 0 ≤ total reserve q.ws ∧
      7 + total reserve q.ws ≤ total score ks := by
  have d := low w mem pos
  have rng := (range q budget mem).1
  unfold deficit at d
  unfold slack at rng
  have sum := Payment.treeCost q.p q.ws
  change q.cost = openCost q.p + total cycleCost q.ws at sum
  have cap := cycleCaps q.tree
  have k := (sumNonneg cycleCost q.ws (fun u m => by have := cap u m;omega)).2 _ mem
  have ps := (sumNonneg reserve q.ws (fun u m => by
    have := cap u m;unfold reserve;split <;>omega)).1
  have diffAll := (sumNonneg (fun u => deficit u - reserve u) q.ws (fun u m => by
    unfold reserve
    split
    · unfold deficit;omega
    · have t := low u m (by omega); omega)).2 w mem
  rw [diff] at diffAll
  have z : reserve w = 0 := by unfold reserve;split <;>omega
  have num := countTree cls catalogue.univ catalogue.nodup catalogue.full q.ws
    (q.p.map cls) q.distinct q.tree
  simp only [List.length_map,catalogue.size] at num
  have ac := sums q.ws
  have scores := total_scores ks
  have massEq := total_mass ks
  rw [cut.flatten] at massEq
  have chargeEq := cut.cost
  have wt := low w mem pos
  omega

end Seven.Cuts.Early
