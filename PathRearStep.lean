import PathRear
import SevenPlus.SprintStep
import SevenPlus.SwiftWalk
namespace Seven.Rear
open Sprint WholeGate Slab LongScan SwiftArms
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem original_eq : original = raw := by unfold original geom; rw [Sole.read_eq]
theorem limit_high (a v n : Nat) : limit a v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [limit];split <;> omega

theorem limit_low (a v k n : Nat) (le : k ≤ n)
    (h : a &&& (raw v k).mask = 0) : k ≤ limit a v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [limit,original_eq]
    split
    · omega
    · apply ih
      by_cases e : k=n+1
      · rw [e] at h;contradiction
      · omega

theorem graphSize : graph.size = 35280 := by simp [graph,grid]

def exits (t : Sprint.Node) := [t.a,t.b,t.c,t.d,t.e]

theorem graphBounds (h : ranges=true) (hi : i < graph.size) :
    ∀ j ∈ exits graph[i], j < 35280 := by
  have all : graph[i] ∈ graph.toList := by simp
  have hv := of_decide_eq_true (List.all_eq_true.mp h _ all)
  simp only [exits,List.mem_cons,List.mem_nil_iff,or_false]
  grind

def Good (f : Engine) (m : Int) :=
  0 ≤ m ∧ ranges=true ∧ ∀ i < 35280, value f.gate i ≤ m ∧ step f.u m f.fees f.gate i ≤ value f.gate i

def Seen (f : Engine) (i : Nat) (u : Bits) (gap x : Int) (n : Nat) :=
  i < 35280 ∧ (value f.gate i < gap ∨ ∃ fuel, traceRear f fuel i u gap x n = true)

def After (f : Engine) (t : Sprint.Node) (u : Bits) (gap x : Int) (n : Nat) :=
  ((x < f.base ∨ 0 < gap) ∨ f.stop u (f.need-gap) x n 0 = true) ∧
  (136 ≤ n ∨ ∀ j ∈ exits t, Seen f j u gap x n)

theorem seenOf (hi : i < 35280)
    (h : (value f.gate i < gap || traceRear f fuel i u gap x n) = true) : Seen f i u gap x n := by
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨hi,h.imp_right (fun hv => ⟨_,hv⟩)⟩

theorem boundExit (a : Array Int) (t : Sprint.Node) (hj : j ∈ exits t) :
    value a j ≤ beyond a t := by
  simp only [exits,List.mem_cons,List.mem_nil_iff,or_false] at hj
  unfold beyond
  rcases hj with rfl|rfl|rfl|rfl|rfl <;> omega

theorem nonneg (p : Array Int) (t : Sprint.Node) : 0 ≤ beyond p t := by
  unfold beyond;omega

theorem cut (h : Good f m) (hi : i < graph.size) (k : i%7 ≠ 0)
    (skip : value f.gate i < gap) (bound : gap ≤ m) :
    value f.gate (i-1) < gap ∧
    (-f.u ≤ value f.fees i → 0 < gap-value f.fees i ∧
      ∀ j ∈ exits graph[i], value f.gate j < gap-value f.fees i) := by
  have hb := (h.2.2 i (by rwa [graphSize] at hi)).2
  have nn := h.1
  simp only [step,k,hi,↓reduceIte,↓reduceDIte] at hb
  split at hb
  next small =>
    refine ⟨by omega, fun valid => ⟨by omega,?_⟩⟩
    intro j m1
    have := (h.2.2 j (graphBounds h.2.1 hi j m1)).1
    omega
  next _ =>
    have : 0 ≤ beyond f.gate graph[i] := nonneg _ _
    refine ⟨by omega, fun _ => ⟨by omega,?_⟩⟩
    intro j m1
    have := boundExit f.gate graph[i] m1
    omega
end Seven.Rear
