import SevenPlus.EndList
import SevenPlus.TerminalTrace
namespace Beginnings.Short

private theorem limits (h : Trace s t z) :
    s.heavy ≤ z.heavy ∧ z.score ≤ s.score + 4*t.length := by
  induction h with
  | done => simp
  | @more s d r t z mem _ ih =>
    have test := (steps _ _ _).mp mem
    have lo := test.1
    have hi := test.2.2.2.1
    simp only [advance] at ih
    simp only [List.length_cons]
    omega

theorem complete (h : Trace s tail z) (hist : List Row) (f n : Nat)
    (size : tail.length < n)
    (low : 38 + f + five tail ≤ z.score) (cost : hist.length + tail.length + z.heavy ≤ 30) :
    hist.reverse ++ tail ∈ stops n s hist f := by
  induction h generalizing hist f n with
  | done s =>
    cases n with
    | zero => simp at size
    | succ k =>
      have ok : 38+f ≤ s.score := by omega
      have valid : ¬ (30 < hist.length + s.heavy ∨ s.score+4*(30-(hist.length+s.heavy)) < 38+f) :=
        by omega
      simp [stops,valid,ok]
  | @more s d r tail z mem next ih =>
    have bound := limits (Trace.more mem next)
    have b : (r::tail).length = tail.length+1 := rfl
    have valid : ¬ (30 < hist.length + s.heavy ∨ s.score+4*(30-(hist.length+s.heavy)) < 38+f) :=
      by omega
    have more : hist.length+s.heavy ≠ 30 := by omega
    cases n with
    | zero => omega
    | succ n =>
      simp only [stops,ite_eq_right valid,ite_eq_right more,List.mem_append]
      right
      apply List.mem_flatMap.mpr
      refine ⟨(d,r),mem,?_⟩
      have counts : five (r::tail) = (if r.2=5 then 1 else 0) + five tail := by
        by_cases e : r.2=5 <;> simp [five,e,Nat.add_comm]
      have k := ih (r::hist) (f+if r.2=5 then 1 else 0) n (by omega)
        (by omega) (by simp only [List.length_cons];omega)
      simpa [List.append_assoc] using k

end Beginnings.Short
