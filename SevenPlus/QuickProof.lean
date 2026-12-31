import SevenPlus.Quick
namespace Seven.Quick
open WholeGate

theorem klass_eq : klass = Index.cls := by
  funext i; simp [klass,classes]

theorem targets_eq (i : Nat) : targets i = five i := by simp [targets,edges]

theorem rows_eq (c : Code) : atRow c (populate c) = c.ordinary.get := by
  unfold populate
  rw [klass_eq]
  exact Sole.read_eq 7 _

def target (t : Fast.Table) (fuel v used gas k : Nat) :=
  match fuel with
  | 0 => false
  | n+1 => Fast.sizes t 0 (Fast.scan t 0 n) v used gas 0 k

theorem scan_eq (t : Fast.Table) (n v u z : Nat) :
    Fast.scan t 0 n v u z 0 = target t n v u z 6 := by cases n <;> rfl

theorem go_sound (c : Code) (n f v u z k : Nat) (le : n ≤ f)
    (ok : go c (populate c) n v u z k = true) : target c.ordinary f v u z k = true := by
  induction n generalizing f v u z k with
  | zero => contradiction
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [go,rows_eq,targets_eq] at ok
        rw [target,Fast.sizes]
        let r := c.ordinary.get v (k+1)
        change (if z+r.pay ≤ c.unit then true else _) = true
        split
        next => rfl
        next high =>
          rw [ite_eq_right high,Bool.and_eq_true] at ok
          rw [Bool.and_eq_true]
          refine ⟨?_,ih (f+1) v u z k (by omega) ok.2⟩
          have h := ok.1
          simp only [Fast.step,Fast.allow,Fast.finish,Fast.height,ite_true,
            Bool.not_true,Bool.or_false]
          split
          next => rfl
          next valid =>
            rw [ite_eq_right valid] at h
            dsimp only at h
            split at h
            next => contradiction
            next paid =>
              change ¬ z+r.pay-c.unit>c.cap at paid
              change (if decide (z+r.pay-c.unit>c.cap) then false else _) = true
              simp only [decide_eq_true_eq,ite_eq_right paid,Fast.all5,Bool.and_eq_true,scan_eq]
              simp only [Bool.and_eq_true] at h
              exact ⟨⟨⟨⟨ih _ _ _ _ 6 (by omega) h.1.1.1.1,ih _ _ _ _ 6 (by omega) h.1.1.1.2⟩,
                ih _ _ _ _ 6 (by omega) h.1.1.2⟩,ih _ _ _ _ 6 (by omega) h.1.2⟩,
                ih _ _ _ _ 6 (by omega) h.2⟩

theorem adequate (c : Code) (ok : payable c = true) : c.payable = true := by
  simp only [payable,Code.payable,Sole.stored_eq,rows_eq,Bool.and_eq_true,List.all_eq_true] at *
  refine ⟨ok.1,fun v hv => ?_⟩
  rw [scan_eq]
  exact go_sound c _ _ _ _ _ _ (by omega) (ok.2 v hv)

end Seven.Quick
