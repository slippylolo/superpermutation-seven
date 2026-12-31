import SevenPlus.ExtendRows
namespace Seven.Extend
open Beginnings
private abbrev Pos := Nat × Bool

private theorem divide (n k : Nat) (s : State) (h : List Row) (u : Pos) :
    ExtendScan.scan rows (k.add n) s h u =
    (frames n s h).foldl (fun v x=>ExtendScan.scan rows k x.2 x.1 v) u := by
  induction n generalizing s h u with
  | zero => rfl
  | succ n ih => simp only [ExtendScan.scan,frames,List.foldl_flatMap,ih]

private def part (xs : List Frame) (u : Pos) :=
  xs.foldl (fun v x=> ExtendScan.scan rows 8 x.2 x.1 v) u

private def runParts (xs : List Frame) (i : Nat) : List (Nat × Nat) → List (Task Bool)
  | [] => [Task.spawn fun _ => (part xs (i,true)).2]
  | (n,j)::ks =>
    (Task.spawn fun _ => decide (part (xs.take n) (i,true) = (j,true))) ::
      runParts (xs.drop n) j ks

private theorem run_ok (ks : List (Nat × Nat)) (xs : List Frame) (i : Nat)
    (ok : (runParts xs i ks).all Task.get = true) : (part xs (i,true)).2 = true := by
  induction ks generalizing xs i with
  | nil => simpa [runParts,Task.spawn] using ok
  | cons x ks ih =>
    obtain ⟨n,j⟩ := x
    simp only [runParts,List.all_cons,Task.spawn,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ih _ _ ok.2
    rw [←ok.1] at h
    unfold part at h
    rwa [←List.foldl_append,List.take_append_drop] at h

private def surveyed (ks : List (Nat × Nat)) :=
  (runParts (frames 11 root [fixed]) 0 ks).all Task.get

theorem surveyed_ok (ks : List (Nat × Nat)) (ok : surveyed ks=true) : ExtendScan.covered rows=true := by
  have h := run_ok ks _ _ ok
  unfold ExtendScan.covered
  rw [show 19=Nat.add 8 11 by decide, divide]
  exact h

private def bounds : List (Nat × Nat) :=
  [(19,3504), (37,5653), (21,8408), (22,11039), (5,14313), (34,16203),
   (26,19603), (33,21574), (36,24329), (2,28186), (22,29656), (33,32963),
   (22,35077), (22,37784), (25,40751), (2,43179), (9,47537), (1,53703),
   (5,54016), (50,57256), (30,59766), (11,62073), (25,64711), (10,67884),
   (28,70198), (41,73211), (29,75467), (19,78225), (38,81267), (26,84674),
   (20,86270), (30,89747), (10,91728), (2,99505), (2,99899), (25,102469),
   (26,105316), (32,107818), (10,111963), (2,113720), (13,116055), (16,118590),
   (19,121464), (6,124325), (17,126871), (11,132723), (1,139440), (2,146684),
   (12,148429), (20,150947), (27,153682), (43,156899), (30,159147)]

theorem witness : ExtendScan.covered rows=true := by
  apply surveyed_ok bounds
  native_decide
end Seven.Extend
