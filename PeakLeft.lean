import PeakReserve
import SevenPlus.LongGood
import SevenPlus.Tagged
import SevenPlus.SoleTest
import SevenPlus.Budget
namespace Seven.SoloPeak
open ClassTree Dense Prefix

theorem low3 (v : Valid b) (low : Ends.LowSuffix b) :
    Fast.drift 1 0 ((back b).map liftRow) := by
  apply backwardDrift liftRow (fun _ => rfl)
  intro l r e
  have h := low (back r) (back l) (by rw [←back_append,←e,back_back v.sizes])
  rw [Ends.D_back] at h
  unfold Ends.D at h
  unfold Dense.D
  omega

theorem later (p : Nat → Nat) (m : Nat) (v : Valid b)
    (ordinary : ∀ a f, b=a++f → Payment.value (price p) (states a) ≤ 100000*a.length + m) :
    Fast.suffixes (bwd 100000 m p) ((back b).map liftRow) := by
  intro l z eq
  let a := (back b).take l.length
  let f := (back b).drop l.length
  have full : back b = a++f := (List.take_append_drop ..).symm
  have rest : f.map liftRow = z := by simp [f,List.map_drop,eq]
  have vb : Valid (a++f) := full ▸ v.mirror
  have vf := vb.parts.2
  have bound := ordinary (back f) (back a) (by rw [←back_append,←full,back_back v.sizes])
  have pay := paymentsB 100000 m p (back f) vf.mirror.sizes
  rw [back_back vf.sizes,rest] at pay
  have n := congrArg List.length rest
  rw [List.length_map] at n
  rw [back_length] at bound
  change Fast.payments (bwd 100000 m p) z ≤ z.length*100000 + m
  omega

theorem leftArm (p : Nat → Nat) (m gas : Nat) (le : gas ≤ m) (n : Index.vId x.1=0)
    (v : Valid (b++x::xs)) (low : Ends.LowSuffix b)
    (only : ∀ i, price p i = 0 → hits cls (states (x::xs)) i)
    (che : Payment.cheapTest (price p) (states (x::xs)) 100000 m)
    (ok : ∀ j < 5, Fast.scan (bwd 100000 m p) 1 720
      (Index.next (Index.reverse 0) j) (Fast.bit 720) gas 0=true) :
    Payment.value (price p) (states b) + gas ≤ 100000 * b.length + m := by
  have vb := v.parts.1
  have sep := Prices135.armsDisjoint _ _ v
  have one : atMostOne cls (states (x::xs)) (states b) := fun i _ h g _ _ => (sep i g h).elim
  have nz : ∀ i, hits cls (states b) i → price p i ≠ 0 := fun i hi eq => sep i hi (only _ eq)
  have suffix := later p m vb (by
    intro a f split
    have va := (split ▸ vb).parts.1
    by_cases no : a=[]
    · simp [no,states,Payment.value]
    · have paid := che (states a) (BridgePrice.validGood va no) (by
        intro i j hi ha _ _
        apply False.elim
        apply sep i _ hi
        simp only [split,states,hits,List.flatMap_append,List.map_append,List.mem_append]
        exact .inl ha)
      rwa [va.cost no] at paid)
  have vm : Valid ((back xs++[revRow x])++back b) := by simpa [back_append,back] using v.mirror
  have start : encoding.vid (last (revRow x)) = Index.reverse 0 := by
    rw [rev_last x (v.parts.2.sizes _ (by simp)),←n,Index.reverse_eq x.1 (rev x.1) rfl]
    rfl
  have bound := Prices135.payArm encoding (bwd 100000 m p) 1 gas 0 (Index.reverse 0)
    (back xs) (back b) (revRow x) vm start ok (fun _ => le)
    (liftValidB 100000 m p _ _ vb one only) (low3 vb low)
    (armFreshB 100000 m p _ vb.sizes nz) suffix
  change gas + Fast.payments (bwd 100000 m p) ((back b).map liftRow) ≤ (back b).length*100000+m at bound
  rw [back_length] at bound
  have val := paymentsB 100000 m p b vb.sizes
  omega
end Seven.SoloPeak
