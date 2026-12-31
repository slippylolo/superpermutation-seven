import PathMirror
import PathRearProof
import PathBellProof
import RearFeesOK
namespace Seven.Bell
open WholeGate Slab SwiftArms LongScan
open Except.Low (profile)
attribute [local irreducible] Sprint.graph Rear.graph Rear.tolls tolls Rear.solve Rear.ranges

def Sound (z : Kit) (c : Code) := z.fees=Rear.tolls c ∧ Rear.validated c z.gate=true

theorem kit_ok (h : (kit c it).ok=true) : Sound (kit c it) c := by
  have eq : rearTolls c=Rear.tolls c := by unfold Rear.tolls;exact rearTolls_eq c
  unfold Sound kit
  simp only [kit,eq] at h
  simp only [eq,true_and]
  exact h

abbrev rearBound (c : Code) := (ceilings (prepared c true) c.mask 4).read
theorem rearCap (c : Code) (v : Nat) : rearBound c v ≤ (c.cap:Int) := upper 4 _ _ _
theorem zero_ok (h : Sound z c) (ok : Rear.run (zero c z) (pack c.mask) 0 0 = true) :
    scan (estimate (prepared c true) (rearBound c) 0) never (136-c.rows)
      (Index.reverse 0) c.mask 0 0 0 0 = true := by
  refine Rear.runOK c (zero c z) rfl h.1 h.2 (by omega) ?_ (rearCap c)
    (by omega) (fun _ e=>e) ok
  intro u s x n y low done
  change x < -2856 ∨ false = true at done
  simp only [Bool.false_eq_true,or_false] at done
  omega

theorem oldPass (md : q.mode=1) (h : Sound z c) (cv : contains c.mask u)
    (ok : beforeOld D n = true ∨
      Rear.run (reply c q z 1 (target c 1) D n) (pack u) s n = true) :
    rightStop c q 1 (leftRule (prepared c true) (rearBound c) q 1 (target c 1)) u s D n 0=true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases old : beforeOld D n=true
  · exact .inl old
  right
  refine Rear.runOK c (reply c q z 1 (target c 1) D n) rfl h.1 h.2
    (by simp [lo,md]) ?_ (rearCap c) (by omega) cv (ok.resolve_left old)
  intro w t x i y _ done
  rcases done with low|yes
  · change x < minD 1-D at low
    exact decide_eq_true (.inr (.inl (by omega)))
  have pass := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).resolve_left old
  simpa [leftStop,md] using pass

theorem lowPass (md : q.mode=1) (h : Sound z c) (cv : contains c.mask u)
    (ok : beforeNew D n = true ∨
      Rear.run (reply c q z 1 (target c 1) D n) (pack u) s n = true) :
    boundNext c q profile (leftRule (prepared c true) (rearBound c) q 2 (target c 1)) u s D n 0=true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases short : beforeNew D n=true
  · exact .inl short
  right
  refine Rear.runOK c (reply c q z 1 (target c 1) D n) rfl h.1 h.2
    (by simp [lo,md]) ?_ (rearCap c) (by omega) cv (ok.resolve_left short)
  intro w t x i y _ done
  rcases done with low|yes
  · change x < 24-D at low
    have lt : D+x<29 := by omega
    exact decide_eq_true (.inr (.inl lt))
  have pass := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2).resolve_left short
  simpa [boundStop,md] using pass

theorem twoPass (md : q.mode=1) (h : Sound z c) (cv : contains c.mask u)
    (ok : n<21 ∨ D<22 ∨ Rear.run (reply c q z 2 (target c 2) D n) (pack u) s n=true) :
    rightStop c q 2 (leftRule (prepared c true) (rearBound c) q 2 (target c 2)) u s D n 0=true := by
  apply Bool.or_eq_true_iff.mpr
  rcases ok with short|low|go
  · exact .inl (decide_eq_true (.inl short))
  · exact .inl (decide_eq_true (.inr (.inl low)))
  right
  refine Rear.runOK c (reply c q z 2 (target c 2) D n) rfl h.1 h.2
    (by simp [lo,md]) ?_ (rearCap c) (by omega) cv go
  intro w t x i y _ done
  rcases done with low|yes
  · change x < minD 2-D at low
    exact decide_eq_true (.inr (.inl (by omega)))
  change leftStop c q 2 D 0 t x i 0=true at yes
  simpa [leftStop,md] using yes
end Seven.Bell
