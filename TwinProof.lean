import TwinGate
import ThirdProof
namespace Seven.PositiveBridge.High.Twin
open Cuts
theorem avoids (run : tables ps cs) (h : Candidate q) (mem : j∈q.ws)
    (pos : 0 < gain j) (s : InRange j) :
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
  obtain ⟨large,_,_,⟨rs,y,o⟩,_⟩ := s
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
    simp [need,p,qty,visits,pathLength,pathSize,o.mass,P]
  change (!need p (pathOf P rs) || book cs (pathOf P rs)) = true at hit
  simp only [matched,Bool.not_true,Bool.false_or] at hit
  exact rejectBetter cs good choose (by rw [h.2.2.1];omega) o P hit
end Seven.PositiveBridge.High.Twin
