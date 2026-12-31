import SevenPlus.MicroLineSound
import SevenPlus.LossPrices
namespace Seven.SoloLoss
open ClassTree Prefix
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def origin : V := ⟨[0,1,2,3,4,5],by decide⟩

theorem normOrigin (v : V) : Rename.state (Rename.normalize v) v = origin := by
  have h := congrArg (List.take 6) (Rename.normalized v)
  apply Subtype.ext
  unfold completed at h
  have len := (Rename.state (Rename.normalize v) v).property.1
  rw (occs := .pos [1]) [←len] at h
  rw [List.take_left] at h
  exact h

theorem lineSimple (v : V) : simple cls (visits (v,6)) := by
  have base : ((visits (origin,6)).map cls).Nodup := by decide +kernel
  have h : simple cls (visits (Rename.row (Rename.normalize v) (v,6))) := by
    simpa [Rename.row,normOrigin,simple] using base
  simpa only [Rename.visits_map,Rename.simple_map] using h

private theorem width (v : V) (n : Nat) (h : Micro.Seams (v,n) (v,n) []) : n=5 := by
  have close := (Rename.seam_map (Rename.normalize v) (v,n) (v,n)).trans h.2
  simp only [Rename.row,normOrigin] at close
  have sz := h.1
  change 1 ≤ n ∧ n ≤ 6 at sz
  have check : ∀ i : Fin 7, seam (origin,i.val) (origin,i.val)=2 → i.val=5 := by decide +kernel
  exact check ⟨n,by omega⟩ close

theorem costTwo (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (h : cycleCost w=2) :
    ∃ v, (visits (v,5)).Perm w := by
  obtain ⟨sp,two⟩ := Micro.treeCycles q.tree _ mem
  obtain ⟨⟨v,n⟩,rs,rot,seams⟩ := Micro.packLight w sp two ((Micro.noHeavy q hi lb).2 _ mem) (by omega)
  have c := Micro.costProfile seams
  rw [rot.cost,h] at c
  have empty : rs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at c;omega)
  subst rs
  rw [width v n seams] at rot
  exact ⟨v,by simpa [states] using rot.perm⟩
end Seven.SoloLoss
