import SoloTwo
import ClaimFocus
namespace Seven.SoloLoss
open ClassTree Prefix
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def partner (n : Nat) (f g : Fin 7) : V :=
  let vals := (rotate origin (n-1)).val.drop 2 ++ [f,g]
  if h : vals.length=6 ∧ vals.Nodup then ⟨vals,h⟩ else origin

def ls (v : V) (n : Nat) := (visits (v,n)).map cls

def GoodThree (v y : V) (n k : Nat) :=
  (n+k=4 ∧ ls y k ⊆ ls v 6) ∨
  (n+k=10 ∧ ls v 6 ++ ls y 6 ⊆ ls v n ++ ls y k) ∨
  (n=5 ∧ k=5 ∧ y.val = v.val.take 4 ++ (v.val.drop 4).reverse)

instance (v y : V) (n k : Nat) : Decidable (GoodThree v y n k) := by
  unfold GoodThree;infer_instance

theorem casesOrigin : ∀ i j : Fin 6, ∀ f g : Fin 7,
    let n := i.val+1
    let k := j.val+1
    let y := partner n f g
    seam (origin,n) (y,k) = 2 → seam (y,k) (origin,n) = 2 →
    (ls origin n ++ ls y k).Nodup → GoodThree origin y n k := by native_decide

theorem atOrigin (y : V) (n k : Nat) (hx : sized (origin,n)) (hy : sized (y,k))
    (go : seam (origin,n) (y,k) = 2) (back : seam (y,k) (origin,n)=2)
    (sp : (ls origin n ++ ls y k).Nodup) : GoodThree origin y n k := by
  have h := search_ok (rotate origin (n-1)).val y.val 6
  change Fits _ _ (seam (origin,n) (y,k)) at h
  rw [go,fits_iff] at h
  obtain ⟨a,b,c,d,f,g,eq⟩ := sixLetters y
  have matchY : partner n f g = y := by
    have ids : (rotate origin (n-1)).val.drop 2 ++ [f,g] = y.val := by simp [h,eq]
    simp [partner,ids,y.property]
  change 1 ≤ n ∧ n ≤ 6 at hx
  change 1 ≤ k ∧ k ≤ 6 at hy
  have useCases := casesOrigin ⟨n-1,by omega⟩ ⟨k-1,by omega⟩ f g
  simp only [show n-1+1=n by omega,show k-1+1=k by omega,matchY] at useCases
  exact useCases go back sp

theorem ls_move (P : Rename.Perm) (v : V) (n : Nat) :
    ls (Rename.state P v) n = (ls v n).map (Rename.cell P) := by
  change (visits (Rename.row P (v,n))).map cls = _
  rw [Rename.visits_map,Rename.classes_map]
  rfl

theorem GoodThree.move (P : Rename.Perm) (h : GoodThree v y n k) :
    GoodThree (Rename.state P v) (Rename.state P y) n k := by
  have contain (a b : List K) (le : a ⊆ b) :
      a.map (Rename.cell P) ⊆ b.map (Rename.cell P) := by
    intro c hc
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hc
    exact List.mem_map.mpr ⟨e,le m,rfl⟩
  unfold GoodThree
  rw [ls_move,ls_move,ls_move,ls_move]
  rcases h with h|h|h
  · exact .inl ⟨h.1,contain _ _ h.2⟩
  · exact .inr (.inl ⟨h.1,by simpa using contain _ _ h.2⟩)
  · exact .inr (.inr ⟨h.1,h.2.1,by simp [Rename.state,h.2.2,List.map_take,List.map_drop]⟩)

theorem three (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (h : cycleCost w=3) :
    ∃ v y n k, 1 ≤ n ∧ n ≤ 6 ∧ 1 ≤ k ∧ k ≤ 6 ∧
      (visits (v,n) ++ visits (y,k)).Perm w ∧ PositiveBridge.Closed w [(v,n),(y,k)] ∧ GoodThree v y n k := by
  obtain ⟨sp,two⟩ := Micro.treeCycles q.tree _ mem
  obtain ⟨⟨v,n⟩,rs,rot,seams⟩ := Micro.packLight w sp two ((Micro.noHeavy q hi lb).2 _ mem) (by omega)
  have c := Micro.costProfile seams
  rw [rot.cost,h,List.length_cons] at c
  obtain ⟨⟨y,k⟩,rfl⟩ := List.length_eq_one_iff.mp (show rs.length=1 by omega)
  have pm : (visits (v,n) ++ visits (y,k)).Perm w := by simpa [states] using rot.perm
  have cl : PositiveBridge.Closed w [(v,n),(y,k)] :=
    ⟨rot,v,Micro.closedRoute seams ((rot.perm.map cls).nodup_iff.mpr sp) (by simp)⟩
  obtain ⟨sz,go,sz',back⟩ := seams
  refine ⟨v,y,n,k,sz.1,sz.2,sz'.1,sz'.2,pm,cl,?_⟩
  let P := Rename.normalize v
  let z := Rename.state P y
  have ev : Rename.row P (v,n) = (origin,n) := Prod.ext (normOrigin v) rfl
  have ey : Rename.row P (y,k) = (z,k) := rfl
  have toZ := (Rename.seam_map P _ _).trans go
  have fromZ := (Rename.seam_map P _ _).trans back
  rw [ev,ey] at toZ fromZ
  have same := (Rename.simple_map P _).mpr ((pm.map cls).nodup_iff.mpr sp)
  rw [List.map_append,←Rename.visits_map,←Rename.visits_map,ev,ey] at same
  have met := atOrigin z n k sz sz' toZ fromZ (by simpa [ls,simple] using same)
  rw [←normOrigin v] at met
  simpa [P,z] using met.move P.symm
end Seven.SoloLoss
