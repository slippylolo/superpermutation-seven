import SevenPlus.SoleSound

namespace Seven.Sole
open ClassTree Payment

private theorem leftover {p : K → Nat} {u : List V} (rest : Cuts.Strings)
    (hg : ∀ v ∈ rest, Cuts.good v) (one : ∀ v ∈ rest, atMostOne cls u v)
    (nonempty : rest ≠ []) (cap : m ≤ 100000) (cheap : cheapTest p u 100000 m) :
    sum (value p) rest ≤ 100000 * sum Cuts.charge rest - 100000 + m := by
  cases rest with
  | nil => contradiction
  | cons a xs =>
    have h := cheap a (hg a (by simp)) (one a (by simp))
    have pay := paySum (value p) Cuts.charge 100000 xs (by
      intro v hv
      have := cheap v (hg v (.tail _ hv)) (one v (.tail _ hv))
      rw [Cuts.charge]
      omega)
    rw [cons,cons,Cuts.charge]
    omega

theorem noAlone (tree : attaches cls (hits cls w) []) (sp : simple cls w)
    (h : Cuts.Partition w ks) (cap : Cuts.total Cuts.charge ks ≤ 137)
    (many : 2 ≤ ks.length) (hit : u ∈ ks) (pay : excludes u) : False := by
  obtain ⟨p,m,limit,z,hc,strict⟩ := pay
  obtain ⟨l,r,eq⟩ := List.append_of_mem hit
  let rest := l++r
  have pm : ks.Perm (u::rest) := by rw [eq]; exact List.perm_middle
  have flat : (u::rest).flatten.Perm w := by rw [←h.flatten]; exact pm.symm.flatten
  have one := (otherPieces u rest w sp flat).2
  have gr := fun v hv => h.allGood v (pm.mem_iff.mpr (.tail _ hv))
  have ne : rest ≠ [] := by
    have len := pm.length_eq
    intro e
    rw [e] at len
    simp only [List.length_cons,List.length_nil] at len
    omega
  have residual := leftover rest gr one ne limit hc
  have b := (rerootBound p w [] tree w [] (.refl _)).1
  have ve : value p w = value p (u::rest).flatten := permSum _ (flat.symm.map cls)
  rw [nil,ve,valueFlat,cons,z] at b
  change sum Cuts.charge ks ≤ 137 at cap
  rw [permSum Cuts.charge pm,cons,Cuts.charge] at cap
  omega

open Cuts.Early
def three (ks ss ws ps : Cuts.Strings) :=
  (∃ u, longTest (ks++ss) u) ∨
  (∃ u, singleTest (ks++ss) (Cuts.total cycleCost ps) u) ∨
  (∃ u v, pairTest ks ss ws (Cuts.total cycleCost ps) u v)

theorem firstThree (cs : List Card) (cov : tests cs) (decision : cs.all valid)
    (ledger : Cuts.Ledger w ws ks ss ps act)
    (sp : simple cls w) (tree : attaches cls (hits cls w) ws)
    (low : Cuts.discounted w ws ≤ 136) : three ks ss ws ps := by
  rcases alternatives ledger sp tree low with a|b|c|⟨no,cut,n,u,m,r,score⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr c)
  subst ws
  have h := ledger.charges
  rw [cut,List.append_nil] at h
  have passive := ledger.nonnegative.1
  exact False.elim (noAlone tree sp ledger.kernel (by omega) n m
     (sixteen cs cov decision u (ledger.kernel.allGood u m) r (by omega)))

end Seven.Sole
