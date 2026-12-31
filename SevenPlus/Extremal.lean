import SevenPlus.Accounts

namespace Seven.Cuts
open ClassTree

def seamUnits (x y : V) := delta x y - 2

private theorem cheapUnits (p : List V) (hc : cheap p) :
    path seamUnits p = 0 ∧ path extra p = 0 := by
  induction p with
  | nil => simp [path]
  | cons x xs ih =>
    cases xs with
    | nil => simp [path]
    | cons y ys =>
      obtain ⟨a,b⟩ := ih hc.2
      have := hc.1
      simp only [path,seamUnits,extra,a,b]
      omega

theorem Partition.seams (h : Partition p ss) :
    path seamUnits p + 1 = ss.length + path extra p := by
  induction h with
  | last g =>
    obtain ⟨a,b⟩ := cheapUnits _ g.2.2
    simp [a,b]
  | cut g large _ ih =>
    obtain ⟨a,b⟩ := cheapUnits _ g.2.2
    simp only [pathJoin,seamUnits,extra,a,b,List.length_cons]
    omega

theorem Forest.noActive (h : Forest ws ss ps as) (zero : total surcharge ws = 0)
    (np : ∀ w ∈ ws, gain w ≤ 0) : ss = [] ∧ ps = ws ∧ as = [] := by
  induction h with
  | nil => simp
  | @skip w ws ss ps as pass _ _ ih =>
    have eq : surcharge w = 0 := by simp [surcharge,pass.1]
    rw [total_cons,eq,Int.zero_add] at zero
    obtain ⟨a,b,c⟩ := ih zero (fun u hu => np u (List.mem_cons_of_mem _ hu))
    exact ⟨a,congrArg _ b,c⟩
  | @take w ts ws ss ps as act _ rest _ =>
    have nonneg := rest.accounts.2.2.1
    have lightW : light w 2 := by
      by_cases h : light w 2
      · exact h
      · have eq : surcharge w = 1 := by simp [surcharge,h]
        rw [total_cons,eq] at zero
        omega
    exact False.elim (act ⟨lightW,np w (by simp)⟩)

theorem Ledger.extremal (h : Ledger p ws ks ss ps as)
    (lo : 137 ≤ discounted p ws) (hi : cost delta p ws ≤ 137)
    (np : ∀ w ∈ ws, gain w ≤ 0) :
    ss = [] ∧ ps = ws ∧ as = [] ∧ cost delta p ws = 137 ∧
    path extra p = 0 ∧ path seamUnits p ≤ 12 ∧
    38 ≤ 5*(p.length : Int)-26*openCost p := by
  have nn := h.nonnegative
  have disc : discounted p ws = cost delta p ws - (path extra p + tours extra ws : Nat)
    - total surcharge ws := rfl
  have zero : total surcharge ws = 0 := by omega
  obtain ⟨es,ep,ea⟩ := h.cycles.noActive zero np
  refine ⟨es,ep,ea,by omega,by omega,?_⟩
  have density := stringsDensity _ h.kernel.allGood
  have cap := h.classes
  have ch := h.charges
  have base := h.kernel.cost
  have seams := h.kernel.seams
  have massK : total mass ks = (p.length : Int) := by rw [total_mass,h.kernel.flatten]
  simp only [es,ea,List.append_nil,List.length_nil] at ch cap
  omega

theorem extremal (ne : p ≠ []) (sp : simple cls p) (t : attaches cls (hits cls p) ws)
    (lo : 137 ≤ discounted p ws) (hi : cost delta p ws ≤ 137)
    (np : ∀ w ∈ ws, gain w ≤ 0) :
    path extra p = 0 ∧ path (fun a b => delta a b - 2) p ≤ 12 ∧
      38 ≤ 5*(p.length : Int)-26*openCost p := by
  obtain ⟨ks,ss,ps,as,h⟩ := treeLedger p ws ne sp t
  exact (h.extremal lo hi np).2.2.2.2

end Seven.Cuts
