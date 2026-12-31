import SevenPlus.PaymentCuts
namespace Seven.Payment
open ClassTree

def denseCertificates (U : Int) :=
  ∀ s, Cuts.good s → openCost s ≤ 134 → 16*Cuts.charge s ≤ 3*(s.length : Int) →
    ∃ p, cheapTest p s U U ∧ pureTest p s U 0 ∧
      U*134 < U*openCost s + full p - value p s

theorem sumNonneg {α : Type} (f : α → Int) (xs : List α)
    (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ sum f xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    rw [cons]
    omega

theorem restrictOne {s w v : List V} (sub : ∀ a, hits cls s a → hits cls w a)
    (one : atMostOne cls w v) : atMostOne cls s v :=
  fun a b sa va sb vb => one a b (sub a sa) va (sub b sb) vb

theorem otherPieces (s : List V) (rest : Cuts.Strings) (w : List V)
    (sp : simple cls w) (pm : (s::rest).flatten.Perm w) :
    (∀ a, hits cls s a → hits cls w a) ∧ (∀ v ∈ rest, atMostOne cls s v) := by
  have nd := (pm.map cls).nodup_iff.mpr sp
  simp only [List.flatten_cons,List.map_append] at nd
  have apart := (List.nodup_append.mp nd).2.2
  constructor
  · intro a ha
    apply (pm.map cls).mem_iff.mp
    simp only [List.flatten_cons,List.map_append,List.mem_append]
    exact .inl ha
  · intro v hv a b sa va _ _
    obtain ⟨x,hx,e⟩ := List.mem_map.mp va
    have ha : a ∈ rest.flatten.map cls :=
      List.mem_map.mpr ⟨x,List.mem_flatten.mpr ⟨v,hv,hx⟩,e⟩
    exact False.elim (apart a sa a ha rfl)

theorem sparseSum (ss : Cuts.Strings)
    (h : ∀ s ∈ ss, 3*(s.length : Int) < 16*Cuts.charge s) :
    3*sum Cuts.mass ss + ss.length ≤ 16*sum Cuts.charge ss := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    simp only [cons,Cuts.mass,List.length_cons]
    omega

theorem sparsePart (U : Int) (cert : denseCertificates U)
    (w : List V) (ss : Cuts.Strings) (ne : ss ≠ []) (sp : simple cls w)
    (perm : ss.flatten.Perm w) (good : ∀ s ∈ ss, Cuts.good s)
    (cap : sum Cuts.charge ss ≤ 135)
    (outside : ∀ p, cheapTest p w U U → pureTest p w U 0 →
      full p ≤ value p w + U*(135-sum Cuts.charge ss)) :
    3*(w.length : Int) < 16*sum Cuts.charge ss := by
  have all : ∀ s ∈ ss, 3*(s.length : Int) < 16*Cuts.charge s := by
    intro s hs
    obtain ⟨l,r,eq⟩ := List.append_of_mem hs
    let rest := l++r
    have pm : ss.Perm (s::rest) := by rw [eq]; exact List.perm_middle
    have flat : (s::rest).flatten.Perm w := pm.symm.flatten.trans perm
    obtain ⟨sub,one⟩ := otherPieces s rest w sp flat
    have gr : ∀ v ∈ rest, Cuts.good v := fun v hv => good v (pm.mem_iff.mpr (.tail _ hv))
    have pos := sumNonneg Cuts.charge rest (by
      intro v hv
      have := openBound v (gr v hv).2.1
      unfold Cuts.charge openCost
      omega)
    have ce := permSum Cuts.charge pm
    rw [cons,Cuts.charge] at ce
    by_cases dense : 16*Cuts.charge s ≤ 3*(s.length : Int)
    · obtain ⟨p,hc,hp,strict⟩ := cert s (good s hs) (by omega) dense
      have bound := outside p (fun v g o => hc v g (restrictOne sub o))
        (fun v nd len pure o => hp v nd len pure (restrictOne sub o))
      have pay := paySum (value p) Cuts.charge U rest (by
        intro v hv
        have := hc v (gr v hv) (one v hv)
        rw [Cuts.charge,Int.mul_add]
        omega)
      have ve : value p w = value p (s::rest).flatten := permSum _ (flat.symm.map cls)
      rw [ve,valueFlat,cons,ce,Int.mul_sub,Int.mul_add,Int.mul_add] at bound
      omega
    · omega
  have h := sparseSum ss all
  have mass := Cuts.total_mass ss
  change sum Cuts.mass ss = _ at mass
  rw [perm.length_eq] at mass
  have : 0 < ss.length := by cases ss <;> simp_all
  omega

theorem sparseCycles (ws : Cuts.Strings)
    (h : ∀ w ∈ ws, 3*((w.length : Int)-1) ≤ 16*cycleCost w) :
    3*added ws ≤ 16*sum cycleCost ws := by
  induction ws with
  | nil => simp [added]
  | cons w ws ih =>
    have := h w (by simp)
    have := ih (fun v hv => h v (by simp [hv]))
    rw [added,cons]
    omega

theorem tree135 (U : Int) (hu : 0 < U) (cert : denseCertificates U)
    (k : List V) (ws : Cuts.Strings) (ne : k ≠ []) (sp : simple cls k)
    (tree : attaches cls (hits cls k) ws) : 135 ≤ cost delta k ws := by
  by_cases bad : cost delta k ws ≤ 134
  · have info := cycleInfo _ _ tree
    have pos : ∀ w ∈ ws, 0 ≤ cycleCost w := by
      intro w hw
      have := (pureSize w (info w hw).1 (info w hw).2).1
      omega
    have total := treeCost k ws
    have uv : 0 ≤ U := by omega
    have bound : 3*(k.length : Int) < 16*(openCost k+1) := by
      obtain ⟨ss,h⟩ := Cuts.openPartition k ne sp
      have c := h.cost
      change openCost k = sum Cuts.charge ss - 1 + _ at c
      have := sumNonneg cycleCost ws pos
      have := sparsePart U cert k ss h.nonempty sp (by rw [h.flatten]) h.allGood (by omega)
        (by
          intro p hc hp
          have pay := pathPrices p k ws tree U U 0 uv (by omega) (by omega) hc hp
          have lower := Int.mul_le_mul_of_nonneg_left
            (show cost delta k ws - openCost k ≤ 135-sum Cuts.charge ss by omega) uv
          rw [Int.mul_sub] at lower
          omega)
      omega
    have cycles := sparseCycles ws (by
      intro w hw
      obtain ⟨sw,len⟩ := info w hw
      by_cases pure : cycleCost w = 1
      · have := (pureSize w sw len).2 pure
        omega
      · obtain ⟨ss,h⟩ := Cuts.cyclePartition w sw len pure
        have c := h.cost
        change cycleCost w = sum Cuts.charge ss + _ + _ at c
        have sur : 0 ≤ Cuts.surcharge w := by unfold Cuts.surcharge; split <;> omega
        obtain ⟨l,r,eq⟩ := List.append_of_mem hw
        let rest := l++r
        have pm : ws.Perm (w::rest) := by rw [eq]; exact List.perm_middle
        have sub : ∀ v ∈ rest, v ∈ ws := fun v hv => pm.mem_iff.mpr (.tail _ hv)
        have := sumNonneg cycleCost rest (fun v hv => pos v (sub v hv))
        have := permSum cycleCost pm
        rw [cons] at this
        have := sparsePart U cert w ss h.nonempty sw h.perm h.allGood (by omega) (by
          intro p hc hp
          have pay := cycleRoot p k w ws rest tree pm U 0 U (by
            intro one
            have := openTest p w k U U uv (by omega) hc one ne sp
            unfold newValue
            omega) (by
            intro v hv one
            obtain ⟨sv,lv⟩ := info v (sub v hv)
            exact attachedTest p w v U U 0 uv (by omega) (by omega) hc hp one sv lv)
          have lower := Int.mul_le_mul_of_nonneg_left
            (show cost delta k ws - cycleCost w+1 ≤ 135-sum Cuts.charge ss by omega) uv
          rw [Int.mul_add,Int.mul_sub] at lower
          omega)
        omega)
    have cover := countTree cls catalogue.univ catalogue.nodup catalogue.full ws (k.map cls) sp tree
    simp only [List.length_map,catalogue.size] at cover
    omega
  · omega

theorem conditional5899 (U : Int) (hu : 0 < U) (cert : denseCertificates U) :
    Almanac.LowerBoundAt 7 5899 :=
  transfer 135 (tree135 U hu cert)
end Seven.Payment
