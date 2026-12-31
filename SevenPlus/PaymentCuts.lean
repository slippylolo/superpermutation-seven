import SevenPlus.Payment
import SevenPlus.Cuts

namespace Seven.Payment
open ClassTree
variable (p : K → Nat)

theorem cycleInfo (R : K → Prop) (ws : List (List V)) (tree : attaches cls R ws) :
    ∀ w ∈ ws, simple cls w ∧ 2 ≤ w.length := by
  induction ws generalizing R with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨sp,one,fresh,next⟩ := tree
    have size : 2 ≤ w.length := by
      obtain ⟨a,h⟩ := one
      obtain ⟨ra,ha⟩ := (h a).mpr rfl
      obtain ⟨b,hb,nb⟩ := fresh
      cases w with
      | nil => simp [hits] at ha
      | cons x xs =>
        cases xs with
        | nil => simp [hits] at ha hb; grind
        | cons y ys => simp
    intro v hv
    rcases List.mem_cons.mp hv with eq | mem
    · subst v; exact ⟨sp,size⟩
    · exact ih _ next v mem

theorem valueFlat (ss : Cuts.Strings) : value p ss.flatten = sum (value p) ss := by
  induction ss with
  | nil => simp [value]
  | cons a ss ih => simp [ih]

theorem pieceOne (q w : List V) (ss : Cuts.Strings) (perm : ss.flatten.Perm w)
    (one : atMostOne cls q w) (s : List V) (mem : s ∈ ss) : atMostOne cls q s := by
  have sub : ∀ a, hits cls s a → hits cls w a := by
    intro a ha
    obtain ⟨x,hx,e⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨x,perm.mem_iff.mp (List.mem_flatten.mpr ⟨s,mem,hx⟩),e⟩
  exact fun a b qa sa qb sb => one a b qa (sub a sa) qb (sub b sb)

def cheapTest (q : List V) (U M : Int) :=
  ∀ s, Cuts.good s → atMostOne cls q s → value p s ≤ U*openCost s+M

def pureTest (q : List V) (U ε : Int) :=
  ∀ w, simple cls w → w.length = 6 → cycleCost w = 1 → atMostOne cls q w →
    newValue p w ≤ U+ε

theorem pieces (q w : List V) (ss : Cuts.Strings) (U M : Int)
    (hm : M ≤ U) (test : cheapTest p q U M)
    (one : atMostOne cls q w) (ne : ss ≠ []) (perm : ss.flatten.Perm w)
    (good : ∀ s ∈ ss, Cuts.good s) :
    value p w ≤ U*sum Cuts.charge ss - U + M := by
  have eq : value p w = value p ss.flatten := permSum _ (perm.symm.map cls)
  rw [eq,valueFlat]
  have bound : ∀ s ∈ ss, value p s ≤ U*Cuts.charge s - U + M := by
    intro s hs
    have := test s (good s hs) (pieceOne q w ss perm one s hs)
    rw [Cuts.charge,Int.mul_add]
    omega
  cases ss with
  | nil => contradiction
  | cons a ss =>
    have := bound a (by simp)
    have := paySum (value p) Cuts.charge U ss (by
      intro s hs
      have := bound s (by simp [hs])
      omega)
    rw [cons,cons,Int.mul_add]
    omega

theorem openTest (q w : List V) (U M : Int) (hu : 0 ≤ U) (hm : M ≤ U)
    (test : cheapTest p q U M) (one : atMostOne cls q w)
    (ne : w ≠ []) (sp : simple cls w) : value p w ≤ U*openCost w+M := by
  obtain ⟨ss,h⟩ := Cuts.openPartition w ne sp
  have := pieces p q w ss U M hm test one h.nonempty (by rw [h.flatten]) h.allGood
  have c := h.cost
  change openCost w = sum Cuts.charge ss - 1 + _ at c
  have := Int.mul_le_mul_of_nonneg_left (show sum Cuts.charge ss ≤ openCost w+1 by omega) hu
  rw [Int.mul_add] at this
  omega

theorem attachedTest (q w : List V) (U M ε : Int)
    (hu : 0 ≤ U) (hm : M ≤ U) (he : 0 ≤ ε)
    (test : cheapTest p q U M) (pure : pureTest p q U ε)
    (one : atMostOne cls q w) (sp : simple cls w) (len : 2 ≤ w.length) :
    newValue p w ≤ (U+ε)*cycleCost w := by
  obtain ⟨pos,six⟩ := pureSize w sp len
  by_cases eq : cycleCost w = 1
  · simpa [eq] using pure w sp (six eq) eq one
  · obtain ⟨ss,h⟩ := Cuts.cyclePartition w sp len eq
    have := pieces p q w ss U M hm test one h.nonempty h.perm h.allGood
    have c := h.cost
    change cycleCost w = sum Cuts.charge ss + _ + _ at c
    have : 0 ≤ Cuts.surcharge w := by unfold Cuts.surcharge; split <;> omega
    have := Int.mul_le_mul_of_nonneg_left (show sum Cuts.charge ss ≤ cycleCost w by omega) hu
    have := Int.mul_nonneg he (show 0 ≤ cycleCost w by omega)
    rw [newValue,Int.add_mul]
    omega

theorem cyclePrices (path q : List V) (ws rest : List (List V))
    (ne : path ≠ []) (sp : simple cls path)
    (tree : attaches cls (hits cls path) ws) (perm : ws.Perm (q::rest))
    (U M ε : Int) (hu : 0 ≤ U) (hm : M ≤ U) (he : 0 ≤ ε)
    (test : cheapTest p q U M) (pure : pureTest p q U ε)
    (zero : ∀ i, hits cls q i → p i = 0) :
    U*cycleCost q + full p - M - ε*sum cycleCost rest ≤ U*cost delta path ws := by
  have h := cycleRoot p path q ws rest tree perm U ε M (by
    intro one
    have := openTest p q path U M hu hm test one ne sp
    unfold newValue
    omega) (by
    intro w hw one
    obtain ⟨a,b⟩ := cycleInfo _ _ tree w (perm.mem_iff.mpr (by simp [hw]))
    exact attachedTest p q w U M ε hu hm he test pure one a b)
  rw [zeroValue p q zero] at h
  omega

theorem pathPrices (path : List V) (ws : List (List V))
    (tree : attaches cls (hits cls path) ws)
    (U M ε : Int) (hu : 0 ≤ U) (hm : M ≤ U) (he : 0 ≤ ε)
    (test : cheapTest p path U M) (pure : pureTest p path U ε) :
    U*openCost path + full p - value p path - ε*sum cycleCost ws ≤ U*cost delta path ws := by
  have h := pathRoot p path ws tree U ε (by
    intro w hw one
    obtain ⟨a,b⟩ := cycleInfo _ _ tree w hw
    exact attachedTest p path w U M ε hu hm he test pure one a b)
  rw [Int.add_mul] at h
  rw [treeCost,Int.mul_add]
  omega

end Seven.Payment
