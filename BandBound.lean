import BandSound
namespace Seven.LowLoss.Band
open ClassTree Reflection WholeGate
def Spending (p : K → Nat) (a : List V) (U fee mn d : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    mn ≤ cycleCost w → cycleCost w ≤ 72 → d ≤ Micro.loss w → Payment.newValue p w ≤ U*(cycleCost w-1)+fee

theorem check_ok (c : Code) (limit minCost minLoss : Nat) (ok : check c limit minCost minLoss = true)
    (key : c.fixed a) (pay : c.payable=true) :
    Spending (Dense.price c.p) a c.unit limit minCost minLoss := by
  intro w one sp sz light lo hi loss
  have := raw c key pay ok sp sz light one lo hi loss
  unfold Payment.newValue
  omega

theorem Spending.rename (P : Rename.Perm) (h : Spending p (a.map (Rename.state P)) U fee mn d) :
    Spending (Rename.pull P p) a U fee mn d := by
  intro w one sp sz light lo hi loss
  have b := h _ (Rename.one_map P one) ((Rename.simple_map P w).mpr sp)
    (by simpa using sz) (Micro.lightMove P light) (by simpa using lo) (by simpa using hi) (by simpa [Micro.loss] using loss)
  simpa [Rename.newValue_map] using b

theorem Spending.replace (h : Spending p a U fee mn d) (eq : ∀ i, hits cls a i ↔ hits cls b i) :
    Spending p b U fee mn d := by
  intro w one
  exact h w (fun i j ai wi aj wj => one i j ((eq i).mp ai) wi ((eq j).mp aj) wj)

theorem Spending.reflect (h : Spending p (flip a) U fee mn d) :
    Spending (MovePrice.reflected p) a U fee mn d := by
  intro w one sp sz light lo hi loss
  have sym : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,rev_delta]
  have ll : Cuts.light (flip w) 2 := by
    rw [Cuts.light_iff,tour_flip _ sym,←Cuts.light_iff]
    exact light
  have b := h _ (MovePrice.one_flip one) (rev_simple w sp) (by simpa using sz)
    ll (by simpa using lo) (by simpa using hi) (by simpa [Micro.loss] using loss)
  simpa [MovePrice.newValue_flip] using b

theorem Spending.back (x : V) (r : Bool) (h : Spending p (a.map (MovePrice.trans x r)) U fee mn d) :
    Spending (Rename.pull (Rename.normalize x).symm (if r then MovePrice.reflected p else p))
      a U fee mn d := by
  let P := (Rename.normalize x).symm
  cases r with
  | false => exact h.rename P
  | true =>
    have he : Spending p (flip (a.map (Rename.state P))) U fee mn d := by
      apply h.replace
      intro i
      simp [hits,Reflection.flip,List.map_map,Function.comp_def,MovePrice.trans,P]
    exact he.reflect.rename P
end Seven.LowLoss.Band
