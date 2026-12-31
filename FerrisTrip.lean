import FerrisMask
import FerrisFuel
namespace Seven.PositiveBridge.Ferris
open ClassTree Dense Prefix Slab Sprint WholeGate

def base (r : Row) := raw (Index.vId r.1) r.2

theorem baseSpec (r : Row) (h : sized r) :
    (∀ i, (base r).mask.testBit i = true ↔ i ∈ (visits r).map (Index.cId ∘ cls)) ∧
    (base r).last = Index.vId (last r) := by
  obtain ⟨hit,_,stop,_⟩ := rowInfoF 0 0 (fun _ => 1) r h
  unfold base raw
  rw [Quick.klass_eq]
  exact ⟨hit,stop⟩

theorem routeFound {root : V} (a : Search) (c : Code) (f d : Nat) (eq : a.pay = grid (entry c f d))
    (ts : List Row) (route : Micro.Route x ts root)
    (valid : Fast.valid c.ordinary (ts.map liftRow))
    (fresh : ∀ i ∈ ts.map liftRow, used &&& (Fast.info c.ordinary i).mask = 0)
    (coveredU : covered c mask used) (cap : z ≤ 1) (zero : 0 < z → used.testBit 720 = true)
    (pre : List Row) (b : marked mask pre)
    (lo : 28 ≤ (pre++ts).length) (hi : (pre++ts).length ≤ 118)
    (up : ∀ r l, pre++ts = r++l → 0 < balance a c f d r)
    (endOk : 28 ≤ pre.length → x=root → a.final (pack mask) pre.length = true)
    (h : ∀ r rest, ts=r::rest → ∃ fuel k, r.2 ≤ k ∧ k ≤ 6 ∧
       FastSweep.Permit a (key (Index.vId root) 0) fuel pre.length (key (Index.vId x) k) mask
         z (balance a c f d pre).toNat) :
    ∃ m, marked m (pre++ts) ∧ a.final (pack m) (pre++ts).length = true := by
  induction ts generalizing pre x used mask z with
  | nil =>
    simp only [List.append_nil] at lo ⊢
    exact ⟨_,b,endOk lo route⟩
  | cons r ts ih =>
    obtain ⟨rfl,sz,v,seam,ne,tail⟩ := route
    obtain ⟨j,hj,link⟩ := Index.next_eq _ _ ne seam
    let tagged := Fast.info c.ordinary (liftRow r)
    let cell := base r
    let rate := cost c f d (Index.vId r.1) r.2
    have rel : covered c cell.mask tagged.mask := by
      have p := (priceInfo c (Index.vId r.1) r.2).2.2.1
      rw [info_eq] at p
      exact p
    have edge : Index.vId v ∈ starts cell.last := by
      rw [show cell.last = Index.vId (last r) from (baseSpec _ sz).2,←link]
      exact there _ _ hj
    have unused : used &&& tagged.mask = 0 := fresh _ (.head _)
    have good : tagged.distinct = true := (valid.1 _ (.head _)).2.2.2.1
    have zeros : z+rate.zeros ≤ 1 ∧ (0 < z+rate.zeros → (used ||| tagged.mask).testBit 720 = true) := by
      have ho : info c (Index.vId r.1) r.2 = tagged := by rw [info_eq];rfl
      have s := newZeros c z used cap zero (Index.vId r.1) r.2 (by rw [ho];exact good)
        (by rw [ho];exact unused)
      rw [ho,←(bill c f d (Index.vId r.1) r.2).2.1] at s
      exact s
    have carry : ∀ i ∈ ts.map liftRow, (used ||| tagged.mask) &&& (Fast.info c.ordinary i).mask = 0 := by
      intro i m
      rw [Nat.and_or_distrib_right,fresh i (.tail _ m),(List.pairwise_cons.mp valid.2.1).1 i m]
      rfl
    obtain ⟨fuel,k,hle,hmax,check⟩ := h r ts rfl
    let p := pre++[r]
    have same : pre++r::ts = p++ts := by simp [p]
    have prev := up pre _ rfl
    rw [same] at up hi lo ⊢
    have plus := up p ts rfl
    have diff : balance a c f d p = balance a c f d pre + rate.pay - fare a pre.length :=
      moreBalance _ _ _ _ pre sz
    have len : p.length = pre.length+1 := by simp [p]
    have bal : (balance a c f d p).toNat = (balance a c f d pre).toNat + rate.pay - fare a pre.length := by omega
    have live : fare a pre.length < (balance a c f d pre).toNat + rate.pay := by omega
    obtain ⟨endYes,child⟩ := FastSweep.proceedFast a c f d _ fuel _ _ _ _ _ r.2 k (Index.vId v)
      eq check sz.1 hle hmax live zeros.1 (coveredU.apart rel unused) edge
    have bits : marked (mask ||| cell.mask) p := by
      intro l
      have hit := (baseSpec _ sz).1 l
      rw [Nat.testBit_or,Bool.or_eq_true,b,hit]
      simp [p,states]
    apply ih tail (Fast.tailValid valid) carry (coveredU.union rel) zeros.1 zeros.2 p bits lo hi up
    · intro bound back
      rw [len]
      exact endYes (by omega) (congrArg Index.vId back)
    · intro next more split
      have sz' := (Fast.tailValid valid).1 (liftRow next) (by simp [split])
      have cov : covered c (base next).mask (Fast.info c.ordinary (liftRow next)).mask := by
        have w := (priceInfo c (Index.vId next.1) next.2).2.2.1
        rw [info_eq] at w;exact w
      have pair := (List.pairwise_cons.mp valid.2.1).1 (liftRow next) (by simp [split])
      have dis := rel.apart cov pair
      have dst : v = next.1 := (show Micro.Route v (next::more) root by rwa [←split]).1
      have le : next.2 ≤ limit cell.mask (Index.vId v) 6 := by
        rw [dst];exact limit_low _ _ _ _ sz'.2.2.1 dis
      have hl : pre.length+1 < 118 := by simp only [List.length_append,split,List.length_cons] at hi;omega
      obtain ⟨m,yes⟩ := child hl
      refine ⟨m,_,le,limit_high _ _ _,?_⟩
      rw [len,bal]
      exact yes
end Seven.PositiveBridge.Ferris
