import Escape
import StrictSound
namespace Seven.PositiveBridge.Escape
open WholeGate Quick Dense ClassTree Prefix
variable {W : Nat} {accept : Nat → Nat → Bool}

theorem proceed (c : Code) (i f v u n b g k j a : Nat)
    (ok : move accept c W (populate c) i f v u n b g k = true)
    (pos : 0 < j) (le : j ≤ k)
    (good : (c.ordinary.get v j).distinct = true)
    (fresh : u &&& (c.ordinary.get v j).mask = 0)
    (live : c.unit < g+(c.ordinary.get v j).pay)
    (edge : ∃ l < 5, c.ordinary.next (c.ordinary.get v j).last l = a) :
    let h := u ||| (c.ordinary.get v j).mask
    let gain := g+(c.ordinary.get v j).pay-c.unit
    (Strict.clear W i a (n+1) (b+j) gain = true ∨ accept (n+2) h = true) ∧
      (n+1 < 118 → ∃ f', move accept c W (populate c) i f' a h (n+1) (b+j) gain 6 = true) := by
  induction f generalizing k with
  | zero => contradiction
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [move,rows_eq,targets_eq] at ok
      have small := Dense.Encoding.monotone Index.cls c.p v j (k+1) le
      change (c.ordinary.get v j).pay ≤ (c.ordinary.get v (k+1)).pay at small
      simp only [ite_eq_right (show ¬g+(c.ordinary.get v (k+1)).pay ≤ c.unit by omega),
        Bool.and_eq_true] at ok
      by_cases top : j = k+1
      · subst j
        let r := c.ordinary.get v (k+1)
        let z := g+r.pay-c.unit
        let fit := fun a => (Strict.clear W i a (n+1) (b+(k+1)) z ||
            accept (n+2) (u ||| r.mask)) &&
          (n+1 == 118 || move accept c W (populate c) i f a (u ||| r.mask) (n+1) (b+(k+1)) z 6)
        have first : (!r.distinct || u &&& r.mask != 0 || Fast.all5 (fun l => fit (c.ordinary.next r.last l))) = true :=
          ok.1
        have h : Fast.all5 (fun l => fit (c.ordinary.next r.last l)) = true := by
          simpa [r,good,fresh] using first
        obtain ⟨l,lo,link⟩ := edge
        have hit := Fast.all5_ok h _ lo
        rw [link] at hit
        obtain ⟨e,more⟩ := Bool.and_eq_true_iff.mp hit
        refine ⟨Bool.or_eq_true_iff.mp e,fun lt => ⟨f,?_⟩⟩
        simpa [show n ≠ 117 by omega] using more
      · exact ih _ ok.2 (by omega)

def marked (c : Code) (mask : Nat) (xs : List Prefix.Row) :=
  ∀ j, mask.testBit j = true ↔ j ∈ (states xs).map (mark c.p)

private theorem endPoint (c : Code) (ts : List Row) (route : Micro.Route x ts z)
    (valid : Fast.valid c.ordinary (ts.map liftRow))
    (fresh : ∀ i ∈ ts.map liftRow, used &&& (Fast.info c.ordinary i).mask = 0)
    (pre : List Row) (seen : marked c used pre) (bound : (pre++ts).length ≤ 118)
    (high : ∀ b d, pre++ts = b++d → b ≠ [] → 0 < Toll.tally c.p c.unit b)
    (h : ts ≠ [] → ∃ f, move accept c W (populate c) first f (Index.vId x)
      used pre.length (states pre).length (Toll.tally c.p c.unit pre).toNat 6 = true)
    (stop : Strict.clear W first (Index.vId x) pre.length (states pre).length
        (Toll.tally c.p c.unit pre).toNat = true ∨ accept (pre.length+1) used = true) :
    Strict.clear W first (Index.vId z) (pre++ts).length (states (pre++ts)).length
        (Toll.tally c.p c.unit (pre++ts)).toNat = true ∨
    ∃ mask, marked c mask (pre++ts) ∧ accept ((pre++ts).length+1) mask = true := by
  induction ts generalizing pre x used with
  | nil =>
    subst x
    simp only [List.append_nil]
    exact stop.imp_right (fun hit => ⟨used,seen,hit⟩)
  | cons r ts ih =>
    obtain ⟨rfl,sz,v,d,ne,tail⟩ := route
    obtain ⟨j,hj,link⟩ := Index.next_eq _ _ ne d
    obtain ⟨f,go⟩ := h (by simp)
    let info := Fast.info c.ordinary (liftRow r)
    have edge : c.ordinary.next info.last j = Index.vId v := by
      have e : info.last = Index.vId (last r) := (rowInfoF c.unit c.cap c.p r sz).2.2.1
      rw [e];exact link
    have new : ∀ i ∈ ts.map liftRow, (used ||| info.mask) &&& (Fast.info c.ordinary i).mask = 0 := by
      intro i m
      rw [Nat.and_or_distrib_right,fresh i (.tail _ m),(List.pairwise_cons.mp valid.2.1).1 i m]
      rfl
    let b := pre++[r]
    have eq : pre++r::ts = b++ts := by simp [b]
    have prev : 0 ≤ Toll.tally c.p c.unit pre := by
      by_cases e : pre = []
      · simp [e,Toll.tally,states,Payment.value]
      · have := high pre _ rfl e;omega
    rw [eq] at high bound ⊢
    have up := high b ts rfl (by simp [b])
    have val : Toll.tally c.p c.unit b = Toll.tally c.p c.unit pre + info.pay - c.unit :=
      Toll.tallyMore c.p _ pre sz
    have live : c.unit < (Toll.tally c.p c.unit pre).toNat + info.pay := by omega
    have num : (states b).length = (states pre).length+r.2 := by simp [states,b,visits]
    have len : b.length = pre.length+1 := by simp [b]
    have same : (Toll.tally c.p c.unit pre).toNat+info.pay-c.unit =
        (Toll.tally c.p c.unit b).toNat := by omega
    have markedNew : marked c (used ||| info.mask) b := by
      intro l
      have hit : info.mask.testBit l = true ↔ l ∈ (visits r).map (mark c.p) :=
        (rowInfoF c.unit c.cap c.p r sz).1 l
      rw [Nat.testBit_or,Bool.or_eq_true,seen,hit]
      simp [b,states]
    obtain ⟨clear,more⟩ := proceed c _ _ _ _ _ _ _ _ r.2 (Index.vId v) go sz.1 sz.2
      (valid.1 _ (.head _)).2.2.2.1 (fresh _ (.head _)) live ⟨j,hj,edge⟩
    apply ih tail (Fast.tailValid valid) new b markedNew bound high
    · intro nz
      have := List.length_pos_iff.mpr nz
      rw [List.length_append] at bound
      rw [len,num,←same]
      exact more (by omega)
    · rw [len,num,←same];exact clear

theorem sound (c : Code) (hw : 0 < W) (ok : verify accept c W = true)
    (zeros : ∀ i, price c.p i = 0 → hits cls support i)
    (fallback : ∀ m ts, marked c m ts → accept (ts.length+1) m = true →
      ownPass (states ts) ((ts.length:Int)+1)) : catches support (price c.p) c.unit W 0 := by
  intro ts z route sp one prof mean hot
  have nlo : (28:Int) ≤ ts.length := by have := prof.1;omega
  have nhi : (ts.length:Int) ≤ 118 := by have := prof.2.1;omega
  have valid := liftValidF c.unit c.cap c.p _ ts (ZeroLoss.routeValid route sp) one zeros
  have high : ∀ b d, []++ts = b++d → b ≠ [] → 0 < Toll.tally c.p c.unit b := by
    intro b d eq ne
    have m := mean b d eq
    have flat : Toll.raise (price c.p) 0 = price c.p := by funext i;simp [Toll.raise]
    simp only [flat,Int.natCast_zero,Int.add_zero] at m
    have := List.length_pos_iff.mpr ne
    have v := Int.mul_pos (show (0:Int)<b.length by omega) (show (0:Int)<W by omega)
    change (b.length:Int)*(W:Int) ≤ (ts.length:Int)*Toll.tally c.p c.unit b at m
    by_cases p : 0 < Toll.tally c.p c.unit b
    · exact p
    · have := Int.mul_le_mul_of_nonneg_left (show Toll.tally c.p c.unit b ≤ 0 by omega)
        (show 0 ≤ (ts.length:Int) by omega)
      omega
  have each := List.all_eq_true.mp ok (Index.vId z) (List.mem_range.mpr (Index.vId_lt z))
  have done := endPoint c ts route valid (used:=0) (by simp) [] (by simp [marked,states])
    (by simp;omega) high (accept:=accept) (W:=W) (first:=Index.vId z)
    (by intro _;refine ⟨720,?_⟩;simpa [Toll.tally,states,Payment.value] using each)
    (.inl (by simp [Strict.clear]))
  simp only [List.nil_append] at done
  rcases done with good|⟨m,seen,a⟩
  · have t := Strict.clearLimit good
    simp [Toll.clear,prof,Toll.tally] at t
    unfold Payment.newValue at hot
    omega
  · exact fallback m ts seen a
end Seven.PositiveBridge.Escape
