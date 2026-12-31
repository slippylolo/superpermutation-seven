import PathRearMove
namespace Seven.Rear
open Sprint WholeGate Slab LongScan SwiftArms
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
attribute [local irreducible] tolls ranges graph

theorem takeEvery (a : Rule) (go : Nat → Check)
    (acts : ∀ i, 0<i → i≤k →
      let r := a.t.get w i
      let y := x+4*(i:Int)-21
      a.allow y=true → fresh u r=true →
      go r.last (u ||| r.mask) (s+r.pay-a.t.unit) y (n+1) (min valley y)=true) :
    widths a go w u s x n valley k=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [widths]
    split
    · rfl
    · have done := ih (fun i lo hi => acts i lo (by omega))
      rw [done,Bool.and_true]
      apply Bool.or_eq_true_iff.mpr
      by_cases pass : (a.allow (x+4*(k+1:Int)-21) && fresh u (a.t.get w (k+1)))=true
      · exact .inr (acts (k+1) (by omega) (by omega)
          (Bool.and_eq_true_iff.mp pass).1 (Bool.and_eq_true_iff.mp pass).2)
      · left; simp [Bool.eq_false_iff.mpr pass]

theorem five (f : Nat → Bool) (hf : ∀ j<5,f j=true) : Fast.all5 f=true := by
  simp only [Fast.all5,hf 0 (by omega),hf 1 (by omega),hf 2 (by omega),
    hf 3 (by omega),hf 4 (by omega),Bool.and_true]

theorem win (c : Code) (f : Engine) (fu : f.u=c.unit) (fp : f.fees=tolls c)
    (good : Good f c.cap) (floor : -2856 ≤ fl)
    (rel : ∀ u s x n y, -2856 ≤ x → (x < f.base ∨ f.stop (pack u) s x n 0 = true) →
      st u s x n y = true)
    (h : ∀ w, hb w ≤ (c.cap:Int)) (d : len ≤ 136-n)
    (cv : contains c.mask u) (xf : -2856 ≤ x)
    (start : s < f.need ∨ x < f.base ∨ f.stop (pack u) s x n 0=true)
    (next : 136 ≤ n ∨ Ready f v u (f.need-s) x n) :
    scan ⟨table c true,hb,f.need,true,fl⟩ st len v u s x n valley = true := by
  have now : (s<f.need || st u s x n valley)=true :=
    Bool.or_eq_true_iff.mpr (start.imp decide_eq_true (rel _ _ _ _ _ xf))
  induction len generalizing v u s x n valley with
  | zero => exact now
  | succ k ih =>
    rw [scan]
    refine Bool.and_eq_true_iff.mpr ⟨now,five _ ?_⟩
    intro j hj
    let w := Index.next v j
    apply Bool.or_eq_true_iff.mpr
    by_cases high : s+hb w<f.need
    · exact .inl (decide_eq_true high)
    right
    apply takeEvery
    intro i pos small row y allow fresh
    change decide (fl ≤ y ∧ y ≤ 0)=true at allow
    have rise := of_decide_eq_true allow
    have mark : row.mask = (raw w i).mask := (rawParts c w i).1
    have last : row.last = (raw w i).last := (rawParts c w i).2
    have dis : u &&& (raw w i).mask=0 := by
      rw [←mark];exact eq_of_beq (Bool.and_eq_true_iff.mp fresh).2
    obtain ⟨kk,hk,seen,limit⟩ := next.resolve_left (by omega) j hj
    change Seen f (key w kk) _ _ _ _ at seen
    have le := limit i small dis
    have sz : key w i < 35280 := by have lt := seen.1; unfold key at *;omega
    have fee : value f.fees (key w i) = (row.pay:Int)-c.unit := by
      rw [fp];exact tollAt c i pos small sz (cv _ dis)
    let z := s+(row.pay:Int)-c.unit
    have drift : x+(4*(i:Int)-21)=y := by unfold y;omega
    have := h w
    have val := select good seen pos le hk (by omega) (by omega) (by omega) dis
      (by rw [fu,fee];omega)
    rw [fee,←mark,drift,show f.need-s-((row.pay:Int)-c.unit)=f.need-z by unfold z;omega] at val
    obtain ⟨stop,kids⟩ := val
    have begin : z < f.need ∨ y < f.base ∨ f.stop (pack (u ||| row.mask)) z y (n+1) 0=true := by
      rcases stop with (lo|low)|yes
      · exact .inr (.inl lo)
      · exact .inl (by omega)
      · rw [show f.need-(f.need-z)=z by omega] at yes
        exact .inr (.inr yes)
    have progress : 136 ≤ n+1 ∨ Ready f row.last (u ||| row.mask) (f.need-z) y (n+1) := by
      rw [last]
      refine kids.imp_right (onward ?_)
      rw [←mark,Nat.or_comm]
      exact contains.more (fun _ e=>e) u
    exact ih (by omega) (cv.more _) (by omega) begin progress
      (Bool.or_eq_true_iff.mpr (begin.imp decide_eq_true (rel _ _ _ _ _ (by omega))))
end Seven.Rear
