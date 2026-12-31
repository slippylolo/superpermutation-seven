import PressureWalk

namespace Seven.PositiveBridge.Toll
open Prefix Dense ClassTree

private theorem completePath (p a : Nat → Nat) (u : Nat) (W fee : Int) (ts : List Row)
    (route : Micro.Route x ts z) (fuel : Nat) (bound : ts.length ≤ fuel)
    (valid : Fast.valid (actual u p) (ts.map liftRow))
    (fresh : ∀ i ∈ ts.map liftRow, used &&& (Fast.info (actual u p) i).mask = 0)
    (pre : List Row) (high : ∀ b c, pre++ts = b++c → rises fee b.length (tally a u b) = true)
    (h : walk (actual u p) (actual u a) W fee first fuel (Index.vId x) used pre.length
      (states pre).length (tally p u pre) (tally a u pre) = true) :
    clear W first (Index.vId z) (pre++ts).length (states (pre++ts)).length (tally p u (pre++ts)) = true := by
  induction ts generalizing pre x used fuel with
  | nil =>
    subst x
    simpa using clear_ok h
  | cons r ts ih =>
    obtain ⟨rfl,sz,v,d,ne,tail⟩ := route
    obtain ⟨j,hj,link⟩ := Index.next_eq _ _ ne d
    cases fuel with
    | zero => simp at bound
    | succ f =>
      let info := Fast.info (actual u p) (liftRow r)
      have new : ∀ i ∈ ts.map liftRow, (used ||| info.mask) &&& (Fast.info (actual u p) i).mask = 0 := by
        intro i m
        rw [Nat.and_or_distrib_right,fresh i (.tail _ m),
          (List.pairwise_cons.mp valid.2.1).1 i m]
        rfl
      let b := pre++[r]
      have eq : pre++r::ts = b++ts := by simp [b]
      rw [eq] at high ⊢
      apply ih tail f (by simpa using bound) (Fast.tailValid valid) new b high
      have len : b.length = pre.length+1 := by simp [b]
      have num : (states b).length = (states pre).length+r.2 := by simp [states,b,visits]
      have t := high b ts rfl
      rw [len,tallyMore a _ _ sz] at t
      have more := next_ok h sz.1 sz.2 (valid.1 _ (.head _)).2.2.2.1 (fresh _ (.head _)) t hj
      have step : (actual u p).next info.last j = Index.vId v := by
        have e : info.last = Index.vId (last r) := (rowInfoF u 0 p r sz).2.2.1
        rw [e];exact link
      rw [len,num,tallyMore a _ _ sz,tallyMore p _ _ sz,←step]
      exact more

def verify (u : Nat) (p : Nat → Nat) (W : Int) (f : Nat) :=
  let t := Sole.stored (actual u p)
  let a := Sole.stored (actual u (fun i => max (p i) f))
  (List.range 5040).all (fun i => walk t a W (W+f) i 118 i 0 0 0 0 0)

theorem proves {W : Int} (checked : verify u p W f = true)
    (zero : ∀ c, price p c = 0 → hits cls support c) :
    catches support (price p) u W f := by
  intro ts z route sp one prof mean hot
  have nlo : (28:Int) ≤ ts.length := by have := prof.1;omega
  have nhi : (ts.length:Int) ≤ 118 := by have := prof.2.1;omega
  have valid := liftValidF u 0 p _ ts (ZeroLoss.routeValid route sp) one zero
  let a := fun i => max (p i) f
  have high : ∀ b c, []++ts = b++c → rises (W+f) b.length (tally a u b) = true := by
    intro b c eq
    have sz : ts.length = b.length+c.length := by simp [show ts=b++c from eq]
    exact rises_ok (mean b c eq) nlo nhi (by omega) (by omega)
  simp only [verify,Sole.stored_eq] at checked
  have each := List.all_eq_true.mp checked (Index.vId z) (List.mem_range.mpr (Index.vId_lt z))
  have done := completePath p a u W (W+f) ts route 118 (by omega) valid (used:=0)
    (by simp) [] high (first:=Index.vId z) (by simpa [tally,states,Payment.value] using each)
  simp [clear,prof,tally] at done
  have := of_decide_eq_true done
  unfold Payment.newValue at hot
  omega
end Seven.PositiveBridge.Toll
