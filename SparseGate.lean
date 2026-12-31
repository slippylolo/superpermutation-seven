import PressureTurn

namespace Seven.PositiveBridge
open ClassTree Prefix Cuts Cuts.Early.Whole

def ownPass (j : List V) (c : Int) :=
  ∃ (p : K → Nat) (U M : Int), 0 ≤ U ∧ M ≤ U ∧ MovePrice.Test p j U M 0 ∧
    U*(137-c)+M < Payment.full p

theorem byOwn (q : Config) (pass : ownPass j (cycleCost j)) : RootTests q j := by
  obtain ⟨p,U,M,scale,cap,ok,strict⟩ := pass
  refine ⟨p,U,0,M,scale,?_,?_,by simpa using strict⟩
  · intro one
    have h := Payment.openTest p j q.p U M scale cap ok.2.1 one q.nonempty q.distinct
    left
    rw [Payment.zeroValue p j ok.1,Payment.newValue]
    omega
  · intro other perm v m _ one
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree v (perm.mem_iff.mpr (.tail _ m))
    exact payReserve ok scale cap (by omega) sp sz one

def profile (cost size : Int) :=
  let g := size-1-5*cost
  29 ≤ cost ∧ cost ≤ 119 ∧ 0 < g ∧ 25 ≤ cost-4*g ∧ cost-2*g ≤ 72 ∧ 35 ≤ 137-cost+g

def catches (a : List V) (p : K → Nat) (U W : Int) (f : Nat) :=
  ∀ ts z, Micro.Route z ts z → simple cls (states ts) → atMostOne cls a (states ts) →
    profile ((ts.length:Int)+1) (states ts).length →
    (∀ b d, ts = b++d → (b.length:Int)*(W+f) ≤
      (ts.length:Int)*(Payment.value (Toll.raise p f) (states b)-U*b.length)) →
    W ≤ Payment.newValue p (states ts) - U*ts.length →
    ownPass (states ts) ((ts.length:Int)+1)

private theorem leastPerm (p : K → Nat) (h : xs.Perm ys) :
    Payment.least p xs = Payment.least p ys := by
  induction h with
  | nil => rfl
  | @cons x xs ys perm ih =>
    have := perm.length_eq
    cases xs <;> cases ys <;> simp_all [Payment.least]
  | swap x y xs => cases xs <;> simp [Payment.least,Nat.min_comm,Nat.min_left_comm]
  | trans h k ih ik => exact ih.trans ik

theorem pressureLimit {W : Int} (ok : catches a p U W f) (h : Opening j rs y)
    (pf : profile (cycleCost j) j.length) (one : atMostOne cls a j) :
    pressure p U j < W ∨ ownPass j (cycleCost j) := by
  by_cases low : pressure p U j < W
  · exact .inl low
  right
  have ne : j ≠ [] := by unfold profile at pf;intro e;rw [e,List.length_nil] at pf;omega
  obtain ⟨ts,z,re,route,sp,c,mean⟩ := Toll.weightedOpening h ne (Int.le_of_not_gt low) f
  have hit (i : K) : hits cls (states ts) i ↔ hits cls j i := (re.map cls).mem_iff
  have val : Payment.newValue p (states ts) = Payment.newValue p j := by
    unfold Payment.newValue Payment.value
    rw [leastPerm p (re.map cls), Payment.permSum _ (re.map cls)]
  obtain ⟨d,A,M,scale,cap,test,strict⟩ := ok ts z route sp
    (fun x y u v s t => one x y u ((hit x).mp v) s ((hit y).mp t))
    (by rw [←c,re.length_eq];exact pf) mean (by rw [val];unfold pressure at low;rw [c,Int.add_sub_cancel] at low;omega)
  exact ⟨d,A,M,scale,cap,test.replace (fun i => (hit i).symm),by rw [c];exact strict⟩

def guards (a : List V) (p : K → Nat) (U W : Int) :=
  ∀ j, simple cls j → light j 2 → profile (cycleCost j) j.length →
    atMostOne cls a j → pressure p U j < W ∨ ownPass j (cycleCost j)

def protects (fix : Strings) (t : Nat) (s : Int) :=
  ∃ a p U M eps W, within a fix.flatten ∧ MovePrice.Test p a U M eps ∧
    0 ≤ U ∧ M ≤ U ∧ 0 ≤ eps ∧
    U*136 + W + Payment.value p fix.flatten ≤ lhs p fix U M eps t s ∧
    guards a p U W

theorem protect (q : Config) (part : Partition q.p ks) (ord : ks.Perm (fix++rest))
    (mem : j ∈ q.ws) (h : Opening j rs y) (pf : profile (cycleCost j) j.length)
    (low : light j 2) (yes : protects fix ks.length (total Early.reserve q.ws)) : RootTests q j := by
  obtain ⟨a,p,U,M,eps,W,sub,ok,scale,cap,fee,b,catcher⟩ := yes
  have anchor : within a q.p := by
    intro x m
    rw [←part.flatten]
    apply (ord.flatten.map cls).mem_iff.mpr
    simpa [hits] using Or.inl (b := hits cls rest.flatten x) (sub x m)
  have root := (Payment.rerootBound p q.p q.ws q.tree q.p q.ws (.refl _)).2 j mem
  rcases catcher j ((h.turn.perm.map cls).nodup_iff.mp h.simple) low pf
    (fun x y u v l r => root x y (anchor _ u) v (anchor _ l) r) with low|own
  · exact sparsePay q part ord sub ok scale cap fee (by omega)
  · exact byOwn q own
end Seven.PositiveBridge
