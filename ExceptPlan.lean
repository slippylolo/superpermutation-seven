import ExceptCase
import ExceptRestore
import NearMargins
import SevenPlus.SprintSound

section

namespace Seven.Except
open ClassTree Prefix Dense WholeGate Cuts.Early.Interval LongScan
theorem widerMargins (c : Code) (v : Valid (b++(a++e)))
    (base : MarginOK c b e) (fixed : c.fixed (states a)) (seen : fits mask w)
    (joint : (List.range 720).any (fun i => c.mask.testBit i && (mask).testBit i) = true)
    (one : atMostOne cls (states (b++(a++e))) w) : MarginOK (enlarged c mask) b e := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp joint
  obtain ⟨key,rfl⟩ := Index.cId_surj _ (List.mem_range.mp hi)
  obtain ⟨f,s⟩ := Bool.and_eq_true_iff.mp h
  have anchor := idsHit.mpr ((fixed key).mp f)
  have onCycle := (seen key).mp s
  have all := idsND v
  rw [ids_append,ids_append,List.nodup_append,List.nodup_append] at all
  have old : ∀ i ∈ ids false (b++(a++e)), (enlarged c mask).mask.testBit i=true → c.mask.testBit i=true := by
    intro n hn he
    change (c.mask ||| mask).testBit n=true at he
    rw [Nat.testBit_or,Bool.or_eq_true] at he
    rcases he with he|he
    · exact he
    rw [idsF,List.mem_map] at hn
    obtain ⟨j,hit,rfl⟩ := hn
    have ka : hits cls (states (b++(a++e))) key := by
      apply idsHit.mp
      rw [ids_append,ids_append]
      exact List.mem_append_right _ (List.mem_append_left _ anchor)
    have eq := one j key hit ((seen j).mp he) ka onCycle
    rw [eq]; exact f
  refine ⟨?_,?_,base.capF,base.capB⟩
  · intro n mem yes
    apply base.front n mem
    apply old n _ yes
    rw [ids_append,ids_append]
    exact List.mem_append_right _ (List.mem_append_right _ mem)
  intro U cv i mem yes
  have first : i ∈ ids false b := by simpa [idsB v.parts.1.sizes] using mem
  rcases cv _ yes with bad|bad
  · have fb := base.rear _ (show covered c.mask c.mask (ids false e) from fun _ h => .inl h)
    apply fb _ mem
    apply old i _ bad
    rw [ids_append]
    exact List.mem_append_left _ first
  · exact all.2.2 _ first _ (List.mem_append_right _ bad) rfl
theorem matchScope (x : Ticket) (ok : agrees x (Slab.pack m) i C B=true) (fit : fits m w) :
    x.index=i ∧ x.cost=C ∧ x.size=B ∧ fits x.mask w := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,?_⟩
  intro i
  have hi := Index.cId_lt i
  have h := List.all_eq_true.mp ok.2 (Index.cId i) (List.mem_range.mpr hi)
  rw [beq_iff_eq,LowLoss.Near.bit _ _ hi] at h
  rw [h,fit i]

theorem getPrice (d : Code) (fixed : d.fixed a) (ok : d.payable=true) (zero : d.excess=0) :
    Prices (price d.p) a d.unit d.cap := by
  obtain ⟨lim,test⟩ := d.paid ok fixed
  rw [zero] at test
  exact ⟨by omega,by omega,test⟩

theorem payArms (c : Code) (ready : Lead.Ready rec b a e) (h : Case 2 z l f b (a++e))
    (sz : 21 ≤ (a++e).length) (mask : c.mask=rec.mask) (len : c.rows=rec.size)
    (pays : Prices (price c.p) (states a) c.unit c.cap)
    (key : fits occupied w) (one : atMostOne cls (states z) w)
    (g : Bounds) (good : adequate g z (a++e))
    (cap : owing (price c.p) c.unit w ≤ g.debt)
    (pass : boundValid (widened c occupied) rec g=true) : hand g.k w b a e := by
  have valid := h.cuts.right ▸ h.valid
  have mg := NearTri.standardMargins c ready mask valid pays
  have bill : cash c false b + cash c false e < LongScan.target c g.k - g.debt := by
    unfold widened at pass
    split at pass
    next yes =>
      have wide := widerMargins c valid mg (fix_of_ready c ready mask) key yes (h.cuts.right ▸ one)
      exact bound_OK (enlarged c occupied) ready h sz len wide good pass
    next => exact bound_OK c ready h sz len mg good pass
  refine ⟨_,_,_,pays,?_⟩
  rw [←cashF,←cashF,Cuts.Early.Interval.target,c.full,ready.rows,←len]
  change cash c false b + cash c false e + owing (price c.p) c.unit w < LongScan.target c g.k
  omega
end Seven.Except

end

section

namespace Seven.Except
open Cuts.Early.Interval ClassTree Dense Prefix WholeGate

def band (k : Nat) (C d D : Int) (n t : Nat) :=
  (k=1 ∧ 34≤t ∧ 3+C+4*d≤D ∧ 4*(35+d)≤D+n ∧ (n:Int)≤137-C ∧
    (D+n<160 → 14≤C ∧ D+n≤156) ∧ (C=3 → 31≤D ∧ 95≤n ∧ n≤133)) ∨
  (k=2 ∧ (n:Int)≤136-C ∧ (28≤D ∨ (14≤C ∧ C+4*d≤30 ∧ 25≤D)) ∧
    (C=3 → n≤131 ∧ (D=28 → n=104 ∨ n=108 ∨ n=112 ∨ n=116) ∧
      (D<31 → 131≤D+n) ∧ (29≤D → 34≤t)))

abbrev Band (k : Nat) (w : List V) (z t : List Row) :=
  band k (cycleCost w) (Micro.loss w) (Ends.D z) z.length t.length

theorem band.adequate (pf : Scope w (states z)) (ok : Case 2 z l f b t)
    (regime : Band k w z t) (size : 21≤t.length) :
    LongScan.adequate (reg k (cycleCost w).toNat w.length debt) z t := by
  have := pf.limits
  have hi := ok.hi
  have mass : (states z).length ≤ 6*z.length := by
    suffices ∀ r, Sizes r → (states r).length ≤ 6*r.length from this z ok.valid.sizes
    intro rs vs
    induction rs with
    | nil => simp [states]
    | cons r y ih =>
      have step := vs r (.head _)
      have tail := ih (fun x t=>vs x (.tail _ t))
      change (visits r ++ states y).length ≤ _
      simp only [List.length_append,visits,List.length_map,List.length_range,List.length_cons,sized] at *
      omega
  have top : Ends.D z + z.length ≤ 4*136 := by unfold Ends.D;omega
  unfold Band band at regime
  unfold LongScan.adequate reg
  have cost : ((cycleCost w).toNat:Int)=cycleCost w := by omega
  simp only [cost,show 5*cycleCost w+1-(w.length:Int)=Micro.loss w from rfl]
  rcases regime with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [Nat.reduceEqDiff,↓reduceIte]
  · omega
  · split <;> omega

theorem restored (x : Ticket) (c : Code) (ready : Lead.Ready rec b a e)
    (fit : fits x.mask w) (cost : x.cost=(cycleCost w).toNat) (mass : x.size=w.length)
    (pf : Scope w (states z)) (ok : Case 2 z l f b (a++e)) (range : Band k w z (a++e))
    (sz : 21≤(a++e).length) (accept : rescue x c rec=true) :
    hand k w b a e := by
  simp only [rescue,Bool.and_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨⟨⟨mask,len,zero⟩,paid⟩,one⟩,two⟩ := accept
  have okp := getPrice c (LongScan.fix_of_ready c ready mask) (Sprint.sound c paid) zero
  have same : owing (price c.p) c.unit w = debts x c := by
    have := pf.limits
    unfold owing debts
    rw [amount_ok c.p fit pf.sp,cost,show ((cycleCost w).toNat:Int)=cycleCost w by omega]
  have good := band.adequate (debt:=debts x c) pf ok range sz
  rw [←cost,←mass] at good
  have number : k=1 ∨ k=2 := range.imp And.left And.left
  let g := reg k x.cost x.size (debts x c)
  have debt : owing (price c.p) c.unit w ≤ g.debt := by simp [g,reg];split <;> simp [same]
  have pass : LongScan.boundValid (widened c x.mask) rec g=true := by
    rcases number with rfl|rfl
    · exact one
    · exact two
  have got := payArms c ready ok sz mask len okp fit pf.one g good debt pass
  have key : g.k=k := by rcases number with rfl|rfl <;> rfl
  rw [key] at got
  exact got
end Seven.Except

end
