import RareLimits
import StockCut
import SoloEnds
import SevenPlus.MovePrice
import MultiTollRule
import MultiThirty
import Wide30
import Wide31
import Wide32
import Wide33
import Reserve
import PeakSplit
import SevenPlus.Remaining
import ThreePieces
import SplitCut
import EndStock
import MediumFinal
import ThreeResult
import ClaimFocus

section

namespace Seven.Cost137
open ClassTree Reflection Cuts.Early.LossTest

def atMostTwo (q : Config) (rs : List Prefix.Row) :=
  Cuts.total rare q.ws ≤ 2 ∧
  (2 ≤ Cuts.total rare q.ws → 79 ≤ Prefix.units (Prefix.terminal rs))

theorem limitRare (h : Eligible q rs b) (a : Account q w ks s l) : atMostTwo q rs := by
  obtain ⟨n,p,t⟩:=quotas h a
  refine ⟨?_,p⟩
  by_cases hit : Cuts.total rare q.ws=3
  · obtain ⟨_,_,cost,lim,d,_⟩:=t hit
    have cap := Stock.cut h
    omega
  · omega
end Seven.Cost137

end

section

namespace Seven.SoloTall
open ClassTree Dense Prefix Reflection Cuts.Early.Whole Cuts.Early.Interval

open Cuts
private theorem closing (sp : simple cls w) (sz : 2 ≤ w.length) (np : cycleCost w ≠ 1)
    (ok : MovePrice.Test p a U M eps) (scale : 0 ≤ U) (cap : M ≤ U)
    (one : atMostOne cls a w) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+M := by
  obtain ⟨ss,h⟩ := cyclePartition w sp sz np
  have b := Payment.pieces p a w ss U M cap ok.2.1 one h.nonempty h.perm h.allGood
  have c := h.cost
  change cycleCost w = Payment.sum charge ss + _ + _ at c
  have : 0 ≤ surcharge w := by unfold surcharge; split <;> omega
  have := Int.mul_le_mul_of_nonneg_left (show Payment.sum charge ss ≤ cycleCost w by omega) scale
  simp only [Int.mul_sub,Int.mul_one,Payment.newValue]
  omega

def Reserve (R : Int) (t : List Row) :=
  ∀ (p : K → Nat) (a : List V) (U M e : Int), 0 ≤ U → M ≤ U → 0 ≤ e →
    MovePrice.Test p a U M e → within a (states t) →
      Payment.full p ≤ Payment.value p (states t)+U*(136-t.length)+M+R*e

theorem reserve (ctx : Cuts.Early.LossTest.Account q w ks s ell) (cost : q.cost=137)
    (few : s ≤ R) (v : Valid t) (eq : states t=q.p) : Reserve R t := by
  have nz : t ≠ [] := by intro h;have := q.nonempty; simp [←eq,h,states] at this
  have n := v.cost nz
  rw [eq] at n
  obtain ⟨rest,perm,toll,_⟩ := ctx.other
  change Payment.sum cycleCost rest = s at toll
  rw [Config.cost,Payment.treeCost,n,Payment.permSum _ perm,Payment.cons,toll] at cost
  have size : cycleCost w-1+s = 136-t.length := by omega
  intro p a U M e nn cap err test sub
  rw [eq] at sub ⊢
  obtain ⟨full,one⟩ := Payment.rerootBound p _ _ q.tree _ _ (perm.cons q.p)
  have only (x : List V) (m : x ∈ w::rest) : atMostOne cls a x :=
    fun i j ai vi aj vj => one x m i j (sub i ai) vi (sub j aj) vj
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree _ ctx.mem
  have tip := closing sp sz (by have := ctx.cost;omega) test nn cap (only w (.head _))
  have other := Payment.paySum (Payment.newValue p) cycleCost (U+e) rest (by
    intro w m
    obtain ⟨nd,len⟩ := Payment.cycleInfo _ _ q.tree w (perm.mem_iff.mpr (.tail _ m))
    exact Payment.attachedTest p a w U M e nn cap err test.2.1 test.2.2
      (only w (.tail _ m)) nd len)
  rw [Payment.cons] at full
  rw [toll,Int.add_mul] at other
  rw [←size,Int.mul_add]
  have := Int.mul_le_mul_of_nonneg_left few err
  rw [Int.mul_comm R e]
  omega

theorem Reserve.mirror (h : Reserve R t) (sz : Dense.Sizes t) : Reserve R (Dense.back t) := by
  intro p a U M e nn cap err test sub
  rw [Dense.states_back sz,Dense.back_length]
  rw [Dense.states_back sz] at sub
  change within a (flip (states t)) at sub
  have other : within (flip a) (states t) := by
    intro i hi
    have v := sub _ ((hit_flip _ _).mp hi)
    simpa [hit_flip] using v
  have ex : MovePrice.Test (MovePrice.reflected p) (flip a) U M e :=
    MovePrice.transport_flip (test.replace (by simp [hit_flip]))
  have res := h _ _ _ _ _ nn cap err ex other
  rw [MovePrice.full_flip,MovePrice.value_flip] at res
  exact res

theorem Reserve.move (h : Reserve R t) (P : Rename.Perm) : Reserve R (permute P t) := by
  intro p a U M e nn cap err test sub
  simp only [permute,Rename.states_map,List.length_map] at sub ⊢
  let z := a.map (Rename.state P.symm)
  have id : z.map (Rename.state P) = a := by simp [z,List.map_map,Function.comp_def]
  have other : within z (states t) := by
    intro i hi
    have back := Rename.hits_map P.symm a _ hi
    have out := sub _ back
    have c := Rename.hits_map P _ _ out
    simpa using c
  have ex : MovePrice.Test (Rename.pull P p) z U M e := by
    refine ⟨?_,?_,?_⟩
    · intro c hc
      apply test.1
      rw [←id,hits,Rename.classes_map]
      exact List.mem_map.mpr ⟨c,hc,rfl⟩
    · intro s good one
      have ten := Rename.one_map P one
      rw [id] at ten
      have := test.2.1 _ ((Rename.good_map P s).mpr good) ten
      simpa [Rename.value_map] using this
    · intro s sm size cost one
      have ten := Rename.one_map P one
      rw [id] at ten
      have := test.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size]) (by simp [cost]) ten
      simpa [Rename.newValue_map] using this
  have res := h _ _ _ _ _ nn cap err ex other
  simpa [Rename.full_map,Rename.value_map] using res
end Seven.SoloTall

end

section

namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense

theorem checkedSpan (cert : ∀ n, 23 ≤ n → n < N → SoloMulti.Covered n)
    (cost : q.cost = 137) (discount : 137 ≤ Cuts.discounted q.p q.ws) (a : Account q w [u] s ell)
    (above : 25 ≤ cycleCost w+4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    ∃ original z l f b t, Solo q w s ell original z l f b t ∧
      N ≤ l.length ∧ N ≤ t.length := by
  have strong := boundary q (Int.le_of_eq cost) discount a.mem a.cost a.loss above
  obtain ⟨original,z,l,f,b,t,v⟩ := solo a strong
  have left := v.shoulder
  have valid := v.interval.valid
  have longer := v.interval.longer
  have bound : N ≤ l.length := by
    apply Classical.byContradiction;intro short
    have c := v.interval.cuts
    have peak := c.peaks.1
    have := a.restLoss
    have score := v.value
    have ub : s ≤ Ends.D (back l)-29 := by rw [Ends.D_back];omega
    have pay := SoloTall.reserve a cost ub v.valid v.path
    have take : SoloTall.Reserve (Ends.D (back l)-29) z := by
      rcases v.dir with e|e <;> rw [e]
      · exact pay
      · exact pay.mirror v.valid.sizes
    have past := c.mirror valid
    have drift := v.drift
    have multi : SoloMulti.Reserve (Ends.D (back l)-29) (back z) := by
      intro p a U M e nn cap err _ test sub
      exact take.mirror valid.sizes p a U M e nn cap err test sub
    have eq := back_length l
    exact SoloMulti.reject (cert _ (by omega) (by omega)) valid.mirror past.right multi
      past.last past.before (by rw [Ends.D_back];omega) (by omega)
  exact ⟨original,z,l,f,b,t,v,bound,Nat.le_trans bound longer⟩
end Seven.SoloLoss

end

section

namespace Seven.SoloMulti
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense

theorem through33 (n : Nat) (lo : 23 ≤ n) (hi : n < 34) : Covered n := by
  by_cases e : n < 30
  · exact covered _ lo e
  by_cases en : n=30
  · rw [en];exact SoloSwift.covered30
  by_cases en : n=31
  · rw [en];exact SoloSwift.covered31
  by_cases en : n=32
  · rw [en];exact SoloSwift.covered32
  rw [show n=33 by omega];exact SoloSwift.covered33

theorem long34 (a : Account q w ks s ell) (pm : ks.Perm (u::vs))
    (heavy : 8 ≤ score u) (afford : s ≤ score u - 8 + 4*(vs.length:Int)) :
    ∃ original z l f b t, Valid original ∧ states original=u ∧ (z=original ∨ z=back original) ∧
      Valid z ∧ Ends.Extrema z l f b t ∧ Ends.D z = score u + 21 ∧
      34 ≤ l.length ∧ l.length ≤ t.length := shoulder a pm heavy afford through33
end Seven.SoloMulti
namespace Seven.SoloLoss
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense

theorem long34 (cost : q.cost = 137) (discount : 137 ≤ Cuts.discounted q.p q.ws)
    (a : Account q w [u] s ell) (above : 25 ≤ cycleCost w+4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    ∃ original z l f b t, Solo q w s ell original z l f b t ∧
      34 ≤ l.length ∧ 34 ≤ t.length := checkedSpan SoloMulti.through33 cost discount a above
end Seven.SoloLoss

end

section

namespace Seven.Cost137
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense Cuts.Early.Interval

def Shoulder (u : List V) (n : Nat) : Prop :=
  ∃ original z l f b t, Valid original ∧ states original=u ∧ (z=original ∨ z=back original) ∧
      Valid z ∧ Ends.Extrema z l f b t ∧ Ends.D z = Cuts.score u + 21 ∧
      n ≤ l.length ∧ l.length ≤ t.length

def Details (ks : Strings) (s : Int) : Prop :=
  (∀ u∈ks, 3*s + openCost u ≤ 116 + 2*Cuts.score u) ∧
  (∀ u vs, ks.Perm (u::vs) → 8 ≤ Cuts.score u →
     s ≤ Cuts.score u - 8 + 4*(vs.length:Int) → Shoulder u 34) ∧
  (∀ u, ks=[u] → Shoulder u 34)

theorem details (a : Account q w ks s l) (sig : Stamp w s) : Details ks s := by
  have both := fun (u : List V) (vs : Strings) (p : ks.Perm (u::vs)) => SoloMulti.long34 a p
  refine ⟨fun _ mem=>reserve a sig mem,both,?_⟩
  intro u eq
  subst ks
  have c := a.scores
  have d := a.restCost
  have z := a.restLoss
  have h := sig.2.1
  simp [Cuts.total] at c
  exact both u [] (by simp) (by omega) (by simp;omega)
end Seven.Cost137

end

section

namespace Seven.Cost137
open ClassTree Prefix Reflection Cuts.Early.LossTest

def Exceptional (q : Config) (w : List V) (ks : Cuts.Strings) (s l : Int) :=
  ¬ Micro.smallProfile w ∧ Account q w ks s l ∧ Stamp w s ∧
  Losses137.possible ks s (attached q) (loss q) ∧ ks.length ≤ 2 ∧ LongPositive ks ∧ Details ks s ∧
  (cycleCost w = 3 → TouchPair w ks) ∧ Tests q ks s ∧
  (cycleCost w=14 → Micro.loss w=3 → ∃ xs y, Edge26Loss.Shape w 3 xs y Edge26Loss.special) ∧
  (cycleCost w=3 → ∃ v y, y.val = v.val.take 4 ++ (v.val.drop 4).reverse ∧
    (visits (v,5) ++ visits (y,5)).Perm w ∧
    (¬ atMostOne cls q.p (visits (v,6)) ∨ ¬ atMostOne cls q.p (visits (y,6)))) ∧
  (∀ r, PositiveBridge.Closed w r → 7 ≤ w.length →
    r.Pairwise (fun x y => ¬ (PositiveBridge.touches q.p x ∧ PositiveBridge.touches q.p y)))

theorem restrictions (h : Eligible q rs b) (a : Account q w ks s l)
    (bad : ¬ Micro.smallProfile w) : Exceptional q w ks s l := by
  have sig := stamp h a bad
  have a1 := sig
  unfold Stamp at a1
  dsimp only at a1
  have sz : Fifth.canCharge w := by unfold Fifth.canCharge;omega
  have above : 26 ≤ cycleCost w + 4*Micro.loss w := by omega
  obtain ⟨count,needed⟩ := threePieces h a bad sz above
  have count2 := twoPieces h a bad sig count needed
  have tests := mediumTests h a sig count
  refine ⟨bad,a,sig,Losses137.necessary a,count2,needed,details a sig,
     pairIsolation h a tests,tests,Edge26Loss.unique q (Int.le_of_eq h.2.2.1) h.2.2.2.1 a.mem,
     SoloLoss.threeOnly h a.mem,?_⟩
  intro r c long
  exact c.kernelClaims h.1 h.2.1 a.mem (by omega) long

def Wide : Prop :=
  ∃ q rs b, Eligible q rs b ∧ Peaks q rs b ∧ atMostTwo q rs ∧
    45 ≤ (terminal rs).length ∧ 45 ≤ (initial rs).length ∧
    65 ≤ score (terminal rs) ∧ 65 ≤ score (initial rs) ∧
    (23*attached q+80*loss q ≤ 730 ∨ 78 ≤ units (terminal rs)) ∧
    ∃ w ks s l, Exceptional q w ks s l

theorem wideFrom (e : Eligible q rs b) (fail : ¬ Remaining.Four q) : Wide := by
  have choose : ∃ w ∈ q.ws, cycleCost w ≠ 1 ∧ ¬ Micro.smallProfile w := by
    apply Classical.byContradiction; intro no
    apply fail
    intro w m
    by_cases line : cycleCost w=1
    · exact .inl line
    · exact .inr (Classical.byContradiction (fun bad=>no ⟨w,m,line,bad⟩))
  obtain ⟨w,m,line,bad⟩ := choose
  obtain ⟨ks,s,l,a⟩ := account q (Int.le_of_eq e.2.2.1) e.2.2.2.1 e.2.2.2.2.1 m line
  have side := restrictions e a bad
  have stops := peaks e
  have high := e.2.2.2.2.2.exactScore
  have first := stops.2.2.1
  have last := stops.2.2.2.1
  have above := side.2.2.1.2.1
  have sep := Losses137.totals a
  have lo := a.loss
  have lc := a.restCost
  have ll := a.restLoss
  have budget : 27 ≤ attached q + 5*loss q := by omega
  have nn : 0 ≤ loss q := by omega
  have ht : 65 ≤ score (terminal rs) := by omega
  have hi : 65 ≤ score (initial rs) := by omega
  have v := tall stops.1 (by omega)
  have w1 := tall stops.2.1 (by omega)
  refine ⟨q,rs,b,e,stops,limitRare e a,v.1,w1.1,ht,hi,?_,w,ks,s,l,side⟩
  exact Stock.ends e nn

theorem wide (h : Remaining.Large) : Wide := by
  obtain ⟨q,rs,b,e,_,_,_,fail⟩ := h
  exact wideFrom e fail
end Seven.Cost137

end
