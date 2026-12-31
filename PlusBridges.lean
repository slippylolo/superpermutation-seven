import NearSound
import PlusCheck
import SevenPlus.IntervalMove
import PlusCards
import SevenPlus.PBounds

section

namespace Seven.EndPlus
open WholeGate Dense ClassTree Prefix Cuts Reflection MovePrice LowLoss.Near
def Bonus (p : K → Nat) (a : List V) (U _M : Int) :=
  ∀ j, simple cls j → 2 ≤ j.length → light j 2 → 14 ≤ cycleCost j → cycleCost j ≤ 60 →
    26 ≤ cycleCost j + 4*Micro.loss j → atMostOne cls a j →
    Payment.newValue p j ≤ U*(cycleCost j-1)

theorem tested (c : Code) (key : c.fixed a) (paid : c.payable=true) (ok : screen c 0=true) :
    Bonus (Dense.price c.p) a c.unit c.cap := by
  intro j sp sz low lo hi pf one
  unfold Payment.newValue
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨m,_,yes⟩ := checkUpTo_core c (zeroHits c paid key) ok sp sz low one (by omega) hi (by omega)
  have := of_decide_eq_true yes
  unfold Micro.loss at pf
  omega

private theorem viaRename (P : Rename.Perm) (a b : V) (xs : List V) :
    via heavyEdge (Rename.state P a) (xs.map (Rename.state P)) (Rename.state P b) =
      via heavyEdge a xs b := by
  induction xs generalizing a <;> simp_all [via,heavyEdge]

theorem Bonus.rename (P : Rename.Perm) (h : Bonus p (a.map (Rename.state P)) U M) :
    Bonus (Rename.pull P p) a U M := by
  intro j sp sz low lo hi pf one
  have k : light (j.map (Rename.state P)) 2 := by
    rw [light_iff] at low ⊢
    cases j <;> simp_all [tour,viaRename]
  have less := h _ ((Rename.simple_map P _).mpr sp) (by simpa using sz) k (by simpa using lo)
    (by simpa using hi) (by simpa [Micro.loss] using pf) (Rename.one_map P one)
  simpa [Rename.newValue_map] using less

theorem Bonus.reflect (h : Bonus p (flip a) U M) : Bonus (reflected p) a U M := by
  intro j sp sz low lo hi pf one
  have k : light (flip j) 2 := by
    rw [light_iff] at low ⊢
    have e : symmetric heavyEdge := by intro x y; simp [heavyEdge,Reflection.rev_delta]
    rw [tour_flip _ e];exact low
  have less := h (flip j) (Reflection.rev_simple _ sp) (by simpa using sz) k (by simpa using lo)
    (by simpa using hi) (by simpa [Micro.loss] using pf) (one_flip one)
  simpa [newValue_flip] using less
end Seven.EndPlus

end

section

namespace Seven.EndPlus
open ClassTree Prefix Dense Cuts.Early.Interval BridgePrice

def enough (k : Nat) (l m r : List Row) :=
  ∃ p U M, Prices p (states l ++ states r) U M ∧ Bonus p (states l ++ states r) U M ∧
    surplus p U m < target p U M k (l.length + r.length)

def shortEnds := ∀ k z l f b r m, Case k z l f b r → 25 ≤ Ends.D z → r.length ≤ 20 →
  Ends.Bridge z l f b r m → enough k l m r

private theorem renameCheap (P : Rename.Perm)
    (h : enough k (permute P l) (permute P m) (permute P r)) : enough k l m r := by
  obtain ⟨p,U,M,ok,cap,s⟩ := h
  rw [Rename.states_map,Rename.states_map,←List.map_append] at ok cap
  refine ⟨Rename.pull P p,U,M,ok.rename P,Bonus.rename P cap,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem flipCheap (vl : Dense.Sizes l) (vm : Dense.Sizes m) (vr : Dense.Sizes r)
    (h : enough k (Dense.back r) (Dense.back m) (Dense.back l)) : enough k l m r := by
  obtain ⟨p,U,M,ok,cap,s⟩ := h
  rw [Dense.states_back vl,Dense.states_back vr] at ok cap
  have fixed : MovePrice.Test p (Reflection.flip (states l ++ states r)) U M 0 := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact ok.test
  have extra : Bonus p (Reflection.flip (states l ++ states r)) U M := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact cap
  refine ⟨MovePrice.reflected p,U,M,⟨ok.scale,ok.limit,MovePrice.transport_flip fixed⟩,
    Bonus.reflect extra,?_⟩
  rw [surplus,MovePrice.value_flip,target,MovePrice.full_flip]
  rw [surplus,Dense.states_back vm,Dense.back_length,Dense.back_length,Dense.back_length,
      Nat.add_comm r.length] at s
  exact s
private theorem passCheap (c : WholeGate.Code) (dir : Bool)
    (con : Pairs.Connect a m b) (hp : Profile k a m b)
    (e : Pairs.raw a = Pairs.left z.a) (f : Pairs.raw b = Pairs.right z.b z.k)
    (ok : c.payable = true) (cap : screen c 0 = true) (yes : gate z c dir = true) :
    enough k a m b := by
  simp only [gate,Bool.and_eq_true,beq_iff_eq,←e,←f] at yes
  obtain ⟨⟨eps,mask⟩,yes⟩ := yes
  have sz : Sizes (a++b) := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact con.parts.1.sizes r h
    · exact con.parts.2.2.sizes r h
  have fixed : c.fixed (states a ++ states b) := by
    intro i
    rw [mask,←Pairs.raw_append,fixedBits sz]
    simp only [states,List.flatMap_append]
  obtain ⟨limit,paid⟩ := c.paid ok fixed
  rw [eps] at paid
  have prices : Prices (price c.p) (states a ++ states b) c.unit c.cap :=
    ⟨by omega,by omega,paid⟩
  refine ⟨price c.p,c.unit,c.cap,prices,tested c fixed ok cap,?_⟩
  rw [←c.full] at yes
  exact sound c.p dir con hp prices (by omega) yes

def BoundedPairs := ∀ i ∈ Pairs.approved, ∃ (c : WholeGate.Code) (dir : Bool),
    c.payable = true ∧ c.score=i ∧ highP c=true ∧ gate (Pairs.decode i) c dir = true

theorem placedCheap (all : BoundedPairs) (h : Pairs.PricedPlacement a m b π z)
    (hp : Profile k a m b) (endA : 25 ≤ Ends.D a) (endB : 25 ≤ Ends.D b) : enough k a m b := by
  obtain ⟨c,d,ok,key,pass,g⟩ := all _ h.passed
  rw [Pairs.decode_eligible h.inScope] at g
  unfold highP at pass
  rw [key,Pairs.decode_eligible h.inScope] at pass
  have cap : screen c 0=true := by
    rcases Bool.or_eq_true_iff.mp pass with nope|yes
    · have clash := of_decide_eq_true nope
      rw [←h.head,←h.tail,Pairs.raw_drift,Pairs.raw_drift] at clash
      simp only [Pairs.drift_map] at clash
      omega
    · exact yes
  exact renameCheap π (passCheap c d h.connected (hp.renamed π) h.head h.tail ok cap g)

theorem verifyBridges (tip : Pairs.tipCheck = true) (pre : Pairs.testAll Pairs.active = true)
    (all : BoundedPairs) : shortEnds := by
  intro k z l f b r m h high _ sep
  have hi : 22 ≤ Ends.D z := by have := h.mode; omega
  have hp := profileCase h sep
  rw [(sep.parts h.cuts h.valid).1,Ends.D_append,Ends.D_append] at high
  have t := sep.upper
  have x : 25 ≤ Ends.D l := by omega
  have y : 25 ≤ Ends.D r := by omega
  rcases Pairs.reduce tip pre h.cuts sep h.valid hi with ⟨π,q,p⟩ | ⟨π,q,p⟩
  · exact placedCheap all p hp x y
  · obtain ⟨a,v,c⟩ := (Pairs.Connect.fromBridge h.cuts sep h.valid hi).parts
    exact flipCheap a.sizes v.sizes c.sizes (placedCheap all p hp.mirrored
      (by simpa [Ends.D_back] using y) (by simpa [Ends.D_back] using x))

private theorem bounded (cs : List WholeGate.Code)
    (all : cs.all WholeGate.Code.payable = true)
    (pass : cs.all (fun c => BridgePrice.gate (Pairs.decode c.score) c c.mixed) = true)
    (eq : cs.map WholeGate.Code.score = Pairs.approved)
    (caps : cs.all highP = true) : shortEnds := by
  apply verifyBridges Pairs.tipSuccess Pairs.successful
  intro i h
  rw [←eq, List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,c.mixed,List.all_eq_true.mp all c mc,rfl,List.all_eq_true.mp caps c mc,
    List.all_eq_true.mp pass c mc⟩

theorem shortPass : shortEnds :=
  bounded Tables.tableP (Tables.paid _ Tables.paidP) Tables.joinsP Tables.labelsP EndPlus.paidP
end Seven.EndPlus

end
