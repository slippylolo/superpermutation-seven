import SevenPlus.BridgeModel
import SevenPlus.PairIDs
import SevenPlus.BridgeGate
import SevenPlus.WholeSound
import SevenPlus.PairReduction

namespace Seven.BridgePrice
open Dense Prefix ClassTree Cuts.Early.Interval

theorem fixedBits (sz : Sizes rs) (k : K) :
    (Pairs.mask (Pairs.hits (Pairs.raw rs))).testBit (Index.cId k) = true ↔
    hits cls (states rs) k := by
  rw [Pairs.maskAt,Pairs.raw_hits sz,List.map_map]
  simp only [List.mem_map,Function.comp_apply,Pairs.index_id,hits]
  constructor
  · rintro ⟨v,h,e⟩; exact ⟨v,h,Index.cId_inj e⟩
  · rintro ⟨v,h,e⟩; exact ⟨v,h,congrArg _ e⟩

theorem pass (c : WholeGate.Code) (dir : Bool)
    (con : Pairs.Connect a m b) (hp : Profile k a m b)
    (e : Pairs.raw a = Pairs.left z.a) (f : Pairs.raw b = Pairs.right z.b z.k)
    (ok : c.payable = true) (yes : gate z c dir = true) :
    bridgePass k a m b := by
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
  refine ⟨price c.p,c.unit,c.cap,prices,?_⟩
  rw [←c.full] at yes
  exact sound c.p dir con hp prices (by omega) yes

def PaidPairs := ∀ i ∈ Pairs.approved, ∃ (c : WholeGate.Code) (dir : Bool),
    c.payable = true ∧ gate (Pairs.decode i) c dir = true

theorem placement (all : PaidPairs) (h : Pairs.PricedPlacement a m b π z)
    (hp : Profile k a m b) : bridgePass k a m b := by
  obtain ⟨c,d,ok,g⟩ := all _ h.passed
  rw [Pairs.decode_eligible h.inScope] at g
  exact bridgeRename π (pass c d h.connected (hp.renamed π) h.head h.tail ok g)

theorem bridges (tip : Pairs.tipCheck = true) (pre : Pairs.testAll Pairs.active = true)
    (all : PaidPairs) : BridgeTests := by
  intro k z l f b r m h _ sep
  have hi : 22 ≤ Ends.D z := by have := h.mode; omega
  have hp := profileCase h sep
  rcases Pairs.reduce tip pre h.cuts sep h.valid hi with ⟨π,q,p⟩ | ⟨π,q,p⟩
  · exact placement all p hp
  · obtain ⟨a,x,c⟩ := (Pairs.Connect.fromBridge h.cuts sep h.valid hi).parts
    exact bridgeFlip a.sizes x.sizes c.sizes (placement all p hp.mirrored)

end Seven.BridgePrice
