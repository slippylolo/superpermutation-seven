import TipPress
import MediumSound
import LongGuard
import SevenPlus.BridgeAll
namespace Seven.PositiveBridge
open ClassTree Dense Prefix Cuts.Early.Interval BridgePrice WholeGate

theorem windowOK (valid : ∀ c ∈ own, Escape.ownOK c)
    (paid : c.payable = true) (key : c.fixed a) (chk : windowTest own c w = true) :
    guards a (price c.p) c.unit w := by
  obtain ⟨test,h⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨pos,d,b⟩ := of_decide_eq_true test
  exact tryEscapeOK own valid c key paid _ _ h pos d b

theorem guards.weaker (h : guards a p U u) (weak : u ≤ v) : guards a p U v := by
  intro j sp low pf one
  exact (h j sp low pf one).imp_left fun z => Int.lt_of_lt_of_le z weak

def peaks (n : Nat) (a b : List Row) :=
  23 ≤ min (Ends.D a) (Ends.D b) ∧ (n=1 → 28 ≤ min (Ends.D a) (Ends.D b))

theorem tipPass (c : Code) (dir : Bool) (good : ∀ c ∈ own, Escape.ownOK c)
    (con : Pairs.Connect a m b) (hp : Profile 2 a m b) (high : peaks n a b)
    (e : Pairs.raw a = Pairs.left z.a) (f : Pairs.raw b = Pairs.right z.b z.k)
    (ok : c.payable = true) (yes : gate z c dir = true)
    (dec : Pairs.decode c.score = z) (press : tipGuard own c = true) :
    protectedBridge n a m b := by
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
  have prices : Prices (price c.p) (states a ++ states b) c.unit c.cap := ⟨by omega,by omega,paid⟩
  refine ⟨price c.p,c.unit,c.cap,prices,?_,?_⟩
  · rw [←c.full] at yes
    exact BridgePrice.sound c.p dir con hp prices (by omega) yes
  · have peq : tipPeak z = min (Ends.D a) (Ends.D b) := by
      rw [tipPeak,←e,←f,Pairs.raw_drift,Pairs.raw_drift]
    simp only [tipGuard,dec,peq,high.1,↓reduceIte] at press
    apply (windowOK good ok fixed press).weaker
    by_cases one : n=1
    · simp [room,one,high.2 one]
    · simp only [room,one,↓reduceIte];split <;> omega

theorem protectedBridge.rename (P : Rename.Perm)
    (h : protectedBridge n (permute P l) (permute P m) (permute P r)) : protectedBridge n l m r := by
  obtain ⟨p,U,M,ok,s,g⟩ := h
  rw [Rename.states_map,Rename.states_map,←List.map_append] at ok g
  refine ⟨Rename.pull P p,U,M,ok.rename P,?_,g.rename P⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

theorem protectedBridge.reflect (vl : Sizes l) (vm : Sizes m) (vr : Sizes r)
    (h : protectedBridge n (back r) (back m) (back l)) : protectedBridge n l m r := by
  obtain ⟨p,U,M,ok,s,g⟩ := h
  rw [Dense.states_back vl,Dense.states_back vr] at ok g
  have eq : Reflection.flip (states l ++ states r) =
      (states r).reverse.map Dense.rev ++ (states l).reverse.map Dense.rev := by
    rw [Reflection.flip,List.reverse_append,List.map_append]
    rfl
  have fix : MovePrice.Test p (Reflection.flip (states l ++ states r)) U M 0 := by
    rw [eq];exact ok.test
  have grd : guards (Reflection.flip (states l ++ states r)) p U (room n U M) := by
    rw [eq];exact g
  refine ⟨MovePrice.reflected p,U,M,⟨ok.scale,ok.limit,MovePrice.transport_flip fix⟩,?_,grd.reflect⟩
  rw [surplus,MovePrice.value_flip,target,MovePrice.full_flip]
  rw [surplus,Dense.states_back vm,Dense.back_length,Dense.back_length,Dense.back_length,
      Nat.add_comm r.length] at s
  exact s

theorem pressureBridges (tip : Pairs.tipCheck = true) (pre : Pairs.testAll Pairs.active = true)
    (good : ∀ k ∈ own, Escape.ownOK k)
    (all : ∀ i ∈ Pairs.approved, ∃ (c : Code), c.score = i ∧ c.payable = true ∧
      gate (Pairs.decode i) c c.mixed = true ∧ tipGuard own c = true) : sparseBridges := by
  have go {a m b π q n} (k : Pairs.PricedPlacement a m b π q) (hp : Profile 2 a m b)
      (high : peaks n a b) : protectedBridge n a m b := by
    obtain ⟨c,eq,ok,g,press⟩ := all _ k.passed
    rw [Pairs.decode_eligible k.inScope] at g
    exact (tipPass c _ good k.connected (hp.renamed π)
      (by simpa only [peaks,Pairs.drift_map] using high) k.head k.tail ok g
      (by rw [eq,Pairs.decode_eligible k.inScope]) press).rename π
  intro n z l f b r m h _ high alone _ sep
  have bound := h.cuts.peaks
  have pk : peaks n l r := ⟨by omega, fun eq => by have := alone eq;omega⟩
  have hi : 22 ≤ Ends.D z := by omega
  have hp := profileCase h sep
  rcases Pairs.reduce tip pre h.cuts sep h.valid hi with ⟨π,q,p⟩|⟨π,q,p⟩
  · exact go p hp pk
  · obtain ⟨a,x,c⟩ := (Pairs.Connect.fromBridge h.cuts sep h.valid hi).parts
    exact (go p hp.mirrored (by simpa [peaks,Ends.D_back,Int.min_comm] using pk)).reflect
      a.sizes x.sizes c.sizes
end Seven.PositiveBridge
