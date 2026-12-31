import SevenPlus.LossLedger
import Edge26Prices
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
namespace Seven.Edge26Loss
open ClassTree Prefix Prices135 Cuts Cuts.Early.LossTest

def extra (c : ZeroLoss.Card) (e : Nat) : WholeGate.Code :=
  { code c with excess := e }

def checkExtra (c : ZeroLoss.Card) (e maxRest : Nat) :=
  let z := extra c e
  decide (13700000 + c.maximum + e*maxRest < z.total + 100000*(c.rows.length+1)) &&
    Sprint.payable z

theorem blockExtra (hi : q.cost ≤ 137) (ctx : Account q w ks s ell) (h : Shape w d rs y p)
    (c : ZeroLoss.Card) (rows : c.rows = p.map ZeroLoss.toID)
    (ok : checkExtra c e r = true) (sl : s ≤ (r:Int)) : False := by
  have sp := (Micro.treeCycles q.tree _ ctx.mem).1
  have v := ZeroLoss.routeValid h.route ((h.rotation.perm.map cls).nodup_iff.mpr sp)
  let a := Rename.normalize y
  let ns := rs.map (Rename.row a)
  have eq : ns.map Micro.token = p := (ZeroLoss.named h.route).trans h.normalizedEq
  have same : ns.map Dense.liftRow = c.rows := by
    simp only [rows,←eq,List.map_map]
    rfl
  have hv : Dense.Valid ns := Rename.valid_map a _ v
  let z := extra c e
  have fixed : z.fixed (states ns) := by
    intro i
    have inj : Function.Injective Index.cId := fun _ _ h => Index.cId_inj h
    have g := seedSpec Dense.encoding Index.cId Index.cls_eq inj (ZeroLoss.cert c) ns hv.sizes same i
    rw [←g,Cert.inSeed,←Cert.seedMask_spec]
    rfl
  simp only [checkExtra,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨budget,test⟩ := ok
  have strict : 13700000 + c.maximum + e*r < z.total + 100000*(c.rows.length+1) :=
    budget
  obtain ⟨cap,paid⟩ := z.paid (Sprint.sound _ test) fixed
  simp only [ns,Rename.states_map] at paid
  obtain ⟨p',tot,un⟩ := MovePrice.transport_perm a paid
  have ex : MovePrice.Test p' w 100000 c.maximum e :=
    un.replace (fun _ => (h.rotation.perm.map cls).mem_iff.symm)
  obtain ⟨rest,perm,cost,_⟩ := ctx.other
  have bound := Payment.cyclePrices p' q.p w q.ws _ q.nonempty q.distinct q.tree perm
    100000 c.maximum e (by decide) (by change c.maximum ≤ 100000 at cap; omega)
    (by omega) ex.2.1 ex.2.2 ex.1
  change Payment.sum cycleCost rest = s at cost
  rw [tot,z.full,cost,h.cost] at bound
  have prod := Int.mul_le_mul_of_nonneg_left sl (show 0 ≤ (e:Int) by omega)
  have len := congrArg List.length same
  simp only [ns,List.length_map] at len
  unfold Config.cost at hi
  rw [←Int.natCast_mul] at prod
  omega
end Seven.Edge26Loss

namespace Seven.Edge26Loss
open ClassTree Prefix Cuts.Early.LossTest

theorem blockOne (data : Array (Nat × Array Nat))
    (q : Config) (hi : q.cost ≤ 137) (mem : w ∈ q.ws)
    (h : Shape w d rs y p) (ok : checkPrice (price data p) = true) : False := by
  have pat : p ∈ orbits := h.pattern
  have sp := (Micro.treeCycles q.tree _ mem).1
  have v := ZeroLoss.routeValid h.route ((h.rotation.perm.map cls).nodup_iff.mpr sp)
  let a := Rename.normalize y
  let ns := rs.map (Rename.row a)
  have eq : ns.map Micro.token = p := (ZeroLoss.named h.route).trans h.normalizedEq
  have same : ns.map Dense.liftRow = (price data p).rows := by
    change ns.map Dense.liftRow = p.map ZeroLoss.toID
    simp only [←eq,List.map_map]
    rfl
  have ex := ZeroLoss.covered ns (Rename.valid_map a _ v) _ same
    (valid _ ok)
  simp only [ns,Rename.states_map,List.length_map,←h.cost] at ex
  exact ZeroLoss.impossible q hi mem (ZeroLoss.reorder h.rotation.perm (ZeroLoss.pull a _ ex))

def checkBoth (e b : Nat) (c : ZeroLoss.Card) :=
  if c.rows.length=13 then checkExtra c e b else checkPrice c

theorem paidBoth (hi : q.cost ≤ 137) (ctx : Account q w ks s ell) (h : Shape w d rs y p)
    (data : Array (Nat × Array Nat)) (all : orbits.all (fun p => checkBoth e b (price data p)) = true)
    (sl : cycleCost w=14 → s ≤ (b:Int)) : False := by
  let c := price data p
  have ok := List.all_eq_true.mp all _ h.pattern
  change checkBoth e b c = true at ok
  have rows : c.rows = p.map ZeroLoss.toID := rfl
  by_cases z : c.rows.length = 13
  · have length : c.rows.length = rs.length := by
      rw [rows,←h.normalizedEq]
      simp [Micro.normalized]
    have bound := sl (by have := h.cost;omega)
    exact blockExtra hi ctx h c rows (e:=e) (by simpa [checkBoth,z] using ok) bound
  · have paid : checkPrice c = true := by simpa [checkBoth,z] using ok
    exact blockOne data q hi ctx.mem h paid
end Seven.Edge26Loss
