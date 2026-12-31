import SevenPlus.ZeroSound
import SevenPlus.SprintSound
import SoloCycleClass
namespace Seven.SoloLoss
open ClassTree Prefix WholeGate

def price (data : Array (Nat × Array Nat)) (p : List Micro.Token) : ZeroLoss.Card :=
  let vars := data[zeros.idxOf p]?.getD (0,#[])
  ⟨p.map ZeroLoss.toID, vars.1, vars.2⟩

def code (c : ZeroLoss.Card) : WholeGate.Code :=
  ⟨0,0,0,Prices135.Cert.seedMask c.rows,false,false,100000,c.maximum,0,c.prices⟩

def checkPrice (c : ZeroLoss.Card) :=
  decide (13700000 + c.maximum < ((List.range 720).map c.p).sum + 100000*(c.rows.length+1)) &&
    Sprint.payable (code c)

theorem valid (c : ZeroLoss.Card) (h : checkPrice c = true) : ZeroLoss.valid c = true := by
  obtain ⟨strict,yes⟩ := Bool.and_eq_true_iff.mp h
  have ok := Sprint.sound _ yes
  simp only [Code.payable,Sole.stored_eq,Bool.and_eq_true] at ok
  simp only [ZeroLoss.valid,ZeroLoss.stored_eq,Bool.and_eq_true]
  exact ⟨⟨⟨⟨ok.1.1.1,strict⟩,ok.1.1.2⟩,ok.1.2⟩,ok.2⟩

theorem block (data : Array (Nat × Array Nat))
    (ok : zeros.all (fun p => checkPrice (price data p)) = true)
    (q : Config) (hi : q.cost ≤ 137) (mem : w ∈ q.ws)
    (h : Shape w d rs y p) : False := by
  have pat : p ∈ zeros := by
    have inlist := h.pattern
    by_cases m : d=0
    · simpa [patterns,m] using inlist
    · simp [patterns,m] at inlist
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
    (valid _ (List.all_eq_true.mp ok _ pat))
  simp only [ns,Rename.states_map,List.length_map,←h.cost] at ex
  exact ZeroLoss.impossible q hi mem (ZeroLoss.reorder h.rotation.perm (ZeroLoss.pull a _ ex))

end Seven.SoloLoss
