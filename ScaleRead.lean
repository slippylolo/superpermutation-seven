import ScaleCheck
import StrideProof
import FleetProof
import AStageView
import ScaleData
import DResult
import AStage
import Fleet
import RapidCycles
import DDelta

namespace Seven.Scale
open EndNames Reflection Beginnings.Scopes

def probe (d : Code) : Bool :=
  let u := Tile.start d
  let t := AStage.direct d u
  let z := DTable.general d (ScaleData.parameters d).schedule
  Discount.economic d && RapidCycles.valid d.c &&
    AStage.generic d t u &&
    Fleet.testFront d (Turbo.Board.ofFn (fun i=>u[i.val])) ⟨t,d.c.unit,d.c.cap⟩ z &&
    DDelta.testBack d (Tight.dues d) z

def trial (d : Code) := !d.label.isEmpty &&
  (probe d || check d (ScaleData.parameters d).schedule 4)

theorem probe_ok (ends : LongEnds) (a : Scope) (d : Code)
    (eq : a.rows=d.label) (ne : d.label≠[]) (ok : probe d = true) : PaysSmall a := by
  simp only [probe,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨eco,cy⟩,gn⟩,fw⟩,bw⟩ := ok
  let z := DTable.general d (ScaleData.parameters d).schedule
  have hf : Stride.testFront d (Tile.start d) (Tile.book d) z = true := by
    rw [AStage.same] at fw
    exact Fleet.check_ok d z _ (Turbo.initial _) fw
  exact Discount.check_ok ends a d z eq ne eco (RapidCycles.valid_ok d.c cy)
    (AStage.check_ok d gn) (Stride.front_ok z hf) (DDelta.closeB z bw)

theorem sample (ends : LongEnds) (ds : List Code) (ok : ds.all trial = true)
    (a : Scope) (hit : a.rows ∈ ds.map Code.label) : PaysSmall a := by
  obtain ⟨d,m,eq⟩ := List.mem_map.mp hit
  obtain ⟨ne,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d m)
  have h : d.label ≠ [] := by intro h; simp [h] at ne
  obtain fast|slow := Bool.or_eq_true_iff.mp test
  · exact probe_ok ends a d eq.symm h fast
  · exact check_ok ends a d eq.symm h slow
end Seven.Scale
