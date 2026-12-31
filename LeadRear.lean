import ClosingBill
import StemData
namespace Seven.PositiveBridge.High

def compatibleEnd (p : Path) : Bool :=
  let a := reservations p
  (prevRows seed).any fun b => b.2 < 6 && (a &&& shadow b == 0)

def compatibleBeginnings (_defer : Unit := ()) := stems.toList.filter compatibleEnd

theorem reverseStart (s : Survives stems xs) (len : 32 ≤ xs.length) :
    xs.take 20 ∈ compatibleBeginnings := by
  let p := xs.take 20
  have nz : p ≠ [] := by
    intro e
    have size : p.length=20 := by simp [p]; omega
    simp [e] at size
  obtain e|⟨m,j,e⟩ := List.eq_nil_or_concat (xs.drop 20)
  · have low := congrArg List.length e; simp at low; omega
  rw [List.concat_eq_append] at e
  have cut : xs=p++m++[j] := by simp [p,←e]
  have idx : j∈xs := by simp [cut]
  have upper := angleBound s.possible cut
  have small : j.2<6 := by
    unfold angles at upper
    have h := (of_decide_eq_true upper).2.1
    simp [size] at h
    omega
  have arc := segmentArc s (p:=p) (u:=m++[j]) (t:=[]) (by simpa using cut) nz
  have back : j ∈ prevRows seed :=
    previous (journey_width s.journey idx) (s.ids _ idx) (passage_last arc).2
  have d := s.apart
  rw [cut,List.pairwise_append] at d
  have no := clearReservations (p:=p) (u:=[j]) (fun a ha=>d.2.2 _ (List.mem_append_left m ha))
  have h := no j (.head _)
  rw [←shadow_eq] at h
  apply List.mem_filter.mpr
  refine ⟨Std.HashSet.mem_toList.mpr s.prefix20, List.any_eq_true.mpr ⟨j,back,?_⟩⟩
  change (decide (j.2<6) && (reservations p &&& shadow j == 0)) = true
  simp [small,h]

end Seven.PositiveBridge.High
