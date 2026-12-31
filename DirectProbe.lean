import DirectRead
import AStage
import Dart
import Recoil

namespace Seven.Forest.Primary
open EndNames

def arms (d : Code) :=
  let u := Tile.start d
  let book := AStage.direct d u
  let board := Turbo.Board.ofFn (fun i=>u[i.val])
  let t : Fleet.Book := ⟨book,d.c.unit,d.c.cap⟩
  decide (d.label ≠ []) && credit d && AStage.generic d book u &&
    Dart.testFront d board t d.c.score &&
    (Recoil.testBack d board ⟨book,d.c.unit,d.c.cap⟩ || DDelta.testBack d (Tight.dues d) (DTable.simple d d.c.score))

def probe (d : Code) := MicroGate.cycleCheck d.c && arms d

def window (ds : List Code) :=
 let shared := ds.foldl (fun a d=> a &&& d.c.mask) ((1 <<< 720)-1)
 let s := RapidCycles.build shared
 ds.all (fun d => RapidCycles.cached s d.c && arms d)

theorem window_ok (h : window ds=true) (hm : d ∈ ds) : probe d=true := by
 unfold window at h
 obtain ⟨cy,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h d hm)
 exact Bool.and_eq_true_iff.mpr ⟨RapidCycles.cached_ok _ _ cy,ok⟩

def play (payload : String) (lo hi : Nat) :=
  let n := hi-lo
  let b := CompactText.bytes payload
  b.size == 3*615*n && (List.range ((n+23)/24)).all (fun q=>
    let i := 24*q
    window ((List.range (min 24 (n-i))).map (fun j=> issue b lo n (i+j))))

theorem play_ok (h : play payload lo hi=true) (lt : j < hi-lo) :
    probe (issue (CompactText.bytes payload) lo (hi-lo) j)=true := by
 simp only [play,Bool.and_eq_true] at h
 have hw := List.all_eq_true.mp h.2 (j/24) (List.mem_range.mpr (by omega))
 apply window_ok hw
 apply List.mem_map.mpr
 refine ⟨j%24,List.mem_range.mpr (by omega),?_⟩
 rw [show 24*(j/24)+j%24 = j by omega]
end Seven.Forest.Primary
