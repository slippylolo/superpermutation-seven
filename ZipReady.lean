import TwinGate
import ReplayDepth
import SparseStart
import SlackGate
import SevenPlus.ParallelLists
namespace Seven.PositiveBridge.High.Zip
def initial (num den depth : Nat) (offer : Offer) :=
  attempt false offer num den depth 0
def batch (num den depth : Nat) (offer : Offer) (cs : List WholeGate.Code) :=
  initial num den depth offer && Tables.parallelLists cs direct

theorem ready (h : batch num den depth offer cs) :
    (walk (Sole.stored plain) num den offer depth 0 true 0 0 0 [] && cs.all direct)=true := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨walks (attempted a),Tables.checkedLists _ _ b⟩

def long (num den depth : Nat) (cs : List WholeGate.Code) :=
  batch num den depth (fun p=> !possible p || book cs p) cs

theorem long_ok (h : long num den depth cs) : stretch num den depth cs := ready h
theorem slim_ok (h : long 163 31 31 cs) : narrowTest cs := long_ok h
theorem first_ok (h : batch 157 30 30 (fun p=> !matching p || book cs p) cs) : testStarts cs := ready h

def elastic (p : Elastic.Pair) (cs : List WholeGate.Code) :=
  initial (5*p.1+p.2) p.1 p.1 (fun a=> !Elastic.need p a || book cs a)
def tables (ps : List Elastic.Pair) (cs : List WholeGate.Code) :=
  Tables.parallelLists cs direct && Tables.parallelLists ps (fun p=>elastic p cs)
theorem tested (hs : tables ps cs) : Elastic.tables ps cs := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp hs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Tables.checkedLists _ _ a,List.all_eq_true.mpr ?_⟩
  intro p m
  have ok:=List.all_eq_true.mp (Tables.checkedLists _ _ b) p m
  exact walks (attempted ok)

def twin (p : Twin.Pair) (cs : List WholeGate.Code) :=
  initial (5*p.1+p.2) p.1 p.1 (fun a=> !Twin.need p a || book cs a)
def both (ps : List Twin.Pair) (cs : List WholeGate.Code) :=
  Tables.parallelLists cs direct && Tables.parallelLists ps (fun p=>twin p cs)
theorem twinChecked (hs : both ps cs) : Twin.tables ps cs := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp hs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Tables.checkedLists _ _ a,List.all_eq_true.mpr ?_⟩
  intro p m
  have ok:=List.all_eq_true.mp (Tables.checkedLists _ _ b) p m
  exact walks (attempted ok)

def cover (set : Flux.IndexSet) := attempt true (Flux.listed set) 223 42 69 69
theorem complete {set : Flux.IndexSet} (ok : cover set) : Flux.covered set:=flux (attempted ok)
end Seven.PositiveBridge.High.Zip
