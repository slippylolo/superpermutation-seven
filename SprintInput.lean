import SprintGroup
import SlabCover
import GroupInput
namespace Seven.PositiveBridge
namespace SprintCross

private theorem save_eq (f : Label) : (save f).read = f := by funext i; simp [save,Saved.read]
private theorem saveGet_eq (f : Get) : (saveGet f).read = f := by
  funext r
  dsimp only [Cells.read,saveGet]
  rw [Sole.read_eq]

def find (gs : Array Group) (book : Book) (z : Lead.Mark) (left : Nat) :=
  match book[maskKey z.mask]? with
  | none => false
  | some i =>
    match gs[i]? with
    | none => false
    | some g => g.accepts z left

def matchAll (x : Input) := labels (prepare x.actions stateId Index.reverse Lead.cell)
  (find x.groups (build x.groups))

theorem matchAll_eq (x : Input) : matchAll x = offered x.actions x.groups (build x.groups) := by
  funext ids
  unfold matchAll labels prepare
  simp only [save_eq,saveGet_eq,List.any_map,Function.comp_def]
  rfl

def stage (x : Input) (subset : List Nat) := SlabCross.starts trial (matchAll x) subset
def header (x : Input) := safe x.actions && safeSeeds x.seeds && completeStarts x.seeds x.starts

theorem cover (x : Input) (h : header x = true) (all : stage x x.starts = true) : x.cover = true := by
  unfold Input.cover
  refine Bool.and_eq_true_iff.mpr ⟨h,?_⟩
  unfold stage at all
  unfold walkStarts
  rw [Sole.stored_eq,←matchAll_eq]
  exact SlabCross.starts_ok all

end SprintCross
end Seven.PositiveBridge
