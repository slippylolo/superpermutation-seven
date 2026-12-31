import CrossData
import SlabCover

namespace Seven.PositiveBridge
def shard (v : Nat) := ((v*7919)%5039)%16
def frame (_defer : Unit := ()) := SprintCross.prepare x.actions stateId Index.reverse Lead.cell
def entries (_defer : Unit := ()) := build x.groups
def lookup := SprintCross.labels frame (SprintCross.find x.groups entries)
def initial (_defer : Unit := ()) := SlabCross.starts trial lookup (x.starts.take 13)
def batch (i : Nat) := SlabCross.starts trial lookup ((x.starts.drop 13).filter (fun v => shard v == i))

theorem batchCover (head : SprintCross.header x = true)
    (first : initial = true)
    (b : ∀ i, i < 16 → batch i = true) : x.cover = true := by
  unfold Input.cover
  refine Bool.and_eq_true_iff.mpr ⟨head,?_⟩
  unfold walkStarts
  rw [Sole.stored_eq,←SprintCross.matchAll_eq,show SprintCross.matchAll x = lookup from rfl]
  apply List.all_eq_true.mpr
  intro v m
  rw [←List.take_append_drop 13 x.starts,List.mem_append] at m
  rcases m with m|m
  · exact List.all_eq_true.mp (SlabCross.starts_ok first) _ m
  · have ok := b (shard v) (Nat.mod_lt _ (by decide))
    exact List.all_eq_true.mp (SlabCross.starts_ok ok) _ (List.mem_filter.mpr ⟨m,by simp⟩)
end Seven.PositiveBridge
