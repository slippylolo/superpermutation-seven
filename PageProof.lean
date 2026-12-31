import Page
import TurboProof
import ReverseProof
import StrideProof
import Primary
import DResult

namespace Seven.Forest.Page
open Reflection EndNames

theorem accepted (s : RapidCycles.Slice) (d : Code) (yes : decideCard s d=true) :
    PaysSmall ⟨d.label,.whole⟩ := by
  simp only [decideCard,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨⟨ne,eco⟩,cy⟩,gen⟩,fw⟩,bw⟩ := yes
  have ok : Turbo.check d=true := gen
  let z := DTable.simple d d.c.score
  have pass : DTable.testBack d (Tight.dues d) z=true := by
    rcases Bool.or_eq_true_iff.mp bw with fast | slow
    · exact ReverseArm.back_ok d fast
    · exact DDelta.closeB z slow
  exact Discount.check_ok (longIfSplit EndNames.excluded) _ d z rfl ne eco
    (RapidCycles.cached_ok s d.c cy) (Turbo.check_ok d ok)
    (Stride.front_ok z fw) pass

def sound (special : List Pattern) := ∀ rs ∈ special, PaysSmall ⟨rs,.whole⟩

theorem rightLabel (p : Ticket.Packet) (j : Nat) (rs : Pattern) :
    (proposal p j rs).label = rs := by
  unfold proposal
  dsimp only
  split <;> rfl

theorem reader_ok (p : Ticket.Packet) (paid : sound special) : validHit (reader special) p := by
  intro j rs hit
  simp only [reader] at hit
  split at hit
  · exact paid rs (of_decide_eq_true hit)
  · simpa only [rightLabel] using accepted p.cache _ hit

theorem complete (paid : sound special) (ok : check generate special lo hi data=true) :
    Primary.Residue lo hi := by
  intro i a b keep other x m _ kind
  have mem : i ∈ List.range' lo (hi-lo) := List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩
  obtain ⟨j,k,h⟩ := fed _ _ 0 _ (beq_iff_eq.mp ok) mem
  simp only [one,other,keep,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨u,pre,bad | ⟨idx,yes⟩⟩ := walked (reader special) _ _ _ _ _ j k h m kind
  · cases bad
  · exact Trunk.sub _ x (reader_ok _ paid _ _ yes) rfl pre

theorem vacuous : sound [] := by simp [sound]
end Seven.Forest.Page
