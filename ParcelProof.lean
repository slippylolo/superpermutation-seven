import Parcel
import SheetProof
namespace Seven.Forest.Fare
def ListPaid : List Part → Prop
  | [] => True
  | x::xs => Primary.Residue x.lo x.hi ∧ ListPaid xs

theorem onePaid (ok : pay a=true) : Primary.Residue a.lo a.hi := by
  unfold pay at ok
  split at ok
  · exact marked ok
  · exact blank ok

theorem joined (ok : paid ps=true) : ListPaid ps := by
  induction ps with
  | nil => exact True.intro
  | cons p rest ih =>
    have lhs : pay p && paid rest = true := ok
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp lhs
    exact ⟨onePaid x,ih y⟩
end Seven.Forest.Fare
