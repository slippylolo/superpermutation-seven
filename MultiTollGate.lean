import SevenPlus.SprintSound
import PeakLeft
import TallCases
import TallToll
import MultiTollReserve
namespace Seven.SoloMulti
open SoloTall (test)
open SoloPeak (Card leftArm)
open ClassTree Dense Prefix Cuts.Early.Interval
set_option maxRecDepth 2048
set_option maxHeartbeats 900000

theorem block (v : Valid (b++x::xs)) (len : (x::xs).length=n) (low : Ends.LowSuffix b)
    (h : Reserve R (b++x::xs)) (start : Index.vId x.1=0) (g : Card)
    (mask : g.code.mask = (Lead.profile (x::xs)).mask) (ok : test n R g = true) (more : 4*g.code.excess ≤ g.code.unit-g.code.cap) : False := by
  let c := g.code
  have fixed : c.fixed (states (x::xs)) := by
    intro i
    rw [show c.mask = _ from mask,Lead.mask_rows _ v.parts.2.sizes]
    constructor
    · rintro ⟨j,e,k⟩
      exact (Index.cId_inj k) ▸ e
    · exact fun e => ⟨i,e,rfl⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Sole.stored_eq] at ok
  obtain ⟨⟨⟨unit,le,budget⟩,test⟩,left⟩ := ok
  change c.unit=100000 at unit
  change 100000*(136-(n:Int))+2*c.cap+R*c.excess<c.total+g.reserve at budget
  have payable : c.payable=true := Sprint.sound c test
  obtain ⟨cap,paid⟩ := c.paid payable fixed
  have only (i : K) : price c.p i = 0 → hits cls (states (x::xs)) i := by
    simp only [WholeGate.Code.payable,Bool.and_eq_true,List.all_eq_true,List.mem_range] at payable
    have zero := payable.1.1.2 _ (Index.cId_lt i)
    change c.p (Index.cId i)=0 → _
    rw [←fixed,←of_decide_eq_true zero]
    simp
  have seen := h (price c.p) (states (x::xs)) c.unit c.cap c.excess (by omega) (by omega)
    (by omega) (by change 4*c.excess ≤ c.unit-c.cap at more; omega) paid (by
      intro i m
      simp only [states,hits,List.flatMap_append,List.map_append,List.mem_append]
      exact .inr m)
  rw [unit] at seen paid
  have charge := leftArm c.p c.cap g.reserve le start v low only paid.2.1 (Fast.all5_ok left)
  rw [c.full, show states (b++x::xs) = states b ++ states (x::xs) from List.flatMap_append ..,
    Payment.valueAppend,Payment.zeroValue _ _ paid.1,List.length_append,len] at seen
  omega

def prices (ps : List Lead.Path) (n : Nat) (f : Lead.Path → Card) :=
  ps.all (fun a => decide ((f a).code.mask = (Lead.mark a).mask ∧ (a.headD (0,0)).1=0)
    && test n (Lead.height a - 29) (f a))
def margin (ps : List Lead.Path) (f : Lead.Path → Card) :=
  ps.all (fun a => decide (4*(f a).code.excess ≤ (f a).code.unit - (f a).code.cap))

theorem avoid (v : Valid z) (eq : z=b++t) (h : Reserve (Ends.D t-29) z)
    (low : Ends.LowSuffix b) (found : ∃ p, Lead.ids (permute p t) ∈ ps)
    (n : Nat) (ge : 1 ≤ n) (ok : prices ps n f=true) (side : margin ps f=true) : t.length ≠ n := by
  intro len
  obtain ⟨p,mem⟩ := found
  have mk := of_decide_eq_true (List.all_eq_true.mp side _ mem)
  let t' := permute p t
  let b' := permute p b
  have path : permute p z = b'++t' := by simp [eq,b',t',permute]
  have rv : Valid (permute p z) := Rename.valid_map p _ v
  have ht : t'.length = n := by simp [t',permute,len]
  have reserve := h.move p
  have lower : Ends.LowSuffix b' := by
    intro a r split
    have eq := congrArg (List.map (Rename.row p.symm)) split
    have old : b = permute p.symm a ++ permute p.symm r := by
      simpa only [b',permute,Rename.rows_left,List.map_append] using eq
    simpa only [driftRename] using low _ _ old
  have useCheck := List.all_eq_true.mp ok _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at useCheck
  let c := f (Lead.ids t')
  have mask : c.code.mask = (Lead.profile t').mask := useCheck.1.1
  have start : ((Lead.ids t').headD (0,0)).1=0 := useCheck.1.2
  have yes : test n (Ends.D t-29) c = true := by
    have h := useCheck.2
    rw [Lead.height_rows,driftRename] at h
    exact h
  rw [path] at rv reserve
  cases e : t' with
  | nil => simp [e] at ht; omega
  | cons x xs =>
    rw [e] at rv reserve ht start mask
    exact block rv ht lower reserve start c mask yes mk
end Seven.SoloMulti
