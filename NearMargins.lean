import NearGate
import NearOffer
import NearValid
namespace Seven.NearTri
open ClassTree Prefix Dense WholeGate Cuts.Early.Interval LongScan

theorem standardMargins (c : Code) (ready : Lead.Ready rec b a e)
    (m : c.mask=rec.mask) (v : Valid (b++(a++e)))
    (ok : Prices (price c.p) (states a) c.unit c.cap) : MarginOK c b e := by
  obtain ⟨fe,fb,ext⟩ := separation c ready m v
  have fix := fix_of_ready c ready m
  exact ⟨fe,ext,forwardCap c ok fix v.parts.2.parts.2 fe,backwardCap c ok fix v.parts.1 fb⟩

def seenMask (c : Code) (w : List V) :=
  ∀ i, (maskOf c.pieces).testBit (Index.cId i) = true ↔ hits cls w i

theorem widerMargins (c : Code) (v : Valid (b++(a++e)))
    (base : MarginOK c b e) (fixed : c.fixed (states a)) (seen : seenMask c w)
    (joint : (List.range 720).any (fun i => c.mask.testBit i && (maskOf c.pieces).testBit i) = true)
    (one : atMostOne cls (states (b++(a++e))) w) : MarginOK (wide c) b e := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp joint
  obtain ⟨key,rfl⟩ := Index.cId_surj _ (List.mem_range.mp hi)
  obtain ⟨f,s⟩ := Bool.and_eq_true_iff.mp h
  have anchor := idsHit.mpr ((fixed key).mp f)
  have onCycle := (seen key).mp s
  have all := idsND v
  rw [ids_append,ids_append,List.nodup_append,List.nodup_append] at all
  have old : ∀ i ∈ ids false (b++(a++e)), (wide c).mask.testBit i=true → c.mask.testBit i=true := by
    intro n hn he
    change (c.mask ||| maskOf c.pieces).testBit n=true at he
    rw [Nat.testBit_or,Bool.or_eq_true] at he
    rcases he with he|he
    · exact he
    rw [idsF,List.mem_map] at hn
    obtain ⟨j,hit,rfl⟩ := hn
    have ka : hits cls (states (b++(a++e))) key := by
      apply idsHit.mp
      rw [ids_append,ids_append]
      exact List.mem_append_right _ (List.mem_append_left _ anchor)
    have eq := one j key hit ((seen j).mp he) ka onCycle
    rw [eq]; exact f
  have up : ∀ b r, capped c b r → capped (wide c) b r := by
    intro b r yes l t E
    have := yes l t E
    change cash c b t ≤ ((c.cap + rise c.pieces : Nat) : Int)
    omega
  refine ⟨?_,?_,up _ _ base.capF,up _ _ base.capB⟩
  · intro n mem yes
    apply base.front n mem
    apply old n _ yes
    rw [ids_append,ids_append]
    exact List.mem_append_right _ (List.mem_append_right _ mem)
  intro U cv i mem yes
  have first : i ∈ ids false b := by simpa [idsB v.parts.1.sizes] using mem
  rcases cv _ yes with bad|bad
  · have fb := base.rear _ (show covered c.mask c.mask (ids false e) from fun _ h => .inl h)
    apply fb _ mem
    apply old i _ bad
    rw [ids_append]
    exact List.mem_append_left _ first
  · exact all.2.2 _ first _ (List.mem_append_right _ bad) rfl
end Seven.NearTri
