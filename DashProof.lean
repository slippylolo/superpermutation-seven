import DashBits
import MarchFastProof

namespace Seven.Dash
open Fleet (Book Board)
theorem move (t : Book) (b : Bool) (unit : t.unit≤1000000)
  (hc : bound≤137000000) (ih : Same go old (bound+1000000)) :
  Same (side t b go old) (MarchFast.side t b old) bound := by
 intro v u s D n f hs hD hn hf
 let e : UInt32 := if b then t.unit.toUInt32 else 0
 let fee := t.unit.toUInt32+e
 let cut : UInt32 := if b then 52 else 26
 let m := n+(if b then 2 else 1)
 let least := if fee<s then 0 else (1+fee-s).toNat
 have eu := read _ (show t.unit≤300000000 by omega)
 have ee : e.toNat = if b then t.unit else 0 := by cases b <;>simp [e,eu]
 have fe : fee.toNat=t.unit+e.toNat := by
   have : e.toNat ≤ t.unit := by rw [ee];split <;>omega
   unfold fee;rw [plus _ _ (by omega),eu]
 have ce : cut.toNat=(if b then 52 else 26) := by cases b <;>rfl
 have me : m.toNat=n.toNat+DTable.bump b ∧ m.toNat≤139 := by
   cases b <;>simp [m,DTable.bump,UInt32.toNat_add] <;>omega
 have le : least=1+fee.toNat-s.toNat := by
   unfold least
   split <;>rename_i g <;>rw [UInt32.lt_iff_toNat_lt] at g
   · omega
   · have small : fee.toNat≤2000000 := by rw [fe,ee]; split <;>omega
     have one : (1+fee).toNat=1+fee.toNat := by rw [plus _ _ (by simp;omega)];rfl
     rw [minus _ _ (by omega) (by omega),one]
 change (if s≤e ∨ (b=true ∧ D≤26) then u else
   Breaker.go t (next go old s fee D cut m f) u least b v) = _
 rw [advance hs hD me.2 hf hc ih]
 simp only [MarchFast.side,UInt32.le_iff_toNat_le,show (26:UInt32).toNat=26 from rfl,
   le,fe,ee,ce,me.1]

theorem walk_eq (t : Book) (a : UInt32) (hc : t.cap≤1000000) (hu : t.unit≤1000000)
  (ha : a.toNat≤1000000) (k bound : Nat) (h : bound+1000000*k≤138000000) :
  Same (walk t a k) (MarchFast.walk t a.toNat k) bound := by
 have cap := read _ (show t.cap≤300000000 by omega)
 induction k generalizing bound with
 | zero =>
   intro v u s D n f hs hD hn hf
   rw [walk,MarchFast.walk,stop _ _ _ _ _ _ (by omega) ha hn hf (by omega),cap]
 | succ k ih =>
   have step := ih (bound+1000000) (by omega)
   intro v u s D n f hs hD hn hf
   have small : bound≤137000000 := by omega
   rw [walk,MarchFast.walk,stop _ _ _ _ _ _ (by omega) ha hn hf (by omega),cap]
   dsimp only
   rw [move t false hu small step _ _ _ _ _ _ hs hD hn hf,
       move t true hu small step _ _ _ _ _ _ hs hD hn hf]

theorem front_ok (d : EndNames.Code) (u : Board) (t : Book) (a : Nat)
 (yes : testFront d u t a=true) : Fleet.testFront d u t (DTable.simple d a)=true := by
 apply MarchFast.front_ok
 simp only [testFront,Bool.and_eq_true,decide_eq_true_eq] at yes
 obtain ⟨⟨e,h,hd,hc,ha,hu,hn,hf,hs⟩,yes⟩ := yes
 let s:=((t.cap:Int)-d.x).toNat
 let D:=(d.ceiling+d.offset).toNat
 let f:=EndCost.count d.label
 have ea := read a (by omega)
 have en := read d.cost (by omega)
 have es := read s (by omega)
 have ed := read D (by omega)
 have ef := read f (by omega)
 have eq := walk_eq t a.toUInt32 hc hu (by omega) 137 1000000 (by omega)
   (Front.finalNode d.label) u s.toUInt32 D.toUInt32 d.cost.toUInt32 f.toUInt32
   (by omega) (by omega) (by omega) (by omega)
 rw [ea,en,es,ed,ef] at eq
 simp only [MarchFast.testFront,Bool.and_eq_true,decide_eq_true_eq]
 refine ⟨⟨e,h⟩,?_⟩
 exact ((congrArg (fun w : Board => !w[1024]) eq).symm.trans yes)
end Seven.Dash
