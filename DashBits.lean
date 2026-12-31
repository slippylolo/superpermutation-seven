import Dash
namespace Seven.Dash
theorem read (n : Nat) (h : n≤300000000) : n.toUInt32.toNat=n := by
 simp only [Nat.toUInt32,UInt32.toNat_ofNat']
 omega

theorem plus (a b : UInt32) (h : a.toNat+b.toNat ≤ 300000000) :
 (a+b).toNat = a.toNat+b.toNat := by rw [UInt32.toNat_add];omega

theorem minus (a b : UInt32) (h : b.toNat ≤ a.toNat) (hh : a.toNat ≤ 300000000) :
 (a-b).toNat = a.toNat-b.toNat := by rw [UInt32.toNat_sub];omega

theorem stop (cap bonus n f s D : UInt32)
 (ha : cap.toNat≤1000000) (hb : bonus.toNat≤1000000)
 (hc : n.toNat≤137) (hd : f.toNat≤137) (he : D.toNat≤138000000) :
 valid cap bonus n f s D = MarchFast.valid cap.toNat bonus.toNat n.toNat f.toNat s.toNat D.toNat := by
 unfold valid MarchFast.valid
 congr 1
 apply propext
 change (s≤cap ∨ n<31 ∨ D<38+f ∨ 137<n+f ∨ (D+n<170 ∧ s≤cap+bonus)) ↔ _
 simp only [UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,
  plus n f (by omega),plus D n (by omega),plus cap bonus (by omega),
  plus 38 f (by simp;omega),UInt32.toNat_ofNat]

def Same (fast : Walk) (slow : MarchFast.Walk) (bound : Nat) :=
 ∀ v u (s D n f : UInt32),s.toNat ≤ bound → D.toNat≤bound → n.toNat≤137 → f.toNat≤137 →
 fast v u s D n f=slow v u s.toNat D.toNat n.toNat f.toNat

theorem advance (hs : s.toNat≤bound) (hD : D.toNat≤bound) (hn : n.toNat≤139)
  (hf : f.toNat≤137) (hc : bound≤137000000)
  (ih : Same go old (bound+1000000)) :
 next go old s fee D cut n f =
 MarchFast.next old s.toNat fee.toNat D.toNat cut.toNat n.toNat f.toNat := by
 funext v w a u
 rw [next]
 by_cases large : w>6 ∨ a>1000000
 · rw [ite_eq_left large]
 rw [ite_eq_right large,MarchFast.next]
 let g := D+5*w.toUInt32
 have ge : g.toNat=D.toNat+5*w := by
   simp only [g,UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_ofNat,read w (by omega)]
   omega
 by_cases bad : g≤cut
 · have le : D.toNat+5*w-cut.toNat=0 := by rw [←ge,UInt32.le_iff_toNat_le] at *;omega
   simp only [show D+5*w.toUInt32=g from rfl,bad,le,Nat.lt_irrefl,false_and,↓reduceIte]
 have pos : cut.toNat<g.toNat := by rw [UInt32.le_iff_toNat_le] at bad;omega
 let y:=g-cut
 have ye : y.toNat=D.toNat+5*w-cut.toNat := by
   rw [show y=g-cut from rfl,minus _ _ (by omega) (by omega),ge]
 let r:=if w==5 then f+1 else f
 have re : r.toNat=f.toNat+(w==5).toNat ∧ r.toNat≤138 := by
   unfold r
   cases w==5 <;>simp [UInt32.toNat_add] <;>omega
 let m:=s+a.toUInt32
 let z:=if m≤fee then 0 else m-fee
 have me : m.toNat=s.toNat+a := by
   simp only [m,UInt32.toNat_add,read a (by omega)]
   omega
 have ze : z.toNat=s.toNat+a-fee.toNat := by
   unfold z
   split <;> rename_i h
   · rw [UInt32.le_iff_toNat_le] at h;simp only [UInt32.toNat_ofNat];omega
   · rw [UInt32.le_iff_toNat_le] at h
     rw [minus _ _ (by omega) (by omega),me]
 rw [ite_eq_right bad]
 change (if n+r≤137 ∧ (38+r).toNat≤y.toNat+Tight.read MarchFast.room (n+r).toNat
     then go v u z y n r else u) = _
 simp only [←ye,←re.1,←ze,show 0<y.toNat by omega,true_and,
    UInt32.le_iff_toNat_le,plus n r (by omega),plus 38 r (by simp;omega),
    show (38:UInt32).toNat=38 from rfl,show (137:UInt32).toNat=137 from rfl]
 split <;> rename_i h
 · apply ih <;> omega
 · rfl
end Seven.Dash
