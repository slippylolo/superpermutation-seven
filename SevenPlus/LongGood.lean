import SevenPlus.LongResult
namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem height_bound (v : Valid l) (le : l.length ≤ n) : Ends.D l ≤ height n := by
  by_cases big : 25 < n
  · have := Dmax l v
    unfold height
    split <;> omega
  by_cases empty : l=[]
  · subst l
    change 0 ≤ height n
    unfold height
    repeat first | omega | split
  have g := BridgePrice.validGood v empty
  obtain ⟨m,hm,upper,holes,_⟩ := cheapBounds (states l) g.1 g.2.1 g.2.2
  have eq := v.cost empty
  have gap := holes (by omega)
  unfold ShortHoles.bound at gap
  unfold Ends.D height
  repeat first | omega | split at gap | split

theorem validWith_ok (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (pay : c.payable=true) (zero : c.excess=0)
    (ok : validWith c rec best steps=true) :
    armsPass k b a e := by
  obtain ⟨lim,test⟩ := c.paid pay (fix_of_ready c ready m)
  rw [zero] at test
  apply gate_ok c ready v large m len ⟨by omega,by omega,test⟩ _ ok
  intro md
  have em : e=[] := by rcases ready.scope with a|a <;> grind
  have le := v.longer
  rw [em,List.append_nil,ready.rows] at le
  exact height_bound (v.cuts.left ▸ v.valid).parts.1 le

theorem valid_ok (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (pay : c.payable=true) (zero : c.excess=0)
    (ok : valid c rec=true) :
    armsPass k b a e :=
  validWith_ok c ready v large m len pay zero (steps:=4)
    (best:=propose c (task rec (height rec.size)) (prepared c true)
      (ceilings (prepared c true) c.mask 4).read) ok
end Seven.LongScan
