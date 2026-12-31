import FerrisProof
import SevenPlus.Required
import Twin
import WholeGuard
namespace Seven.PositiveBridge
open ClassTree Cuts Cuts.Early WholeGate Required

def PairCheck := ∀ u v (t : Nat) (s : Int), good u → good v → simple cls (u++v) →
    tiny u → tiny v → 2 ≤ t → t ≤ 109 → 0 ≤ s →
    s ≤ score u + score v + ((t:Int)-2)*3-7 → protects [u,v] t s

theorem pairCheck (ok : ready book) (cov : matched book pick)
    (checks : ∀ (i : Nat) c, book[i]? = some c → twin c = true) : PairCheck := by
  intro u v t s gu gv sp tu tv lo hi pos maxs
  obtain ⟨P,k,m,num,rows,x,anchor⟩ := Required.pair u v gu gv sp tu tv
  obtain ⟨c,i,y,r,here,fits,pay,key⟩ := pickPrice ok cov k (List.mem_append_right _ m) P
    [u,v].flatten (by simpa using anchor)
  have n : c.pieces = 2 := fits.1.symm.trans num
  have test := checks i c here
  simp [twin,n,Bool.and_eq_true] at test
  have marginOK : (3:Int) ≤ margin c t s := by
    have e := test.1 t (by omega)
    rw [←x,fits.2.2.1] at maxs
    have w := (of_decide_eq_true e) (by omega) lo
    have := Int.mul_le_mul_of_nonneg_right maxs (show (0:Int) ≤ c.excess by omega)
    unfold margin
    rw [n,show ((2:Nat):Int)=2 from rfl]
    omega
  apply guardedWhole c [u,v] P (by simpa [total,←fits.2.1] using rows) n pay key _ marginOK
  rcases test.2 with fast | original
  · exact Ferris.checked c _ key pay [] (by simp) fast
  exact (Toll.proves (Strict.sound c (by decide) original) (zeroHits c pay key)).guards

end Seven.PositiveBridge
