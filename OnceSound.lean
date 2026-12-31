import SevenPlus.Required
import ScoreOne
import WholeGuard
namespace Seven.PositiveBridge
open ClassTree Cuts Cuts.Early WholeGate Required

def OneCheck := ∀ u (t : Nat) (s : Int), good u → 5 ≤ t → t ≤ 109 → 0 ≤ s →
    score u = 1 → (openCost u = 18 ∨ openCost u = 22) →
    s ≤ (t:Int)-5 → protects [u] t s

theorem oneCheck (ok : ready book) (cov : matched book pick)
    (checks : ∀ (i : Nat) c, book[i]? = some c → onceGuard c = true) : OneCheck := by
  intro u t s good lo hi _ sc sizes maxs
  obtain ⟨P,k,m,num,rows,x,anchor⟩ := Required.medium u good (by omega) (by omega) (by omega)
  obtain ⟨c,i,y,r,here,fits,pay,key⟩ := pickPrice ok cov k (List.mem_append_left _ m) P
    [u].flatten (by simpa using anchor)
  have n : c.pieces = 1 := fits.1.symm.trans num
  have mixed : c.mixed=true := fits.2.2.2
  have score1 : c.score=1 := by have := fits.2.2.1;omega
  have size : c.rows=18 ∨ c.rows=22 := by have := fits.2.1;omega
  have test := checks i c here
  simp only [onceGuard,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,mixed,n,score1,
    size,true_and,↓reduceIte,List.all_eq_true,List.mem_range] at test
  have marginOK : (36000:Int) ≤ margin c t s := by
    have e := test.1 t (by omega)
    have w := (of_decide_eq_true e) lo
    have := Int.mul_le_mul_of_nonneg_right maxs (show (0:Int) ≤ c.excess by omega)
    unfold margin
    rw [n,show ((1:Nat):Int)=1 from rfl]
    omega
  apply guardedWhole c [u] P (by simpa [total,←fits.2.1] using rows) n pay key _ marginOK
  exact (Toll.proves (Strict.sound c (by decide) test.2) (zeroHits c pay key)).guards
end Seven.PositiveBridge
