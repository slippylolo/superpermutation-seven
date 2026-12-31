import HitCuts
namespace Seven.PositiveBridge.High.Hits
open Fast

private def actual : Path → Nat
  | [] => 0
  | a::p => (Lead.cell a).mask ||| actual p

private theorem markMore (p : Path) (a : Lead.Mark) :
    (p.foldl (fun a r=>Lead.add a r (Lead.cell r)) a).mask = a.mask ||| actual p := by
  induction p generalizing a with
  | nil => simp [actual]
  | cons r p ih =>
    rw [List.foldl_cons,ih,actual]
    exact Nat.or_assoc ..

theorem prepend (f : WholeGate.Code) (h : fits f p) (r : Path) : fits f (r++p) := by
  unfold fits Lead.mark at h ⊢
  rw [List.foldl_append,markMore]
  rw [markMore] at h
  simp only [Nat.zero_or,beq_iff_eq] at h ⊢
  rw [Nat.and_or_distrib_left,h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_or]
  cases f.mask.testBit i <;> simp

theorem approval (h : certify f) : approved f := by
  simp only [certify,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  simp only [approved,h.1.1.1,Bool.false_eq_true,↓reduceIte,payable,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨Sprint.sound _ h.1.1.2,h.1.2⟩,h.2⟩

theorem spend (s : Survives stems xs) (e : xs=p++a++m++r)
    (valid : approved f) (h : fits f p) :
    owed f p false ≤ (payments f.ordinary p:Int) + charge f.ordinary a + charge f.ordinary r := by
  have pay := (s.segments (p++a++m) r (r++p++a) m e (by simp)).2 f valid
  have matchSet := extendFits f (prepend f h r) a
  simp only [pressure,matchSet,Bool.not_true,Bool.false_or,decide_eq_true_eq] at pay
  have add (a b : Path) : payments f.ordinary (a++b) = payments f.ordinary a + payments f.ordinary b := by
    simp [payments]
  simp only [owed,List.length_append,add,Int.natCast_add,Int.mul_add,charge_eq,
     show f.ordinary.unit=f.unit from rfl,Bool.false_eq_true,↓reduceIte,
     Int.mul_comm (a.length:Int),Int.mul_comm (r.length:Int)] at pay ⊢
  split at pay <;> omega

theorem notBlocked (s : Survives stems xs) (large : 32 ≤ xs.length) (cap : 3*size xs ≤ 16*xs.length)
    (p : Plan) (e : xs=p.lead++u) (pass : block p) : False := by
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨nz,cnt⟩,fit⟩,lack⟩,front⟩,back⟩,ok⟩ := pass
  obtain ⟨a,m,r,h,b,c⟩ := arms s large cap _ e nz cnt front back
  rw [Sole.stored_eq] at b c
  have cost := spend s (p:=p.lead) (a:=a) (m:=m) (r:=r) (by simp [e,h]) (approval ok) fit
  omega

end Seven.PositiveBridge.High.Hits
