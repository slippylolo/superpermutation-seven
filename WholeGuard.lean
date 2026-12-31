import Guard
import StrictSound
import SevenPlus.WholeLink

namespace Seven.PositiveBridge
open ClassTree Required MovePrice WholeGate Cuts Cuts.Early.Whole

private theorem choose (book : Array Code) (w : Witness) (s : Shape)
    (flag : Bool) (ok : aligned book w s) :
    w.perm < 5040 ∧ ∃ (i : Nat) (c : Code), book[i]? = some c ∧
      c.mask = image s.mask w.perm w.rev ∧ suits s c flag := by
  unfold aligned at ok
  split at ok
  next h =>
    refine ⟨h,?_⟩
    cases h1 : book[w.mixed]? <;> cases h2 : book[w.allpos]? <;>
      simp only [h1,h2,decide_eq_true_eq,Bool.false_eq_true] at ok
    next a b =>
      obtain ⟨am,bp,ap1,ap2⟩ := ok
      cases flag
      · exact ⟨_,a,h1,ap1.2.2.2.symm,ap1.1,ap1.2.1,ap1.2.2.1,am⟩
      · exact ⟨_,b,h2,ap2.2.2.2.symm,ap2.1,ap2.2.1,ap2.2.2.1,bp⟩
  next h => contradiction

theorem pickPrice (ok : ready book) (cov : matched book pick)
    (s : Shape) (mem : s ∈ singles ++ pairs) (P : Rename.Perm) (a : List V)
    (anchor : ∀ c, s.mask.testBit (Index.cId c) = true ↔ hits cls (a.map (Rename.state P)) c) :
    ∃ (c : Code) (i : Nat) (x : V) (flip : Bool),
      book[i]? = some c ∧ suits s c false ∧ c.payable = true ∧
      c.fixed ((a.map (Rename.state P)).map (MovePrice.trans x flip)) := by
  let w := pick s.mask
  obtain ⟨sm,i,c,here,tgt,fits⟩ := choose book w s false (List.all_eq_true.mp cov s mem)
  obtain ⟨x,hx⟩ := Index.vId_surj w.perm sm
  refine ⟨c,i,x,w.rev,here,fits,(Bool.and_eq_true_iff.mp (ok i c here)).2,?_⟩
  intro j
  rw [tgt,←hx]
  exact carried s.mask _ anchor x w.rev j

theorem zeroHits (c : Code) (pay : c.payable = true) (key : c.fixed a) :
    ∀ i, Dense.price c.p i = 0 → hits cls a i := by
  have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pay).1).1).2
  intro i hi
  have h := List.all_eq_true.mp z (Index.cId i) (List.mem_range.mpr (Index.cId_lt i))
  apply (key i).mp
  rw [←of_decide_eq_true h]
  exact beq_iff_eq.mpr hi

def margin (c : Code) (t : Nat) (s : Int) :=
  (c.unit:Int)*(c.rows+(t:Int)-1) + c.total - ((t:Int)-c.pieces)*c.cap - s*c.excess - c.unit*136

theorem guardedWhole (c : Code) (fix : Strings) (P : Rename.Perm)
    (singleton : (c.rows:Int) = total openCost fix) (num : c.pieces = fix.length)
    (pay : c.payable = true) (key : c.fixed ((fix.flatten.map (Rename.state P)).map (MovePrice.trans x r)))
    (guard : guards ((fix.flatten.map (Rename.state P)).map (MovePrice.trans x r))
      (Dense.price c.p) c.unit threshold)
    (gap : threshold ≤ margin c t s) : protects fix t s := by
  obtain ⟨cap,ck⟩ := c.paid pay key
  obtain ⟨q,full,g,test⟩ := mapGuard x r guard ck
  obtain ⟨p,eq,h,valid⟩ := transportGuard P g test
  refine ⟨fix.flatten,p,c.unit,c.cap,c.excess,threshold,fun _ h => h,valid,
    by omega,by omega,by omega,?_,h⟩
  rw [Payment.zeroValue p _ valid.1,lhs,eq,full,c.full,←singleton,←num]
  unfold margin at gap
  omega

end Seven.PositiveBridge
