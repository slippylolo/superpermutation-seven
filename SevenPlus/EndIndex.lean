import SevenPlus.EndTest
import SevenPlus.PriorSound
import SevenPlus.LongRoute
namespace Seven.EndCost
open Prefix EndNames

theorem digit_rank (w : ShortHoles.Word) : rank (ShortHoles.digits w)=Index.rank w := by
  cases w; rfl

theorem name (v : V) : digits (Index.vId v)=code Fin.val v := by
  change ShortHoles.digits (Index.word (Index.vId v))=_
  rw [Index.word_eq,asWord_digits];rfl

def num (r : Row) := number (token Fin.val r)
def node (r : Row) := head (num r)
def cell (d : Code) (r : Row) := (graph d).rows.read (num r)
def hseam (r t : Row) := seam r t == 3

theorem number_token (r : Row) : num r = 6*Index.vId r.1+r.2-1 := by
  simp only [num,number,token,←name]
  change 6*rank (ShortHoles.digits (Index.word (Index.vId r.1)))+r.2-1=_
  rw [digit_rank,Index.word_eq];rfl

theorem pieces (sz : sized r) :
    num r / 6 = Index.vId r.1 ∧ num r % 6+1=r.2 ∧ num r < 30240 := by
  have := Index.vId_lt r.1
  rw [number_token]; unfold sized at sz;omega

theorem nodeParts (sz : sized r) : node r/2 = Index.vId r.1 ∧ (node r%2==1)=(r.2==6) := by
  obtain ⟨a,b,_⟩ := pieces sz
  unfold node head
  rw [a]
  by_cases six : r.2=6
  · simp [show num r%6=5 by omega,six];omega
  · simp [show (num r%6==5)=false by simp;omega,show (r.2==6)=false by simp [six]]

theorem linked (sz : sized r) (tz : sized t) (ok : legal r t) (dis : apart r t) :
    num r ∈ previous (node t) (hseam r t) := by
  have d : (if hseam r t then 3 else 2)=seam r t := by
    rcases ok.1 with h|h <;> simp [hseam,h]
  have raw := Reflection.Prior.raw Fin.val r t sz ok
  have law := Reflection.Prior.ok Fin.val (fun _ _ h => Fin.ext h) r t [] ok
    (by simp [dis])
  simp only [previous,(nodeParts tz).1,(nodeParts tz).2,d,name,List.mem_map,List.mem_filter]
  refine ⟨token Fin.val r,⟨raw,?_⟩,rfl⟩
  exact (Bool.and_eq_true_iff.mp law).1

theorem stepCell (d : Code) (sz : sized r) :
    (cell d r).next=node r ∧
    (∀ i, (cell d r).mask.testBit i=true ↔ i ∈ ((claims r).map cls).map Index.cId) ∧
    (cell d r).value = Payment.value (Dense.price d.c.p) (visits r)-(d.c.unit:Int) ∧
    (cell d r).score = 5*(r.2:Int)-26 ∧ (cell d r).five=(r.2==5).toNat := by
  obtain ⟨a,b,_⟩ := pieces sz
  let q : Row := (r.1,reserve r.2)
  have szq : sized q := by unfold q reserve; split <;> simp_all [sized]
  have mask := (LongScan.actual d.c false q szq).1
  have pay := (LongScan.actual d.c false r sz).2.1
  rw [LongScan.idsF] at mask pay
  simp only [states,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mask pay
  simp only [cell,graph,build_eq,LongScan.prepared_eq,item,a,b]
  refine ⟨rfl,mask,?_,trivial,trivial⟩
  rw [pay,←Dense.sumValue]
  simp only [List.map_map,Dense.price]
  rfl
end Seven.EndCost
