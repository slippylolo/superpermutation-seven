import EscapeSound
import WholeGuard
namespace Seven.PositiveBridge.Escape
open ClassTree Prefix Dense WholeGate

theorem known (seen : marked c m ts) (away : m.testBit 720 = false) :
    ∀ i, m.testBit (Index.cId i) = true ↔ hits cls (states ts) i := by
  have id (v : V) (mem : v ∈ states ts) : mark c.p v = Index.cId (cls v) := by
    by_cases zero : c.p (Index.cId (cls v)) = 0
    · have a := (seen 720).mpr (List.mem_map.mpr ⟨v,mem,by simp [mark,Fast.tag,zero]⟩)
      rw [away] at a
      contradiction
    · simp [mark,Fast.tag,zero]
  intro i
  rw [seen,hits,List.mem_map,List.mem_map]
  constructor
  · rintro ⟨v,k,e⟩
    exact ⟨v,k,Index.cId_inj ((id _ k).symm.trans e)⟩
  · rintro ⟨v,k,rfl⟩
    exact ⟨v,k,id _ k⟩

def ownOK (own : Code) :=
  own.payable = true ∧ own.excess=0 ∧ own.mask.testBit 720 = false ∧
    (own.unit:Int)*(137-(own.rows:Int))+own.cap < own.total

theorem ownPrice (ok : ownOK own) (seen : marked c own.mask ts)
    (num : ts.length+1=own.rows) : ownPass (states ts) ((ts.length:Int)+1) := by
  have key : own.fixed (states ts) := known seen ok.2.2.1
  obtain ⟨cap,test⟩ := own.paid ok.1 key
  refine ⟨price own.p,own.unit,own.cap,by omega,by omega,by simpa [ok.2.1] using test,?_⟩
  rw [own.full,show (ts.length:Int)+1=own.rows by omega]
  exact ok.2.2.2
end Seven.PositiveBridge.Escape
