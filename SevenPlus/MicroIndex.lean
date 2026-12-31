import SevenPlus.WholeSound
import SevenPlus.CyclePrices
namespace Seven.MicroGate
open ClassTree Micro WholeGate

def rows := catalogue.univ.map fun i => (Micro.code i, Index.cId i)
def dict : Std.HashMap Nat Nat := .ofList rows

def index (i : Nat) := dict[i]?.getD 720

private theorem codeInj : Function.Injective Micro.code :=
  fun _ _ e => Subtype.ext (key_injective e)

theorem decode (k : K) : index (Micro.code k) = Index.cId k := by
  have nd : rows.Pairwise (fun a b => (a.1 == b.1) = false) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ catalogue.nodup
    intro x y h
    exact beq_eq_false_iff_ne.mpr (fun e => h (codeInj e))
  have hit : (Micro.code k, Index.cId k) ∈ rows :=
    List.mem_map.mpr ⟨k,catalogue.full k,rfl⟩
  have e : dict[Micro.code k]? = some (Index.cId k) :=
    Std.HashMap.getElem?_ofList_of_mem (by simp) nd hit
  simp [index,e]

theorem validIndex (n : Nat) (lt : index n < 720) : ∃ k, Micro.code k = n := by
  by_cases yes : n ∈ rows.map Prod.fst
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp yes
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,eq⟩
  · have e : dict[n]? = none :=
      Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using yes)
    simp [index,e] at lt

def masked (c : Code) (i : Nat) := decide (i < 720) && c.mask.testBit i

theorem fixedKey (fixed : Code.fixed c a) (n : Nat) :
    masked c (index n) = decide (n ∈ blocked a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [masked,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨lt,bit⟩
    obtain ⟨k,rfl⟩ := validIndex n lt
    rw [decode] at bit
    exact List.mem_map.mpr ⟨k,(fixed k).mp bit,rfl⟩
  · intro yes
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp yes
    rw [decode]
    exact ⟨Index.cId_lt k,(fixed k).mpr m⟩

end Seven.MicroGate
