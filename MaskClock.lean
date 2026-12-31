import SevenPlus.EndGate
namespace Seven.EndNames
private def stock (_load : Unit := ()) :=
  Array.ofFn fun j : Fin 30240 => (Fast.reference Index.cls (fun _ => 1) (j.val/6) (j.val%6+1)).mask

private def readKnown (v k : Nat) : Nat :=
  if h:v < 5040 ∧ 0 < k ∧ k ≤ 6 then
    stock[6*v+k-1]'(by simp only [stock,Array.size_ofFn];omega)
  else (Fast.reference Index.cls (fun _ => 1) v k).mask

theorem readKnown_eq (v k : Nat) :
    readKnown v k = (Fast.reference Index.cls (fun _ => 1) v k).mask := by
  unfold readKnown
  split
  · simp only [stock,Array.getElem_ofFn]
    have a : (6*v+k-1)/6 = v := by omega
    have b : (6*v+k-1)%6+1 = k := by omega
    rw [a,b]
  · rfl

def rowFast (r : Beginnings.Row) := readKnown (rank r.1) r.2
def fastMask : Pattern → Nat
  | [] => 0
  | r::rs => rowFast r ||| fastMask rs

theorem rowFast_eq (r : Beginnings.Row) : rowFast r = rowMask r := readKnown_eq _ _
theorem fastMask_eq (r : Pattern) : fastMask r = mask r := by
  induction r with
  | nil => rfl
  | cons r rs ih => simp only [fastMask,mask,rowFast_eq,ih]
end Seven.EndNames
