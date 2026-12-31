import SevenPlus.Reference
import SevenPlus.Mirror
import SevenPlus.DFS

namespace Seven.Dense
open Prefix ClassTree
theorem visits_next (v : V) (n : Nat) (h : n < 6) :
    visits (v,n+1) = v :: visits (rotate v 1,n) := by
  obtain ⟨a,b,c,d,e,f,hv⟩ := sixLetters v
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [visits,List.range_succ,rotate,List.rotateLeft,hv] <;>
    exact Subtype.ext hv.symm

theorem last_next (v : V) (n : Nat) (h : 0 < n) (lt : n < 6) :
    last (v,n+1) = last (rotate v 1,n) := by
  obtain ⟨a,b,c,d,e,f,hv⟩ := sixLetters v
  have : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [last,rotate,List.rotateLeft,hv]

structure Encoding where
  vid : V → Nat
  small : ∀ v, vid v < 5040
  turns : ∀ v, Index.turn (vid v) = vid (rotate v 1)
  edges : ∀ v w, cls v ≠ cls w → delta v w = 2 →
    ∃ j < 5, Index.next (vid v) j = vid w

namespace Encoding
variable (e : Encoding) (c p : Nat → Nat)
def lift (r : Row) : Fast.Row := (e.vid r.1,r.2)
def tag (v : V) := Fast.tag p (c (e.vid v))
def pay (v : V) := p (c (e.vid v))

theorem accurate (v : V) (n : Nat) (h : n ≤ 6) :
    let f := Fast.reference c p (e.vid v) n
    let vs := visits (v,n)
    (∀ i, f.mask.testBit i = true ↔ i ∈ vs.map (e.tag c p)) ∧
    f.pay = (vs.map (e.pay c p)).sum ∧
    (n > 0 → f.last = e.vid (last (v,n))) ∧
    ((vs.map (e.tag c p)).Nodup → f.distinct = true) := by
  induction n generalizing v with
  | zero => simp [Fast.reference,visits]
  | succ n ih =>
    obtain ⟨hm,hp,hl,hd⟩ := ih (rotate v 1) (by omega)
    simp only [Fast.reference,e.turns,visits_next v n (by omega),List.map_cons]
    refine ⟨?_,by simp [hp,pay],?_,?_⟩
    · intro i
      simp only [Nat.testBit_or, Fast.bit_at, Bool.or_eq_true, decide_eq_true_eq, hm, List.mem_cons]
      rw [eq_comm (a := i)]; rfl
    · intro _
      by_cases z : n = 0
      · simp [z,last,rotate_zero]
      · simp [z,hl (by omega),last_next v n (by omega) (by omega)]
    · intro nd
      obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
      have hb := Fast.freshBit _ _ (fun a => ne ((hm _).mp a))
      simp only [tag] at hb
      simp [hb,hd rest]

theorem monotone (v j k : Nat) (h : j ≤ k) :
    (Fast.reference c p v j).pay ≤ (Fast.reference c p v k).pay := by
  induction j generalizing k v with
  | zero => simp [Fast.reference]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => simpa [Fast.reference] using ih (Index.turn v) k (by omega)
end Encoding
end Seven.Dense
