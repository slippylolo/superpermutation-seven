import SevenPlus.Distance
import SevenPlus.Permutations
namespace Seven.Prefix
open ClassTree

def rotate (v : V) (i : Nat) : V :=
  ⟨v.val.rotateLeft i, by
    have h : (v.val.rotateLeft i).Perm v.val := by
      simp only [List.rotateLeft, v.property.1, show ¬6 ≤ 1 by decide, ↓reduceIte]
      exact List.perm_append_comm.trans (by simp)
    exact ⟨h.length_eq.trans v.property.1, h.nodup_iff.mpr v.property.2⟩⟩

abbrev Row := V × Nat
def visits (r : Row) := (List.range r.2).map (rotate r.1)
def claims (r : Row) := visits (r.1, if r.2 = 5 then 6 else r.2)
def last (r : Row) := rotate r.1 (r.2-1)
def seam (r t : Row) := delta (last r) t.1
def apart (r t : Row) := ∀ c, hits cls (claims r) c → ¬ hits cls (claims t) c

def legal (r t : Row) :=
  let d := seam r t
  (d = 2 ∨ d = 3) ∧
  (r.2 = 6 → t.1.val.getD (6-d) 0 ∈ (last r).val.drop 1) ∧
  (t.2 = 6 → (last r).val.getD (d-1) 0 ∈ t.1.val.take 5)

def rises (r : Row) (w q : Nat) : List Row → Prop
  | [] => True
  | t :: ts =>
    let d := seam r t
    legal r t ∧ 1 ≤ t.2 ∧ t.2 ≤ 6 ∧
      (d = 3 → w > 26 ∧ q < 12) ∧
      26*(d-1) < w+5*t.2 ∧ rises t (w+5*t.2-26*(d-1)) (q+(d-2)) ts

def beginning (rs : List Row) :=
  rs.Pairwise apart ∧ ∃ r ts, rs = r :: ts ∧ r.2 = 6 ∧ ts.length = 19 ∧ rises r 4 0 ts
end Seven.Prefix
