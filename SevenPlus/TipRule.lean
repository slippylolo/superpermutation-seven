import SevenPlus.PairWords
namespace Seven.Pairs
open Prefix Dense

def positive (ts : Seq) :=
  let ws := ts.map Prod.snd
  (List.range ws.length).all (fun i => 21*(i+1) < 4*(ws.take (i+1)).sum)

def tipCheck (_defer : Unit := ()) := OpenSearch.short.all fun s =>
  if 22 ≤ drift s ∧ positive s then active.any (fun a => decide (tip a=s)) else true

theorem normWidth (rs : List Row) : (normalize (raw rs)).map Prod.snd = rs.map Prod.snd := by
  simp only [normalize,raw,List.map_map];rfl

theorem tipCoverage (ok : tipCheck = true) (h : Ends.Catalogued rs)
    (hi : 22 ≤ Ends.D rs) (rise : Ends.Rising rs) :
    ∃ a ∈ active, tip a = normalize (raw rs) := by
  obtain ⟨r,s,e,mem⟩ := h
  have mem' : normalize (raw rs) ∈ OpenSearch.short := by subst rs;exact mem
  have pos : positive (normalize (raw rs)) = true := by
    unfold positive
    rw [normWidth]
    let ws := rs.map Prod.snd
    apply List.all_eq_true.mpr
    intro i hi
    have := List.mem_range.mp hi
    have n : (ws.take (i+1)).length = i+1 := by simp [ws];simp at this;omega
    have nz : ws.take (i+1) ≠ [] := by intro bad;rw [bad] at n;simp at n
    have rd := rise.widths _ _ (List.take_append_drop (i+1) ws).symm nz
    rw [n] at rd
    simp only [decide_eq_true_eq]
    dsimp [ws] at rd;omega
  have high : 22 ≤ drift (normalize (raw rs)) := by
    unfold drift
    rw [normWidth,Ends.mass]
    simpa [normalize,raw,Ends.D] using hi
  have one := List.all_eq_true.mp ok _ mem'
  simp only [high,pos,and_self,ite_true,List.any_eq_true,decide_eq_true_eq] at one
  exact one

end Seven.Pairs
