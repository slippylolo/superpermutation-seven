import Shapes
import Discount
import ScaleLow

namespace Seven.DTable
open EndNames EndCost
abbrev arc := Tight.Arc
abbrev Sheet := Memo Tight.Six

def row (front : Bool) (z : Nat) : arc := 
  if front then Tight.arcs.read z else { Tight.arcs.read z with next := head z }

def list (front b : Bool) (v : Nat) :=
  (((if front then Front.geometry else EndCost.geometry) b).read v).map (row front)

def forwardLight (_defer : Unit := ()) := build 10080 (list true false)
def forwardHeavy (_defer : Unit := ()) := build 10080 (list true true)
def backwardLight := build 10080 (list false false)
def backwardHeavy := build 10080 (list false true)

def catalog (front heavy : Bool) :=
 if front then if heavy then forwardHeavy else forwardLight
 else if heavy then backwardHeavy else backwardLight

def abstract (d : Code) (forward : Bool) := if forward then Front.graph d else EndCost.graph d

def charged (pay : Sheet) (r : arc) := ((Tight.read pay r.idx).read r.width : Int)

def expand (d : Code) (r : arc) : Item :=
  ⟨r.next,r.mask,charged (Tight.dues d) r - (d.c.unit:Int),
    5*(r.width:Int)-26,(r.width==5).toNat⟩

private theorem entry (d : Code) (f : Bool) (z : Nat) :
    expand d (row f z) = (abstract d f).rows.read z := by
  have h := Tight.dues_eq d (z/6) (z%6+1) (by omega) (by omega)
  have w := (Tight.table_props d z).2.1
  simp only [Front.graph,build_eq,Front.item,EndCost.item,LongScan.prepared_eq,Tight.arc] at w
  cases f <;> simp only [row,Tight.arcs,build_eq,expand,charged,Tight.arc,Bool.false_eq_true,
    ↓reduceIte,abstract,Front.graph,graph,Front.item,EndCost.item,LongScan.prepared_eq,h,w] <;> rfl

theorem fixed (d : Code) (front : Bool) : (abstract d front).fixed = Tight.fixed d.label := by
  cases front
  · have aux (a : Pattern) : used (EndCost.graph d).rows a = Tight.fixed a := by
      induction a with
      | nil => rfl
      | cons r rs ih =>
        have hh (z : Nat) : ((EndCost.graph d).rows.read z).mask = occupiedBy z := by
          simp only [EndCost.graph,build_eq,EndCost.item,LongScan.prepared_eq,occupiedBy,rawMask,
                     Sole.read_eq,raw,LongScan.table,LongScan.info]
        simp only [used,Tight.fixed,Tight.arcs,build_eq,Tight.arc,hh,ih]
    exact aux _
  · exact Tight.fixed_eq d

theorem choice (d : Code) (f b : Bool) (v : Nat) (h : r∈choices (abstract d f) v b) :
    ∃ x∈Tight.read (catalog f b) v, expand d x=r := by
  have key : ∃ z ∈ ((if f then Front.geometry else EndCost.geometry) b).read v,
      (abstract d f).rows.read z=r := by
    have aux (xs : List Nat) (rows : Memo Item) (m : Nat)
        (mem : r ∈ xs.filterMap (fun z => if m &&& (rows.read z).mask=0 then some (rows.read z) else none)) :
        ∃ z∈xs, rows.read z=r := by
      obtain ⟨z,mem,h⟩ := List.mem_filterMap.mp mem
      split at h
      · exact ⟨z,mem,Option.some.inj h⟩
      · contradiction
    cases f
    · have eq : (if b then (EndCost.graph d).heavy else (EndCost.graph d).light) = 
          EndCost.offers (EndCost.graph d).rows (EndCost.graph d).fixed b := by cases b <;> rfl
      simp only [abstract,Bool.false_eq_true,↓reduceIte,choices,eq,EndCost.offers,build_eq] at h ⊢
      exact aux _ _ _ h
    · have eq : (if b then (Front.graph d).heavy else (Front.graph d).light) =
          Front.offers (Front.graph d).rows (Front.graph d).fixed b := by cases b <;> rfl
      simp only [abstract,↓reduceIte,choices,eq,Front.offers,build_eq] at h ⊢
      exact aux _ _ _ h
  obtain ⟨z,m,eq⟩ := key
  have ls : Tight.read (catalog f b) v = list f b v := by
    cases f <;> cases b <;>
      simp [Tight.rd,catalog,forwardLight,forwardHeavy,backwardLight,backwardHeavy,build_eq]
  rw [ls]
  exact ⟨row f z,List.mem_map_of_mem m,(entry d f z).trans eq⟩

end Seven.DTable
