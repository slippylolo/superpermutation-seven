import TurboDown
namespace Seven.Turbo
open Tight

def top (p : Rates) (w : Nat) := if w=4 then p.hi4 else if w=5 then p.hi5 else p.hi
def probe (w : Nat) (t : Book) (go : Go) (s : UInt32) (u : Board) (v : Address) :=
  if w=4 then probe4 t go s u v else if w=5 then probe5 t go s u v else probe6 t go s u v

def handle (t : Book) (go : Go) (q : Rates) (s : UInt32) (u : Board) (k w : Nat) :=
  if k=0 then u else if k=w then down t.unit t.cap go q s k (change u q.cls k true)
  else if s+q.get k ≤ t.unit then u else down t.unit t.cap go q s k (change u q.cls k true)

theorem probe_eq (hw : 4 ≤ w ∧ w≤6) :
    probe w t go s u v =
    let q := t.dues.uget v.val v.property
    if s + top q w ≤ t.unit then u
    else handle t go q s u (min w (allowed u q.cls)) w := by
  have cases' : w=4 ∨ w=5 ∨ w=6 := by omega
  rcases cases' with rfl|rfl|rfl
  all_goals
    simp only [probe,probe4,probe5,probe6,top,Nat.reduceEqDiff,↓reduceIte]
    let q := t.dues.uget v.val v.property
    split
    · rfl
    unfold allowed
    by_cases h : u[q.cls.a.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,handle]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : u[q.cls.b.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,handle,down,Nat.reduceEqDiff]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : u[q.cls.c.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,handle,down,Nat.reduceEqDiff]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : u[q.cls.d.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,handle,down,Nat.reduceEqDiff]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : (u[q.cls.e.val] || u[q.cls.f.val])=true <;> unfold q at h <;> simp only [h,Bool.false_eq_true,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,handle,down,Nat.reduceEqDiff]

theorem staged (t : Tile.Book) (g : Tile.Group) (h : g.idx<5040)
    (hg : ∃ v r, g=Tile.group v r) :
    (stage t).dues.uget (address g).val (address g).property =
      load g.cls (exits g.pick) (Tight.read t.dues g.idx).paid (Tight.read t.dues g.idx).hi := by
  have id : (address g).val.toNat = g.idx := by simp only [address,h,↓reduceDIte];rfl
  have elem (a : Address) (b : Vector Rates 5040) : b.uget a.val a.property =
       b[a.val.toNat]'a.property := rfl
  rw [elem]
  simp only [id,stage,Vector.getElem_ofFn,convert]
  have eq : Tight.read routes g.idx = exits (Tight.read Tile.ends g.idx) := by
    simp only [routes,Tight.rd,EndCost.build_eq]
  rw [eq]
  obtain ⟨v,r,he⟩ := hg
  simp only [he,Tile.group]

theorem top_eq (p : Tile.Rates) (g : Tile.Group) (hw : 4 ≤ w ∧ w ≤ 6) :
    top (load g.cls (exits g.pick) p.paid p.hi) w = small (min p.hi (Tile.cash p.paid w)) := by
  have cases' : w=4 ∨ w=5 ∨ w=6 := by omega
  rcases cases' with rfl|rfl|rfl <;> rfl

end Seven.Turbo
