import SevenPlus.AnchorCover
import SevenPlus.Lifted
import SevenPlus.Arms
import SevenPlus.RenameDense

namespace Seven.Rename
open Prefix Dense ClassTree

abbrev universeTable := Fast.table 0 0 Index.cls (fun _ => 1)

def Coverage (seeds : Fast.Anchor.Seeds) :=
  ∀ k rs, Fast.valid universeTable ((0,k)::rs) → Fast.drift 2 0 ((0,k)::rs) →
    ∃ a ∈ seeds, a.IsPrefix ((0,k)::rs)

def Faithful (e : Encoding) :=
  (∀ x, completed x = [0,1,2,3,4,5,6] → e.vid x = 0) ∧
  (∀ x y, Index.cls (e.vid x) = Index.cls (e.vid y) → cls x = cls y)

theorem plain_valid (e : Encoding) (faith : Faithful e)
    (rs : List Row) (h : Valid rs) : Fast.valid universeTable (rs.map e.lift) := by
  apply e.valid _ _ _ _ rs h
  have s := h.simple
  unfold simple at s
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.pairwise_map.mp s)
  intro x y ne eq
  exact ne (faith.2 x y eq)

theorem split_anchor {seeds : Fast.Anchor.Seeds} (cover : Coverage seeds)
    (e : Encoding) (faith : Faithful e) {s : List V} {l r : List Row}
    (h : Split s l r) :
    ∃ (p : Perm) (a b : List Row),
      Split (s.map (state p)) (l.map (row p)) (a++b) ∧ a.map e.lift ∈ seeds := by
  cases r with
  | nil => have := h.reaches; simp [D,states] at this
  | cons x rs =>
    let p := normalize x.1
    let t := (x::rs).map (row p)
    have sp : Split (s.map (state p)) (l.map (row p)) t := split_map p h
    have va := plain_valid e faith _ sp.valid.parts.2
    have dr := (Split.drift e.lift (fun _ => rfl) sp).1
    have first : e.vid (state p x.1) = 0 := faith.1 _ (normalized x.1)
    have eq : t.map e.lift = (0,x.2)::((rs.map (row p)).map e.lift) := by
      simp only [t,List.map_cons,Encoding.lift,row,first]
    rw [eq] at va dr
    obtain ⟨z,hz,us,hz'⟩ := cover _ _ va dr
    rw [← eq] at hz'
    refine ⟨p,t.take z.length,t.drop z.length,by simpa using sp,?_⟩
    rw [List.map_take,← hz',List.take_left]
    exact hz

theorem dense_of_cover {seeds : Fast.Anchor.Seeds} (cover : Coverage seeds)
    (e : Encoding) (faith : Faithful e) (U : Int)
    (pay : ∀ s l a b, Split s l (a++b) → a.map e.lift ∈ seeds → certifies s U) :
    Payment.denseCertificates U := by
  intro s good _ dense
  obtain ⟨l,r,h⟩ := splitDense good dense
  obtain ⟨p,a,b,sp,hz⟩ := split_anchor cover e faith h
  exact certificate_pull p (pay _ _ _ _ sp hz)

end Seven.Rename
