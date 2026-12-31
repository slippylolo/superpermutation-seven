import SevenPlus.TerminalTrace
import SevenPlus.GuardRules
namespace Seven.Reflection.Guard
open Prefix ClassTree
private theorem map_inj {f : Naming} (inj : Function.Injective f)
    (a b : W) (h : a.map f = b.map f) : a = b := by
  induction a generalizing b with
  | nil => simpa using h.symm
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨e,g⟩ := List.cons.inj h
      rw [inj e,ih b g]

private theorem head_code (f : Naming) (v : V) (i : Nat) (hi : i ≤ 6) :
    (code f v).take i = (v.val.take i).map f := by
  simp [code,whole,List.map_take,List.take_append,v.property.1,Nat.sub_eq_zero_of_le hi]

private theorem symbol (f : Naming) (v : V) (i : Nat) (hi : i < 6) :
    (code f v).getD i 7 = f (v.val.getD i 0) := by
  have h : i < v.val.length := by simpa [v.property.1]
  simp [code,whole,List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem leaving (f : Naming) (v : V) :
    ((code f v).drop 1).take 5 = (v.val.drop 1).map f := by
  simp [code,whole,List.drop_append,v.property.1]

private theorem spelling (x y : V) (h : delta x y = 2 ∨ delta x y = 3) :
    ∃ s, window s 0 = x.val ∧ window s (delta x y) = y.val ∧
      window s 1 = x.val.drop 1 ++ [y.val.getD (6-delta x y) 0] ∧
      window s (delta x y-1) = x.val.getD (delta x y-1) 0 :: y.val.take 5 := by
  let n := delta x y
  refine ⟨x.val.take n ++ y.val,?_⟩
  have e := (fits_iff x y n).mp (search_ok _ _ _)
  obtain ⟨a,b,c,d,j,f,u⟩ := sixLetters x
  obtain ⟨g,i,k,l,m,o,v⟩ := sixLetters y
  rcases h with h|h <;> simp [window,n,h,u,v] at e ⊢ <;> grind


theorem namedEq (f : Naming) (inj : Function.Injective f) (a z : V)
    (i : Nat) (h : code f a = Beginnings.turn (code f z) i) : a = rotate z i := by
  rw [rotates] at h
  have eq := map_inj inj _ _ h
  apply Subtype.ext
  have := congrArg (List.take 6) eq
  simpa [whole,a.property.1,(rotate z i).property.1] using this

private theorem namesShift (f : Naming) (inj : Function.Injective f)
    (v u : V) (d : delta v u = 2 ∨ delta v u = 3) :
    Beginnings.gap (code f v) (code f u) = delta v u := by
  have fit : Fits v.val u.val (delta v u) := search_ok _ _ _
  have h := fit 0 (by simp; omega)
  have lt : delta v u < v.val.length := by simp [v.property.1]; omega
  have ul : 0 < u.val.length := by simp [u.property.1]
  have two : 2 < v.val.length := by simp [v.property.1]
  have eq : v.val[delta v u] = u.val[0] := by simpa [lt,ul] using h
  unfold Beginnings.gap
  simp [code,whole,v.property.1,u.property.1,←eq]
  split
  · rename_i he
    exact v.property.2.getElem_inj.mp (inj he)
  · grind

theorem entering (x : Config) (mn : x.minimal) (l : List V) (y a : V)
    (m r : List V) (eq : x.p = (l++[y]) ++ (a::(m++r)))
    (cl : delta (finish a m) a = 1) (len : 1 ≤ m.length)
    (d : delta y a = 2 ∨ delta y a = 3) (f : Naming) (inj : Function.Injective f) :
    Beginnings.entryOK (code f y) (code f a) = true := by
  obtain ⟨s,start,stop,_,inn⟩ := spelling y a d
  have h := repeatedOnEntry x mn l y a m r eq len cl (by omega) s start stop
  rw [inn] at h
  have nd := (List.take_sublist 5 a.val).nodup a.property.2
  have hit : y.val.getD (delta y a-1) 0 ∈ a.val.take 5 := by grind
  unfold Beginnings.entryOK
  rw [namesShift f inj y a d,symbol _ _ _ (by omega),head_code _ _ _ (by omega)]
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_,hit,rfl⟩)

theorem departing (x : Config) (mn : x.minimal) (l : List V) (a : V)
    (m : List V) (y : V) (r : List V) (eq : x.p = l ++ (a::(m++y::r)))
    (z : V) (endZ : z = finish a m) (cl : delta z a = 1) (len : 1 ≤ m.length)
    (d : delta z y = 2 ∨ delta z y = 3) (f : Naming) (inj : Function.Injective f) :
    Beginnings.exitOK (code f z) (code f y) = true := by
  obtain ⟨s,start,stop,out,_⟩ := spelling z y d
  have h := repeatedOnExit x mn l a m y r eq len z endZ cl (by omega) s start stop
  rw [out] at h
  have nd := (List.drop_sublist 1 z.val).nodup z.property.2
  simp only [List.nodup_append] at h
  have hit : y.val.getD (6-delta z y) 0 ∈ z.val.drop 1 := by grind
  unfold Beginnings.exitOK
  rw [namesShift f inj z y d,symbol _ _ _ (by omega),leaving]
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_,hit,rfl⟩)

end Seven.Reflection.Guard
