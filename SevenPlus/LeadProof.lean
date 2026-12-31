import SevenPlus.LeadSearch
namespace Seven.Lead

theorem get_eq (v k : Nat) (hv : v < 5040) (lo : 1 ≤ k) (hi : k ≤ 6) :
    get (v,k) = cell (v,k) := by
  have i : v*6+(k-1)<5040*6 := by omega
  have a : (v*6+(k-1))/6=v := by omega
  have b : (k-1)%6+1=k := by omega
  simp [get,cache,i,a,b]

@[simp] theorem mark_snoc (pre : Path) (r : Fast.Row) :
    mark (pre++[r]) = add (mark pre) r (cell r) := by simp [mark]

theorem size_mark (pre : Path) : (mark pre).size = pre.length := by
  suffices ∀ l : Path, (mark l.reverse).size = l.length by simpa using this pre.reverse
  intro l
  induction l with
  | nil => rfl
  | cons r l ih => simp [add,ih]

def climbs : Int → Path → Prop
  | d,[] => 22 ≤ d
  | d,r::rs => 0 < d+change r ∧ climbs (d+change r) rs

def Hits (c : Record) (pre rest : Path) :=
  c.toMark = mark pre ∧ (c.mode=1 ∨ (rest=[] ∧
    (c.mode=2 ∨ (c.mode=3 ∧ topOK c pre = true))))

def Covered (cs : Array Record) (rows : Path) :=
  ∃ (i : Nat) (c : Record) (pre rest : Path), cs[i]? = some c ∧ rows=pre++rest ∧ pre≠[] ∧ Hits c pre rest

private theorem offered_ok (cs : Array Record) (bk : Book) (stop : Bool)
    (pre rest : Path) (nz : pre ≠ []) (hs : stop = true → rest = [])
    (ok : offered cs bk stop (mark pre) pre.reverse = true) : Covered cs (pre++rest) := by
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp ok
  unfold accepts at h
  cases e : cs[i]? with
  | none => simp [e] at h
  | some c =>
    refine ⟨i,c,pre,rest,e,rfl,nz,?_⟩
    simp [e] at h
    unfold Hits
    grind

private theorem pick (f : Nat → Bool) (h : all6 f = true) (k : Nat)
    (lo : 1 ≤ k) (hi : k ≤ 6) : f k = true := by
  have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  simp only [all6,Bool.and_eq_true] at h
  grind

theorem valid_walk (cs : Array Record) (bk : Book) (fuel : Nat)
    (pre : Path) (r : Fast.Row) (rest : Path)
    (ok : walk cs bk fuel r.1 (mark pre) pre.reverse = true)
    (v : Fast.valid plain (r::rest)) (d : climbs (mark pre).drift (r::rest))
    (len : 21 ≤ (pre++r::rest).length)
    (free : ∀ s ∈ r::rest, (mark pre).mask &&& (cell s).mask = 0) :
    Covered cs (pre++r::rest) := by
  induction fuel generalizing pre r rest with
  | zero => simp [walk] at ok
  | succ n ih =>
    obtain ⟨lt,lo,hi,_⟩ := v.1 r (by simp)
    have go := pick _ ok _ lo hi
    have gi : get r = cell r := get_eq _ _ lt lo hi
    let head := pre++[r]
    have ex : pre++r::rest = head++rest := by simp [head]
    have rev : r::pre.reverse = head.reverse := by simp [head]
    have upd : add (mark pre) r (cell r) = mark head := (mark_snoc ..).symm
    have ne : head ≠ [] := by simp [head]
    have pos := d.1
    have tail : climbs (mark head).drift rest := by rw [← upd]; exact d.2
    rw [ex] at len ⊢
    simp [step,gi,free r (by simp),show ¬ (mark pre).drift+change r ≤ 0 by omega,
      upd,rev] at go
    rcases go with whole | ⟨st,next⟩
    · exact offered_ok cs bk false head rest ne (by simp) whole.2
    · cases rest with
      | nil =>
        change 22 ≤ (mark head).drift at tail
        have sz : 21 ≤ (mark head).size := by simpa [size_mark] using len
        exact offered_ok cs bk true head [] ne (by simp) (by grind)
      | cons t ts =>
        obtain ⟨j,hj,e⟩ := v.2.2 [] r t ts rfl
        have call := Fast.all5_ok next _ hj
        have link : Index.next (mark head).last j = t.1 := by rw [← upd]; exact e
        rw [link] at call
        apply ih head t ts call (Fast.tailValid v) tail len
        intro s hs
        have disj := (List.pairwise_cons.mp v.2.1).1 s hs
        rw [← upd]
        change ((mark pre).mask ||| (cell r).mask) &&& (cell s).mask = 0
        rw [Nat.and_or_distrib_right,free _ (.tail _ hs),disj];rfl

theorem sound (cs : Array Record) (ok : checked cs = true)
    (k : Nat) (rs : Path) (v : Fast.valid plain ((0,k)::rs))
    (d : climbs 0 ((0,k)::rs)) (len : 21 ≤ ((0,k)::rs).length) :
    Covered cs ((0,k)::rs) :=
  valid_walk cs _ _ [] (0,k) rs ok v d len (by simp [mark])
end Seven.Lead
