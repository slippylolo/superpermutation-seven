import SevenPlus.LongWalk
import SevenPlus.LongMenu
namespace Seven.LongScan
open Fast

theorem ordered_menu (t mask h v) :
    ((menus t mask h).read v).Pairwise (fun x y => ordered x y=true) := by
  simp only [menus,cache_eq]
  apply List.pairwise_mergeSort
  · intro a b c; simp only [ordered,decide_eq_true_eq];omega
  · intro a b; simp only [ordered,Bool.or_eq_true,decide_eq_true_eq];omega

theorem mem_menu {t : Table} (hj : j<5) (pos : 0<i) (le : i≤6)
    (eq : t.next v j=w) (row : t.get w i=r) (free : fresh mask r=true) :
    move t h (out t h) w i r ∈ (menus t mask h).read v := by
  simp only [menus,cache_eq,List.mem_mergeSort,List.mem_flatMap]
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  rw [eq]
  simp only [listing,List.mem_filterMap,List.mem_reverse,List.mem_range]
  exact ⟨i-1,by omega,by simp [show i-1+1=i by omega,row,free]⟩

theorem choose_ok {xs : List Move} (ord : xs.Pairwise (fun x y => ordered x y=true)) (m : r ∈ xs)
    (al : a.allow (x+r.drift)=true) (fr : u &&& r.mask=0)
    (en : a.need ≤ s+r.top) (chk : choose a go u s x n y xs=true) :
    go r.last (u ||| r.mask) (s+r.pay) (x+r.drift) (n+1) (min y (x+r.drift))=true := by
  induction xs with
  | nil => simp at m
  | cons z zs ih =>
    rw [List.pairwise_cons] at ord
    rcases List.mem_cons.mp m with rfl|m
    · simp [choose,show ¬s+r.top<a.need by omega,al,fr] at chk
      exact chk.1
    · have le := ord.1 r m
      simp only [ordered,decide_eq_true_eq] at le
      rw [choose,ite_eq_right (by omega)] at chk
      exact ih ord.2 m (Bool.and_eq_true_iff.mp chk).2

theorem Path.searched (p : Path a.t mask a.allow v u x y n U S X Y)
    (fuel : n ≤ depth) (paid : a.need ≤ s+S)
    (h : search a (menus a.t mask (ceiling a.t mask k)) stop depth v u s x m y=true) :
    stop U (s+S) X (m+n) Y=true := by
  induction p generalizing depth s m with
  | nil =>
    have no : ¬ s<a.need := by omega
    cases depth with
    | zero => simpa [search,no] using h
    | succ d =>
      rw [search] at h
      simpa [no] using (Bool.and_eq_true_iff.mp h).1
  | step v j i hj hi hi' w eq r row f an al cap rest ih =>
    cases depth with
    | zero => omega
    | succ d =>
      rw [search] at h
      let g := ceiling a.t mask k
      have hu := row_high hi hi' r row an cap rest.high k
      have hr := rest.high k
      have en : a.need ≤ s+(move a.t g (out a.t g) w i r).top := by
        simp only [move,g];omega
      have fr := (Bool.and_eq_true_iff.mp f).2
      have chk := choose_ok (ordered_menu _ _ g _) (mem_menu hj hi hi' eq row an)
        (by simpa [move,Int.add_sub_assoc] using al) (beq_iff_eq.mp fr) en
        (Bool.and_eq_true_iff.mp h).2
      simp only [move,← Int.add_sub_assoc] at chk
      have done := ih (by omega) (by omega) chk
      simpa only [Int.add_assoc, Int.sub_eq_add_neg,Nat.add_assoc,Nat.add_comm 1] using done
end Seven.LongScan
