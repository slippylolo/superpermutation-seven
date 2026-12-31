import SevenPlus.SwiftWalk
namespace Seven.SwiftArms
open LongScan

theorem ordered_back (t mask h v) :
    ((returnMenu t mask h).read v).Pairwise (fun x y => ordered x y=true) := by
  simp only [returnMenu,cache_eq]
  apply List.pairwise_mergeSort
  · intro a b c; simp only [ordered,decide_eq_true_eq];omega
  · intro a b; simp only [ordered,Bool.or_eq_true,decide_eq_true_eq];omega

theorem mem_back {t : Fast.Table} (hj : j<5) (pos : 0<i) (le : i≤6)
    (eq : t.next v j=w) (row : t.get w i=r) (free : fresh mask r=true) :
    move t h (fun _ => t.m) w i r ∈ (returnMenu t mask h).read v := by
  simp only [returnMenu,cache_eq,List.mem_mergeSort,List.mem_flatMap]
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  rw [eq]
  simp only [listing,List.mem_filterMap,List.mem_reverse,List.mem_range]
  exact ⟨i-1,by omega,by simp [show i-1+1=i by omega,row,free]⟩

theorem backscan (cv : contains mask u) (ok : LongScan.search a (returnMenu a.t mask a.high) st d v u s x n y=true) :
    scan a st d v u s x n y=true := by
  induction d generalizing v u s x n y with
  | zero => exact ok
  | succ d ih =>
    rw [LongScan.search,Bool.and_eq_true] at ok
    rw [scan,Bool.and_eq_true]
    refine ⟨ok.1,?_⟩
    have all (j : Nat) (hj : j<5) :
        let w := a.t.next v j
        (decide (s+a.high w<a.need) || widths a (scan a st d) w u s x n y 6)=true := by
      let w := a.t.next v j
      by_cases under : s+a.high w < a.need
      · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true under))
      apply Bool.or_eq_true_iff.mpr; right
      have each (k : Nat) (small : k ≤ 6) : widths a (scan a st d) w u s x n y k=true := by
        induction k with
        | zero => rfl
        | succ k lower =>
          simp only [widths]
          split
          · rfl
          next good =>
            apply Bool.and_eq_true_iff.mpr
            refine ⟨?_,lower (by omega)⟩
            let r := a.t.get w (k+1)
            by_cases skip : (a.allow (x+4*((k:Int)+1)-21) && fresh u r)=false
            · apply Bool.or_eq_true_iff.mpr; left; rw [skip];rfl
            have hit : (a.allow (x+4*((k:Int)+1)-21) && fresh u r)=true := by simpa using skip
            obtain ⟨allow,free⟩ := Bool.and_eq_true_iff.mp hit
            obtain ⟨distinct,bits⟩ := Bool.and_eq_true_iff.mp free
            have fr := beq_iff_eq.mp bits
            have anchor : fresh mask r=true :=
              Bool.and_eq_true_iff.mpr ⟨distinct,beq_iff_eq.mpr (cv _ fr)⟩
            let move := LongScan.move a.t a.high (fun _ => a.t.m) w (k+1) r
            have mem : move ∈ (returnMenu a.t mask a.high).read v := mem_back hj (by omega) small rfl rfl anchor
            have money : a.need ≤ s+move.top := by
              unfold move LongScan.move r;dsimp only;omega
            have app : a.allow (x+move.drift)=true := by
              simpa only [move,LongScan.move,Int.natCast_add,Int.natCast_one,Int.add_sub_assoc] using allow
            have step := choose_ok (ordered_back _ _ _ _) mem app fr money ok.2
            simp only [move,LongScan.move,Int.natCast_add,Int.natCast_one,←Int.add_sub_assoc] at step
            apply Bool.or_eq_true_iff.mpr
            exact .inr (ih (cv.more _) step)
      exact each _ (by omega)
    simp only [Fast.all5,Bool.and_eq_true]
    exact ⟨⟨⟨⟨all 0 (by omega),all 1 (by omega)⟩,all 2 (by omega)⟩,all 3 (by omega)⟩,all 4 (by omega)⟩
end Seven.SwiftArms
