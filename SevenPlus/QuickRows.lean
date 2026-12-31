import SevenPlus.SwiftProof
import SevenPlus.QuickArms
namespace Seven.SwiftArms
open LongScan

theorem lazy_build (f : Nat → α) : (lazyBuild f).read = f := by
  funext i
  simp only [lazyBuild]
  rw [cache_eq]
  simp only [Memo.read,Array.size_empty,Nat.not_lt_zero,↓reduceDIte]
  rfl

theorem sorted (back : Bool) (rs : List Move) :
    (rs.mergeSort ordered).map (addMark back) =
      (rs.map (addMark back)).mergeSort compareMotion :=
  List.map_mergeSort (fun _ _ _ _ => rfl)

theorem back_eq (b : Fast.Table) (mask : Nat) (h : Nat → Int) :
    (backMenu b mask h).read = (motions true (returnMenu b mask h)).read := by
  funext v
  simp only [backMenu,returnMenu,arranged,motions,↓reduceIte,lazy_build,cache_eq,sorted,List.map_flatMap]

theorem front_eq (f : Fast.Table) (mask : Nat) (h : Nat → Int) :
    (frontMenu f mask h).read = (motions false (menus f mask h)).read := by
  funext v
  simp only [frontMenu,menus,arranged,motions,Bool.false_eq_true,↓reduceIte,cache_eq,sorted,List.map_flatMap]
end Seven.SwiftArms
