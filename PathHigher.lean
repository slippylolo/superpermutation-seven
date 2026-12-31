import PathBellProof
namespace Seven.Bell
open Sprint WholeGate Slab LongScan SwiftArms
set_option maxRecDepth 4096
attribute [local irreducible] tolls graph ranges

theorem moveHigher (a b : Rule) (f h : Nat → Check) (xs : List Move)
    (up : a.need ≤ b.need) (allow : a.allow=b.allow)
    (ind : ∀ v u s x n y, f v u s x n y=true → h v u s x n y=true)
    (ok : choose a f u s x n y xs = true) : choose b h u s x n y xs = true := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [choose]
    by_cases low : s+t.top<b.need
    · simp only [low,↓reduceIte]
    simp only [choose,show ¬s+t.top<a.need by omega,allow,↓reduceIte,Bool.and_eq_true] at ok
    simp only [low,↓reduceIte,Bool.and_eq_true]
    exact ⟨Bool.or_eq_true_iff.mpr
      ((Bool.or_eq_true_iff.mp ok.1).imp_right (ind _ _ _ _ _ _)),ih ok.2⟩

def afterCash (g : Int) (st : Check) : Check :=
  fun u s x n y => s<g || st u s x n y

theorem searchHigher (a b : Rule) (up : a.need ≤ b.need) (allow : a.allow=b.allow)
    (ok : LongScan.search a mm (afterCash b.need st) k v u s x n y=true) :
    LongScan.search b mm st k v u s x n y=true := by
  have terminal (w p z i l) (yes : (p<a.need || afterCash b.need st w p z i l)=true) :
      (p<b.need || st w p z i l)=true := by
    rcases Bool.or_eq_true_iff.mp yes with small|pass
    · have lower := of_decide_eq_true small
      exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (by omega)))
    · exact pass
  induction k generalizing v u s x n y with
  | zero => exact terminal _ _ _ _ _ ok
  | succ k ih =>
    simp only [LongScan.search,Bool.and_eq_true] at ok ⊢
    exact ⟨terminal _ _ _ _ _ ok.1,moveHigher a b _ _ _ up allow (fun _ _ _ _ _ _ pass=>ih pass) ok.2⟩

theorem runHigher (c : Code) {gate : Array Int} (valid : validated c gate = true)
    (up : g ≤ need) (rel : ∀ u s x n, contains c.mask u → need ≤ s →
        (x < base ∨ stop (pack u) s x n 0 = true) → st u s x n 0 = true)
    (h : ∀ w, hf w ≤ (c.cap:Int)) (d : len ≤ 136 - n)
    (ok : run ⟨c.unit,g,tolls c,gate,stop,base⟩ v c.mask x n = true) :
    LongScan.search ⟨prepared c false,hf,need,false,0⟩ (menus (prepared c false) c.mask hf)
      st len v c.mask 0 x n 0 = true := by
  refine searchHigher ⟨prepared c false,hf,g,false,0⟩ _ up rfl ?_
  refine runOK c valid ?_ h d ok
  intro u s x n cv yes
  apply Bool.or_eq_true_iff.mpr
  by_cases low : s<need
  · exact .inl (decide_eq_true low)
  exact .inr (rel _ _ _ _ cv (by omega) yes)
end Seven.Bell
