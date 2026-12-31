import FourSwapMove
import HighCheck
import NearGate
namespace Seven.LowHigh
open Cuts.Early.Interval ClassTree Prefix WholeGate LowFour.Swap
def pairsBound (p : K → Nat) (a : List V) (U M : Int) :=
  ∀ v y, mates v y → ¬(touch a v ∧ touch a y) →
    Payment.value p (visits (v,5)) + Payment.value p (visits (y,5)) ≤ 2*U+(U-M)

def Bonus (p : K → Nat) (a : List V) (U M : Int) :=
  2*M ≤ U ∨ pairsBound p a U M

theorem tested (c : Code) (key : c.fixed a) (paid : c.payable=true) (ok : screen c 0=true) :
    Bonus (Dense.price c.p) a c.unit c.cap := by
  obtain small|all := Bool.or_eq_true_iff.mp ok
  · exact .inl (by have := of_decide_eq_true small;omega)
  refine .inr ?_
  intro v y mate no
  have mem : item (Index.vId v) ∈ pairs := List.mem_map.mpr ⟨_,List.mem_range.mpr (Index.vId_lt v),rfl⟩
  have test := List.all_eq_true.mp all _ mem
  simp only [LowHigh.valid,item,agrees mate,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at test
  rcases test with money|⟨left,right⟩
  · rw [actual _ 5 (by omega),actual _ 5 (by omega)] at money
    have := (c.paid paid key).1
    rw [←pays,←pays]
    omega
  · exact (no ⟨contacted c key paid left,contacted c key paid right⟩).elim
open Reflection
theorem Bonus.rename (P : Rename.Perm) (h : Bonus p (a.map (Rename.state P)) U M) :
    Bonus (Rename.pull P p) a U M := by
  rcases h with small|pairs
  · exact .inl small
  refine .inr ?_
  intro v y mate no
  have named : mates (Rename.state P v) (Rename.state P y) := by
    unfold mates at mate ⊢
    simp [Rename.state,mate,List.map_take,List.map_drop]
  have prior (z) (hh : touch (a.map (Rename.state P)) (Rename.state P z)) : touch a z := by
    obtain ⟨i,m,n⟩ := hh
    rw [mapLine] at n
    exact ⟨_,Rename.hits_map P _ _ m,Rename.hits_map P _ _ n⟩
  have b := pairs _ _ named (fun ⟨h,g⟩=>no ⟨prior _ h,prior _ g⟩)
  simpa [mapLine,Rename.value_map] using b

theorem Bonus.reflect (h : Bonus p (flip a) U M) : Bonus (MovePrice.reflected p) a U M := by
  rcases h with small|pairs
  · exact .inl small
  refine .inr ?_
  intro v y mate no
  have prior (z) (hh : touch (flip a) (ref z)) : touch a z := by
    obtain ⟨i,m,n⟩ := hh
    exact ⟨_,(hit_flip _ _).mp m,(hit_flip _ _).mp (((turnSix _).map cls).mem_iff.mp n)⟩
  have b := pairs _ _ (reflectMates mate) (fun ⟨h,g⟩=>no ⟨prior _ h,prior _ g⟩)
  simpa [turnFive,MovePrice.value_flip] using b

theorem Bonus.backwards (h : Bonus p a U M) : Bonus (MovePrice.reflected p) (flip a) U M := by
  apply Bonus.reflect
  simpa [Reflection.flip,List.map_map,Function.comp_def] using h
def StrongArms (k : Nat) (b a e : List Row) :=
  ∃ p U M, Prices p (states a) U M ∧ Bonus p (states a) U M ∧
    surplus p U b + surplus p U e < target p U M k a.length

def Scope (q : Config) (w : List V) :=
  (cycleCost w=3 ∧ ∃ v y, LowFour.Swap.mates v y ∧
    (visits (v,5) ++ visits (y,5)).Perm w ∧ ¬(LowFour.Swap.touch q.p v ∧ LowFour.Swap.touch q.p y))

theorem Bonus.credit (plus : Bonus p a U M) (sub : Cuts.Early.Whole.within a q.p)
    (ok : Prices p a U M) (one : atMostOne cls a w)
    (sp : simple cls w) (sz : 2 ≤ w.length) (large : Scope q w) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+(U-M) := by
  obtain ⟨three,v,y,mate,perm,no⟩ := large
  rcases plus with cheap|pairs
  · exact NearTri.standard ok cheap one sp sz (by omega)
  have covers (t) (hit : LowFour.Swap.touch a t) : LowFour.Swap.touch q.p t := by
    obtain ⟨i,m,n⟩ := hit
    exact ⟨i,sub _ m,n⟩
  have b := pairs v y mate (fun ⟨m,n⟩=>no ⟨covers _ m,covers _ n⟩)
  rw [←Payment.valueAppend] at b
  have e : Payment.value p (visits (v,5) ++ visits (y,5)) = Payment.value p w :=
    Payment.permSum _ (perm.map cls)
  rw [e] at b
  unfold Payment.newValue
  rw [three]
  omega
end Seven.LowHigh
