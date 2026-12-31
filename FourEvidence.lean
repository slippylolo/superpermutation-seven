import FourGate
import FourSwapMove
namespace Seven.LowFour
open ClassTree Prefix Dense WholeGate Cuts.Early.Interval

def hasTest (c : Code) := screen c && Swap.screen c
theorem combine (cs : List Code) (a : cs.all screen=true) (b : cs.all Swap.screen=true) :
    cs.all hasTest=true := by
  apply List.all_eq_true.mpr
  intro c m
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp a c m,List.all_eq_true.mp b c m⟩

def Bonus (p : K → Nat) (a : List V) (U M : Int) :=
  bonus p a U M ∧ Swap.enough p a U M

theorem Bonus.ofTests (c : Code) (h : hasTest c) (fixed : c.fixed a)
    (pay : c.payable=true) (ok : Prices (price c.p) a c.unit c.cap) :
    Bonus (price c.p) a c.unit c.cap :=
  ⟨ofScreen c (Bool.and_eq_true_iff.mp h).1 fixed pay ok,
    Swap.tested c fixed pay (Bool.and_eq_true_iff.mp h).2⟩

theorem Bonus.rename (P : Rename.Perm) (h : Bonus p (a.map (Rename.state P)) U M) :
    Bonus (Rename.pull P p) a U M := ⟨bonusRename P h.1,Swap.rename P h.2⟩

theorem Bonus.backwards (h : Bonus p a U M) : Bonus (MovePrice.reflected p) (Reflection.flip a) U M :=
  ⟨bonusFlip h.1,Swap.backwards h.2⟩

theorem Bonus.reflect (h : Bonus p (Reflection.flip a) U M) : Bonus (MovePrice.reflected p) a U M :=
  ⟨LowFour.reflect h.1,Swap.reflect h.2⟩

def StrongArms (k : Nat) (b a e : List Row) :=
  ∃ p U M, Prices p (states a) U M ∧ Bonus p (states a) U M ∧
    surplus p U b + surplus p U e < target p U M k a.length

def Scope (q : Config) (w : List V) :=
  Applies w ∨ (cycleCost w=3 ∧ ∃ v y, Swap.mates v y ∧
    (visits (v,5) ++ visits (y,5)).Perm w ∧ ¬(Swap.touch q.p v ∧ Swap.touch q.p y))

theorem Bonus.credit (plus : Bonus p a U M) (sub : Cuts.Early.Whole.within a q.p)
    (ok : Prices p a U M) (one : atMostOne cls a w)
    (sp : simple cls w) (sz : 2 ≤ w.length) (light : Cuts.light w 2) (large : Scope q w)
    (loss : 0 ≤ Micro.loss w) (hi : cycleCost w ≤ 52) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+2*(U-M) := by
  rcases large with general|⟨three,v,y,mate,perm,no⟩
  · exact plus.1 w one sp sz light general loss hi
  rcases plus.2 with cheap|pairs
  · exact standard ok cheap one sp sz (by omega)
  have covers (t) (hit : Swap.touch a t) : Swap.touch q.p t := by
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
end Seven.LowFour
