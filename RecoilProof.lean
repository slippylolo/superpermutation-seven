import RecoilScan
namespace Seven.Recoil
open ArmPricing
def Linked (go : Walk) (slow : ReverseArm.Walk) := ∀ v u n l s,
 S (go v u n l s) (slow v (Turbo.shadow u) n l s)
theorem act (sim : Linked go slow) : Link (Recoil.next go x n l s) (ReverseArm.next slow x n l s) := by
   intro v w p u
   exact sim _ _ _ _ _
theorem round (z : Nat) (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t) (b : Bool) (sim : Linked go slow) :
 Linked (Recoil.side ⟨a,t.unit,t.cap⟩ z b go) (ReverseArm.side t z b slow) := by
 intro v u n l s
 unfold Recoil.side ReverseArm.side
 dsimp only
 by_cases gate : (decide (z<n+(if b then 2 else 1)) || (b && decide (s≤t.unit)))=true
 · rw [ite_eq_left gate,ite_eq_left gate];exact fun _=>rfl
 · rw [ite_eq_right gate,ite_eq_right gate]
   exact traverse _ _ valid (act sim)

theorem stop (t : Tile.Book) (a : Turbo.Book) (m n l s : Nat) :
 Recoil.good ⟨a,t.unit,t.cap⟩ m n l s = ReverseArm.good t m n l s := rfl

theorem follow (z : Nat) (m : Nat) (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t) (k : Nat) :
 Linked (Recoil.walk ⟨a,t.unit,t.cap⟩ z m k) (ReverseArm.walk t z m k) := by
 induction k with
 | zero =>
   intro v u n l s
   simp only [Recoil.walk,ReverseArm.walk,stop]
   by_cases gate : ReverseArm.good t m n l s=true
   · simp only [gate,↓reduceIte];exact fun _=>rfl
   · simp only [gate,Bool.false_eq_true,↓reduceIte];exact failure
 | succ k ih =>
   intro v u n l s
   simp only [Recoil.walk,ReverseArm.walk,stop]
   by_cases gate : ReverseArm.good t m n l s=true
   · simp only [gate,↓reduceIte]
     exact compose (round z t a valid false ih v u n l s)
       (g := fun b=>Recoil.side ⟨a,t.unit,t.cap⟩ z true (Recoil.walk ⟨a,t.unit,t.cap⟩ z m k) v b n l s)
       (f := fun b=>ReverseArm.side t z true (ReverseArm.walk t z m k) v b n l s)
       (fun b=>round z t a valid true ih v b n l s)
   · simp only [gate,Bool.false_eq_true,↓reduceIte];exact failure

theorem same (d : EndNames.Code)  (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t) (u : Turbo.Board)
    (h : Recoil.testBack d u ⟨a,t.unit,t.cap⟩=true) :
    ReverseArm.testBack d (Turbo.shadow u) t=true :=
 agree (follow (137-d.cost) (t.cap+d.c.score) t a valid 137 (EndCost.first d.label) u 0 0 (t.cap+d.c.score)) h

theorem check_ok (d : EndNames.Code)  (u : Turbo.Board) (hu : Turbo.shadow u = Tile.start d)
 (h : Recoil.testBack d u (Recoil.stage (Tile.book d))=true) :
 ReverseArm.testBack d (Tile.start d) (Tile.book d)=true := by
 rw [←hu]
 exact same d (Tile.book d) _ (table d) u h

end Seven.Recoil
