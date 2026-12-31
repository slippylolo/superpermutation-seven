import AProbe
namespace Seven.ALane
open Turbo ARoute

def Shields (s unit : UInt32) (p : Rates) := ∀ w z k, 1≤w → w≤6 → 4≤z → z≤6 → k≤w →
  s+upper p w ≤ unit → ¬s+Turbo.top p z≤unit → s+p.get k ≤ unit
def Legal (t : Book) := ∀ v s, s≤t.cap → Increases s (slot t v) ∧ Shields s t.unit (slot t v)

def codeW (p : Tight.Six) (h w : Nat) : Nat :=
  if w≤3 then Tile.cash p w else min h (Tile.cash p w)
theorem width_load (hw : 1≤w) (hk : w≤6) :
    upper (load a b p h) w = Pace.small (codeW p h w) := by
  have hx : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem full_load (hw : 4≤w) (hk : w≤6) :
    Turbo.top (load a b p h) w = Pace.small (min h (Tile.cash p w)) := by
  have hx : w=4 ∨ w=5 ∨ w=6 := by omega
  rcases hx with rfl|rfl|rfl <;> rfl

theorem legal_rate (a : Tile.Tags) (b : Exits) (p : Tight.Six) (h : Nat)
    (price : ∀ i j, i≤j → j≤6 → Tile.cash p i ≤ Tile.cash p j)
    (hs : s ≤ 100000) (hu : u ≤ 100000) :
    Increases (Pace.small s) (load a b p h) ∧
    Shields (Pace.small s) (Pace.small u) (load a b p h) := by
  constructor
  · intro i j ij hi
    rw [AStage.at_load _ _ _ _ _ (by omega),AStage.at_load _ _ _ _ _ hi,
       UInt32.le_iff_toNat_le,Pace.plus _ _ hs,Pace.plus _ _ hs]
    have m := price i j ij hi
    omega
  · intro w z k wl wh zl zh kw small big
    rw [width_load wl wh,Pace.below _ _ _ hs hu] at small
    rw [full_load zl zh,Pace.below _ _ _ hs hu] at big
    rw [AStage.at_load _ _ _ _ _ (by omega),Pace.below _ _ _ hs hu]
    have m := price k w kw wh
    unfold codeW at small
    split at small <;> omega

theorem uget (v : Address) (a : Vector Rates 5040) :
    a.uget v.val v.property = a[v.val.toNat]'v.property := rfl

theorem legal_stage (g : Tile.Book) (hu : g.unit≤100000) (hm : g.cap≤g.unit) (mon : Mono g) :
    Legal (Turbo.stage g) := by
  intro v s hs
  let i := v.val.toNat
  let q := Tight.read g.dues i
  have mo : ∀ x y, x≤y → y≤6 → Tile.cash q.paid x ≤ Tile.cash q.paid y :=
    mon i
  change s≤Pace.small g.cap at hs
  rw [UInt32.le_iff_toNat_le,Pace.small_nat] at hs
  have sl : s.toNat ≤ 100000 := by omega
  have eqs : s=Pace.small s.toNat := by
    apply UInt32.toNat_inj.mp
    rw [Pace.small_nat]
    omega
  simp only [slot,uget,Turbo.stage,Vector.getElem_ofFn,Turbo.convert,Turbo.small]
  rw [eqs]
  exact legal_rate _ _ q.paid q.hi mo sl hu

theorem legality (d : EndNames.Code) (hu : d.c.unit≤100000) (hm : d.c.cap≤d.c.unit) :
    Legal (AStage.direct d (Tile.start d)) := by
  rw [AStage.same]
  exact legal_stage (Tile.book d) hu hm (Turbo.monotone d)

def Stable (t : Book) := ∀ i, (slot t i).cls=(atSlot i).cls ∧ (slot t i).pick=(atSlot i).pick
theorem stable (d : EndNames.Code) (u : Tile.Board) : Stable (AStage.direct d u) := by
  intro i
  have eq (g : Rates) (p : Vector UInt32 1025) :
      (AStage.tally g p u).cls=g.cls ∧ (AStage.tally g p u).pick=g.pick := ⟨rfl,rfl⟩
  simp only [slot,atSlot,AStage.direct,uget,Vector.getElem_map,eq,and_self]

end Seven.ALane
