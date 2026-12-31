import AChain
import AGeometry

namespace Seven.ALane
open Turbo ARoute EndNames

theorem continue_ok (t : Book) (st : Stable t) (leg : Legal t) (n : Nat) :
    answers t (walk t n) (Turbo.walk t n) := by
  induction n with
  | zero =>
    intro r v u s _ _ _
    simp [call,walk,Turbo.walk]
  | succ n ih =>
    intro r v u s hs ad
    have pr : Prepared t (walk t n) (Turbo.walk t n) s := ⟨shapes,st,leg,hs,ih⟩
    have eq : call (walk t (n+1)) r v u s=scan t (walk t n) s r u v := by
      unfold call
      by_cases h : r=.stop
      · subst r
        have good := ad.1
        cases v <;> simp [proper] at good <;> simp only [scan,↓reduceIte]
      · rw [ite_eq_right h];rfl
    rw [eq,Turbo.walk]
    exact local_ok pr ad

theorem initial (pr : Prepared t go slow s) (gs : List Tile.Group) (u : Board) :
    agrees u (scan t go s .usual u (first gs)) (Turbo.scan t slow s u (first gs)) := by
  induction gs with
  | nil => intro _;exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    intro yes
    by_cases f : Turbo.fits g 6
    · let i := address g
      let o : Op := ⟨i,6,6,.fresh⟩
      let z := probe6 t go .fresh s u i
      have permissive : permission t u o := by
        refine ⟨Nat.le_refl _,Nat.min_le_left _ _,?_⟩
        simp [holds,o,need,ARoute.steps,history]
      have fast : scan t go s .usual u (first (g::gs)) =
          if z[1024] then z else scan t go s .usual z (first gs) := by rw [first,ite_eq_left f];rfl
      have old : Turbo.scan t slow s u (first (g::gs)) =
          let z := Turbo.probe6 t slow s u i
          if z[1024] then z else Turbo.scan t slow s z (first gs) := by rw [first,ite_eq_left f];rfl
      rw [fast] at yes ⊢
      have zz : z[1024]=false := by
        cases e : z[1024]
        · rfl
        · simp [ok,e] at yes
      obtain ⟨a,b⟩ := cover pr permissive zz
      change z=u at a
      have eq : Turbo.probe6 t slow s u i = u := b 6 (by decide) (by decide) (Nat.le_refl 6)
      have flag : u[1024]=false := by rw [←a];exact zz
      rw [old]
      simp only [a,eq,flag,Bool.false_eq_true,↓reduceIte] at yes ⊢
      exact ih yes
    · simp only [first,f,↓reduceIte,scan] at yes
      exact (bad u yes).elim

theorem toStage (d : Code) (h : check d=true) : AStage.check d=true := by
  let u := Tile.start d
  let t := AStage.direct d u
  let b := Board.ofFn (fun i=>u[i.val])
  change generic d t u=true at h
  change AStage.generic d t u=true
  simp only [generic,AStage.generic,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h ⊢
  obtain ⟨bounds,good⟩ := h
  refine ⟨bounds,?_⟩
  have st : Stable t := stable d u
  have leg : Legal t := legality d bounds.2 bounds.1
  have pr : Prepared t (walk t 137) (Turbo.walk t 137) 0 :=
    ⟨shapes,st,leg,by simp,continue_ok t st leg 137⟩
  have eq := initial pr Tile.starts b good
  change ok (Turbo.scan t (Turbo.walk t 137) 0 b (first Tile.starts))
  rw [eq.2,←eq.1]
  exact good

theorem check_ok (d : Code) (h : check d=true) : EndCost.generic (Front.graph d)=true :=
  AStage.check_ok d (toStage d h)
end Seven.ALane
