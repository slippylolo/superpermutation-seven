import TurboNav
namespace Seven.Turbo
open EndNames

theorem walk_ok (t : Tile.Book) (hu : t.unit≤100000) (hc : t.cap≤t.unit) (mo : Mono t)
    (k : Nat) : Sim t.cap (walk (stage t) k) (Tile.walk t k) := by
  induction k with
  | zero => intro _ _ _ _ _;rfl
  | succ k ih =>
    intro v u s hs test
    have pr : Premises t (walk (stage t) k) (Tile.walk t k) s :=
      ⟨hu,by omega,by omega,ih,by omega,mo⟩
    by_cases h : v < Tile.moves.data.size
    · simp only [walk,route,steps,Array.size_map,Array.getElem_map,h,↓reduceDIte,Tile.walk,Tight.read] at test ⊢
      exact nav_ok pr (Brisk.c_moves v h) u test
    · simp only [walk,route,steps,Array.size_map,h,↓reduceDIte,scan] at test
      exact (bad u test).elim

theorem same (d : Code) (h : check d=true) : Tile.check d=true := by
  let t := Tile.book d
  let u := Tile.start d
  let v := Board.ofFn (fun i=>u[i.val])
  change run t u=true at h
  simp only [run,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨le,hi⟩,o⟩ := h
  have mo : Mono t := monotone d
  have sim := walk_ok t hi le mo 137
  have pr : Premises t (walk (stage t) 137) (Tile.walk t 137) 0 :=
    ⟨hi,by omega,by omega,sim,by omega,mo⟩
  have eq := init_ok pr Brisk.c_lead v o
  have iv : shadow v = u := initial u
  rw [iv] at eq
  simp only [Tile.check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  refine ⟨le,?_⟩
  change Tile.ok (Tile.scan t (Tile.walk t 137) u 0 Tile.starts)
  rw [←eq]
  exact (look _ 1024 (by decide)).trans o

theorem check_ok (d : Code) (h : check d=true) : EndCost.generic (Front.graph d)=true :=
  Tile.check_ok d (same d h)
end Seven.Turbo
