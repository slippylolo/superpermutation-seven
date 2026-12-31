import TurboChain
namespace Seven.Turbo

def action (t : Tile.Book) (go : Go) (s : Nat) (x : Nav) (u : Board) :=
  scan (stage t) go (small s) u x
theorem failed : Chain t slow s gs (action t go s .bad) := by
  intro u h
  exact (bad u h).elim

theorem init_ok (pr : Premises t go slow s) (cg : Brisk.canonical gs) :
  Chain t slow s gs (action t go s (first gs)) := by
  induction gs with
  | nil => intro _ _;rfl
  | cons g gs ih =>
    rw [first]
    by_cases f : fits g 6
    · rw [ite_eq_left f]
      have a := ordinary pr g (cg g (by simp)) f (by decide)
      have b := ih (fun x h => cg x (by simp [h]))
      have eq : action t go s (.head (address g) (first gs)) =
          link (tryOne t go s 6 g) (action t go s (first gs)) := by
        funext u
        simp only [action,scan,link,tryOne,probe,Nat.reduceEqDiff,↓reduceIte]
      rw [eq]
      exact chain a b
    · rw [ite_eq_right f]
      exact failed

theorem pair (pr : Premises t go slow s) (cg : Brisk.canonical [a,b]) (ha : fits a 6) (hb : fits b 4) :
    Chain t slow s [a,b] (action t go s (.use1 (address a) (address b))) := by
  have x := ordinary pr a (cg a (by simp)) ha (by decide)
  have y := ordinary pr b (cg b (by simp)) hb (by decide)
  have eq : action t go s (.use1 (address a) (address b)) =
        link (tryOne t go s 6 a) (tryOne t go s 4 b) := by
    funext u
    simp only [action,scan,link,tryOne,probe,Nat.reduceEqDiff,↓reduceIte]
  rw [eq]
  exact chain x (last y)

theorem five (pr : Premises t go slow s) (cg : Brisk.canonical [a,b,c,d,e])
    (ha : fits a 4) (hb : fits b 5) (hc : fits c 6) (hd : fits d 6) (he : fits e 4) :
    Chain t slow s [a,b,c,d,e] (action t go s
      (.use0 (bake a.cls.a) (bake b.cls.a) (bake d.cls.e) (address a) (address b) (address c) (address d) (address e))) := by
  have x0 := ordinary pr a (cg a (by simp)) ha (by decide)
  have x1 := ordinary pr b (cg b (by simp)) hb (by decide)
  have x2 := ordinary pr c (cg c (by simp)) hc (by decide)
  have x3 := ordinary pr d (cg d (by simp)) hd (by decide)
  have x4 := ordinary pr e (cg e (by simp)) he (by decide)
  have z3 := narrow pr d (cg d (by simp)) hd
  intro u h
  let full := link (tryOne t go s 4 a) (link (tryOne t go s 5 b)
        (link (tryOne t go s 6 c) (link (tryOne t go s 6 d) (tryOne t go s 4 e)))) u
  let short := link (tryOne t go s 6 c) (link (shortened t go s d) (tryOne t go s 4 e)) u
  let hit := u[(bake a.cls.a).index.val] && u[(bake b.cls.a).index.val]
  have eq : action t go s
      (.use0 (bake a.cls.a) (bake b.cls.a) (bake d.cls.e) (address a) (address b) (address c) (address d) (address e)) u =
        if hit then short else full := by
    simp only [hit,short,full,shortened,action,scan,link,tryOne,probe,Nat.reduceEqDiff,↓reduceIte]
  rw [eq] at h ⊢
  by_cases hh : hit=true
  · simp only [hh,↓reduceIte] at h ⊢
    simp only [hit,rebake,Bool.and_eq_true] at hh
    rw [skip_one pr.su hh.1,skip_one pr.su hh.2]
    exact chain x2 (chain z3 (last x4)) u h
  · simp only [hh,Bool.false_eq_true,↓reduceIte] at h ⊢
    exact chain x0 (chain x1 (chain x2 (chain x3 (last x4)))) u h

theorem nav_ok (pr : Premises t go slow s) (cg : Brisk.canonical gs) :
    Chain t slow s gs (action t go s (nav gs)) := by
  unfold nav
  split
  · split
    · next h => exact five pr cg h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    · exact failed
  · split
    · next h => exact pair pr cg h.1 h.2
    · exact failed
  · exact failed
end Seven.Turbo
