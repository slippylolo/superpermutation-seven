import TurboGroup
namespace Seven.Turbo

def Chain (t : Tile.Book) (slow : Tile.Go) (s : Nat) (gs : List Tile.Group) (f : Board → Board) :=
  ∀ u, ok (f u) → shadow (f u) = Tile.scan t slow (shadow u) s gs
def Cell (t : Tile.Book) (slow : Tile.Go) (s : Nat) (g : Tile.Group) (f : Board → Board) :=
  ∀ u, ok (f u) → shadow (f u) = one t slow s (shadow u) g
def link (f next : Board → Board) (u : Board) :=
  let z := f u
  if z[1024] then z else next z

theorem continue_one (hs : Tile.ok (one t slow s u g)) :
    Tile.scan t slow u s (g::gs) = Tile.scan t slow (one t slow s u g) s gs := by
  simp only [one,Tile.scan] at hs ⊢
  split
  · rfl
  · split
    · rfl
    · simp_all only [Tile.ok,Bool.false_eq_true,↓reduceIte]

theorem chain (a : Cell t slow s g f) (b : Chain t slow s gs next) :
    Chain t slow s (g::gs) (link f next) := by
  intro u h
  have o : ok (f u) := by
    cases e : (f u)[1024]
    · exact e
    · simp [link,e,ok] at h
  have e := a u o
  have le : link f next u = next (f u) := by simp [link,show (f u)[1024]=false from o]
  have hs : Tile.ok (one t slow s (shadow u) g) := by
    rw [←e]
    exact (look (f u) 1024 (by decide)).trans o
  rw [le] at h ⊢
  rw [continue_one hs,←e]
  exact b _ h

theorem last (a : Cell t slow s g f) : Chain t slow s [g] f := by
  intro u h
  have e := a u h
  have hs : Tile.ok (one t slow s (shadow u) g) := by
    rw [←e]
    exact (look (f u) 1024 (by decide)).trans h
  rw [continue_one hs,Tile.scan,←e]

def tryOne (t : Tile.Book) (go : Go) (s w : Nat) (g : Tile.Group) (u : Board) :=
    probe w (stage t) go (small s) u (address g)
theorem ordinary (pr : Premises t go slow s) (g : Tile.Group) (cg : ∃ v r, g=Tile.group v r)
    (f : fits g k) (hw : 4≤k ∧ k≤6) : Cell t slow s g (tryOne t go s k g) := by
  intro u h
  exact fast_one pr ⟨cg,f.1⟩ hw (by rw [f.2]) h

def shortened (t : Tile.Book) (go : Go) (s : Nat) (g : Tile.Group) (u : Board) :=
  if u[(bake g.cls.e).index.val] then tryOne t go s 4 g u else tryOne t go s 6 g u

theorem narrow (pr : Premises t go slow s) (g : Tile.Group) (cg : ∃ v r, g=Tile.group v r)
    (f : fits g 6) : Cell t slow s g (shortened t go s g) := by
  intro u h
  by_cases e : u[g.cls.e.val]=true
  · have low : allowed u g.cls ≤ 4 := by simp [allowed,e];split <;> grind
    have eq : min 4 (allowed u g.cls) = min g.max (allowed u g.cls) := by rw [f.2];omega
    simp only [shortened,rebake,e,↓reduceIte] at h ⊢
    exact fast_one pr ⟨cg,f.1⟩ (by decide) eq h
  · simp only [shortened,rebake,e,Bool.false_eq_true,↓reduceIte] at h ⊢
    exact ordinary pr g cg f (by decide) u h

theorem skip_one (su : s≤t.unit) (h : u[g.cls.a.val]=true) :
    Tile.scan t slow (shadow u) s (g::gs) = Tile.scan t slow (shadow u) s gs := by
  simp [Tile.scan,Tile.allowed,look,h,Tile.cash,su]
end Seven.Turbo
