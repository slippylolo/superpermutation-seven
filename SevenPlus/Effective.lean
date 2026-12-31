import SevenPlus.SamePart
namespace Seven.Cuts.Early
open ClassTree

def tiny (u : List V) :=
  (openCost u = 13 ∧ score u = 2) ∨ (openCost u = 16 ∧ score u = 3)

def longTest (xs : Strings) (u : List V) :=
  u ∈ xs ∧ 29 ≤ openCost u ∧ openCost u ≤ 136 ∧ 0 < score u ∧
    (xs.length=1 → 35 ≤ earning u ∧ 3 ≤ score u)

def pairTest (ks ss ws : Strings) (s : Int) (u v : List V) :=
  samePart ks ss ws u v ∧ simple cls (u++v) ∧ tiny u ∧ tiny v ∧
    window (ks++ss).length 2 (score u + score v) 3 s True

def obstruction (ks ss ws ps : Strings) :=
  (∃ u, longTest (ks++ss) u) ∨
  (∃ u, singleTest (ks++ss) (total cycleCost ps) u) ∨
  (∃ u v, pairTest ks ss ws (total cycleCost ps) u v) ∨
  (ws = [] ∧ ss = [] ∧ 2 ≤ ks.length ∧
   ∃ u ∈ ks, openCost u = 16 ∧ score u = 3)

theorem feasible (xs : Strings) (valid : ∀ u ∈ xs, good u) :
    0 ≤ total charge xs ∧ ∀ u ∈ xs, charge u ≤ total charge xs := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    obtain ⟨a,b⟩ := ih (fun u m => valid u (.tail _ m))
    obtain ⟨k,h,_⟩ := cheapBounds v (valid v (.head _)).1
       (valid v (.head _)).2.1 (valid v (.head _)).2.2
    have c : 0 ≤ charge v := by unfold charge;omega
    rw [total_cons]
    refine ⟨by omega,?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    · have := b u m; omega

private theorem one (xs : Strings) (u : List V) (mem : u ∈ xs)
    (earn : 35 ≤ total earning xs) (high : 3 ≤ total score xs) (k : xs.length=1) :
    35 ≤ earning u ∧ 3 ≤ score u := by
  have eq : xs = [u] := by
    cases xs with
    | nil => simp at mem
    | cons a ys =>
      have e : ys = [] := by simpa using k
      simp [e] at *
      grind
  simpa [eq,total] using And.intro earn high

private theorem two (h : Ledger p ws ks ss ps as)
    (sp : simple cls p) (tree : attaches cls (hits cls p) ws)
    (g : 35 ≤ total earning (ks++ss)) (d : 3 + total cycleCost ps ≤ total score (ks++ss))
    (small : ∀ u ∈ ks++ss, 0 < score u → tiny u)
    (hit : samePart ks ss ws u v) : pairTest ks ss ws (total cycleCost ps) u v := by
  obtain ⟨a,b,c,w,z⟩ := joint h sp tree hit
  have m := z.mem_iff.mpr (show u ∈ [u,v]++w by simp)
  have n := z.mem_iff.mpr (show v ∈ [u,v]++w by simp)
  have info := selected (ks++ss) [u,v] w (total cycleCost ps) 3 True z d (by
    intro x hx
    by_cases k : 0 < score x
    · have := small x (z.mem_iff.mpr (List.mem_append_right _ hx)) k
      unfold tiny at this; omega
    · omega) (by simpa using And.intro a b) (by
    intro all
    have := (allPositive _ h.allGood g (fun x m => by
      have := small x m (all x m); unfold tiny at this; omega)).1
    exact ⟨this,by simp⟩)
  exact ⟨hit,c,small u m a,small v n b,by simpa [total] using info⟩

theorem alternatives (h : Ledger p ws ks ss ps as)
    (sp : simple cls p) (tree : attaches cls (hits cls p) ws)
    (low : discounted p ws ≤ 136) : obstruction ks ss ws ps := by
  obtain ⟨earn,sc⟩ := scoreLow h low
  have nn := h.nonnegative
  have high : 3 + total cycleCost ps ≤ total score (ks++ss) := by omega
  by_cases long : ∃ u, longTest (ks++ss) u
  · exact .inl long
  have cap : ∀ u ∈ ks++ss, 0 < score u → openCost u ≤ 28 := by
    intro u mem pos
    have left := (feasible _ h.allGood).2 u mem
    change openCost u+1 ≤ _ at left
    have ch := h.charges
    by_cases yes : openCost u ≤ 28
    · exact yes
    exact False.elim (long ⟨u,mem,by omega,by omega,pos,one _ u mem earn (by omega)⟩)
  by_cases oneHit : ∃ u, singleTest (ks++ss) (total cycleCost ps) u
  · exact .inr (.inl oneHit)
  have small : ∀ u ∈ ks++ss, 0 < score u → tiny u :=
    middle _ h.allGood earn high cap (fun u x => oneHit ⟨u,x⟩)
  by_cases pair : ∃ u v, samePart ks ss ws u v
  · obtain ⟨u,v,k⟩ := pair
    exact .inr (.inr (.inl ⟨u,v,two h sp tree earn high small k⟩))
  have hi (u : List V) (m : u ∈ ks++ss) : score u ≤ 3 := by
    by_cases k : 0 < score u
    · have := small u m k;unfold tiny at this;omega
    · omega
  have a := onlyOne ks (fun u m => hi u (List.mem_append_left _ m))
    (fun u v m => pair ⟨u,v,.inl m⟩)
  have b := cycleCap h.cycles (fun u m => hi u (List.mem_append_right _ m))
    (fun w m ts cut sub u v z => pair ⟨u,v,.inr ⟨w,m,ts,cut,sub,z⟩⟩)
  rw [total_append] at sc
  have no : as = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨es,ew,l⟩ := uncharged h.cycles no
  have empty : ws=[] := List.length_eq_zero_iff.mp (by omega)
  have eq : total score ks = 3 := by omega
  obtain ⟨u,m,s⟩ := a.2 eq
  have both := List.mem_append_left ss m
  have k := small u both (by omega)
  unfold tiny at k
  have lo := (shortProfiles (h.allGood u both) (by omega)).1
  have ne := List.length_pos_iff.mpr h.kernel.nonempty
  have many : 2 ≤ ks.length := by
    by_cases oneK : (ks++ss).length = 1
    · have j := one _ u both earn (by omega) oneK
      omega
    · simp only [es,List.append_nil] at oneK
      omega
  exact .inr (.inr (.inr ⟨empty,es,many,u,m,by omega,s⟩))

end Seven.Cuts.Early
