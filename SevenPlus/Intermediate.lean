import SevenPlus.Seam
namespace Seven
open ClassTree

def window (s : W) (i : Nat) := (s.drop i).take 6

theorem windowDistance (s : W) (i k : Nat) : dist (window s i) (window s (i+k)) ≤ k := by
  apply dist_le
  intro j h
  simp only [window, List.getElem?_take, List.getElem?_drop, h, j.isLt, ↓reduceIte,
    Nat.add_assoc]

theorem intermediate (a b : V) (s : W) (start : window s 0 = a.val)
    (stop : window s (delta a b) = b.val) (i : Nat) (le : i ≤ delta a b)
    (nd : (window s i).Nodup) :
    ∃ v : V, v.val = window s i ∧ delta a v = i ∧ delta v b = delta a b - i := by
  have n : (window s i).length = 6 := by
    have len := congrArg List.length stop
    simp only [window,List.length_take,List.length_drop,b.property.1] at *
    omega
  let v : V := ⟨window s i,n,nd⟩
  have lo := windowDistance s 0 i
  have hi := windowDistance s i (delta a b-i)
  rw [Nat.zero_add,start] at lo
  rw [show i+(delta a b-i) = delta a b by omega,stop] at hi
  change delta a v ≤ i at lo
  change delta v b ≤ delta a b-i at hi
  have h := triangleV a v b
  exact ⟨v,rfl,by omega,by omega⟩

theorem repeatedOnEntry (q : Config) (mn : q.minimal) (l : List V) (y a : V)
    (m r : List V) (split : q.p = (l ++ [y]) ++ (a :: (m ++ r)))
    (len : 1 ≤ m.length) (close : delta (finish a m) a = 1) (seam : 2 ≤ delta y a)
    (s : W) (left : window s 0 = y.val) (right : window s (delta y a) = a.val) :
    ¬ (window s (delta y a - 1)).Nodup := by
  intro nd
  obtain ⟨v,_,f,g⟩ := intermediate y a s left right _ (by omega) nd
  exact forbidEntry q mn l y a m r split len _ rfl close ⟨v,by omega,by omega⟩

theorem repeatedOnExit (q : Config) (mn : q.minimal) (l : List V) (a : V)
    (m : List V) (y : V) (r : List V) (split : q.p = l ++ (a :: (m ++ y :: r)))
    (len : 1 ≤ m.length) (z : V) (last : z = finish a m) (close : delta z a = 1)
    (seam : 2 ≤ delta z y)
    (s : W) (left : window s 0 = z.val) (right : window s (delta z y) = y.val) :
    ¬ (window s 1).Nodup := by
  intro nd
  obtain ⟨v,_,f,g⟩ := intermediate z y s left right _ (by omega) nd
  exact forbidExit q mn l a m y r split len z last close ⟨v,f,by omega⟩
end Seven
