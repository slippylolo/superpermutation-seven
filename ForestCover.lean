import ForestKeys
import Trunk
import SevenPlus.Remaining

namespace Seven.Forest
open Beginnings Scopes Reflection

def validHit (d : Reader α) (p : α) :=
  ∀ j u, d.hit p j u=true → PaysSmall ⟨u,.whole⟩

def validFallback (d : Reader α) :=
  ∀ a∈obligations retained job, a.kind=.whole → d.fallback a.rows=true → PaysSmall a

def Interval (t : Table) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i < hi → retained i=true → ∀ a∈demands t i,
    a ∈ obligations retained job → a.kind=.whole → PaysSmall a

theorem valid (d : Reader α) (p : α) (hit : validHit d p) (fallback : validFallback d)
    (ok : batch t d p lo hi bytes=true) : Interval t lo hi := by
  intro i lower upper keep a m real whole
  obtain ⟨u,pre,old | ⟨j,yes⟩⟩ := processed t ok lower upper keep m whole
  · exact fallback a real whole old
  · exact Trunk.sub ⟨u,.whole⟩ a (hit j u yes) rfl pre

theorem join (a : Interval t lo mid) (b : Interval t mid hi) : Interval t lo hi := by
  intro i u v
  by_cases f : i < mid
  · exact a i u f
  · exact b i (by omega) v

theorem wholeCover (t : Table) (auth : bound t=true) (all : Interval t 0 161706)
    (a : Scope) (m : a∈obligations retained job) : PaysSmall a := by
  cases e : a.kind with
  | stop => exact Remaining.tested_ok a m (.inl e)
  | extend => exact Remaining.tested_ok a m (.inr (.inl e))
  | whole =>
    obtain ⟨i,lim,keep,here⟩ := authentic t auth m
    exact all i (Nat.zero_le i) lim keep a here m e

theorem done (t : Table) (auth : bound t=true) (all : Interval t 0 161706) :
    ¬Remaining.Unpaid Remaining.tested := by
  rintro ⟨_,_,_,_,_,_,a,m,_,bad,_⟩
  exact bad (wholeCover t auth all a m)
end Seven.Forest
