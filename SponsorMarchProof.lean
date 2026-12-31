import SponsorMarch
import MarchFastProof
namespace Seven.SponsorMarch
open EndNames

theorem walk_same (d : Code) (t : Fleet.Book) (v : Nat) (u : Fleet.Board) (s D : Int) (n f : Nat) :
 run d t v u s D n f = Fleet.walk t (DTable.simple d d.c.score) 137 v u s D n f := by
 unfold run
 split
 · rename_i e
   exact MarchFast.walk_eq d t d.c.score 137 e.1 v u s D n f e.2
 · rfl

theorem same (d : Code) (t : Turbo.Book) (rs : Pattern) (u : Turbo.Board) :
 test d t rs u = SponsorFleet.test d t rs u := by
 simp only [test,SponsorFleet.test,walk_same]
 rfl
end Seven.SponsorMarch
