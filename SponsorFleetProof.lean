import SponsorFleet
import FleetProof
namespace Seven.SponsorFleet
open EndNames ArmPricing

theorem money (valid : Valid a t) (h : value a rs = some x) : x=Patron.value t rs := by
 induction rs generalizing x with
 | nil => simpa [value,Patron.value] using h.symm
 | cons r rs ih =>
   rw [value] at h
   dsimp only at h
   split at h <;> rename_i idx
   next =>
     split at h
     · contradiction
     rename_i bound
     cases q : value a rs
     · simp [q] at h
     next z =>
       have e := ih q
       have ok := valid _ idx (Nat.lt_of_not_ge bound)
       have rate := forward (k:=EndCost.number r%6+1) ok (by omega) (by omega)
       simp only [q,Option.map_some,Option.some.injEq,rate,e] at h
       exact h.symm
   next => contradiction

theorem same (d : Code) (t : Tile.Book) (a : Turbo.Book) (valid : Valid a t)
 (unit : t.unit=d.c.unit) (cap : t.cap=d.c.cap) (rs : Pattern) (u : Turbo.Board)
 (hu : Turbo.shadow u = Tile.start {d with label:=rs})
 (h : test d a rs u=true) : Patron.test d t rs=true := by
 simp only [test,Patron.test,Bool.and_eq_true] at h ⊢
 refine ⟨h.1,?_⟩
 have check := h.2
 cases eq : value a (rs.drop d.label.length)
 · simp only [eq,Bool.false_eq_true] at check
 next x =>
   rw [eq] at check
   have pay := money valid eq
   let s := x - (d.c.unit:Int)*((weight rs:Int)-d.cost)
   have go := Fleet.follow (DTable.simple d d.c.score) t a valid 137
        (Front.finalNode rs) u s (height rs) (weight rs) (EndCost.count rs)
   rw [unit,cap] at go
   have pass := agree go check
   rw [hu] at pass
   unfold s at pass
   rw [pay] at pass
   exact pass

theorem check_ok (d : Code) (rs : Pattern) (u : Turbo.Board)
 (hu : Turbo.shadow u = Tile.start {d with label:=rs})
 (h : test d (Turbo.stage (Tile.book d)) rs u=true) : Patron.test d (Tile.book d) rs=true :=
 same d (Tile.book d) _ (table d) rfl rfl rs u hu h
end Seven.SponsorFleet
