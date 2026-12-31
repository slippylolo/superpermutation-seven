import SevenPlus.MicroMean
import SevenPlus.Micro10
import SevenPlus.Micro12

namespace Seven.Micro
open ShortHoles Prefix ClassTree

def profile (rs : List Row) :=
  (rs.length = 10 ∧ (states rs).length = 54) ∨
  (rs.length = 12 ∧ (states rs).length = 64)

theorem classified (x : V) (rs : List Row) (sizes : profile rs)
    (closed : Route x rs x) (simpleRows : simple cls (states rs))
    (mean : Rises rs.length rs) :
    normalized x rs ∈ prototypes ∧
      rs.map token = (normalized x rs).map (rename (labels (asWord x))) := by
  obtain ⟨ps,cycle,visits,rows⟩ := encodeRoute closed
  have len : ps.length = rs.length := by
    simpa [tokens_length] using congrArg List.length rows
  have count : (states rs).length = 5*rs.length+4 := by unfold profile at sizes; omega
  have ok := viability (asWord x) ps _ [] rs rows mean count
  have apart := normalize _ _ (visits.symm ▸ asWord_simple _ simpleRows)
  have cl : after unit ps = unit := by
    rw [←name_unit x,after_name,cycle]
  have normalizedEq : normalized x rs = tokens unit ps := by
    rw [normalized,←rows,←tokens_name,name_unit]
  rw [normalizedEq]
  have checked : tokens unit ps ∈ prototypes := by
    rcases sizes with ⟨n,_⟩|⟨n,_⟩
    · obtain ⟨c,hc⟩ := checked10
      exact sound rs.length ps _ 0 0 [] [] c ok cl apart (by simp) (q := 4)
        (.inl rfl) (by rw [len,n]; exact hc)
    · obtain ⟨c,hc⟩ := checked12 _ (part_lt unit ps)
      exact sound rs.length ps _ 0 0 [] [] c ok cl apart (by simp) (q := part unit ps)
        (.inr (.inr rfl)) (by rw [len,n]; exact hc)
  refine ⟨checked,?_⟩
  rw [←rows,←tokens_name]
  rfl

theorem rotateClassified (x : V) (rs : List Row) (sizes : profile rs)
    (closed : Route x rs x) (sp : simple cls (states rs)) :
    ∃ a b y, rs = a++b ∧ Route y (b++a) y ∧ Rises rs.length (b++a) ∧
      normalized y (b++a) ∈ prototypes ∧
      (b++a).map token = (normalized y (b++a)).map (rename (labels (asWord y))) := by
  have sum : deviation rs.length rs = 0 := by
    rcases sizes with ⟨n,s⟩|⟨n,s⟩ <;> simp [deviation,n,s]
  obtain ⟨a,b,rfl,mean⟩ := rotate_mean sum
  obtain ⟨y,left,right⟩ := (route_append _ _ _ _).mp closed
  have route := (route_append y y b a).mpr ⟨x,right,left⟩
  have perm : (states (b++a)).Perm (states (a++b)) := by
    simp only [states,List.flatMap_append]; exact List.perm_append_comm
  have eq : (b++a).length = (a++b).length := by simp [Nat.add_comm]
  have sz : profile (b++a) := by simpa only [profile,eq,perm.length_eq] using sizes
  have nd : simple cls (states (b++a)) := (perm.map cls).nodup_iff.mpr sp
  refine ⟨a,b,y,rfl,route,mean,?_⟩
  exact classified _ _ sz route nd (by rw [eq]; exact mean)

end Seven.Micro
