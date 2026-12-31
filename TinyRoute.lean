import TinyMean

namespace Seven.Tiny
open ShortHoles Prefix ClassTree
open Micro (tokens token Route normalized rename name_unit after_name tokens_name)

theorem classifyOpening (closed : Route x rs x) (sp : simple cls (states rs))
    (size : 5*rs.length+7 ≤ (states rs).length) (len : rs.length ≤ 20)
    (rise : Rises rs) (check : Covered 20 []) :
    normalized x rs = prototype ∧ rs.map token = prototype.map (rename (labels (asWord x))) := by
  obtain ⟨ps,cycle,visits,rows⟩ := Micro.encodeRoute closed
  have count : ps.length = rs.length := by
    simpa [Micro.tokens_length] using congrArg List.length rows
  have ok := viability (asWord x) ps [] rs rows rise size
  have apart := normalize _ _ (visits.symm ▸ asWord_simple _ sp)
  have cl : after unit ps = unit := by
    rw [←name_unit x,after_name,cycle]
  have eq : tokens unit ps = prototype := check ps (by omega) ok cl apart (by simp [replay])
  constructor
  · rw [normalized,←rows,←tokens_name,name_unit,eq]
  · rw [←rows,←eq,←tokens_name]
    rfl

theorem classifyRotation (x : V) (rs : List Row) (closed : Route x rs x)
    (sp : simple cls (states rs)) (size : 5*rs.length+7 ≤ (states rs).length)
    (len : rs.length ≤ 20) (check : Covered 20 []) :
    ∃ a b y, rs = a++b ∧ Route y (b++a) y ∧ Rises (b++a) ∧
      normalized y (b++a) = prototype ∧
      (b++a).map token = prototype.map (rename (labels (asWord y))) := by
  have sum : 0 ≤ deviation rs := by unfold deviation; omega
  obtain ⟨a,b,rfl,mean⟩ := rotate_mean sum
  obtain ⟨y,left,right⟩ := (Micro.route_append _ _ _ _).mp closed
  have route := (Micro.route_append y y b a).mpr ⟨x,right,left⟩
  have perm : (states (b++a)).Perm (states (a++b)) := by
    simp only [states,List.flatMap_append]; exact List.perm_append_comm
  have eq : (b++a).length = (a++b).length := by simp [Nat.add_comm]
  have nd : simple cls (states (b++a)) := (perm.map cls).nodup_iff.mpr sp
  refine ⟨a,b,y,rfl,route,mean,?_⟩
  exact classifyOpening route nd (by rw [eq,perm.length_eq]; exact size)
    (by rw [eq]; exact len) mean check

end Seven.Tiny
