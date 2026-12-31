import SevenPlus.Orientation
namespace Seven.Reflection
open Prefix

def toll (r t : Row) : List Int := List.replicate (seam r t - 2) (-26)
def entryPoints (r : Row) : Int := 5*(r.2 : Int)-26

def ticks : List Row → List Int
  | [] => []
  | [r] => [entryPoints r]
  | r::t::ts => entryPoints r :: (toll r t ++ ticks (t::ts))

def bridge : List Row → List Row → List Int
  | [], _ => []
  | [_], [] => []
  | [r], t::_ => toll r t
  | _::u::us, ts => bridge (u::us) ts

def charged (b t : List Row) := ticks b ++ bridge b t

theorem ticks_append (b t : List Row) : ticks (b++t) = charged b t ++ ticks t := by
  induction b with
  | nil => simp [charged,bridge,ticks]
  | cons x xs ih =>
    cases xs with
    | nil => cases t <;> simp [ticks,charged,bridge]
    | cons y ys => simp_all [ticks,charged,bridge,List.append_assoc]

theorem bridge_first (b c t : List Row) (ne : c ≠ []) :
    bridge b (c++t) = bridge b c := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases c <;> simp_all [bridge]
    | cons y ys => exact ih

theorem ticks_size (rs : List Row) : (ticks rs).length = units rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons t ts =>
      simp only [ticks,List.length_cons,List.length_append,toll,List.length_replicate,ih,units,heavies]
      omega

theorem ticks_score (rs : List Row) : (ticks rs).sum = score rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [ticks,entryPoints,scoreSingle]
    | cons t ts =>
      rw [scoreStep,ticks,List.sum_cons,List.sum_append,ih]
      simp [toll,entryPoints]; omega

theorem ticks_prefix {s rs : List Row} (h : s.IsPrefix rs) : (ticks s).IsPrefix (ticks rs) := by
  obtain ⟨t,eq⟩ := h
  exact ⟨bridge s t ++ ticks t,by rw [←eq,ticks_append,charged,List.append_assoc]⟩

theorem ticks_suffix {s rs : List Row} (h : s.IsSuffix rs) : (ticks s).IsSuffix (ticks rs) := by
  obtain ⟨t,eq⟩ := h
  exact ⟨charged t s,by rw [←eq,ticks_append]⟩

end Seven.Reflection
