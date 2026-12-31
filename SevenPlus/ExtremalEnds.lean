import SevenPlus.Drift
import SevenPlus.LeadMotifs

namespace Seven.Ends
open Prefix ClassTree Dense

def D (rs : List Row) : Int := 4*(states rs).length - 21*rs.length

@[simp] theorem D_nil : D [] = 0 := rfl
theorem D_cons (r : Row) (rs : List Row) : D (r::rs) = 4*(r.2 : Int)-21 + D rs := by
  simp only [D,states,List.flatMap_cons,List.length_append,visits,List.length_map,
    List.length_range,List.length_cons]
  omega
theorem D_append (l r : List Row) : D (l++r) = D l + D r := by
  simp only [D,states,List.flatMap_append,List.length_append]
  omega
theorem D_back (rs : List Row) : D (back rs) = D rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [back_cons,D_append,ih,D_cons,D_cons]; simp [revRow]; omega

def Rising (rs : List Row) := ∀ l r, rs = l++r → l ≠ [] → 0 < D l
def Falling (rs : List Row) := ∀ l r, rs = l++r → D l ≤ 0
def LowSuffix (rs : List Row) := ∀ l r, rs = l++r → D r ≤ 0

theorem minimum (rs : List Row) :
    ∃ l r, rs = l++r ∧ LowSuffix l ∧ Rising r := by
  induction rs with
  | nil => exact ⟨[],[],rfl,by simp [LowSuffix],by simp [Rising]⟩
  | cons x xs ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := ih
    by_cases low : D (x::l) ≤ 0
    · refine ⟨x::l,r,rfl,?_,hr⟩
      intro a b eq
      cases a with
      | nil => simp at eq; rw [←eq]; exact low
      | cons _ as => exact hl _ _ (List.cons.inj eq).2
    · refine ⟨[],x::(l++r),rfl,by simp [LowSuffix],?_⟩
      intro a b eq ne
      cases a with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨rfl,parts⟩ := List.cons.inj eq
        rcases List.append_eq_append_iff.mp parts with ⟨u,e,f⟩|⟨u,e,f⟩
        · have nonneg : 0 ≤ D u := by
            by_cases z : u=[]
            · simp [z]
            · have := hr u b f z; omega
          rw [e,←List.cons_append,D_append]
          omega
        · have := hl ys u e
          rw [e,←List.cons_append,D_append] at low
          omega

theorem backward_falls (h : LowSuffix l) (sz : Sizes l) : Falling (back l) := by
  intro a b e
  have eq : l = back b ++ back a := by rw [←back_back sz,e,back_append]
  simpa [D_back] using h _ _ eq

structure Extrema (w p f b t : List Row) : Prop where
  left : w = p++f
  right : w = b++t
  first : Rising (back p)
  after : Falling f
  before : LowSuffix b
  last : Rising t

theorem extrema (w : List Row) (v : Valid w) :
    ∃ p f b t, Extrema w p f b t := by
  obtain ⟨b,t,e,h,j⟩ := minimum w
  obtain ⟨f,p,eq,lo,hi⟩ := minimum (back w)
  have valid := v.mirror
  rw [eq] at valid
  have sz := valid.parts
  refine ⟨back p,back f,b,t,?_,e,?_,backward_falls lo sz.1.sizes,h,j⟩
  · rw [←back_append,←eq,back_back v.sizes]
  · rwa [back_back sz.2.sizes]

theorem Extrema.mirror (h : Extrema w p f b t) (v : Valid w) :
    Extrema (back w) (back t) (back b) (back f) (back p) := by
  have a := (h.right ▸ v).parts
  have c := (h.left ▸ v).parts
  refine ⟨by rw [h.right,back_append],by rw [h.left,back_append],?_,
      backward_falls h.before a.1.sizes,?_,h.first⟩
  · rw [back_back a.2.sizes]; exact h.last
  · intro x y eq
    have : f = back y ++ back x := by rw [←back_back c.2.sizes,eq,back_append]
    simpa [D_back] using h.after _ _ this

theorem Extrema.peaks (h : Extrema w p f b t) : D w ≤ D p ∧ D w ≤ D t := by
  have hi := h.after f [] (by simp)
  have lo := h.before [] b rfl
  constructor
  · rw [h.left,D_append]; omega
  · rw [h.right,D_append]; omega

theorem orient (w : List Row) (v : Valid w) :
    ∃ z p f b t, (z=w ∨ z=back w) ∧ Valid z ∧ D z = D w ∧ z.length = w.length ∧
      Extrema z p f b t ∧ p.length ≤ t.length := by
  obtain ⟨p,f,b,t,h⟩ := extrema w v
  by_cases choice : p.length ≤ t.length
  · exact ⟨w,p,f,b,t,Or.inl rfl,v,rfl,rfl,h,choice⟩
  · exact ⟨back w,back t,back b,back f,back p,Or.inr rfl,v.mirror,
      D_back w,back_length w,h.mirror v,by simp only [back_length]; omega⟩

theorem mass (w : List Row) : (w.map Prod.snd).sum = (states w).length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [states_cons,visits,ih]

theorem Rising.widths (h : Rising w) : OpenSearch.rises 0 (w.map Prod.snd) := by
  intro l t eq ne
  have left : (w.take l.length).map Prod.snd = l := by rw [List.map_take,eq]; simp
  have pos := h _ _ (List.take_append_drop l.length w).symm (by intro z; simp [z] at left; contradiction)
  have count := congrArg List.length left
  simp only [List.length_map] at count
  unfold D at pos
  rw [←mass,left,count] at pos
  omega

theorem longBeginning (h : Extrema w p f b t) (v : Valid w) (long : 21 ≤ t.length) :
    ∃ r a z, t = (r::a)++z ∧ z ≠ [] ∧ (r::a).length = 20 ∧
      Micro.normalized r.1 (r::a) ∈ OpenSearch.leads := by
  have tv := (h.right ▸ v).parts.2
  let a := t.take 20
  let z := t.drop 20
  have eq : t = a++z := (List.take_append_drop 20 t).symm
  have len : a.length = 20 := by simp [a]; omega
  have ne : z ≠ [] := by intro bad; rw [eq,bad,List.append_nil] at long; omega
  have va := (eq ▸ tv).parts.1
  have rise : Rising a := fun l s e nz => h.last l (s++z) (by rw [eq,e,List.append_assoc]) nz
  cases e : a with
  | nil => simp [e] at len
  | cons r l =>
    rw [e] at eq len va rise
    exact ⟨r,l,z,eq,ne,len,OpenSearch.leadsRows r l va.sizes va.edges va.simple len rise.widths⟩

end Seven.Ends
