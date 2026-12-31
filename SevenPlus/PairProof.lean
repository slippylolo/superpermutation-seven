import SevenPlus.PairBits

namespace Seven.Pairs
open ShortHoles

@[simp] theorem drift_nil : drift [] = 0 := rfl
theorem drift_cons (r : Token) (rs : Seq) :
    drift (r::rs) = 4*(r.2 : Int)-21+drift rs := by
  simp only [drift,List.map_cons,List.length_cons,List.sum_cons]
  omega

def entry (rs : Seq) (q : Word) := (rs.headD (q,0)).1

def links (q : Word) : Seq → Prop
  | [] => True
  | r::rs => 1 ≤ r.2 ∧ r.2 ≤ 6 ∧ entry rs q ∈ moves (endpoint r) ∧ links q rs

def envelope (rs : Seq) (bot d : Int) :=
  ∀ p t, rs=p++t → bot ≤ d+drift p ∧ d+drift p ≤ 0 ∧ drift rs ≤ drift p

theorem scan_sound (rs : Seq) (s fuel : Nat) (q : Word) (bot top d low : Int)
    (ne : rs ≠ []) (route : links q rs) (nd : ((hits rs).map cid).Nodup)
    (free : fresh s (hits rs)) (range : envelope rs bot d)
    (ends : d+drift rs ≤ top ∧ d+drift rs ≤ low) :
    scan q bot top fuel (first rs) s d low = true := by
  induction rs generalizing fuel s d low with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨lo,hi,go,rest⟩ := route
    let w := row (r.2-1) r.1
    let u := w.foldl insert s
    have e : hits (r::rs) = w++hits rs := List.flatMap_cons
    rw [e] at nd free
    have tf := fresh.split free nd
    rw [List.map_append,List.nodup_append] at nd
    cases fuel with
    | zero =>
      have fst : r.1 ∈ w := by unfold w; cases r.2-1 <;> simp [row]
      have no := tf.1 (cid r.1) (List.mem_map.mpr ⟨_,fst,rfl⟩)
      simpa [scan,first] using no
    | succ fuel =>
      let z := d+4*(r.2:Int)-21
      have nxt := range [r] rs rfl
      simp only [drift_cons,drift_nil] at nxt
      rw [drift_cons] at ends
      have mem := widthPossible (r.2-1) 6 0 r.1 s (by omega) tf.1 nd.1
      rw [show 0+(r.2-1)+1=r.2 by omega] at mem
      simp only [scan,List.any_eq_true]
      refine ⟨⟨r.2,endpoint r,u⟩,mem,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.or_eq_true]
      refine ⟨by omega,entry rs q,go,?_⟩
      by_cases lastRow : rs=[]
      · subst rs
        apply Or.inl
        simp only [drift_nil] at ends
        exact ⟨rfl,by omega,by omega⟩
      · apply Or.inr
        have ee : entry rs q = first rs := by cases rs <;> simp_all [entry,first]
        rw [ee]
        refine ih u fuel z (min z low) lastRow rest nd.2.1 tf.2 ?_ (by dsimp [z];omega)
        intro p t eq
        have h := range (r::p) t (by simp [eq])
        rw [drift_cons,drift_cons] at h
        dsimp [z];omega

end Seven.Pairs
