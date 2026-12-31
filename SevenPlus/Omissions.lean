import SevenPlus.Branch
import SevenPlus.Reroot
import SevenPlus.Pure

namespace Seven
open ClassTree

private theorem disjointParts (q : Config) (u v : List V) (a b : K)
    (all : ∀ c, hits cls q.p c → hits cls u c ∨ hits cls v c)
    (ha : separates q u a) (hb : separates q v b)
    (w : List V) (mem : w ∈ q.ws) (here : hits cls w a) : ¬ hits cls w b := by
  intro there
  obtain ⟨D,inc,na,h⟩ := ha
  have nb : ¬ D b := fun db => h w mem ⟨b,a,there,here,db,na⟩
  exact disjointOmissions q u v b b all ⟨D,inc,nb,h⟩ hb rfl

abbrev Omission := List V × K

def validOmission (q : Config) (h : Omission) :=
  ¬ hits cls q.p h.2 ∧ separates q h.1 h.2

def disjointLosses (q : Config) (h k : Omission) :=
  ∀ c, hits cls q.p c → hits cls h.1 c ∨ hits cls k.1 c

private theorem witnesses (q : Config) (holes : List Omission)
    (valid : ∀ h ∈ holes, validOmission q h)
    (disj : holes.Pairwise (disjointLosses q)) :
    ∃ parts : List (List V), parts.length = holes.length ∧ parts.Nodup ∧
      ∀ w ∈ parts, w ∈ q.ws ∧ ∃ h ∈ holes, hits cls w h.2 := by
  induction holes with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons h hs ih =>
    have ok := valid h (.head _)
    obtain ⟨different,tail⟩ := List.pairwise_cons.mp disj
    obtain ⟨parts,len,nd,spec⟩ := ih (fun a m => valid a (.tail _ m)) tail
    have tr := q.tree
    have seed : reached cls [q.p] = hits cls q.p := by funext a; simp [reached]
    rw [← seed] at tr
    obtain ⟨w,m,hit⟩ := (toOrder cls _ _ (.root q.p) tr).2 h.2
    have mw : w ∈ q.ws := by
      rcases List.mem_cons.mp m with eq | mem
      · exact False.elim (ok.1 (eq ▸ hit))
      · exact mem
    have fresh : w ∉ parts := by
      intro same
      obtain ⟨_,k,mk,hk⟩ := spec w same
      exact disjointParts q _ _ _ _ (different k mk) ok.2 (valid k (.tail _ mk)).2 w mw hit hk
    refine ⟨w :: parts,by simp [len],List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
    intro v m
    rcases List.mem_cons.mp m with eq | mem
    · subst v; exact ⟨mw,h,.head _,hit⟩
    · obtain ⟨mv,k,mk,hk⟩ := spec v mem
      exact ⟨mv,k,.tail _ mk,hk⟩

private theorem forestCost (ws : List (List V)) (R : K → Prop)
    (tree : attaches cls R ws) : (ws.length : Int) ≤ (tours delta ws : Int) - added ws := by
  induction ws generalizing R with
  | nil => simp [tours,added]
  | cons w ws ih =>
    obtain ⟨sp,one,fresh,next⟩ := tree
    have size : 2 ≤ w.length := by
      obtain ⟨a,h⟩ := one
      obtain ⟨ra,ha⟩ := (h a).mpr rfl
      obtain ⟨b,hb,nb⟩ := fresh
      cases w with
      | nil => simp [hits] at ha
      | cons x xs =>
        cases xs with
        | nil => simp [hits] at ha hb; grind
        | cons y ys => simp
    have cc := (pureSize w sp size).1
    have t := ih _ next
    simp only [cycleCost,added,tours,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem omissionCost (q : Config) (holes : List Omission)
    (valid : ∀ h ∈ holes, validOmission q h)
    (disj : holes.Pairwise (disjointLosses q)) :
    (holes.length : Int) ≤ (tours delta q.ws : Int) - added q.ws := by
  obtain ⟨parts,len,nd,spec⟩ := witnesses q holes valid disj
  obtain ⟨rest,perm⟩ := markOnce parts q.ws nd (fun w mem => (spec w mem).1)
  have n := perm.length_eq
  rw [List.length_append,len] at n
  have t := forestCost q.ws _ q.tree
  omega

end Seven
