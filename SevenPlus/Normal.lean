import SevenPlus.Cycle

namespace Seven
open ClassTree

structure Config where
  p : List V
  ws : List (List V)
  nonempty : p ≠ []
  distinct : simple cls p
  tree : attaches cls (hits cls p) ws

def Config.cost (q : Config) := ClassTree.cost delta q.p q.ws
def Config.travel (q : Config) := path delta q.p + tours delta q.ws

theorem costEqTravel (q : Config) : q.cost = (q.travel : Int) - 718 := by
  have h := costTree cls delta catalogue.univ catalogue.nodup catalogue.full
    q.p q.ws q.distinct q.tree
  rw [catalogue.size] at h
  unfold Config.cost Config.travel
  omega

def Config.minimal (q : Config) :=
  ∀ r : Config, q.cost ≤ r.cost ∧ (r.cost ≤ q.cost → q.p.length ≤ r.p.length)

theorem least {α : Type} (s : α → Prop) (value : α → Nat) (hex : ∃ x, s x) :
    ∃ x, s x ∧ ∀ y, s y → value x ≤ value y := by
  classical
  obtain ⟨a,h⟩ := hex
  have go : ∀ n : Nat, ∀ x, s x → value x = n →
      ∃ z, s z ∧ ∀ y, s y → value z ≤ value y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hn
      by_cases lower : ∃ y, s y ∧ value y < n
      · obtain ⟨y,hy,lt⟩ := lower
        exact ih _ lt y hy rfl
      · exact ⟨x,hx,by grind⟩
  exact go _ a h rfl

theorem chooseMinimal (w : W) (sup : Almanac.IsSuperpermutation 7 w)
    (third : Config → Nat) :
    ∃ q : Config, 5764 + q.cost ≤ (w.length : Int) ∧ q.minimal ∧
      ∀ r : Config, r.cost = q.cost → r.p.length = q.p.length → third q ≤ third r := by
  obtain ⟨p,ws,hp,nd,tree,bound⟩ := reduction w sup
  let start : Config := ⟨p,ws,hp,nd,tree⟩
  obtain ⟨a,_,ha⟩ := least (fun _ : Config => True) Config.travel ⟨start,True.intro⟩
  have low : ∀ r : Config, a.cost ≤ r.cost := by
    intro r
    have := ha r True.intro
    simp only [costEqTravel]; omega
  obtain ⟨b,hb,lb⟩ := least (fun r : Config => r.cost = a.cost)
    (fun r => r.p.length) ⟨a,rfl⟩
  obtain ⟨q,⟨costEq,len⟩,lq⟩ := least (fun r : Config =>
    r.cost = a.cost ∧ r.p.length = b.p.length) third ⟨b,hb,rfl⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · have t := low start
    change 5764 + start.cost ≤ (w.length : Int) at bound
    omega
  · intro r
    have t := low r
    refine ⟨by omega, fun h => ?_⟩
    have := lb r (by omega)
    omega
  · intro r hc hl
    exact lq r ⟨hc.trans costEq, hl.trans len⟩

private theorem moveMiddle (l m r : List V) :
    (l ++ (m ++ r)).Perm (m ++ (l ++ r)) := by
  simp only [← List.append_assoc]
  exact List.Perm.append_right r List.perm_append_comm

theorem detach (q : Config) (mn : q.minimal) (l m r : List V)
    (split : q.p = l ++ (m ++ r)) (len : 2 ≤ m.length)
    (v : V) (hit : hits cls m (cls v)) :
    path delta q.p < path delta (l ++ v :: r) + tour delta m := by
  let outside := l ++ r
  let short := l ++ v :: r
  have a : q.p.Perm (m ++ outside) := by rw [split]; exact moveMiddle l m r
  have b : short.Perm (v :: outside) := List.perm_middle
  have both := (a.map cls).nodup_iff.mp q.distinct
  rw [List.map_append, List.nodup_append] at both
  obtain ⟨mid,other,disj⟩ := both
  have apart : ∀ c, hits cls m c → ¬ hits cls outside c := by
    intro c hm ho; exact disj c hm c ho rfl
  have nd : simple cls short := (b.map cls).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨apart _ hit,other⟩)
  have seen : ∀ c, hits cls short c ↔ c = cls v ∨ hits cls outside c := by
    intro c
    unfold hits
    rw [(b.map cls).mem_iff]
    simp
  have prev : ∀ c, hits cls q.p c ↔ hits cls m c ∨ hits cls outside c := by
    intro c; unfold hits; rw [(a.map cls).mem_iff]; simp
  have new : ∃ c, hits cls m c ∧ ¬ hits cls short c := by
    cases m with
    | nil => simp at len
    | cons x xs =>
      cases xs with
      | nil => simp at len
      | cons y ys =>
        have ax : hits cls (x :: y :: ys) (cls x) := by simp [hits]
        have ay : hits cls (x :: y :: ys) (cls y) := by simp [hits]
        have diff : cls x ≠ cls y := by
          intro eq; exact (List.nodup_cons.mp mid).1 (by simp [eq])
        by_cases h : cls x = cls v
        · exact ⟨cls y,ay,by grind⟩
        · exact ⟨cls x,ax,by grind⟩
  have unionEq : grow cls (hits cls short) m = hits cls q.p := by
    funext c; unfold grow; grind
  have one : ∀ c, hits cls short c ∧ hits cls m c ↔ c = cls v := by grind
  have next : attaches cls (hits cls short) (m :: q.ws) :=
    ⟨mid,⟨cls v,one⟩,new,unionEq.symm ▸ q.tree⟩
  let t : Config := ⟨short,m :: q.ws,by simp [short],nd,next⟩
  have smaller : t.p.length < q.p.length := by simp [t,short,split]; omega
  have strict : q.cost < t.cost := by have := (mn t).2; omega
  rw [costEqTravel, costEqTravel] at strict
  simp only [Config.travel,t,short,tours,List.map_cons,List.sum_cons] at strict
  omega
end Seven
