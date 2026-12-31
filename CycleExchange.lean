import CycleOpening
import SevenPlus.OrientedWord
namespace Seven.PositiveBridge
open ClassTree Prefix

private theorem addPerm {u v : List (List V)} (h : u.Perm v) : added u = added v := by
  induction h <;> simp_all [added] <;> omega

private theorem sumLong (ws : List (List V)) (lo : ∀ w ∈ ws, 2 ≤ w.length) :
    ws.length ≤ added ws := by
  induction ws with
  | nil => simp [added]
  | cons w ws ih =>
    have t := lo w (.head _)
    have u := ih (fun x m => lo x (.tail _ m))
    simp only [added,List.length_cons];omega

private theorem reattach (R : K → Prop) (ws : List (List V))
    (lo : ∀ w ∈ ws, 2 ≤ w.length) (conn : connectedFrom cls R ws) :
    ∃ zs, attaches cls R zs ∧ added zs ≤ added ws ∧ (added zs = added ws → ws.Perm zs) := by
  classical
  by_cases done : ∀ a, R a
  · have t := sumLong ws lo
    refine ⟨[], done, by change 0 ≤ added ws; omega, ?_⟩
    intro same
    have e : ws.length = 0 := by change 0 = added ws at same;omega
    simp [List.length_eq_zero_iff.mp e]
  have gap : ∃ a, ¬ R a := by grind
  obtain ⟨w, mem, a, b, ha, hb, ra, nb⟩ := conn R (fun _ h => h) gap
  obtain ⟨left, right, eq⟩ := List.append_of_mem mem
  obtain ⟨v, sub, nd, spec⟩ := selectVisits cls (fun c => c = a ∨ ¬ R c) w
  have one : ∀ c, (R c ∧ hits cls v c) ↔ c = a := by grind
  have fresh : hits cls v b := (spec b).mpr ⟨hb, Or.inr nb⟩
  have all : ∀ c, hits cls w c → grow cls R v c := by unfold grow; grind
  have next : connectedFrom cls (grow cls R v) (left ++ right) := by
    intro D includes missing
    obtain ⟨u, hu, crossing⟩ := conn D (fun c h => includes c (.inl h)) missing
    have ne : u ≠ w := by
      intro same
      obtain ⟨_, c, _, hc, _, nc⟩ := crossing
      exact nc (includes c (all c (same ▸ hc)))
    refine ⟨u, ?_, crossing⟩
    simpa [eq, ne] using hu
  have perm : ws.Perm (w::(left++right)) := by rw [eq];exact List.perm_middle
  obtain ⟨tail,tree,cap,same⟩ := reattach _ _ (fun x m => lo x (perm.mem_iff.mpr (.tail _ m))) next
  have short := sub.length_le
  have cnt := addPerm perm
  simp only [added] at cnt
  refine ⟨v::tail, ⟨nd,⟨a,one⟩,⟨b,fresh,nb⟩,tree⟩, by simp only [added];omega, ?_⟩
  intro full
  simp only [added] at full
  have vw := sub.eq_of_length (by omega)
  rw [vw]
  exact perm.trans (.cons _ (same (by omega)))
termination_by ws.length
decreasing_by simp [eq]

private theorem fromTree (ws : List (List V)) (R : K → Prop)
    (tree : attaches cls R ws) : connectedFrom cls R ws := by
  classical
  intro D contains gap
  induction ws generalizing R with
  | nil => obtain ⟨a,h⟩ := gap; exact False.elim (h (contains a (tree a)))
  | cons w ws ih =>
    obtain ⟨_,⟨a,one⟩,_,next⟩ := tree
    obtain ⟨seen,mem⟩ := (one a).mpr rfl
    by_cases all : ∀ b, hits cls w b → D b
    · obtain ⟨u,m,h⟩ := ih _ next (fun c hc => hc.elim (contains c) (all c))
      exact ⟨u,.tail _ m,h⟩
    · have ex : ∃ b, hits cls w b ∧ ¬ D b := by grind
      obtain ⟨b,h,notD⟩ := ex
      exact ⟨w,.head _,a,b,mem,h,contains a seen,notD⟩

private def size (ws : List (List V)) :=
  ((ws.filter (fun w => cycleCost w != 1)).map List.length).sum

private theorem sums {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p <;> simp_all <;> omega

private theorem sizePerm {ws zs : List (List V)} (p : ws.Perm zs) : size ws = size zs :=
  sums ((p.filter _).map List.length)

theorem noExchange (q : Config) (minQ : q.minimal) (third : Reflection.tertiary q)
    (perm : q.ws.Perm (j::rest)) (np : cycleCost j ≠ 1)
    (short : u.length + 5 = j.length) (two : 2 ≤ u.length)
    (six : line.length = 6) (pure : cycleCost line = 1)
    (pay : tour delta u + tour delta line ≤ tour delta j) :
    ¬ connectedFrom cls (hits cls q.p) (u::line::rest) := by
  intro conn
  have lo : ∀ w ∈ u::line::rest, 2 ≤ w.length := by
    simp only [List.forall_mem_cons]
    exact ⟨two,by omega,fun w m => (Micro.treeCycles q.tree w (perm.mem_iff.mpr (.tail _ m))).2⟩
  obtain ⟨zs,tree,_,same⟩ := reattach _ _ lo conn
  have old := countTree cls catalogue.univ catalogue.nodup catalogue.full _ _ q.distinct q.tree
  have new := countTree cls catalogue.univ catalogue.nodup catalogue.full _ _ q.distinct tree
  have cnt := addPerm perm
  have reordered := same (by simp only [added] at cnt ⊢;omega)
  let r : Config := ⟨q.p,zs,q.nonempty,q.distinct,tree⟩
  have up : r.cost ≤ q.cost := by
    rw [costEqTravel r,costEqTravel q]
    have p := sums (perm.map (tour delta))
    have t := sums (reordered.map (tour delta))
    simp only [Config.travel,r,tours,List.map_cons,List.sum_cons] at *
    omega
  have bound := third r (Int.le_antisymm up (minQ r).1) rfl
  change size q.ws ≤ size zs at bound
  rw [sizePerm perm,←sizePerm reordered] at bound
  by_cases h : cycleCost u = 1 <;> simp [size,np,pure,h] at bound <;> omega

def separated (parts : List (List V)) (u : List V) (a : K) :=
  ∃ D : K → Prop, (∀ c, hits cls u c → D c) ∧ ¬ D a ∧
    ∀ w ∈ parts, ¬ crosses cls D w

theorem cutExchange (q : Config) (perm : q.ws.Perm (j::rest))
    (cover : ∀ c, hits cls j c → hits cls u c ∨ hits cls line c)
    (disconn : ¬ connectedFrom cls (hits cls q.p) (u::line::rest))
    (ha : hits cls line a) : separated (q.p::rest) u a := by
  classical
  unfold connectedFrom at disconn
  obtain ⟨D,contains,gap,none⟩ :
      ∃ D : K → Prop, (∀ b, hits cls q.p b → D b) ∧ (∃ b, ¬ D b) ∧
      ∀ w ∈ u::line::rest, ¬ crosses cls D w := by
    apply Classical.byContradiction
    intro h
    apply disconn
    intro D inc miss
    apply Classical.byContradiction
    intro no
    exact h ⟨D,inc,miss,fun w m cross => no ⟨w,m,cross⟩⟩
  obtain ⟨w,mem,hw⟩ := fromTree q.ws _ q.tree D contains gap
  have notRest (v : List V) (h : v ∈ q.p::rest) : ¬ crosses cls D v := by
    rcases List.mem_cons.mp h with rfl|h
    · unfold crosses;grind
    · exact none v (.tail _ (.tail _ h))
  have wj : w = j := by
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with eq|h
    · exact eq
    · exact (notRest w (.tail _ h) hw).elim
  subst w
  obtain ⟨v,b,hv,hb,dv,nb⟩ := hw
  have i := cover v hv
  have k := cover b hb
  have un := none u (.head _)
  have ln := none line (.tail _ (.head _))
  unfold crosses at un ln
  by_cases da : D a
  · refine ⟨fun x => ¬D x,by grind,by grind,?_⟩
    intro v h ⟨x,y,hx,hy,nx,ny⟩
    exact notRest v h ⟨y,x,hy,hx,by grind,nx⟩
  · exact ⟨D,by grind,da,notRest⟩

theorem connectedParts (q : Config) (D : K → Prop) (yes : ∃ i, D i) (no : ∃ i, ¬ D i) :
    ∃ w ∈ q.p::q.ws, crosses cls D w := by
  classical
  by_cases all : ∀ i, hits cls q.p i → D i
  · obtain ⟨w,m,h⟩ := fromTree q.ws _ q.tree D all no
    exact ⟨w,.tail _ m,h⟩
  by_cases none : ∀ i, hits cls q.p i → ¬ D i
  · obtain ⟨i,hi⟩ := yes
    obtain ⟨w,m,a,b,ha,hb,na,db⟩ :=
      fromTree q.ws _ q.tree (fun b=>¬ D b) none ⟨i,fun n=>n hi⟩
    exact ⟨w,.tail _ m,b,a,hb,ha,by grind,na⟩
  · refine ⟨q.p,.head _,?_⟩
    obtain ⟨a,ha,da⟩ : ∃ a, hits cls q.p a ∧ D a := by
      apply Classical.byContradiction
      intro h
      exact none (fun i k d => h ⟨i,k,d⟩)
    obtain ⟨b,hb,nb⟩ : ∃ b, hits cls q.p b ∧ ¬ D b := by
      apply Classical.byContradiction
      intro h
      exact all (fun i k => Classical.byContradiction fun n => h ⟨i,k,n⟩)
    exact ⟨a,b,ha,hb,da,nb⟩

theorem disjointCuts (q : Config) (perm : q.ws.Perm (j::rest))
    (all : ∀ c, hits cls j c → hits cls u c ∨ hits cls v c)
    (ha : separated (q.p::rest) u a) (hb : separated (q.p::rest) v b) : a ≠ b := by
  obtain ⟨D,du,da,hd⟩ := ha
  obtain ⟨E,ev,eb,he⟩ := hb
  intro eq
  subst b
  have see := fun c h => (all c h).imp (du c) (ev c)
  have len := (Micro.treeCycles q.tree _ (perm.mem_iff.mpr (.head _))).2
  obtain ⟨x,hx⟩ : ∃ x, x ∈ j := by cases j <;> simp_all
  obtain ⟨w,m,x,y,hx,hy,seen,miss⟩ :=
    connectedParts q (fun c => D c ∨ E c) ⟨cls x,see _ (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
      ⟨a,fun h => h.elim da eb⟩
  have tail : w ∈ q.p::rest := by
    rcases List.mem_cons.mp m with rfl | m
    · exact .head _
    rcases List.mem_cons.mp (perm.mem_iff.mp m) with rfl | m
    · exact (miss (see _ hy)).elim
    · exact .tail _ m
  rcases seen with d | e
  · exact hd w tail ⟨x,y,hx,hy,d,fun h => miss (.inl h)⟩
  · exact he w tail ⟨x,y,hx,hy,e,fun h => miss (.inr h)⟩

end Seven.PositiveBridge
