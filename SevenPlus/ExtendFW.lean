import SevenPlus.ExtendF
import SevenPlus.FrontTrace
import SevenPlus.EndWalk
namespace Seven.ExtendFront
open EndCost

theorem run_ok {d : EndNames.Code} {xs : List Step} (ord : xs.Pairwise (fun x y=>desc x y=true)) (mem : r ∈ xs)
    (allowed : r.cost=2 → 26<D) (ok : Front.good (n+r.cost) (f+r.five) (D+r.drift)=true)
    (free : u &&& r.mask = 0) (gt : d.x < s+r.top)
    (check : ExtendFront.runSteps d go u s D n f xs=true) :
    go r.next (u ||| r.mask) (s+r.cash) (D+r.drift) (n+r.cost) (f+r.five)=true := by
  induction xs with
  | nil => simp at mem
  | cons z xs ih =>
    rw [List.pairwise_cons] at ord
    rcases List.mem_cons.mp mem with rfl|a
    · have gate : (r.cost==2 && D ≤ 26)=false := by
        by_cases e : r.cost=2
        · have := allowed e; simp [show ¬D≤26 by omega]
        · simp [e]
      rw [ExtendFront.runSteps,ite_eq_right (by omega)] at check
      simpa [gate,ok,free] using (Bool.and_eq_true_iff.mp check).1
    · have le := ord.1 r a
      simp only [desc,decide_eq_true_eq] at le
      rw [ExtendFront.runSteps,ite_eq_right (by omega)] at check
      exact ih ord.2 a (Bool.and_eq_true_iff.mp check).2

theorem checked {d : EndNames.Code} {N F : Nat} (g : Graph) (check : generic g=true)
    (strict : d.cost<N) (lo : 31≤N) (hi : N+F≤137) (score : 38+(F:Int)≤S)
    (way : route g v u xs) (w : within g.fixed u) (lim : xs.length ≤ 137)
    (l : Front.live N F S n f D xs) (size : xs.length ≤ fuel)
    (gt : d.x < s+money g xs)
    (ok : ExtendFront.walk d (menus g (ceilings g k).read) fuel v u s D n f=true) :
    s+money g xs ≤ target d N S := by
  induction xs generalizing v u s D n f fuel with
  | nil =>
    obtain ⟨e,eq,y⟩ := l
    have st : ExtendFront.stop d n f s D=true := by
      cases fuel with
      | zero => exact ok
      | succ fuel => exact (Bool.and_eq_true_iff.mp ok).1
    rw [e,eq,y,ExtendFront.stop,decide_eq_true_eq] at st
    rw [money,Int.add_zero];omega
  | cons a xs ih =>
    obtain ⟨b,r⟩ := a
    simp only [List.length_cons] at size lim
    cases fuel with
    | zero => omega
    | succ fuel =>
      let h := (ceilings g k).read
      let z := step g h b r
      have bound : money g ((b,r)::xs) ≤ z.top := top_bound check (by omega) w way k
      have next := ExtendFront.run_ok (ordered_menu g h v) (mem_menu way.1)
        (show z.cost=2 → 26<D from fun e => l.1 (by cases b <;> simp_all [z,step]))
        l.2.1 way.2.2.1 (show d.x < s+z.top by omega) (Bool.and_eq_true_iff.mp ok).2
      change ExtendFront.walk d _ fuel _ _ (s+(r.value-toll g b)) _ _ _ =true at next
      rw [money] at gt ⊢
      have h := ih way.2.2.2 (w.more _) (by omega) l.2.2 (by omega) (by omega) next
      omega
open EndNames Prefix Reflection
theorem valid_ok (d : Code) (v : ExtendFront.valid d=true) (h : Front.Context (a++f)) (ne : a≠[])
    (named : a.map (token Fin.val)=d.label) (cost : units a=d.cost)
    (strict : d.cost < units (a++f)) (pts : score a=d.ceiling+d.offset) :
    Front.payment d a f ≤ d.x + if endGain (a++f) ≤ 33 then (d.c.score:Int) else 0 := by
  obtain ⟨gen,ok⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨xs,len,pay,way,loc⟩ := Front.routeStart d h ne named cost pts
  rw [←pay]
  by_cases low : money (Front.graph d) xs ≤ d.x
  · split <;> omega
  · have gt : d.x < 0+money (Front.graph d) xs := by omega
    have be := ExtendFront.checked _ gen strict h.long h.total h.high way (fun _ y=>y) len loc len gt ok
    have eq : (score (a++f)+(units (a++f):Int) ≤ 165) ↔ endGain (a++f) ≤ 33 := by
      unfold score endGain;omega
    simpa only [Int.zero_add,target,eq] using be
end Seven.ExtendFront
