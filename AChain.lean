import AEntry
namespace Seven.ALane
open Turbo ARoute

def links (t : Book) (go : Step) (s : UInt32) (u : Board) : List Op → Board
 | [] => u
 | o::xs =>
    if o.width=0 then links t go s u xs else
    let z := choose o.width t go o.mark s u o.idx
    if z[1024] then z else links t go s z xs

theorem plan_eq (h : proper xs=true) :
    scan t go s r u xs= links t go s u (recipe xs r) := by
  cases xs <;> simp only [proper,Bool.false_eq_true] at h
  all_goals cases r <;>
    simp only [scan,recipe.eq_def,links,advance,choose,Nat.reduceEqDiff,reduceCtorEq,
      or_self,or_true,true_or,↓reduceIte,ite_self]

def payment (t : Book) (slow : Go) (s : UInt32) (u : Board) (xs : List Op) :=
  ∀ o∈xs,pledged t slow s u o

theorem receipt (pr : Prepared t go slow s) (perm : ∀ o∈xs,permission t u o)
    (yes : ok (links t go s u xs)) :
    links t go s u xs=u ∧ payment t slow s u xs := by
  induction xs with
  | nil => simp [links,payment]
  | cons o xs ih =>
    have p := perm o (.head _)
    have all : ∀ j∈xs,permission t u j := fun j h=>perm j (.tail _ h)
    let z := choose o.width t go o.mark s u o.idx
    have out : links t go s u (o::xs) =
        if o.width=0 then links t go s u xs else if z[1024] then z else links t go s z xs := rfl
    by_cases zero : o.width=0
    · rw [out,ite_eq_left zero] at yes ⊢
      obtain ⟨eq,more⟩ := ih all yes
      have h : ok z := by
        rw [eq] at yes
        simpa [z,choose,zero] using yes
      have prev := (cover pr p h).2
      exact ⟨eq, List.forall_mem_cons.mpr ⟨prev,more⟩⟩
    rw [out,ite_eq_right zero] at yes ⊢
    have h : z[1024]=false := by
      cases e : z[1024]
      · rfl
      · simp [ok,e] at yes
    obtain ⟨eq,prev⟩ := cover pr p h
    change z=u at eq
    simp only [h,Bool.false_eq_true,↓reduceIte] at yes ⊢
    rw [eq] at yes ⊢
    obtain ⟨back,more⟩ := ih all yes
    exact ⟨back,List.forall_mem_cons.mpr ⟨prev,more⟩⟩

theorem normal_pair (yes : ok u)
    (pay : payment t slow s u (recipe (.use1 a b) r)) :
    Turbo.scan t slow s u (.use1 a b)=u := by
  simp only [payment,recipe.eq_def,List.forall_mem_cons,pledged] at pay
  have x : Turbo.probe6 t slow s u a = u := pay.1 6 (by decide) (by decide) (by decide)
  have y : Turbo.probe4 t slow s u b = u := pay.2.1 4 (by decide) (by decide) (by decide)
  simp only [Turbo.scan,x,y,show u[1024]=false from yes,Bool.false_eq_true,↓reduceIte]

theorem fivefold (p : Bool) (q : Board → Bool) (f0 f1 f2 f3 f4 g3 : Board → Board)
    (o : u[1024]=false) (n0 : f0 u=u) (n1 : f1 u=u) (n2 : f2 u=u)
    (n3 : f3 u=u) (n4 : f4 u=u) (m3 : g3 u=u) :
    (if p then
      let u := f2 u
      if u[1024] then u else
      let u := if q u then g3 u else f3 u
      if u[1024] then u else
      f4 u
    else
    let u := f0 u
    if u[1024] then u else
    let u := f1 u
    if u[1024] then u else
    let u := f2 u
    if u[1024] then u else
    let u := f3 u
    if u[1024] then u else
    f4 u)=u := by
  simp only [n0,n1,n2,n3,n4,m3,o,Bool.false_eq_true,↓reduceIte,ite_self]
theorem pass5 (yes : ok u)
  (n0 : Turbo.probe4 t slow s u a=u)
  (n1 : Turbo.probe5 t slow s u b=u)
  (n2 : Turbo.probe6 t slow s u c=u)
  (n3 : Turbo.probe6 t slow s u d=u)
  (m3 : Turbo.probe4 t slow s u d=u)
  (n4 : Turbo.probe4 t slow s u e=u)
    : Turbo.scan t slow s u (.use0 x y z a b c d e)=u := by
  rw [Turbo.scan]
  exact fivefold (u[x.index.val] && u[y.index.val]) (fun v=>v[z.index.val])
   (fun v=>Turbo.probe4 t slow s v a) (fun v=>Turbo.probe5 t slow s v b)
   (fun v=>Turbo.probe6 t slow s v c) (fun v=>Turbo.probe6 t slow s v d)
   (fun v=>Turbo.probe4 t slow s v e) (fun v=>Turbo.probe4 t slow s v d)
   yes n0 n1 n2 n3 n4 m3

theorem take4 (p : pledged t slow s u o) (h : 4≤o.full) :
    Turbo.probe4 t slow s u o.idx=u := by
  have eq := p 4 (by decide) (by decide) h
  simpa only [Turbo.probe,Nat.reduceEqDiff,↓reduceIte] using eq
theorem take5 (p : pledged t slow s u o) (h : 5≤o.full) :
    Turbo.probe5 t slow s u o.idx=u := by
  have eq := p 5 (by decide) (by decide) h
  simpa only [Turbo.probe,Nat.reduceEqDiff,↓reduceIte] using eq
theorem take6 (p : pledged t slow s u o) (h : 6≤o.full) :
    Turbo.probe6 t slow s u o.idx=u := by
  have eq := p 6 (by decide) (by decide) h
  simpa only [Turbo.probe,Nat.reduceEqDiff,↓reduceIte] using eq
theorem normal_five (yes : ok u)
    (pay : payment t slow s u (recipe (.use0 x y z a b c d e) r)) :
    Turbo.scan t slow s u (.use0 x y z a b c d e)=u := by
  simp only [payment,recipe.eq_def,List.forall_mem_cons] at pay
  have n0 := take4 pay.1 (by exact Nat.le_refl 4)
  have n1 := take5 pay.2.1 (by exact Nat.le_refl 5)
  have n2 := take6 pay.2.2.1 (by exact Nat.le_refl 6)
  have n3 := take6 pay.2.2.2.1 (by exact Nat.le_refl 6)
  have n4 := take4 pay.2.2.2.1 (show 4≤6 by decide)
  have n5 := take4 pay.2.2.2.2.1 (by exact Nat.le_refl 4)
  exact pass5 (t:=t) (slow:=slow) (s:=s) (x:=x) (y:=y) (z:=z) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) yes n0 n1 n2 n3 n4 n5
theorem local_ok (pr : Prepared t go slow s) (ad : admitted t u xs r) :
    agrees u (scan t go s r u xs) (Turbo.scan t slow s u xs) := by
  intro test
  have eq := plan_eq (t:=t) (go:=go) (s:=s) (r:=r) (u:=u) ad.1
  rw [eq] at test ⊢
  obtain ⟨back,all⟩ := receipt pr ad.2 test
  rw [back] at test
  refine ⟨back,?_⟩
  have h := ad.1
  cases xs <;> simp only [proper,Bool.false_eq_true] at h
  · exact normal_five test all
  · exact normal_pair test all

end Seven.ALane
