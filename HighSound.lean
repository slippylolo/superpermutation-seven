import CycleNumeric
import HighWalk
import SevenPlus.LeadRows
namespace Seven.PositiveBridge.High
open Prefix ClassTree

def journey (num den : Nat) : Path → Nat → Bool → Nat → Nat → Prop
  | [],v,b,n,m => v=0 ∧ b=true ∧ 21 ≤ n ∧ 5*n+7 ≤ m
  | (x,k)::xs,v,b,n,m =>
    x=v ∧ 1 ≤ k ∧ k ≤ 6 ∧ (k=6 → b=true) ∧ num*(n+1) ≤ den*(m+k) ∧
    ∃ j, j<5 ∧ let w := (plain.get v k).last
              (k=6 → lock w j = true) ∧
              journey num den xs (Index.next w j) (lock w j) (n+1) (m+k)

theorem sound (walked : walk plain num den offer fuel v b used n m pre = true)
    (path : journey num den xs v b n m) (cap : xs.length ≤ fuel)
    (nd : xs.Pairwise (fun r t => claim r &&& claim t = 0))
    (avoid : ∀ t ∈ xs, used &&& claim t = 0) : offer (pre.reverse++xs) = true := by
  induction xs generalizing fuel v b used n m pre with
  | nil =>
    have paid : stop offer v b n m pre = true := by
      cases fuel with
      | zero => exact walked
      | succ _ => exact (Bool.and_eq_true_iff.mp walked).1
    simpa [stop,path.1,path.2.1,path.2.2.1,path.2.2.2] using paid
  | cons x xs ih =>
    obtain ⟨x,k⟩ := x
    obtain ⟨e,lo,hi,enter,mean,j,hj,leave,tail⟩ := path
    subst x
    cases fuel with
    | zero => simp at cap
    | succ fuel =>
      have cut := List.all_eq_true.mp (Bool.and_eq_true_iff.mp walked).2
        (k-1) (List.mem_range.mpr (by omega))
      rw [show k-1+1=k by omega] at cut
      have a : ¬ ((k=6 ∧ !b) ∨ num*(n+1)>den*(m+k)) := by grind
      have d : used &&& reserved plain v k = 0 := avoid _ (.head _)
      simp only [process,ite_eq_right a,d,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at cut
      have next := Fast.all5_ok cut j hj
      have ok : ¬(k=6 ∧ !lock (plain.get v k).last j) := by grind
      simp only [ite_eq_right ok] at next
      have pair := List.pairwise_cons.mp nd
      have clear : ∀ t ∈ xs, (used ||| reserved plain v k) &&& claim t = 0 := by
        intro t mem
        change (used ||| claim (v,k)) &&& claim t = 0
        rw [Nat.and_or_distrib_right,avoid _ (.tail _ mem),pair.1 _ mem]
        rfl
      have done := ih next tail (by simpa using cap) pair.2 clear
      simpa [List.append_assoc] using done

def Tall (num den : Nat) (rs : List Row) :=
  ∀ a b, rs = a++b → num*a.length ≤ den*(states a).length

abbrev pathOf (p : Rename.Perm) (xs : List Row) := Lead.ids (xs.map (Rename.row p))

private theorem lift (c : Chosen q j rest) (rot : Closed j (r::rs))
    (full : r.2=6) (z : Index.vId (Rename.state p r.1)=0)
    (slope : Tall num den (r::rs)) (lo : 21 ≤ (r::rs).length)
    (g : 5*(r::rs).length+7 ≤ (states (r::rs)).length)
    (pre xs : List Row) (eq : r::rs=pre++xs) (h : Micro.Route x xs r.1)
    (f : (xs.headD r).2=6 → b=true) :
    journey num den (pathOf p xs) (Index.vId (Rename.state p x)) b pre.length (states pre).length := by
  induction xs generalizing pre x b with
  | nil =>
    change x=r.1 at h
    simp at eq
    subst pre
    exact ⟨by simp [h,z],f full,lo,g⟩
  | cons t ts ih =>
    obtain ⟨e,sz,y,d,diff,h⟩ := h
    subst x
    let next := ts.headD r
    have step : y=next.1 := by
      cases ts with
      | nil => exact h
      | cons _ _ => exact h.1
    have cyc : Closed j (t::(ts++pre)) := by
      rw [eq] at rot
      exact rot.flip
    have edge : legal t next := by
      cases ts with
      | cons _ _ => exact (c.neighbors cyc).2
      | nil =>
        cases pre with
        | nil => simp at eq;grind
        | cons a us =>
          have same : r=a := (List.cons.inj eq).1
          subst a
          exact (c.neighbors cyc).2
    let v := Rename.state p t.1
    let w := Rename.state p (last t)
    let u := Rename.state p y
    obtain ⟨i,small,link⟩ := Index.next_eq w u (by
      simp only [w,u,Rename.cls_map]
      exact fun eq=>diff (Rename.cell_inj p eq)) (by simp [w,u,d])
    have allowed (use : t.2=6 ∨ next.2=6) : lock (Index.vId w) i = true := by
      rw [lock,Sole.read_eq,latch,link]
      apply touch_rename
      rw [step]
      exact legal_touch edge (by simpa [seam,step] using d) use
    have rear : (plain.get (Index.vId v) t.2).last = Index.vId w := by
      have a := (Dense.rowInfoF 0 0 (fun _=>1) (Rename.row p t) sz).2.2.1
      change (plain.get (Index.vId v) t.2).last = Index.vId (last (Rename.row p t)) at a
      simpa [w,last,Rename.row,←Rename.rotate_map] using a
    have eq' : r::rs=(pre++[t])++ts := by simp [eq]
    have rise := slope _ _ eq'
    have m : (states (pre++[t])).length=(states pre).length+t.2 := by simp [states,visits]
    have n : (pre++[t]).length=pre.length+1 := by simp
    rw [n,m] at rise
    have tail := ih (pre++[t]) eq' h (fun g=>allowed (.inr g))
    change journey _ _ ((Index.vId v,t.2)::pathOf p ts) (Index.vId v) b _ _
    refine ⟨rfl,sz.1,sz.2,f,rise,i,small,?_⟩
    simp only [rear,link]
    rw [n,m] at tail
    exact ⟨fun g=>allowed (.inl g),tail⟩
theorem fromMean (num den : Nat) (o : Opening j rs y) (lo : 0 < rs.length)
    (g : num*rs.length ≤ den*j.length) : Tall num den rs := by
  intro a b eq
  have k := o.mean a b eq
  have ge : (num:Int)*rs.length ≤ (den:Int)*j.length := by
    rw [←Int.natCast_mul,←Int.natCast_mul];omega
  have h := Int.mul_le_mul_of_nonneg_right ge (show 0 ≤ (a.length:Int) by omega)
  have l := Int.mul_le_mul_of_nonneg_left k (show 0 ≤ (den:Int) by omega)
  have ok : (num:Int)*a.length ≤ (den:Int)*(states a).length := by
    apply Int.le_of_mul_le_mul_left (a:=(rs.length:Int)) _ (by omega)
    grind
  rw [←Int.natCast_mul,←Int.natCast_mul] at ok
  omega

theorem ground (num den : Nat) (above : 5*den < num) (o : Opening j rs y) (c : Chosen q j rest)
    (lo : 21 ≤ rs.length) (g : 5*rs.length+7 ≤ j.length)
    (high : num*rs.length ≤ den*j.length) :
    journey num den (pathOf (Rename.normalize y) rs) 0 true 0 0 ∧
    (pathOf (Rename.normalize y) rs).Pairwise (fun a b=>claim a &&& claim b=0) := by
  cases rs with
  | nil => simp at lo
  | cons r rs =>
    have slope := fromMean num den o (by omega) high
    have first := slope [r] rs rfl
    have size := o.route.2.1
    have full : r.2=6 := by
      simp [states,visits] at first
      unfold sized at size
      by_cases e : r.2 ≤ 5
      · have := Nat.mul_le_mul_left den e
        omega
      · omega
    have eq : y = r.1 := o.route.1
    subst y
    let p := Rename.normalize r.1
    have z : Index.vId (Rename.state p r.1) = 0 := Index.vId_zero _ (Rename.normalized _)
    have h : Closed j (r::rs) := ⟨o.turn,_,o.route⟩
    have path := lift c h full z slope lo (by rw [o.mass];exact g) [] _ rfl o.route (b:=true) (fun _=>rfl)
    rw [z] at path
    have mem : j ∈ q.ws := c.perm.mem_iff.mpr (.head _)
    obtain ⟨law,disj⟩ := h.rules c.mn c.third mem c.np c.long
    have sizes : Dense.Sizes (r::rs) := by
      intro a m
      obtain ⟨l,u,x⟩ := List.append_of_mem m
      have cl := o.route
      rw [x] at cl
      obtain ⟨_,_,t⟩ := (Micro.route_append _ _ _ _).mp cl
      exact t.2.1
    have nd : (pathOf p (r::rs)).Pairwise (fun a b=>claim a &&& claim b=0) := by
      simp only [pathOf,Lead.ids,List.pairwise_map]
      apply disj.imp_of_mem
      intro a b ha hb hab
      exact apart_claim (r:=Rename.row p a) (t:=Rename.row p b) (sizes a ha) (sizes b hb) (apart_rename p hab)
    exact ⟨path,nd⟩

theorem foundBy (num den depth : Nat) (above : 5*den < num) (o : Opening j rs y) (c : Chosen q j rest)
    (lo : 21 ≤ rs.length) (hi : rs.length ≤ depth) (g : 5*rs.length+7 ≤ j.length)
    (high : num*rs.length ≤ den*j.length)
    (check : walk (Sole.stored plain) num den offer depth 0 true 0 0 0 []) :
    offer (pathOf (Rename.normalize y) rs) = true := by
    obtain ⟨path,nd⟩ := ground num den above o c lo g high
    rw [Sole.stored_eq] at check
    exact sound check path (by simpa [pathOf,Lead.ids] using hi) nd (by simp)

theorem found (o : Opening j rs y) (c : Chosen q j rest)
    (lo : 21 ≤ rs.length) (hi : rs.length ≤ 135) (g : 5*rs.length+7 ≤ j.length)
    (high : 43*rs.length ≤ 8*j.length) (check : covered 43 8 offer) :
    offer (pathOf (Rename.normalize y) rs) = true :=
  foundBy 43 8 135 (by decide) o c lo hi g high check

end Seven.PositiveBridge.High
