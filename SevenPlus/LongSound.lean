import SevenPlus.LongRange
import SevenPlus.LongMenuProof
namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem backChecked (ready : Lead.Ready rec b a e) (v : Case k z l f b (a++e))
    (m : c.mask=rec.mask) (prices : Prices (price c.p) (states a) c.unit c.cap)
    (cv : covered U c.mask (ids false e))
    (A : Rule) (teq : A.t=table c true) (heq : A.high=ceiling A.t c.mask steps)
    (accept : allowed A.allow 0 (back b))
    (fuel : b.length ≤ depth) (gt : A.need ≤ s+cash c false b)
    (chk : scan A stop depth (Index.reverse 0) U s 0 n 0=true) :
    ∃ B Y, lower 0 0 Y (back b) ∧ stop B (s+cash c false b) (Ends.D b) (n+b.length) Y=true := by
  have vv := v.cuts.right ▸ v.valid
  have vb := vv.parts.1
  obtain ⟨p,hp,eq⟩ := (ends ready vv).2
  obtain ⟨_,fr,ext⟩ := separation c ready m vv
  have nd : (ids true (back b)).Nodup := by
    rw [idsB vb.sizes]; exact (List.reverse_perm _).nodup_iff.mpr (idsND vb)
  have af := ext _ (show covered c.mask c.mask (ids false e) from fun _ h=>.inl h)
  have cap := backwardCap c prices (fix_of_ready c ready m) vb fr
  obtain ⟨B,Y,_,low,path⟩ := makePath c true _ hp nd (ext U cv) af accept cap 0
  rw [eq,back_length,cashB c vb.sizes,Ends.D_back,Int.zero_add,←teq] at path
  exact ⟨B,Y,low,path.checked (teq ▸ payMono c true) heq fuel gt chk⟩

def rightRule (c : WholeGate.Code) (k : Nat) (best : Int) (steps : Nat) : Rule :=
  ⟨table c false,ceiling (table c false) c.mask steps,target c k-best,false,0⟩

theorem frontChecked (ready : Lead.Ready rec b a e) (v : Case k z l f b (a++e))
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (prices : Prices (price c.p) (states a) c.unit c.cap)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (paid : target c k ≤ cash c false b + cash c false e)
    (maxB : rec.mode=1 → cash c false b ≤ best)
    (chk : test c (task rec H) best (table c true) (table c false) hb
      (ceiling (table c false) c.mask steps) (menus (table c false) c.mask
        (ceiling (table c false) c.mask steps)) k=true) :
    ∃ U Y, covered U c.mask (ids false e) ∧
      rightStop c (task rec H) k (leftRule (table c true) hb (task rec H) k (target c k))
        U (cash c false e) (rec.drift+Ends.D e) (c.rows+e.length) Y=true := by
  unfold test at chk
  by_cases md : rec.mode=1
  · simp only [show (task rec H).mode=1 from md,↓reduceIte] at chk
    have vv := v.cuts.right ▸ v.valid
    have ve := vv.parts.2.parts.2
    obtain ⟨p,hp,eq⟩ := (ends ready vv).1
    obtain ⟨fe,_,_⟩ := separation c ready m vv
    let A := rightRule c k best steps
    have ac : allowed A.allow rec.drift e := by
      intro l r eq ne
      exact decide_eq_true ((signs ready v high).1 l r eq ne)
    obtain ⟨U,Y,seen,_,path⟩ := makePath c false _ hp (idsND ve) fe fe ac
      (forwardCap c prices (fix_of_ready c ready m) ve fe) 0
    rw [eq] at path
    have hi := v.hi
    rw [v.cuts.right,List.length_append,List.length_append,ready.rows,←len] at hi
    have bound := maxB md
    have fuel : e.length ≤ 136-c.rows := by omega
    have payment : A.need ≤ 0+cash c false e := by change target c k-best ≤ _;omega
    have ok := Path.searched (a:=A) (k:=steps) path fuel payment chk
    rw [Int.zero_add] at ok
    exact ⟨U,Y,seen,ok⟩
  · have em : e=[] := by rcases ready.scope with a|a; contradiction;exact a.1
    refine ⟨c.mask,0,fun _ h => .inl h,?_⟩
    simpa [task,md,em,cash,Ends.D,states] using chk
end Seven.LongScan
