import SevenPlus.BridgePrice
import SevenPlus.PairPlacement
namespace Seven.BridgePrice
open Pairs
open ShortHoles (Word tau row iter)

theorem paid_cons (p : Price) (w : Word) (ws : List Word) :
    paid p (w::ws) = p w + paid p ws := by simp [paid]

private theorem takeRow (p : Price) (test : Nat → Word → Nat → Int → Bool)
    (n f j : Nat) (w : Word) (s : Nat) (v : Int) (bound : n < f)
    (h : fresh s (row n w)) (nd : ((row n w).map cid).Nodup)
    (yes : test (j+n+1) (iter tau n w) ((row n w).foldl insert s) (v+paid p (row n w)) = true) :
    rows p test f j w s v = true := by
  induction n generalizing f j w s v with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      have no := h (cid w) (by simp [row])
      rw [rows,ite_eq_right no,Bool.or_eq_true]
      left
      simpa [iter,row,paid,Pairs.insert,Pairs.bit] using yes
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      have no := h (cid w) (by simp [row])
      have sub := fresh.split (u:=[w]) (v:=row n (tau w)) h nd
      have ok := (List.nodup_cons.mp nd).2
      rw [rows,ite_eq_right no,Bool.or_eq_true]
      right
      apply ih f (j+1) (tau w) (insert s w) (v+p w) (by omega) sub.2 ok
      simpa [row,iter,paid_cons,Int.add_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using yes

theorem earned_cons (p : Price) (U : Int) (r : Token) (rs : Seq) :
    earned p U (r::rs) = paid p (row (r.2-1) r.1)-U+earned p U rs := by
  simp only [earned,hits,List.flatMap_cons,paid,List.map_append,List.sum_append,
    List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

def limited (p : Price) (U M : Int) (rs : Seq) :=
  ∀ a b, rs=a++b → earned p U b ≤ M

theorem scan_sound (q : Request) (rs : Seq) (s fuel : Nat) (v d low n : Int)
    (ne : rs ≠ []) (route : links q.goal rs) (nd : ((hits rs).map cid).Nodup)
    (free : fresh s (hits rs)) (range : envelope rs q.bot d)
    (ends : d+drift rs ≤ q.top ∧ d+drift rs ≤ low)
    (len : rs.length ≤ fuel) (size : q.minSize ≤ n+rs.length+d+drift rs)
    (budget : q.need ≤ v + earned q.price q.unit rs)
    (cap : limited q.price q.unit q.cap rs) :
    scan q fuel (first rs) s v d low n = true := by
  induction rs generalizing fuel s v d low n with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨lo,hi,go,rest⟩ := route
    let w := row (r.2-1) r.1
    let u := w.foldl insert s
    have e : hits (r::rs) = w++hits rs := List.flatMap_cons
    rw [e] at nd free
    have tf := fresh.split free nd
    rw [List.map_append,List.nodup_append] at nd
    simp only [List.length_cons] at len size
    cases fuel with
    | zero => omega
    | succ fuel =>
      let z := d+4*(r.2:Int)-21
      let val := v-q.unit+paid q.price w
      have nxt := range [r] rs rfl
      simp only [drift_cons,drift_nil] at nxt
      rw [drift_cons] at ends size
      rw [earned_cons] at budget
      have enough : q.need ≤ val + earned q.price q.unit rs := by unfold val w; omega
      have rem := cap [r] rs rfl
      rw [scan]
      apply takeRow _ _ (r.2-1) 6 0 r.1 s (v-q.unit) (by omega) tf.1 nd.1
      rw [show 0+(r.2-1)+1=r.2 by omega]
      change (decide (q.bot ≤ z ∧ z ≤ 0 ∧ q.need ≤ val+q.cap) &&
        (moves (endpoint r)).any (fun x =>
          decide (x=q.goal ∧ z ≤ q.top ∧ z ≤ low ∧ q.need ≤ val ∧ q.minSize ≤ n+1+z) ||
          scan q fuel x u val z (min z low) (n+1))) = true
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.or_eq_true]
      refine ⟨by unfold z;omega,entry rs q.goal,go,?_⟩
      by_cases lastRow : rs=[]
      · subst rs
        apply Or.inl
        simp only [drift_nil,List.length_nil] at ends size
        simp [earned,hits,paid] at enough
        exact ⟨rfl,by unfold z;omega,by unfold z;omega,enough,by unfold z;omega⟩
      · apply Or.inr
        have ee : entry rs q.goal = first rs := by cases rs <;> simp_all [entry,first]
        rw [ee]
        refine ih u fuel val z (min z low) (n+1) lastRow rest nd.2.1 tf.2 ?_
          (by unfold z;omega) (by omega) (by unfold z;omega) enough ?_
        · intro p t eq
          have h := range (r::p) t (by simp [eq])
          rw [drift_cons,drift_cons] at h
          unfold z;omega
        · exact fun a b eq => cap (r::a) b (by simp [eq])

theorem rejection (p : Price) (U M total : Int) (k : Nat) (a m b : Seq)
    (path : Path a m b) (len : a.length + m.length + b.length ≤ 136)
    (bot : (if k=1 then 24 else 22) ≤ drift a + drift m + drift b)
    (size : (if k=1 then 160 else 0) ≤ drift a + drift m + drift b +
      (a.length + m.length + b.length : Nat))
    (cap : limited p U M m) (ok : reject p U M total a b k = true) :
    earned p U m < (request p U M total a b k).need := by
  let q := request p U M total a b k
  apply Classical.byContradiction
  intro ge
  have enough : q.need ≤ earned p U m := by dsimp only [q]; omega
  have start := cap [] m rfl
  have peak := path.last
  have pass : ¬(decide (q.top < q.bot) || decide (M < q.need)) = true := by
    have under : q.bot ≤ q.top := by dsimp only [q,request];omega
    simp [show ¬ q.top < q.bot by omega,show ¬ M < q.need by omega]
  change (if decide (q.top < q.bot) || decide (M < q.need) then true else
    !(moves (stop a)).any (fun w => scan q (136-(a.length+b.length))
      w (mask (hits (a++b))) 0 0 0 0)) = true at ok
  rw [ite_eq_right pass] at ok
  have fresh : Pairs.fresh (mask (hits (a++b))) (hits m) :=
    fun i hi h => path.disjoint _ ((maskAt ..).mp h) _ hi rfl
  have range : envelope m q.bot 0 := by
    intro l r eq
    have := path.range l r eq
    dsimp only [q,request]; omega
  have h := scan_sound q m _ (136-(a.length+b.length)) 0 0 0 0 path.nonempty path.steps
    path.simple fresh range (by
      have := range m [] (by simp)
      dsimp only [q,request]; omega) (by omega)
      (by dsimp only [q,request]; omega) (by simpa [q,request] using enough) cap
  have yes : (moves (stop a)).any (fun w =>
      scan q (136-(a.length+b.length)) w (mask (hits (a++b))) 0 0 0 0) = true :=
    List.any_eq_true.mpr ⟨_,path.incoming,h⟩
  rw [yes] at ok
  contradiction

end Seven.BridgePrice
