import PathBellMove
namespace Seven.Bell
open Sprint WholeGate Slab LongScan SwiftArms
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem takeAll (a : Rule) (go : Nat → Check) (xs : List Move)
    (acts : ∀ t ∈ xs, a.need ≤ s+t.top → a.allow (x+t.drift)=true → u &&& t.mask=0 →
      go t.last (u ||| t.mask) (s+t.pay) (x+t.drift) (n+1) (min y (x+t.drift))=true) :
    choose a go u s x n y xs = true := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [choose]
    split
    · rfl
    next high =>
      have tail := ih (fun k m => acts k (.tail _ m))
      rw [tail,Bool.and_true]
      by_cases allow : a.allow (x+t.drift)=true
      · by_cases dis : u &&& t.mask = 0
        · exact Bool.or_eq_true_iff.mpr (.inr (acts _ (.head _) (by omega) allow dis))
        · simp [dis]
      · simp [allow]

theorem parts {r : Move} (hit : r ∈ (menus t m h).read v) :
    ∃ j<5, ∃ i, 0<i ∧ i≤6 ∧
      let w := t.next v j
      fresh m (t.get w i)=true ∧ r = move t h (out t h) w i (t.get w i) := by
  simp only [menus,cache_eq,List.mem_mergeSort,List.mem_flatMap,List.mem_range] at hit
  obtain ⟨j,hj,hit⟩ := hit
  simp only [listing,List.mem_filterMap,List.mem_reverse,List.mem_range] at hit
  obtain ⟨k,hk,hit⟩ := hit
  split at hit
  next fr => exact ⟨j,hj,k+1,by omega,by omega,fr,(Option.some.inj hit).symm⟩
  next => cases hit

theorem rawParts (c : Code) (v i : Nat) :
    ((table c false).get v i).mask = (raw v i).mask ∧
    ((table c false).get v i).last = (raw v i).last := by
  unfold raw
  rw [Quick.klass_eq]
  exact ⟨rfl,rfl⟩

theorem winning (c : Code) (f : Engine) (fu : f.u=c.unit) (fp : f.fees=tolls c)
    (good : Good f c.cap)
    (rel : ∀ u s x n, contains c.mask u → (x < f.base ∨ f.stop (pack u) s x n 0 = true) →
      st u s x n 0 = true)
    (h : ∀ w, hf w ≤ (c.cap:Int)) (d : len ≤ 136-n)
    (cv : contains c.mask u)
    (start : s < f.need ∨ x < f.base ∨ f.stop (pack u) s x n 0=true)
    (next : 136 ≤ n ∨ Ready f v u (f.need-s) x n) :
    LongScan.search ⟨table c false,hf,f.need,false,0⟩ (menus (table c false) c.mask hf)
      st len v u s x n 0 = true := by
  have now : (s < f.need || st u s x n 0) = true :=
    Bool.or_eq_true_iff.mpr (start.imp decide_eq_true (rel _ _ _ _ cv))
  induction len generalizing v u s x n with
  | zero => exact now
  | succ k ih =>
    rw [LongScan.search]
    refine Bool.and_eq_true_iff.mpr ⟨now,takeAll _ _ _ ?_⟩
    intro t hit high allow fresh
    obtain ⟨j,hj,i,pos,small,_,hv⟩ := parts hit
    let w := Index.next v j
    let row := (table c false).get w i
    change t = move (table c false) hf (out (table c false) hf) w i row at hv
    have top : t.top ≤ hf w := by rw [hv]; unfold move;dsimp only;omega
    have drift : t.drift = 4*(i:Int)-21 := by rw [hv];rfl
    have mark : t.mask = (raw w i).mask := by rw [hv];exact (rawParts c w i).1
    have last : t.last = (raw w i).last := by rw [hv];exact (rawParts c w i).2
    change decide (0 < x+t.drift)=true at allow
    have rise := of_decide_eq_true allow
    have pay : t.pay = (row.pay:Int)-c.unit := by rw [hv];rfl
    have dis : u &&& (raw w i).mask=0 := mark ▸ fresh
    obtain ⟨kk,hk,seen,limit⟩ := next.resolve_left (by omega) j hj
    change Seen f (key w kk) _ _ _ _ at seen
    have le := limit i small dis
    have sz : key w i < 35280 := by have h := seen.1; unfold key at *;omega
    have fee : value f.fees (key w i) = t.pay := by rw [fp,tollAt c i pos small sz (cv _ dis),pay]
    change f.need ≤ s+t.top at high
    have := h w
    have val := select good seen pos le hk (by omega) (by omega) dis (by rw [fu,fee,pay];omega)
    rw [fee,←mark,←drift,show f.need-s-t.pay=f.need-(s+t.pay) by omega] at val
    have cv' := cv.more t.mask
    obtain ⟨stop,kids⟩ := val
    have begin : s+t.pay < f.need ∨ x+t.drift < f.base ∨
        f.stop (pack (u ||| t.mask)) (s+t.pay) (x+t.drift) (n+1) 0=true := by
      rcases stop with (lo|low)|yes
      · exact .inr (.inl lo)
      · exact .inl (by omega)
      · rw [show f.need-(f.need-(s+t.pay))=s+t.pay by omega] at yes
        exact .inr (.inr yes)
    have progress : 136 ≤ n+1 ∨ Ready f t.last (u ||| t.mask) (f.need-(s+t.pay)) (x+t.drift) (n+1) := by
      rw [last]
      refine kids.imp_right (onward ?_)
      rw [←mark,Nat.or_comm]
      exact contains.more (fun _ e=>e) u
    rw [show min 0 (x+t.drift)=0 by omega]
    exact ih (by omega) cv' begin progress
      (Bool.or_eq_true_iff.mpr (begin.imp decide_eq_true (rel _ _ _ _ cv')))
end Seven.Bell
