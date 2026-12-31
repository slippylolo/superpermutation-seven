import OrbitRush
import OrbitBudget
import SevenPlus.SlabProof
namespace Seven.PositiveBridge.High.Orbit
open Slab Fast

theorem card_eq (r : Row) : bits r=pack (shadow r) := by
  unfold bits cards
  rw [Sole.read_eq]
  rfl

theorem queue (b : Bool) (v k : Nat) :
    Sole.read (if b then south else north) (small b) v k=small b v k := by
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,north,south,Sole.read_eq]

theorem merged (b : Bool) (v j : Nat) : coalesce b v j=group b v j := by
  let i:=if j=6 then 1 else 0
  let x:=if b || j==6 then v else ((Sole.stored plain).get v j).last
  change (if neighbors b v j == neighbors b x (width i) then
    Sole.read (if b then south else north) (small b) x i else group b v j)=_
  split
  · rename_i ok
    rw [queue]
    simp only [small,group,beq_iff_eq.mp ok]
  · rfl

theorem ask_ok (w : Walk) (r : Row) : ask w (purse w) r=w.get r := by
  unfold purse
  split
  · simp [ask]
  · exact congrFun (congrFun (Sole.read_eq 7 (fun v k=>w.get (v,k))) r.1) r.2

theorem grouping (b : Bool) (r : Row) : groups b r=group b r.1 r.2 := by
  cases b <;> simp only [groups,Bool.false_eq_true,↓reduceIte,east,west,chart,Sole.read_eq,merged]

theorem collect_more {bank : Bank} (e : r∈a) : r∈collect w bank v x s h b ps a := by
  induction ps generalizing a with
  | nil=>exact e
  | cons z ps ih=>
    simp only [collect]
    split
    · exact ih e
    · apply ih;split <;> simp [e]

theorem collect_row {w : Walk} (hit : port r∈ps) (ok : seen &&& shadow r=0) (pay : x≤v+w.get r) :
    Pick.mk r h (v+w.get r) b∈collect w (purse w) v x (pack seen) h b ps a := by
  induction ps generalizing a with
  | nil=>simp at hit
  | cons z ps ih=>
    rcases List.mem_cons.mp hit with e|hit
    · subst z
      simp only [collect,port,ask_ok,card_eq,Slab.overlap_false ok,Bool.false_eq_true,↓reduceIte,
        show ¬v+w.get r<x by omega]
      exact collect_more (.head _)
    · simp only [collect]
      split <;> exact ih hit

theorem bundle_cons (w : Walk) (bank : Bank) (back : Bool) (a b : Side) (s : Bits)
    (k : Nat) (z : Batch) (ps : List Batch) (acc : List Pick) :
    bundles w bank back a b s k (z::ps) acc =
      (let h:=a.h+z.holes
       let m:=window w.grid back (a.n+1) h b.n b.h k
       bundles w bank back a b s k ps (if m=0 then acc else
         collect w bank a.value (w.minPay-b.low) s h m z.entries acc)) := by
  simp only [bundles,batches,window,lookup]
  rfl

theorem bundles_more {bank : Bank} (e : r∈acc) : r∈bundles w bank back a b s k ps acc := by
  induction ps generalizing acc with
  | nil=>exact e
  | cons z ps ih=>
    rw [bundle_cons];apply ih
    split
    · exact e
    · exact collect_more e

theorem batch_one {w : Walk} (m : z∈ps) (hit : port r∈z.entries)
    (v : h=a.h+z.holes) (o : k=window w.grid back (a.n+1) h b.n b.h band)
    (pos : k≠0) (ok : seen &&& shadow r=0) (pay : w.minPay-b.low≤a.value+w.get r) :
    Pick.mk r h (a.value+w.get r) k ∈ bundles w (purse w) back a b (pack seen) band ps acc := by
  induction ps generalizing acc with
  | nil=>simp at m
  | cons p ps ih=>
    rcases List.mem_cons.mp m with e|m
    · subst p
      simp only [bundle_cons,←v,←o,pos,↓reduceIte]
      exact bundles_more (collect_row hit ok pay)
    · rw [bundle_cons];exact ih m

theorem gathered (h : j∈moves w back a b seen band) :
    j∈gather w (purse w) back a b (pack seen) band := by
  obtain ⟨r,m,e⟩:=List.mem_filterMap.mp h
  unfold choose at e
  dsimp only at e
  split at e
  · cases e
  rename_i nonzero
  split at e
  · cases e
  rename_i cond
  cases Option.some.inj e
  have i : 6-r.2<7:=by omega
  let ps:=neighbors back a.tip.1 a.tip.2
  let z : Batch := ⟨6-r.2,(ps.filter (fun x=>6-x.2==6-r.2)).map port⟩
  have gt : z ∈ groups back a.tip := by
    rw [grouping]
    exact List.mem_map.mpr ⟨6-r.2,List.mem_range.mpr i,rfl⟩
  have hit : port r∈z.entries:=List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at cond
  exact batch_one gt hit rfl rfl nonzero (by omega) (by omega)
theorem rush_impossible (s : Current ex w xs p t u a b seen band)
    (yes : rush w (purse w) fuel a b (pack seen) band) : False := by
  induction fuel generalizing a b seen band u with
  | zero => cases yes
  | succ fuel ih =>
    rw [rush] at yes
    obtain ⟨finish,next⟩:=Bool.and_eq_true_iff.mp yes
    cases u with
    | nil => rw [close s] at finish;cases finish
    | cons z u =>
      obtain ⟨r,hf,h⟩:=currentFront s
      have m:=gathered hf
      have f : (gather w (purse w) false a b (pack seen) band).isEmpty = false := by
        cases eq:gather w (purse w) false a b (pack seen) band with
        | nil=>simp [eq] at m
        | cons=>rfl
      obtain bad|⟨l,x,e⟩:=List.eq_nil_or_concat (z::u)
      · cases bad
      rw [List.concat_eq_append] at e
      rw [e] at s
      obtain ⟨q,hb,g⟩:=currentRear s
      have k:=gathered hb
      have b : (gather w (purse w) true b a (pack seen) band).isEmpty = false := by
        cases eq:gather w (purse w) true b a (pack seen) band with
        | nil=>simp [eq] at k
        | cons=>rfl
      simp only [f,b,Bool.false_eq_true,↓reduceIte] at next
      split at next
      · apply ih g
        simpa only [card_eq,Slab.join_ok] using List.all_eq_true.mp next _ k
      · apply ih h
        simpa only [card_eq,Slab.join_ok] using List.all_eq_true.mp next _ m

theorem run_reject (s : Gravity xs) (e : xs=p++u++t) (nz : p≠[]) (g : w.grid=build ex)
    (pay : Terms w xs p t) (ok : run w p t) : False := by
  have low:=pay.partialPay [] u [] (by simp [e])
  have bit:=limits_ok (ex:=ex) s e
  rw [←g] at bit
  simp only [run,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with (h|h)|h
  · exact notZero bit h
  · change w.minPay≤0 at low;omega
  apply rush_impossible (ex:=ex) (xs:=xs) (p:=p) (t:=t) (u:=u) _ h
  refine ⟨s,g,pay,by simp [left,right,e],?_,?_,?_,clear s e,bit⟩
  · simpa only [left,right,endpoints] using segmentArc s.survived e nz
  · simp only [left,List.reverse_nil,List.append_nil]
    exact ⟨rfl,rfl,rfl,[],[],rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,[],[],rfl,rfl⟩

end Seven.PositiveBridge.High.Orbit
