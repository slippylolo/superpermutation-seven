import SevenPlus.SwiftReturn
import SevenPlus.PathTest

namespace Seven.SwiftArms
open LongScan
open Slab (pack)

theorem returned (c : WholeGate.Code) (q : Task) (k : Nat)
    (eq : bm.get.read = (motions true (returnMenu b c.mask hb)).read)
    (cv : contains c.mask u) (ok : next c q (bm : Thunk _) k (pack u) s D n y=true) :
    rightStop c q k (leftRule b hb q k (target c k)) u s D n y=true := by
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp ok with early|yes
  · exact .inl early
  right
  let a := leftRule b hb q k (target c k)
  let m := Plant.mk bm.get (target c k) (lo q k) true (fun _ => leftStop c q k D 0)
  have rel : Matches m a (returnMenu b c.mask hb) (leftStop c q k D) c.mask :=
    ⟨eq,rfl,rfl,rfl,fun _ _ _ _ _ _ pass=>pass⟩
  exact backscan cv (launch_ok rel cv yes)

theorem tested (c : WholeGate.Code) (q : Task) (k : Nat)
    (bm fm : Thunk (Memo (List Motion)))
    (bk : bm.get.read = (motions true (returnMenu b c.mask hb)).read)
    (fw : fm.get.read = (motions false mm).read) (ok : swift c q best bm fm k=true) :
    test c q best b f hb hf mm k=true := by
  unfold swift at ok
  unfold test
  have init : contains c.mask c.mask := fun _ e=>e
  by_cases md : q.mode=1
  · simp only [md,↓reduceIte] at ok ⊢
    let m := Plant.mk fm.get (target c k-best) 0 false (next c q bm k)
    let a := Rule.mk f hf (target c k-best) false 0
    have rel : Matches m a mm (rightStop c q k (leftRule b hb q k (target c k))) c.mask :=
      ⟨fw,rfl,rfl,rfl,fun _ _ _ _ _ cv yes => returned c q k bk cv yes⟩
    exact launch_ok rel init ok
  · simp only [md,↓reduceIte] at ok ⊢
    exact returned c q k bk init ok

theorem lazy_eq (x : α) : (Thunk.mk (fun _ => x)).get = x := rfl

theorem fast (c : WholeGate.Code) (q : Task) (k : Nat)
    (ok : swift c q best (Thunk.mk fun _ => motions true (returnMenu b c.mask hb))
       (Thunk.mk fun _ => motions false mm) k=true) :
    test c q best b f hb hf mm k=true :=
  tested c q k _ _ (congrArg Memo.read (lazy_eq _)) (congrArg Memo.read (lazy_eq _)) ok

theorem sound (c : WholeGate.Code) (r : Lead.Record) (ok : valid c r=true) : LongScan.valid c r=true := by
  simp only [valid,Bool.and_eq_true] at ok
  simp only [LongScan.valid,LongScan.auto,Bool.and_eq_true]
  exact ⟨⟨ok.1.1,fast _ _ _ ok.1.2⟩,fast _ _ _ ok.2⟩

theorem checkList (cs : List WholeGate.Code) (ok : cs.all (Tables.whichPath valid)=true) :
    cs.all Tables.paths=true := by
  apply List.all_eq_true.mpr
  intro c hit
  have yes := List.all_eq_true.mp ok c hit
  unfold Tables.paths Tables.whichPath at *
  cases h : Lead.records[c.pieces]? with
  | none => simp [h] at yes
  | some r =>
    simp only [h,Bool.and_eq_true] at yes ⊢
    exact ⟨yes.1,sound c r yes.2⟩
end Seven.SwiftArms
