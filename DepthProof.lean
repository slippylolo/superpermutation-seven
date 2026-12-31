import ZipDepth
import ZipProof
namespace Seven.PositiveBridge.High.Zip
open Slab

theorem baseLimit (get : Nat → Bool → Nat) (v : Nat) (b : Bool) :
    read (table get) v b≤ get v b := by
  by_cases h : v<5040
  · have lt : offset v b<10080:= by cases b <;> simp [offset] <;> omega
    have one : offset v b / 2=v:= by cases b <;> simp [offset] <;> omega
    have two : (offset v b%2==1)=b:=by cases b <;> simp [offset]
    simp [read,table,lt,one,two]
  · have e : ¬offset v b<10080:=by unfold offset;omega
    simp [read,table,e]

theorem size_ok (num den d : Nat) : (horizon num den d).size=d+1 := by
  induction d <;> simp_all [horizon]

theorem saved (d num den i : Nat) (h : i≤d) :
    (horizon num den d)[i]? = (horizon num den i)[i]? := by
  induction d with
  | zero => simp [show i=0 by omega]
  | succ d ih =>
    by_cases e:i=d+1
    · rw [e]
    have lt:i<(horizon num den d).size:= by rw [size_ok];omega
    rw [horizon,Array.getElem?_push_lt lt]
    simpa [lt] using ih (by omega)

theorem credit_as (x : Array (Array Nat)) (v i : Nat) (b : Bool) :
    credit x i v b=read (x[i]?.getD #[]) v b := by
  by_cases e:i<x.size <;> simp [credit,read,e]

theorem nextLimit (h : i+1≤d) : credit (horizon num den d) (i+1) v b ≤
    limitStep num den (credit (horizon num den d) i) v b := by
  let x:=horizon num den d
  have same : credit x i=read ((horizon num den i)[i]?.getD #[]) := by
    funext v b
    simp only [credit_as,x,saved d num den i (by omega)]
  rw [same,credit_as,saved _ _ _ _ h,horizon,← size_ok num den i,Array.getElem?_push_size]
  simp only [Option.getD_some]
  exact baseLimit _ _ _

theorem startLimit (num den d v : Nat) (b : Bool) : credit (horizon num den d) 0 v b≤atZero v b := by
  rw [credit_as,saved _ _ _ _ (Nat.zero_le d),horizon,show (#[table atZero])[0]?=some (table atZero) by simp]
  simp only [Option.getD_some]
  exact baseLimit _ _ _

theorem lowest (xs : List Nat) (u : Nat) : xs.foldr min u≤u := by
  induction xs <;> simp_all;omega
theorem pickLow (h : x∈xs) (u : Nat) : List.foldr min u xs≤x := by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    rcases List.mem_cons.mp h with e|h
    · subst y;exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

theorem zcredit (h : i≤d) : credit (horizon num den d) i 0 true=0 := by
  cases i with
  | zero=>have z:=startLimit num den d 0 true;simp [atZero] at z;exact z
  | succ i=>
    have a:=nextLimit (num:=num) (den:=den) (v:=0) (b:=true) h
    unfold limitStep at a
    exact Nat.eq_zero_of_le_zero (Nat.le_trans a (lowest _ _))

theorem direction (h : i+1≤d) (lo : 1≤k) (hi : k≤6) (allowed : k=6 → b=true)
    (hm : z∈(node v k).out) :
    credit (horizon num den d) (i+1) v b ≤ num+credit (horizon num den d) i z.next z.ready-den*k := by
  have a:=nextLimit (num:=num) (den:=den) (v:=v) (b:=b) h
  unfold limitStep at a
  have r:k-1∈List.range (if b then 6 else 5):= by cases b <;> simp_all <;> omega
  apply Nat.le_trans a
  apply Nat.le_trans (pickLow (List.mem_map.mpr ⟨_,r,rfl⟩) _)
  simp only [show k-1+1=k by omega]
  exact pickLow (List.mem_map.mpr ⟨_,hm,rfl⟩) _
end Seven.PositiveBridge.High.Zip
