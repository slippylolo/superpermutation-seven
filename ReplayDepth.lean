import DepthProof
namespace Seven.PositiveBridge.High.Zip
open Slab

theorem wholeLoop {go : Go} (ok : ∀ k, 1≤k → k≤6 → (k=6 → a=true) → num*(n+1)≤den*(m+k) →
    take flag go v k s n m top p=true) : loop flag go num den v a s n m top p=true := by
  have test (j : Nat) (lo : 1≤j) (hi : j≤6) :
      num*(n+1)>den*(m+j) ∨ (j=6 ∧ a=false) ∨ take flag go v j s n m top p=true := by
    by_cases b:num*(n+1)≤den*(m+j)
    · by_cases c:j=6 ∧ a=false
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (ok _ lo hi (by grind) b))
    · left;omega
  have a1:=test 1 (by decide) (by decide)
  have a2:=test 2 (by decide) (by decide)
  have a3:=test 3 (by decide) (by decide)
  have a4:=test 4 (by decide) (by decide)
  have a5:=test 5 (by decide) (by decide)
  have a6:=test 6 (by decide) (by decide)
  simp only [loop,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  grind

structure Late (look : Nat) (flag : Bool) (num den i v : Nat) (b : Bool) (n m top d : Nat) : Prop where
  small : d≤look
  room : i≤d ∨ (flag=true ∧ top≤n+d)
  bound : den*m<num*n+credit (horizon num den look) d v b

theorem Late.exit (x : Late look flag num den i v b n m top d) (h : num*n≤den*m) :
    stop offer v b n m p=true := by
  simp only [stop]
  split
  · rename_i z
    obtain ⟨rfl,rfl,_⟩:=z
    have cut:=x.bound
    rw [zcredit x.small] at cut
    omega
  · rfl

theorem Late.down (x : Late look flag num den (i+1) v b n m top d) (h : num*n≤den*m)
    (en : flag=true → n<mx ∧ mx≤top) (lo : 1≤k) (hi : k≤6) (ready : k=6→b=true)
    (z : Move) (hit : z∈(node v k).out) : Late look flag num den i z.next z.ready (n+1) (m+k) mx (d-1) := by
  have hh:=x.small
  have lim:=x.room
  have size:d>0:= by rcases lim with a|⟨a,t⟩ <;> grind
  refine ⟨by omega,?_,?_⟩
  · rcases lim with a|⟨a,t⟩
    · left;omega
    · right;have q:=en a; exact ⟨a,by omega⟩
  have m:=x.bound
  have a:=direction (num:=num) (den:=den) (d:=look) (i:=d-1) (by omega) lo hi ready hit
  simp only [show d-1+1=d by omega,Nat.mul_add,Nat.mul_one] at a ⊢
  omega

abbrev outside (look : Nat) (flag : Bool) (num den i v : Nat) (b : Bool) (n m top : Nat) :=
  ∃d,Late look flag num den i v b n m top d

theorem later (ok ups : Go) (h : num*n≤den*m)
  (info : (stop offer v b n m pre=true ∧ (ends=true ∨
       loop flag ups num den v b bits n m top pre=true)) ∨ outside look flag num den (i+1) v b n m top)
  (z : ¬ends=true)
  (transfer : ∀ {n m v b bits top pre}, num*n≤den*m →
      (ups v b bits n m top pre=true ∨ outside look flag num den i v b n m top) →
      ok v b bits n m top pre=true) :
  loop flag ok num den v b bits n m top pre=true := by
  apply wholeLoop
  intro k lo hi ready cut
  have ready' : take flag ups v k bits n m top pre=true ∨ outside look flag num den (i+1) v b n m top := by
    rcases info with a|a
    · exact .inl (loop_ok (a.2.resolve_left z) lo hi ready cut)
    · exact .inr a
  simp only [take] at ready' ⊢
  generalize hp:node v k=pt at ready' ⊢
  generalize hc:Flux.ceiling (n+1) (m+k)=upTo at ready' ⊢
  split
  · rfl
  rename_i no
  let mx:= if flag then min top upTo else top
  change (if flag && decide (mx≤n) then true else _)=true
  split
  · rfl
  rename_i up
  have endok : flag=true → n<mx ∧ mx≤top := by
    intro hf
    have q:=up
    simp only [hf,Bool.true_and,decide_eq_true_eq] at q
    refine ⟨by omega,?_⟩
    simp only [mx,hf,↓reduceIte];exact Nat.min_le_left _ _
  apply List.all_eq_true.mpr
  intro v' hit
  apply transfer cut
  rcases ready' with pay|⟨_,b⟩
  · left
    rw [ite_eq_right no] at pay
    change (if flag && decide (mx≤n) then true else _)=true at pay
    rw [ite_eq_right up] at pay
    exact List.all_eq_true.mp pay v' hit
  · right
    exact ⟨_,b.down h endok lo hi ready v' (hp.symm ▸ hit)⟩


theorem witness (h : num*n≤den*m)
    (s : sprint flag (horizon num den look) offer num den i v b bits n m top pre=true ∨
          outside look flag num den i v b n m top) :
    run flag offer num den i v b bits n m top pre=true := by
  induction i generalizing v b bits n m top pre with
  | zero =>
    rcases s with s|⟨_,q⟩
    · exact s
    · exact q.exit h
  | succ i ih =>
    let ups:=sprint flag (horizon num den look) offer num den i
    let ends:=flag && decide (top≤n)
    have info : (stop offer v b n m pre=true ∧ (ends=true ∨
         loop flag ups num den v b bits n m top pre=true)) ∨ outside look flag num den (i+1) v b n m top := by
      rcases s with s|s
      · rw [sprint] at s
        rcases Bool.or_eq_true_iff.mp s with z|z
        · right
          obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp z
          have d:=of_decide_eq_true a
          rw [size_ok] at d
          refine ⟨_,⟨by omega,?_,of_decide_eq_true c⟩⟩
          cases flag <;> simp <;> omega
        · exact Or.inl ⟨(Bool.and_eq_true_iff.mp z).1,Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp z).2⟩
      · exact Or.inr s
    rw [run]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · rcases info with a|⟨_,a⟩
      · exact a.1
      · exact a.exit h
    apply Bool.or_eq_true_iff.mpr
    by_cases z:ends=true
    · exact Or.inl z
    right
    exact later _ ups h info z (fun c y=>ih c y)

theorem attempted (pass : attempt flag offer num den depth top=true) :
    run flag offer num den depth 0 true (pack 0) 0 0 top []=true := witness (look:=9) (by simp) (Or.inl pass)
end Seven.PositiveBridge.High.Zip
