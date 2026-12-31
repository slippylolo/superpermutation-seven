import ReverseClean
namespace Seven.ReverseArm
set_option maxRecDepth 4096
open Tile EndNames DTable

def Law (go : Walk) := ∀ v u n l s, ok (go v u n l s) → Below (go v u n l s) u

theorem Law.next (h : Law go) : Clean (ReverseArm.next go base n l s) :=
 fun _ _ _ _ hz => h _ _ _ _ _ hz

theorem Law.side (h : Law go) : Law (side t z b go) := by
 intro v u n l s hz
 unfold ReverseArm.side at hz ⊢
 dsimp only at hz ⊢
 by_cases gate : (decide (z<n+(if b then 2 else 1)) || (b && decide (s≤t.unit)))=true
 · rw [ite_eq_left gate];exact fun _ e=>e
 · rw [ite_eq_right gate] at hz ⊢; exact ReverseArm.scan_clear h.next hz

theorem chain {u a b : Board} {g : Bool}
 (h : ok (if g then if a[1024] then a else b else u.set 1024 true)) :
 g=true ∧ ok a ∧ ok b ∧
   (if g then if a[1024] then a else b else u.set 1024 true)=b := by
 cases g <;> cases e : a[1024] <;> simp [ok,e] at h ⊢
 exact h

theorem pass (z a₀ : Nat) (hz : ok (walk t z a₀ (k+1) v u n l s)) :
 good t a₀ n l s=true ∧
 let a := ReverseArm.side t z false (walk t z a₀ k) v u n l s
 ok a ∧ ok (ReverseArm.side t z true (walk t z a₀ k) v a n l s) ∧
 walk t z a₀ (k+1) v u n l s = ReverseArm.side t z true (walk t z a₀ k) v a n l s := by
 rw [walk] at hz ⊢
 exact chain hz

theorem walk_clean (t : Book) (z a₀ : Nat) (k : Nat) : Law (walk t z a₀ k) := by
 induction k with
 | zero =>
   intro _ _ _ _ _ hz
   rw [walk] at hz ⊢
   split <;> rename_i eq
   · exact fun _ e=>e
   · rw [ite_eq_right eq] at hz;simp [ok] at hz
 | succ k ih =>
   intro _ _ _ _ _ hz
   obtain ⟨_,a,b,eq⟩ := pass z a₀ hz
   rw [eq]; exact (ih.side _ _ _ _ _ b).trans (ih.side _ _ _ _ _ a)

end Seven.ReverseArm
