import SevenPlus.ZeroMemo
import SevenPlus.Tagged
import SevenPlus.RenameDense
import SevenPlus.RenameWord
import SevenPlus.DFS

namespace Seven.Losses137
open ClassTree Prefix
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

def uniform (a b c : Nat) : Fast.Table := Dense.fwd b c (fun _ => a)

theorem constantValue (a : Nat) (s : List V) :
    Payment.value (Dense.price (fun _ => a)) s = s.length * (a : Int) := by
  induction s with
  | nil => simp [Payment.value, Payment.sum]
  | cons x xs ih =>
    simp [Payment.value, Payment.weight, Dense.price, Int.add_mul] at *
    omega

theorem castPay (a b c : Nat) (rs : List Row) (sz : Dense.Sizes rs) :
    Fast.payments (uniform a b c) (rs.map Dense.liftRow) = (states rs).length*a := by
  have z := Dense.paymentsF b c (fun _ => a) rs sz
  rw [constantValue] at z
  unfold uniform
  exact_mod_cast z

theorem valid (a b c : Nat) (positive : 0<a) (rs : List Row) (h : Dense.Valid rs) :
    Fast.valid (uniform a b c) (rs.map Dense.liftRow) := by
  apply Dense.liftValidF b c _ [] rs h
  · intro i j hi
    simp [hits] at hi
  · intro _ hi
    change a=0 at hi
    omega

theorem atZero (r : Row) :
    (Dense.liftRow (Rename.row (Rename.normalize r.1) r)).1 = 0 := by
  change Index.rank (asWord (Rename.state (Rename.normalize r.1) r.1)) = 0
  rw [Rename.normalized_word]
  decide +kernel

theorem allRows (a b c : Nat) (pos : 0<a)
    (ok : Fast.scan (ZeroLoss.stored (uniform a b c)) 0 720 0 0 0 0 = true)
    (rs : List Row) (h : Dense.Valid rs) :
    (states rs).length*a ≤ rs.length*b+c := by
  rw [ZeroLoss.stored_eq] at ok
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs with
  | ind n ih =>
    cases rs with
    | nil => simp [states]
    | cons r xs =>
      let p := Rename.normalize r.1
      let head := Rename.row p r
      let tail := xs.map (Rename.row p)
      have h' : Dense.Valid (head::tail) := Rename.valid_map p (r::xs) h
      have later : Fast.suffixes (uniform a b c) (tail.map Dense.liftRow) := by
        intro l z eq
        let rts := tail.drop l.length
        have ext : rts.map Dense.liftRow = z := by
          simp [rts,List.map_drop,eq]
        have hd : Dense.Valid rts := by
          have ht := (Dense.Valid.parts (l := [head]) (r := tail) h').2
          rw [←List.take_append_drop l.length tail] at ht
          exact ht.parts.2
        have lt : rts.length < n := by
          simp [rts,tail] at *
          omega
        have step := ih rts.length lt rts hd rfl
        rw [←ext]
        unfold Fast.bounded
        rw [castPay a b c _ hd.sizes,List.length_map]
        exact step
      have start : (Dense.liftRow head).1 = 0 := atZero r
      have result := Fast.arm (uniform a b c) 0 720 0 0 0 (Dense.liftRow head)
        (tail.map Dense.liftRow) (by rw [start];exact ok) (valid a b c pos _ h')
        (Fast.driftZero _) (by simp) later
      have hpay := castPay a b c _ h'.sizes
      simp only [List.map_cons] at hpay
      rw [hpay,Nat.zero_add] at result
      have e : head::tail = (r::xs).map (Rename.row p) := rfl
      rw [e,Rename.states_map,List.length_map] at result
      simpa [uniform,Dense.fwd,Fast.table,tail,← hn] using result
end Seven.Losses137
