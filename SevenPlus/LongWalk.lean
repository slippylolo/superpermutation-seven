import SevenPlus.LongScan
import SevenPlus.DFS
import SevenPlus.RowInfo
namespace Seven.LongScan
open Fast

theorem payments_eq (C p : Nat → Nat) (v n : Nat) :
    payments (fun w => p (C w)) v n = (reference C p v n).pay := by
  induction n generalizing v <;> simp_all [payments, reference]

theorem prepared_eq (c : WholeGate.Code) (b : Bool) : prepared c b = table c b := by
  cases b <;> simp [prepared,table,forwardGeometry,backwardGeometry,Sole.stored_eq,
    forwardClasses,backwardClasses,cache_eq,Sole.read_eq,Fast.table,payments_eq] <;> rfl

theorem payMono (c : WholeGate.Code) (b : Bool) (v i j : Nat) (ij : i ≤ j) :
    ((table c b).get v i).pay ≤ ((table c b).get v j).pay :=
  Dense.Encoding.monotone _ _ _ _ _ ij

theorem out_gt (t : Table) (h : Nat → Int) (v j : Nat) (hj : j < 5) :
    h (t.next v j) ≤ out t h v := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  unfold out max5
  rcases this with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem bound_ge (t : Table) (mask : Nat) (g : Nat → Int) (v i j : Nat)
    (pos : 0 < i) (le : i ≤ j) (f : fresh mask (t.get v i) = true) :
    (t.get v i).pay-(t.unit:Int)+g (t.get v i).last ≤ bound t mask g v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [bound]
    by_cases e : i=j+1
    · subst i
      simp only [f,↓reduceIte]
      omega
    · have := ih (by omega)
      split <;> omega

inductive Path (t : Table) (mask : Nat) (ok : Int → Bool) :
    Nat → Nat → Int → Int → Nat → Nat → Int → Int → Int → Prop where
  | nil (v u x y) : Path t mask ok v u x y 0 u 0 x y
  | step (v j i : Nat) (hj : j<5) (hi : 0<i) (hi' : i≤6)
    (w : Nat) (toW : t.next v j=w) (r : Info) (row : t.get w i=r)
    (free : fresh u r=true) (anchor : fresh mask r=true)
    (allow : ok (x+4*(i:Int)-21)=true)
    (cap : (r.pay:Int)-t.unit+cash ≤ t.m)
    (tail : Path t mask ok r.last (u ||| r.mask) (x+4*(i:Int)-21)
      (min y (x+4*(i:Int)-21)) n endU cash endX endY) :
    Path t mask ok v u x y (n+1) endU ((r.pay:Int)-t.unit+cash) endX endY

theorem Path.cap (p : Path t mask ok v u x y n U S X Y) : S ≤ t.m := by
  cases p <;> omega

theorem row_high (pos : 0 < i) (le : i ≤ 6) (r : Info) (row : t.get w i=r)
    (f : fresh mask r=true) (cap : (r.pay:Int)-t.unit+cash ≤ t.m)
    (next : ∀ k, cash ≤ out t (ceiling t mask k) r.last) (k : Nat) :
    (r.pay:Int)-t.unit+cash ≤ ceiling t mask k w := by
  induction k with
  | zero => simpa only [ceiling,ceilings,cache_eq] using cap
  | succ k ih =>
    have := next k
    have hb := bound_ge t mask (out t (ceiling t mask k)) w i 6 pos le (row.symm ▸ f)
    rw [row] at hb
    simp only [ceiling,ceilings,cache_eq] at ih this hb ⊢
    omega

theorem Path.high (p : Path t mask ok v u x y n U S X Y) :
    ∀ k, S ≤ out t (ceiling t mask k) v := by
  induction p with
  | nil => intro k;unfold out;omega
  | step v j i hj hi hi' w eq r row f an al cap rest ih =>
    intro k
    have a := row_high hi hi' r row an cap ih k
    have b := out_gt t (ceiling t mask k) v j hj
    rw [eq] at b
    omega

def Mono (t : Table) := ∀ v i j, i ≤ j → (t.get v i).pay ≤ (t.get v j).pay

theorem widths_ok (mono : Mono a.t) (h : widths a go w u s x n y k=true)
    (pos : 0 < i) (le : i ≤ k) (r : Info) (hr : a.t.get w i=r)
    (free : fresh u r=true) (al : a.allow (x+4*(i:Int)-21)=true)
    (pay : a.need ≤ s+r.pay-(a.t.unit:Int)+a.t.m) :
    go r.last (u ||| r.mask) (s+r.pay-(a.t.unit:Int)) (x+4*(i:Int)-21)
       (n+1) (min y (x+4*(i:Int)-21))=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have m := mono w i (k+1) le
    rw [hr] at m
    rw [widths, ite_eq_right (by omega)] at h
    obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i=k+1
    · subst i
      simp only [Int.natCast_add,Int.natCast_one] at al ⊢
      simpa [hr,al,free] using h
    · exact ih h' (by omega)

theorem Path.checked (p : Path a.t mask a.allow v u x y n U S X Y)
    (mh : Mono a.t) (eh : a.high=ceiling a.t mask k) (fuel : n ≤ depth)
    (paid : a.need ≤ s+S) (h : scan a stop depth v u s x m y=true) :
    stop U (s+S) X (m+n) Y=true := by
  induction p generalizing depth s m with
  | nil =>
    have no : ¬ s<a.need := by omega
    cases depth with
    | zero => simpa [scan,no] using h
    | succ d =>
      rw [scan] at h
      simpa [no] using (Bool.and_eq_true_iff.mp h).1
  | step v j i hj hi hi' w eq r row f an al cap rest ih =>
    cases depth with
    | zero => omega
    | succ d =>
      rw [scan] at h
      have hw := all5_ok (Bool.and_eq_true_iff.mp h).2 j hj
      have hu := row_high hi hi' r row an cap rest.high k
      simp only [eq,eh,Bool.or_eq_true,decide_eq_true_eq] at hw
      obtain bad|hw := hw
      · omega
      have rem := rest.cap
      have chk := widths_ok mh hw hi hi' r row f al (by omega)
      have done := ih (by omega) (by omega) chk
      simpa only [Int.add_assoc, Int.sub_eq_add_neg,Nat.add_assoc,Nat.add_comm 1] using done
end Seven.LongScan
