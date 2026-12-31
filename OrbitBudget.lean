import OrbitMoney
import OrbitSound
import HitBill
namespace Seven.PositiveBridge.High.Orbit
open WholeGate Fast

theorem cls_ok (v : Nat) : clsAt v=Index.cls v := by simp [clsAt,classes]

theorem units_ok (f : Code) (v k : Nat) :
    units f v k = (reference Index.cls f.p v k).pay := by
  induction k generalizing v with
  | zero=>rfl
  | succ k ih=>simp only [units,reference,ih,cls_ok]

theorem total_ok (f : Code) (p : Path) : total f p=charge f.ordinary p := by
  have eq : (fun r : Fast.Row=>takePay f r.1 r.2)=weight f.ordinary := by
    funext r;unfold takePay;rw [units_ok];rfl
  simp [total,charge,eq]

theorem spends (s : Gravity xs) (e : xs=p++a++u++b++t) (ok : approved f)
    (fit : fits f (t++p)) :
    due f-(if u.isEmpty then 0 else (f.cap:Int)) ≤ total f (t++p)+total f a+total f b := by
  let v:=b++(t++p)++a
  have pay := (s.survived.segments (p++a++u) (b++t) v u (by simp [e]) (by simp [v])).2 f ok
  have made : fits f v := extendFits f (Hits.prepend f fit b) a
  simp only [pressure,made,Bool.not_true,Bool.false_or,decide_eq_true_eq] at pay
  have k:=charge_eq f.ordinary v
  rw [←total_ok] at k
  have c : total f v=total f b+total f (t++p)+total f a := by simp [v,total,Int.add_assoc]
  rw [c,show f.ordinary.unit=f.unit from rfl] at k
  simp only [owed,Int.mul_add,Int.mul_one,Int.mul_comm (f.unit:Int) (v.length:Int)] at pay
  unfold due
  omega

variable {stop : Path → Bool}
theorem priced_amount (xs : Path) : amount (priced g p t f stop mode) xs=total f xs := by
  simp only [amount,priced,total]

theorem paid (s : Gravity xs) (done : stop xs=false) (ok : approved f)
    (fit : fits f (t++p)) : Terms (priced g p t f stop mode) xs p t := by
  constructor
  · intro a u b e
    have c:=spends s e ok fit
    rw [priced_amount,priced_amount]
    change due f-total f (t++p)-f.cap≤_
    split at c <;> omega
  · intro a b e
    have c:=spends s (u:=[]) (a:=a) (b:=b) (by simpa using e) ok fit
    simp only [List.isEmpty_nil,↓reduceIte,Int.sub_zero] at c
    rw [priced_amount,priced_amount]
    exact ⟨by change due f-total f (t++p)≤_;omega,by simpa only [priced,←e] using done⟩

theorem unpaid (done : stop xs=false) : Terms (free g p t stop mode) xs p t := by
  have z (ps : Path) : amount (free g p t stop mode) ps=0 := by
    induction ps with
    | nil=>rfl
    | cons x ps ih=>change 0+amount (free g p t stop mode) ps=0;omega
  constructor
  · intro a _ b _;rw [z,z];exact Int.le_refl 0
  · intro a b e;rw [z,z];exact ⟨Int.le_refl 0,by simpa only [free,←e] using done⟩

end Seven.PositiveBridge.High.Orbit
