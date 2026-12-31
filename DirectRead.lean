import PrimaryCard
namespace Seven.Forest.Primary
open EndNames

def ink : Pattern → Nat
 | [] => 0
 | r::rs => EndCost.rawMask (rank r.1) r.2 ||| ink rs

theorem ink_eq (u : Pattern) : ink u = mask u := by
 have eq : LongScan.cls false = Index.cls := by funext i; simp only [LongScan.cls,Bool.false_eq_true,↓reduceIte]
 induction u with
 | nil => rfl
 | cons r rs ih => simp only [ink,mask,rowMask,EndCost.rawMask,Sole.read_eq,EndCost.raw,eq,ih]

@[always_inline] private def byte (b : ByteArray) (i : Nat) :=
 if h : i < b.size then b[i].toNat else 0

def readNumbers (b : ByteArray) (m j n : Nat) : Array Nat := Id.run do
 let lane := 615*n
 let mut k := 615*j
 let mut v := Array.emptyWithCapacity 720
 let mut bits := m
 for _ in [:12] do
   let mut x := bits.toUInt64
   bits := bits >>> 60
   for _ in [:60] do
     if x &&& 1 == 0 then
       v := v.push (byte b k + 64*byte b (k+lane) + 4096*byte b (k+2*lane))
       k := k+1
     else v := v.push 0
     x := x >>> 1
 return v

def issue (b : ByteArray) (lo n j : Nat) : Code :=
  let u := rows (lo+j)
  let m := ink u
  let c : WholeGate.Code := ⟨lo+j,u.length,26000,m,false,false,100000,76800,0,readNumbers b m j n⟩
  ⟨c,u,weight u,0,height u,-85000,false⟩

def credit (d : Code) :=
  decide (d.cost=weight d.label ∧ d.ceiling+d.offset=height d.label) &&
  d.c.mask == ink d.label &&
  (List.range 720).all (fun i => !d.c.mask.testBit i || d.c.p i == 0) &&
  decide ((d.c.unit:Int)*d.cost+d.c.total > (d.c.unit:Int)*137 + d.x)

theorem credit_eq (d : Code) : credit d=cash d := by rw [credit,ink_eq,cash]
end Seven.Forest.Primary
