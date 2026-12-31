import FluxGate
namespace Seven.PositiveBridge.High.Flux
def decodePrice (key : Nat × Nat) (text : String) : WholeGate.Code :=
  let v := (text.splitOn " ").map (fun s=>s.toNat?.getD 0)
  ⟨1,key.1,0,key.2,false,false,100000,v.headD 0,0,v.tail.toArray⟩

def package (idx : List (Nat × Nat)) (price : List String) := idx.zipWith decodePrice price

def certify (idx : List (Nat × Nat)) (price : List String) :=
  let cs := package idx price
  cs.all direct && (cs.map (fun c=>(c.rows,c.mask)) == idx)
end Seven.PositiveBridge.High.Flux
