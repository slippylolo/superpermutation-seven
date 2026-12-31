import OrbitBook
import SevenPlus.Sprint
namespace Seven.PositiveBridge.High.Orbit

def nval (s : String) := s.toNat?.getD 0
def readPath (s : String) : Path :=
  if s=="-" then [] else (s.splitOn ",").map fun v=>
    let n:=nval v
    (n/8,n%8)

def sext (a : Char) : Nat :=
  let i:=a.toNat
  if i≥97 then i-71 else if i≥65 then i-65 else if i≥48 then i+4 else if i=43 then 62 else 63

def unpack : List Char → List Nat
  | []=>[]
  | a::xs=> if a=='.' then 0::unpack xs else
      match xs with
      | b::c::ys=>(4096*sext a+64*sext b+sext c)::unpack ys
      | _=>[]

def digit (c : Char) :=
  let i:=c.toNat
  i-35-(if i>92 then 1 else 0)-(if i>124 then 1 else 0)

def extract : List Char → List Nat
  | []=>[]
  | a::xs=>
    if a=='!' then 0::extract xs else
    match xs with
    | []=>[]
    | b::ys=>
      let v:=digit a
      if v<82 then (14800+v*90+digit b)::extract ys
      else match ys with
        | []=>[]
        | c::zs=>((v-82)*8100+digit b*90+digit c)::extract zs

def fill (mask : Nat) : Nat → Nat → List Nat → List Nat
  | 0,_,_=>[]
  | n+1,i,xs=>
    if mask.testBit i then 0::fill mask n (i+1) xs
    else xs.headD 0 :: fill mask n (i+1) xs.tail

def decode (xs : Path) (data : String) : List Nat :=
  match data.toList with
  | '^'::rest => fill (Lead.mark xs).mask 720 0 (extract rest)
  | '%'::rest => extract rest
  | chars => unpack chars

def makeCard (xs : Path) (cap gift data : String) : WholeGate.Code :=
  let p:=decode xs data
  let mask:=p.foldr (fun v m=>2*m + if v==0 then 1 else 0) 0
  let x:=gift.toInt?.getD 0
  ⟨1,0,x.natAbs,mask,decide (x<0),false,100000,nval cap,0,p.toArray⟩

abbrev Codes := Table × List WholeGate.Code

def record (lead : Path) (v : Codes) (s : String) : Codes :=
  match s.splitOn " " with
  | ["c",cap,gift,data] => (v.1, makeCard [] cap gift data::v.2)
  | op::a::b::ps=>
      let place:=(readPath a,readPath b)
      let z:=match op,ps with
         | "s",[dir] => Order.split (dir=="1")
         | "p",[rule,cap,gift,data] => Order.priced (nval rule) (makeCard (place.2++lead++place.1.reverse) cap gift data)
         | _,[rule] => Order.free (nval rule)
         | _,_ => Order.free 2
      (v.1.insert place z,v.2)
  | _ => v

abbrev Chunk := String × String

def load (v : Chunk) : Program :=
  let p:=readPath v.1
  let records := ((v.2.splitOn "|").foldl (record p) ({},[]))
  ⟨p,records.1,records.2⟩

def grade (f : WholeGate.Code) := !f.mixed && f.score==0 && f.excess==0 && Sprint.payable f

def check (ok : Approval) (xs : List Chunk) :=
  let field:=build false
  xs.all (fun z=>inspect ok field (load z))

def names (xs : List Chunk) := xs.map fun z=>readPath z.1

end Seven.PositiveBridge.High.Orbit
