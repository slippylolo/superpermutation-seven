import SevenPlus.WholeGate

namespace Seven.WholeGate

def digit (s : ByteArray) (n : Nat) : Nat := (s[n]?.getD 0).toNat - 48

def unpack (s : String) : Array Nat :=
  let b := s.toUTF8
  Array.ofFn fun j : Fin 720 =>
    let i := 3*j.val
    digit b i + 47*digit b (i+1) + 2209*digit b (i+2)

def decimal (s : String) := s.toNat?.getD 0

def parseCode : List String → Code
  | [n,r,z,mask,m,a,cap,eps,prices] =>
    ⟨decimal n,decimal r,decimal z,decimal mask,m=="1",a=="1",100000,
        decimal cap,decimal eps,unpack prices⟩
  | _ => default

def parse (body : String) := (body.splitOn "\n").map (fun s => parseCode (s.splitOn " "))

end Seven.WholeGate
