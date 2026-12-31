import Guide
namespace Seven.PositiveBridge.High

abbrev Stems := Std.HashSet Path

private def token (s : String) : Fast.Row :=
  let i := s.toNat?.getD 0
  (i/8,i%8)

private def loadLine (a : Stems × Path) (s : String) : Stems × Path :=
  match s.splitOn " " with
  | [] => a
  | n :: codes =>
    let p := a.2.take (n.toNat?.getD 0) ++ codes.map token
    (a.1.insert p,p)

def parseStems (text : String) : Stems :=
  ((text.splitOn "|").foldl loadLine ({},[])).1

def listed (s : Stems) (xs : Path) := xs.length == 20 && s.contains xs

def checkStems (s : Stems) :=
  guide (Sole.stored plain) 5251 1000 (fun p=> !possible p) (listed s)
    135 0 true 0 0 0 []

end Seven.PositiveBridge.High
