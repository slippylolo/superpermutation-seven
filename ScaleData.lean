import ScaleTerms
import SevenPlus.EndText
namespace Seven.ScaleData
open Scale EndNames

def parameters (d : Code) : Scheme :=
  let n := d.c.score
  if n=31000 then ⟨1,n,15800,600,0,55200⟩
  else if n=36500 then ⟨4,n,10500,1000,0,61000⟩
  else if n=27200 then ⟨2,n,5200,1230,130,60020⟩
  else ⟨2,n,0,0,0,n⟩
end Seven.ScaleData
