import DuetNum
import DuetCode
namespace Seven.PositiveBridge.Second
open ClassTree Prefix

def decode (x : Decoder) (g : Group) (src : String) : Triple :=
  let s := src.toUTF8
  let u := next x s 0
  let v := next x s u.2
  let A := trial.mask ||| g.mask
  let p := unpack x A s v.2
  ⟨⟨0,0,0,A,false,false,100000,u.1,0,p⟩,v.1,g⟩

def read (groups : Array Group) (x : Decoder) (start size : Nat) (src : String) : List Triple :=
  let records := (src.splitOn "\n").toArray
  (List.range size).map fun k =>
    decode x (groups[start+k]?.getD default) (records[k]?.getD "")

theorem located (h : start ≤ i) (h' : i < start+size) (m : gs[i]? = some g) :
    ∃ d ∈ read gs x start size src, d.g = g := by
  let k := i-start
  have le : k < size := by unfold k;omega
  have idx : start+k=i := by unfold k;omega
  refine ⟨_,List.mem_map.mpr ⟨k,List.mem_range.mpr le,rfl⟩,?_⟩
  simp only [idx,m,Option.getD_some,decode]

end Seven.PositiveBridge.Second
