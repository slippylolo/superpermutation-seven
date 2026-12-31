import Fare
import PageDictionary
namespace Seven.Forest.Fare
open Beginnings Scopes
structure Cursor where
  pos : Nat
  keys : Array Entropy.Key

def consume (data : Bytes) (mask : Nat) (t : Cursor) :=
  let j := t.pos
  let kind := byte data (j+1)
  let ks :=
    if 96 ≤ kind ∧ kind<128 then
      t.keys.push (mask,byte data (j+4),50 * byte data (j+5))
    else t.keys
  Cursor.mk (j+4+word data (j+2)) ks

def collect (data : Bytes) : Nat → Tree → Nat → Nat → Cursor → Cursor
  | 0,_,_,_,t => t
  | _+1,.whole,_,mask,t => consume data mask t
  | n+1,.split _ xs,size,mask,t =>
      xs.foldl (fun u e => collect data n e.2 (size+1) (mask ||| EndNames.rowFast e.1) u) t
  | _+1,_,_,_,t => t

def skip (data : Bytes) : Nat → Nat → Nat
  | 0,j => j
  | n+1,j => skip data n (j+2170+8*(if byte data j<128 then byte data j else 0))

def keys (data : Bytes) (lo hi : Nat) :=
  let aux (t : Cursor) (i : Nat) :=
    if Primary.routed i || !retained i then t
    else
      let j := skip data (byte data t.pos) (t.pos+1)
      let x := Forest.table i
      collect data 120 (job i x.2) 20 (EndNames.fastMask x.1) {t with pos := j}
  ((List.range' lo (hi-lo)).foldl aux ⟨0,#[]⟩).keys

def sheet (s : List EndNames.Pattern) (lo hi : Nat) (a b : String) : Bool :=
  let data := (CompactText.bytes a).data
  let code := Entropy.decode dictionary b (keys data lo hi)
  check Page.empty s lo hi data code
end Seven.Forest.Fare
