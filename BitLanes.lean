namespace Seven.BitLanes
def lanes (v : Nat) : Array UInt64 :=
  Array.ofFn fun i : Fin 12 => (v >>> (i.val*64)).toUInt64
@[inline] def has (a : @&Array UInt64) (n : Nat) : Bool :=
  a[n/64]! &&& (1 <<< (n%64).toUInt64) != 0
def table (v : Nat) : Array Bool :=
  let b := lanes v
  Array.ofFn (fun i : Fin 720 => has b i.val)
end Seven.BitLanes
