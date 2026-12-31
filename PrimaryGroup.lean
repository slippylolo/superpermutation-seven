import DirectProbe
namespace Seven.Forest.Primary

def grouped : List String → Nat → Nat → Bool
  | [],lo,hi => lo==hi
  | b::bs,lo,hi =>
    let mid := min hi (lo+192)
    play b lo mid && grouped bs mid hi
end Seven.Forest.Primary
