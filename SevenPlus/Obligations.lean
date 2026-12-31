import SevenPlus.Reference
import SevenPlus.DFS
namespace Seven.Prices135

structure Cert where
  seed : List Fast.Row
  price : Nat → Nat
  m : Nat
  backGas : Nat
  frontGas : Nat

namespace Cert
variable (c : Cert)

def fw := Fast.table 100000 c.m Index.cls c.price
def bw := Fast.table 100000 c.m (Index.cls ∘ Index.reverse) c.price
def front := (Fast.info c.fw (c.seed.getLastD (0,0))).last
def rear := Index.reverse (c.seed.headD (0,0)).1
def height := 3*(c.seed.map Prod.snd).sum - 16*c.seed.length

def inSeed (i : Nat) :=
  ∃ r ∈ c.seed, (Fast.reference Index.cls (fun _ => 1) r.1 r.2).mask.testBit i = true

def lines :=
  ∀ i < 840, (Fast.info c.fw (6*i,6)).distinct = true →
    ∀ j < 6, (Fast.info c.fw (6*i,6)).pay ≤ 100000 + c.price (Index.cls (6*i+j))

structure OK : Prop where
  nonempty : c.seed ≠ []
  cap : c.m ≤ 100000
  back : c.backGas ≤ c.m
  stop : 16 ≤ c.height → c.frontGas ≤ c.m
  zero : ∀ i < 720, c.price i = 0 ↔ c.inSeed i
  strict : 13400000 + 2*c.m <
    ((List.range 720).map c.price).sum + 100000*c.seed.length + c.backGas + c.frontGas
  line : c.lines
  generic : ∀ i < 5040, Fast.scan c.fw 0 720 i 0 0 0 = true
  left : ∀ j < 5, Fast.scan c.bw 1 720 (Index.next c.rear j) (Fast.bit 720) c.backGas 0 = true
  right : ∀ j < 5, Fast.scan c.fw 2 720 (Index.next c.front j) (Fast.bit 720)
    c.frontGas c.height = true
end Cert
end Seven.Prices135
