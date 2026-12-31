import SevenPlus.SwiftArms
namespace Seven.SwiftArms
open LongScan Slab

def compareMotion (a b : Motion) := ordered a.row b.row

def lazyBuild (fn : Nat → α) : Memo α :=
  let m := build (fun i => Thunk.mk (fun _ => fn i))
  ⟨#[], fun i => (m.read i).get⟩

def arranged (back : Bool) (t : Fast.Table) (mask : Nat) (h g : Nat → Int) :=
  let rows := build (fun w => (listing t mask h g w).map (addMark back))
  (if back then lazyBuild else build) fun v =>
    ((List.range 5).flatMap (fun j => rows.read (t.next v j))).mergeSort compareMotion

def backMenu (b : Fast.Table) (mask : Nat) (h : Nat → Int) :=
  arranged true b mask h (fun _ => b.m)

def frontMenu (f : Fast.Table) (mask : Nat) (h : Nat → Int) :=
  arranged false f mask h (build (out f h)).read

def rapid (c : WholeGate.Code) (r : Lead.Record) :=
  let q := task r (height r.size)
  let b := prepared c true
  let hb := (ceilings b c.mask 4).read
  let best := propose c q b hb
  let back := Thunk.mk fun _ => backMenu b c.mask hb
  let front := Thunk.mk fun _ =>
    let f := prepared c false
    frontMenu f c.mask (ceilings f c.mask 4).read
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
    swift c q best back front 1 && swift c q best back front 2
end Seven.SwiftArms
