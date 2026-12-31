import SevenPlus.GuardAt
namespace Beginnings.Prior

def raw (y : Word) (d : Nat) : List Row :=
  (orders (d+1) (y.drop (6-d))).flatMap fun p =>
    let x := p.take d ++ y.take (6-d) ++ p.drop d
    [1,2,3,4,5,6].map fun k => (turn x (7-k),k)

def ok (d : Nat) (r t : Row) (ts : List Row) : Bool :=
  let x := finalVisit r
  (r.2 != 6 || ((x.drop 1).take 5).contains (t.1.getD (6-d) 7)) &&
  (t.2 != 6 || (t.1.take 5).contains (x.getD (d-1) 7)) &&
  (claims r).all (fun c => !((t::ts).flatMap claims).contains c)

end Beginnings.Prior
