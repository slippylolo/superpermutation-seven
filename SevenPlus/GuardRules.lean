import SevenPlus.Rows
namespace Beginnings

def finalVisit (r : Row) := turn r.1 (r.2-1)
def gap (x y : Word) := if x[2]? = y[0]? then 2 else 3
def entryOK (x y : Word) := (y.take 5).contains (x.getD (gap x y-1) 7)
def exitOK (x y : Word) := ((x.drop 1).take 5).contains (y.getD (6-gap x y) 7)
def avoids (v : Word) (rs : List Row) :=
  rs.all fun r => (List.range r.2).all fun i => key (turn r.1 i) != key v

def boundary (pre : List Row) (a z : Word) (post : List Row) :=
  (if a = turn z 1 then
     (pre.take 1).all (fun r => entryOK (finalVisit r) a) &&
     (post.take 1).all (fun r => exitOK z r.1)
   else true) &&
  (if a = turn z 2 then avoids (turn z 1) pre && avoids (turn z 1) post else true)

def ends (pre : List Row) (a : Word) : List Row → Bool
  | [] => true
  | r::rs => boundary pre a (finalVisit r) rs && ends pre a rs

def starts (pre : List Row) : List Row → Bool
  | [] => true
  | r::rs => ends pre r.1 (r::rs) && starts (r::pre) rs

def guard (ts : List Row) : Bool := starts [] ts
end Beginnings
