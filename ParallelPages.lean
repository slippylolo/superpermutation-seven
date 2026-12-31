import Std

namespace Seven.ParallelPages

def all (fs : List (Unit → Bool)) :=
  (fs.map (fun f => Task.spawn f)).all (fun t => t.get)

theorem first (h : all (f :: fs) = true) : f () = true := by
  have alt : (f () && all fs) = true := h
  exact (Bool.and_eq_true_iff.mp alt).1

theorem rest (h : all (f :: fs) = true) : all fs = true := by
  have alt : (f () && all fs) = true := h
  exact (Bool.and_eq_true_iff.mp alt).2

theorem second (h : all (a :: f :: fs) = true) : f () = true :=
  first (rest h)

theorem third (h : all (a :: b :: f :: fs) = true) : f () = true :=
  second (rest h)

theorem fourth (h : all (a :: b :: c :: f :: fs) = true) : f () = true :=
  third (rest h)

theorem fifth (h : all (a :: b :: c :: d :: f :: fs) = true) : f () = true :=
  fourth (rest h)

theorem sixth (h : all (a :: b :: c :: d :: e :: f :: fs) = true) : f () = true :=
  fifth (rest h)

end Seven.ParallelPages
