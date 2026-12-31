import ForestMasks

namespace Beginnings.ForestMasks

structure Visit where
  r : Row
  added : Nat
  last : Word

def makeVisit (r : Row) : Visit := ⟨r,marks (claims r),turn r.1 (r.2-1)⟩

structure Line where
  head : Nat
  widths : List Visit

def makeLine (v : Word) : Line :=
  ⟨marks [key v], (List.range 6).map (fun i=>makeVisit (v,i+1))⟩

def states (_defer : Unit := ()) := orders 7 [0,1,2,3,4,5,6]
def lines (_defer : Unit := ()) := remember makeLine states

structure Link where
  leave : Bool
  enter : Bool
  line : Line

def link (u : Word) (d : Nat) (v : Word) : Link :=
  ⟨((u.drop 1).take 5).contains (v.getD (6-d) 7),
   (v.take 5).contains (u.getD (d-1) 7),fetch makeLine lines v⟩

def links (u : Word) (d : Nat) : List Link :=
  let f := u.take d ++ u.drop 6
  (orders f.length f).map (fun t=>link u d ((u.take 6).drop d ++ t))

def choices (v : Word) := (links v 2,links v 3)
def shortcuts (_defer : Unit := ()) := remember choices states

structure Point where
  word : Word
  full : Bool
  score : Nat
  heavy : Nat
  seen : Nat

def point (s : State) (seen : Nat) : Point := ⟨s.last,s.full,s.score,s.heavy,seen⟩

def next (s : Point) (d : Nat) (v : Visit) : Point :=
  ⟨v.last,v.r.2==6,s.score+5*v.r.2-26*(d-1),s.heavy+(d-2),s.seen ||| v.added⟩

def startOK (s : Point) (l : Link) :=
  (!s.full || l.leave) && (s.seen &&& l.line.head == 0)

def widthOK (s : Point) (d : Nat) (l : Link) (v : Visit) :=
  decide (26*(d-1) < s.score + 5*v.r.2) &&
    (v.r.2 != 6 || l.enter) && (s.seen &&& v.added == 0)

def go (s : Point) (ok : Row → Point → Bool) : Bool :=
  let p := fetch choices shortcuts s.word
  let tryLinks := fun d (ls : List Link) => ls.all fun l =>
    !(startOK s l) || l.line.widths.all (fun v => !(widthOK s d l v) || ok v.r (next s d v))
  tryLinks 2 p.1 && (!(s.score > 26 && s.heavy < 12) || tryLinks 3 p.2)

theorem go_ok (safe : Safe seen s) (pass : go (point s seen) ok=true) (m : e∈children s) :
    ok e.2 (point (advance s e.1 e.2) (seen ||| marks (claims e.2)))=true := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp m
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hm
  let v := keep s d ++ t
  change e∈(if permitted s d v then _ else []) at hm
  have pv : permitted s d v=true := by cases h:permitted s d v <;> simp_all
  simp only [pv,↓reduceIte,List.mem_filter,List.mem_map] at hm
  obtain ⟨⟨i,mi,rfl⟩,fit⟩ := hm
  let r := (v,i+1)
  change fits s d r=true at fit
  let l := link s.last d v
  have lineEq : l.line=makeLine v := by simp only [l,link,lines,fetch_eq]
  have member : l∈links s.last d := List.mem_map.mpr ⟨t,ht,rfl⟩
  have arrive : startOK (point s seen) l=true := by
    simp only [permitted,Bool.and_eq_true] at pv
    have fresh : [key v].all (fun c=> !s.taken.contains c)=true := by simpa using pv.2
    simp only [startOK,lineEq,makeLine,Bool.and_eq_true,beq_iff_eq]
    exact ⟨pv.1,disjoint safe fresh⟩
  have valid : widthOK (point s seen) d l (makeVisit r)=true := by
    simp only [fits,Bool.and_eq_true] at fit
    simp only [widthOK,Bool.and_eq_true,beq_iff_eq]
    exact ⟨fit.1,disjoint safe fit.2⟩
  let test := fun (k : Nat) (z : Link) =>
    !(startOK (point s seen) z) || z.line.widths.all
      (fun y => !(widthOK (point s seen) k z y) || ok y.r (next (point s seen) k y))
  have hp : fetch choices shortcuts (point s seen).word = choices s.last := by simp only [point,shortcuts,fetch_eq]
  simp only [go,hp,choices,Bool.and_eq_true] at pass
  have full : (links s.last d).all (test d)=true := by
    by_cases heavy : s.score>26 ∧ s.heavy<12
    · simp [seams,heavy] at hd
      rcases hd with rfl|rfl
      · exact pass.1
      · simpa [point,heavy.1,heavy.2,test] using pass.2
    · have eq : d=2 := by simpa [seams,heavy] using hd
      subst d; exact pass.1
  have one := List.all_eq_true.mp full l member
  simp only [test,arrive,Bool.not_true,Bool.false_or] at one
  have mv : makeVisit r∈l.line.widths := by
    rw [lineEq]
    exact List.mem_map.mpr ⟨i,mi,rfl⟩
  have result := List.all_eq_true.mp one _ mv
  simp only [valid,Bool.not_true,Bool.false_or] at result
  exact result
end Beginnings.ForestMasks
