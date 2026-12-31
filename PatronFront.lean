import Patron
import StrideProof
import DResult

section

namespace Seven.Patron
open EndNames EndCost Prefix Reflection

theorem read (d : Code) (r : Row) (e : sized r) :
    ((Tight.read (Tile.book d).dues (num r/6)).paid.read (num r%6+1):Int) =
    Payment.value (Dense.price d.c.p) (visits r) := by
  have f := (Tight.table_props d (num r)).2.2
  change (Front.cell d r).value=_ at f
  rw [(Front.cellFacts d r).2.2.1,(stepCell d e).2.2.1] at f
  simp only [Tile.book,Tile.price,Tight.dues_eq d (num r/6) (num r%6+1) (by omega) (by omega)]
  omega

theorem value_ok (d : Code) (a : List Row) (h : lawful a) :
    value (Tile.book d) (names a) = Payment.value (Dense.price d.c.p) (states a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    have tail := suffix_law h (show rs.IsSuffix (r::rs) from ⟨[r],rfl⟩)
    change ((Tight.read (Tile.book d).dues (num r/6)).paid.read (num r%6+1):Int)+
      value (Tile.book d) (names rs) = _
    rw [read d r (lawfulHead _ _ h),ih tail,states_cons,Payment.valueAppend]

theorem more (a b : Pattern) : within (Tight.fixed a) (Tight.fixed (a++b)) := by
 induction a with
 | nil => intro _ h;simp [Tight.fixed] at h
 | cons r rs ih =>
   simp only [List.cons_append,Tight.fixed]
   let k := (Tight.arcs.read (number r)).mask
   change within (k ||| _) (k ||| _)
   rw [Nat.or_comm k,Nat.or_comm k]
   exact ih.union _

theorem mask (d : Code) (a : List Row) : occupy d a = Tight.fixed (names a) := by
 rw [←Front.startMask]
 change (Front.graph {d with label:=names a}).fixed = _
 exact Tight.fixed_eq _

theorem route (d : Code) (h : Front.Context (a++f)) (ne : a≠[])
    (named : names a=rs) (sub : within (Front.graph d).fixed (Tight.fixed rs)) :
    ∃ xs : Path, xs.length ≤ 137 ∧ money (Front.graph d) xs=Front.payment d a f ∧
      EndCost.route (Front.graph d) (Front.finalNode rs) (Tight.fixed rs) xs ∧
      Front.live (units (a++f)) (fives (a++f)) (score (a++f))
        (weight rs) (count rs) (height rs) xs := by
  have law := Direct.firstLaw a f h.law
  have cost := weight_named a law
  have pts := height_named a law
  have fv : count rs=fives a := by simp [count,←named,names,List.filter_map,token,Function.comp_def,fives]
  have eq := List.dropLast_concat_getLast ne
  have last : Front.finalNode rs=Front.node (a.getLast ne) := by
    rw [←named,names,Front.finalNode,List.getLast?_map,List.getLast?_eq_some_getLast ne];rfl
  obtain ⟨xs,len,pay,way,loc⟩ := Front.trace (d:=d) h a.dropLast (a.getLast ne) f
    (by rw [eq]) (by rwa [eq,mask,named])
  rw [eq] at pay way loc
  refine ⟨xs,?_,pay,by rwa [last,←named,←mask],by rwa [fv,←named,cost,pts]⟩
  have := h.total
  simp only [units,List.length_append] at this
  omega

end Seven.Patron

end

section

namespace Seven.Patron
open EndNames EndCost Prefix Reflection

theorem chain (d : Code) (a y f : List Row) :
    Front.payment d a y + Front.payment d (a++y) f = Front.payment d a (y++f) := by
  simp only [Front.payment,states,List.flatMap_append,Payment.valueAppend,List.append_assoc,Int.mul_sub]
  omega

theorem front (d : Code) (gen : generic (Front.graph d)=true)
    (ok : test d (Tile.book d) rs=true) (ctx : Front.Context ((a++y)++f)) (ne : a≠[])
    (named : names a=d.label) (whole : names (a++y)=rs) (cost : units a=d.cost) :
    Front.payment d a (y++f) ≤ DTable.target d (DTable.small d.c.score)
        (units ((a++y)++f)) (score ((a++y)++f)) := by
  let z := DTable.simple d d.c.score
  let s := Front.payment d a y
  have mix : rs=d.label++names y := by rw [←whole,←named];simp [names]
  have sub : within (Front.graph d).fixed (Tight.fixed rs) := by
    rw [Tight.fixed_eq,mix];exact more _ _
  have base : Tile.Inside (Tile.start d) (Tight.fixed rs) := by
    intro i k
    apply sub
    rw [Tight.fixed_eq]
    exact Tile.start_safe d _ k
  obtain ⟨xs,len,pay,way,loc⟩ := Patron.route d ctx (by simp [ne]) whole sub
  have law := Direct.firstLaw (a++y) f ctx.law
  have l := suffix_law law (show y.IsSuffix (a++y) from ⟨a,rfl⟩)
  have start : value (Tile.book d) (rs.drop d.label.length) - (d.c.unit:Int)*((weight rs:Int)-d.cost)=s := by
    have k : rs.drop d.label.length = names y := by rw [mix];simp
    rw [k,value_ok d _ l,←whole,weight_named _ law,←cost];rfl
  rw [←chain,←pay]
  change s+money (Front.graph d) xs ≤ DTable.target d z.rate _ _
  rw [←z.amount]
  by_cases low : s+money (Front.graph d) xs ≤ z.minimum
  · exact Int.le_trans low (z.floor ..)
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',start] at ok
  have check := Stride.stride_ok z base (Tile.start_safe {d with label:=rs}) ok.2
  have ref := DDelta.closeF z check
  exact DTable.paidFront (Front.graph d) (Tight.dues d) z (DTable.covered d true)
    gen ctx.long ctx.total ctx.high way sub len loc len (by omega) ref

end Seven.Patron

end
