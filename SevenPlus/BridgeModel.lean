import SevenPlus.BridgeLimit
import SevenPlus.BridgeDFS
import SevenPlus.PairBridge
import SevenPlus.IntervalMove

namespace Seven.BridgePrice
open Dense Prefix ClassTree Cuts.Early.Interval
open Pairs (Seq raw cid drift Connect)

def goalSize (k : Nat) : Int := if k=1 then 160 else 0
def goalDrift (k : Nat) : Int := if k=1 then 24 else 22

structure Profile (k : Nat) (a m b : List Row) : Prop where
  kind : k = 1 ∨ k = 2
  bound : a.length + m.length + b.length ≤ 136
  bot : goalDrift k ≤ Ends.D a + Ends.D m + Ends.D b
  size : goalSize k ≤ Ends.D a + Ends.D m + Ends.D b + (a.length+m.length+b.length:Nat)

theorem Profile.mirrored (h : Profile k a m b) : Profile k (back b) (back m) (back a) := by
  obtain ⟨i,n,t,s⟩ := h
  refine ⟨i,?_,?_,?_⟩ <;> simp only [back_length,Ends.D_back] <;> omega

theorem Profile.renamed (h : Profile k a m b) (π : Rename.Perm) :
    Profile k (Pairs.permute π a) (Pairs.permute π m) (Pairs.permute π b) := by
  obtain ⟨i,n,t,s⟩ := h
  refine ⟨i,?_,?_,?_⟩ <;> simp only [Pairs.drift_map,Pairs.permute,List.length_map] <;> assumption

theorem profileCase (h : Case k z a f l b) (sep : Ends.Bridge z a f l b m) : Profile k a m b := by
  have eq := (sep.parts h.cuts h.valid).1
  have len := h.hi
  have dm := h.mode
  have d : Ends.D z = Ends.D a + Ends.D m + Ends.D b := by rw [eq,Ends.D_append,Ends.D_append]
  have n : z.length = a.length+m.length+b.length := by simp only [eq,List.length_append]
  have e : Ends.D z = 4*(states z).length - 21*(z.length:Int) := rfl
  rcases dm with ⟨rfl,_,_⟩ | ⟨rfl,_⟩ <;>
    refine ⟨by omega,by omega,?_,?_⟩ <;> simp [goalSize,goalDrift] <;> omega

def compatible (q : Price) (p : K → Nat) := ∀ v, q (asWord v) = p (cls v)

theorem earnMatches (h : compatible q p) (U : Int) (sz : Sizes w) :
    earned q U (raw w) = surplus p U w := by
  have aux (xs : List V) : paid q (xs.map asWord) = Payment.value p xs := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      rw [List.map_cons,paid_cons,h v,ih]
      simp [Payment.value,Payment.weight]
  rw [earned,Pairs.raw_hits sz,aux,surplus]
  simp [raw]

theorem separated (h : Connect a m b) : atMostOne cls (states a ++ states b) (states m) := by
  have sp := h.v.simple
  simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at sp
  simp only [atMostOne,hits,List.map_append,List.mem_append,states]
  grind

theorem caps (h : compatible q p) (con : Connect a m b)
    (ok : Prices p (states a ++ states b) U M) (nn : 0 ≤ M) : limited q U M (raw m) := by
  intro l t eq
  obtain ⟨x,y,e,hx,hy⟩ := List.map_eq_append_iff.mp eq
  change raw y = t at hy
  have v := con.parts.2.1
  have vy := v
  rw [e] at vy
  rw [←hy,earnMatches h U vy.parts.2.sizes]
  exact intervalLimit ok nn v (separated con) (l:=x) (r:=[]) (by simpa using e)

theorem forward (h : compatible q p) (con : Connect a m b) (hp : Profile k a m b)
    (ok : Prices p (states a ++ states b) U M) (nn : 0 ≤ M)
    (accept : both q U M (Payment.full p) (raw a) (raw b) = true) :
    surplus p U m < target p U M k (a.length+b.length) := by
  simp only [both,Bool.and_eq_true] at accept
  have yes : reject q U M (Payment.full p) (raw a) (raw b) k = true := by
    rcases hp.kind with rfl|rfl
    · exact accept.2
    · exact accept.1
  have t := rejection q U M (Payment.full p) k _ _ _ con.path
    (by simpa [raw] using hp.bound)
    (by simpa only [Pairs.raw_drift,goalDrift] using hp.bot)
    (by simp only [Pairs.raw_drift];simpa only [raw,List.length_map,goalSize] using hp.size)
    (caps h con ok nn) yes
  rw [earnMatches h U con.parts.2.1.sizes] at t
  simpa only [request,target,raw,List.length_map] using t

private theorem flip_back (h : Sizes rs) : Reflection.flip (states (back rs)) = states rs := by
  have eq := states_back (back_sizes h)
  rw [back_back h] at eq
  exact eq.symm

private theorem mirrorPrice (h : Connect a m b) (ok : Prices p (states a ++ states b) U M) :
    Prices (MovePrice.reflected p) (states (back b) ++ states (back a)) U M := by
  refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
  have e (l r : List V) : Reflection.flip (l++r) = Reflection.flip r ++ Reflection.flip l := by
    simp [Reflection.flip]
  rw [e,flip_back h.parts.1.sizes,flip_back h.parts.2.2.sizes]
  exact ok.test

theorem sound (p : Nat → Nat) (dir : Bool) (con : Connect a m b) (hp : Profile k a m b)
    (ok : Prices (p ∘ Index.cId) (states a ++ states b) U M) (nn : 0 ≤ M)
    (accept : check p U M (Payment.full (p ∘ Index.cId)) (raw a) (raw b) dir = true) :
    surplus (p ∘ Index.cId) U m < target (p ∘ Index.cId) U M k (a.length+b.length) := by
  cases dir with
  | false =>
    have compat : compatible (fun w => p (cid w)) (p ∘ Index.cId) := by
      intro v; simp [Pairs.index_id]
    exact forward compat con hp ok nn accept
  | true =>
    have compat : compatible (fun w => p (cid (Pairs.backward w)))
        (MovePrice.reflected (p ∘ Index.cId)) := by
      intro v
      have ec : cls (rev v) = Reflection.mirror (cls v) := Subtype.ext (rev_cls v)
      simp only [←Pairs.reverse_word,Pairs.index_id,ec,MovePrice.reflected,Function.comp_apply]
    have h := forward compat con.mirrored hp.mirrored (mirrorPrice con ok) nn (by
      rw [MovePrice.full_flip,Pairs.raw_back con.parts.2.2.sizes,Pairs.raw_back con.parts.1.sizes]
      exact accept)
    simpa only [surplus,target,MovePrice.value_flip,flip_back con.parts.2.1.sizes,MovePrice.full_flip,
      back_length,Nat.add_comm b.length] using h

end Seven.BridgePrice
