import FourSwap
import BandSound

section

namespace Seven.LowFour.Swap
open ClassTree Prefix WholeGate

def mates (v y : V) := y.val = v.val.take 4 ++ (v.val.drop 4).reverse

def touch (a : List V) (v : V) :=
  ∃ i, hits cls a i ∧ hits cls (visits (v,6)) i

def pairsBound (p : K → Nat) (a : List V) (U M : Int) :=
  ∀ v y, mates v y → ¬(touch a v ∧ touch a y) →
    Payment.value p (visits (v,5)) + Payment.value p (visits (y,5)) ≤ 2*U+2*(U-M)

def enough (p : K → Nat) (a : List V) (U M : Int) :=
  3*M ≤ 2*U ∨ pairsBound p a U M

theorem agrees (h : mates v y) : partner (Index.vId v) = Index.vId y := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters v
  have other : y.val = [a,b,c,d,f,e] := by simpa [mates,eq] using h
  have marker : missing y = missing v := by
    apply missing_unique
    have hh := missing_spec v
    simp [eq,other] at *
    grind
  rw [partner,Index.word_eq,Index.vId]
  simp [asWord,eq,other,marker]

theorem actual (v : V) (n : Nat) (small : n ≤ 6) :
    ids (Index.vId v) n = (visits (v,n)).map (Index.cId ∘ cls) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [ids,Quick.klass_eq,Index.cls_eq,Index.turn_eq,ih _ (by omega),Dense.visits_next _ _ (by omega)]
    rfl

theorem pays (c : Code) (xs : List V) :
    (pay c (xs.map (Index.cId ∘ cls)):Int) = Payment.value (Dense.price c.p) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,pay,Int.natCast_add,ih,Payment.value,Payment.cons,Payment.weight]
    rfl

theorem contacted (c : Code) (key : c.fixed a) (paid : c.payable=true)
    (hit : contact c (ids (Index.vId v) 6) = true) : touch a v := by
  rw [actual _ _ (by omega)] at hit
  obtain ⟨i,mem,zero⟩ := List.any_eq_true.mp hit
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
  exact ⟨cls t,LowLoss.Band.zeroHits c paid key _ (beq_iff_eq.mp zero),List.mem_map.mpr ⟨t,m,rfl⟩⟩

theorem tested (c : Code) (key : c.fixed a) (paid : c.payable=true) (ok : screen c=true) :
    enough (Dense.price c.p) a c.unit c.cap := by
  obtain small|all := Bool.or_eq_true_iff.mp ok
  · exact .inl (by have := of_decide_eq_true small;omega)
  refine .inr ?_
  intro v y mate no
  have mem : item (Index.vId v) ∈ pairs := List.mem_map.mpr ⟨_,List.mem_range.mpr (Index.vId_lt v),rfl⟩
  have test := List.all_eq_true.mp all _ mem
  simp only [valid,item,agrees mate,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at test
  rcases test with money|⟨left,right⟩
  · rw [actual _ 5 (by omega),actual _ 5 (by omega)] at money
    have := (c.paid paid key).1
    rw [←pays,←pays]
    omega
  · exact (no ⟨contacted c key paid left,contacted c key paid right⟩).elim
end Seven.LowFour.Swap

end

section

namespace Seven.LowFour.Swap
open ClassTree Prefix Reflection

theorem mapLine (P : Rename.Perm) (v : V) (k : Nat) :
    visits (Rename.state P v,k) = (visits (v,k)).map (Rename.state P) :=
  Rename.visits_map P (v,k)

theorem rename (P : Rename.Perm) (h : enough p (a.map (Rename.state P)) U M) :
    enough (Rename.pull P p) a U M := by
  rcases h with small|pairs
  · exact .inl small
  refine .inr ?_
  intro v y mate no
  have named : mates (Rename.state P v) (Rename.state P y) := by
    unfold mates at mate ⊢
    simp [Rename.state,mate,List.map_take,List.map_drop]
  have prior (z) (hh : touch (a.map (Rename.state P)) (Rename.state P z)) : touch a z := by
    obtain ⟨i,m,n⟩ := hh
    rw [mapLine] at n
    exact ⟨_,Rename.hits_map P _ _ m,Rename.hits_map P _ _ n⟩
  have b := pairs _ _ named (fun ⟨h,g⟩=>no ⟨prior _ h,prior _ g⟩)
  simpa [mapLine,Rename.value_map] using b

def ref (v : V) := rev (rotate v 4)

theorem reflectMates (h : mates v y) : mates (ref v) (ref y) := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters v
  unfold mates at h
  simp [mates,ref,rev,rotate,List.rotateLeft,h,eq]

theorem turnFive (v : V) : visits (ref v,5) = flip (visits (v,5)) :=
  Dense.rev_visits (v,5) (by simp [sized])

theorem turnSix (v : V) : (visits (ref v,6)).Perm (flip (visits (v,6))) := by
  have finish (t : V) : visits (t,6) = visits (t,5) ++ [rotate t 5] := by
    unfold visits;rw [show List.range 6 = List.range 5 ++ [5] from List.range_succ,List.map_append];rfl
  have eq : rotate (ref v) 5 = rev (rotate v 5) := by
    obtain ⟨a,b,c,d,e,f,vv⟩ := sixLetters v
    apply Subtype.ext
    simp [ref,rotate,rev,List.rotateLeft,vv]
  rw [finish,finish,turnFive,eq]
  unfold Reflection.flip
  rw [List.reverse_append,List.map_append]
  exact List.perm_append_comm

theorem reflect (h : enough p (flip a) U M) : enough (MovePrice.reflected p) a U M := by
  rcases h with small|pairs
  · exact .inl small
  refine .inr ?_
  intro v y mate no
  have prior (z) (hh : touch (flip a) (ref z)) : touch a z := by
    obtain ⟨i,m,n⟩ := hh
    exact ⟨_,(hit_flip _ _).mp m,(hit_flip _ _).mp (((turnSix _).map cls).mem_iff.mp n)⟩
  have b := pairs _ _ (reflectMates mate) (fun ⟨h,g⟩=>no ⟨prior _ h,prior _ g⟩)
  simpa [turnFive,MovePrice.value_flip] using b

theorem backwards (h : enough p a U M) : enough (MovePrice.reflected p) (flip a) U M := by
  apply reflect
  simpa [Reflection.flip,List.map_map,Function.comp_def] using h
end Seven.LowFour.Swap

end
