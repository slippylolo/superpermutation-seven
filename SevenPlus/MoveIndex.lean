import SevenPlus.Indexed
import SevenPlus.RenameWord
import SevenPlus.ConfigFlip

namespace Seven.MovePrice
open ShortHoles (Word)

def digit (x : Word) (i : Nat) :=
  bif i == 0 then x.a else bif i == 1 then x.b else bif i == 2 then x.c
  else bif i == 3 then x.d else bif i == 4 then x.e else bif i == 5 then x.f else x.g

def index (x : Word) (r : Bool) (v : Word) :=
  let w := ShortHoles.relabel (digit x) v
  Index.rank (Index.centered (bif r then Index.backward w else w))

def trans (x : V) (r : Bool) (v : V) :=
  let y := Rename.state (Rename.normalize x).symm v
  bif r then Reflection.rev y else y

private theorem digit_get (x : Word) (n : Nat) (lt : n < 7) :
    (ShortHoles.digits x)[n]? = some (digit x n) := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem digit_spec (x : V) (a : Fin 7) :
    digit (asWord x) a.val = ((Rename.normalize x).symm.toFun a).val := by
  have h := digit_get (asWord x) a.val a.isLt
  have lt : a.val < (completed x).length := by simp [completed,x.property.1]
  rw [asWord_digits,List.getElem?_map,List.getElem?_eq_getElem lt] at h
  exact (Option.some.inj h).symm

private theorem digits_inj : Function.Injective ShortHoles.digits := by
  intro a b h
  cases a; cases b
  simp [ShortHoles.digits] at h
  grind

theorem renamed_word (x v : V) :
    asWord (Rename.state (Rename.normalize x).symm v) =
      ShortHoles.relabel (digit (asWord x)) (asWord v) := by
  apply digits_inj
  change ShortHoles.digits _ = (ShortHoles.digits (asWord v)).map (digit (asWord x))
  rw [asWord_digits,asWord_digits,Rename.completed_map]
  simp [List.map_map,Function.comp_def,digit_spec]

theorem mirror_cls (v : V) : cls (Reflection.rev v) = Reflection.mirror (cls v) :=
  Subtype.ext (Reflection.rev_cls v)

theorem trans_congr (x : V) (r : Bool) {u v : V} (h : cls u = cls v) :
    cls (trans x r u) = cls (trans x r v) := by
  cases r <;> simp [trans,mirror_cls,h]

theorem literal_index (x : V) (r : Bool) (v : V) :
    Index.cId (cls (trans x r v)) = index (asWord x) r (asWord v) := by
  unfold Index.cId Index.vId
  rw [Index.center_word]
  have rev (u : V) : asWord (Reflection.rev u) = Index.backward (asWord u) :=
    Index.reverse_word _ _ rfl
  cases r <;> simp [trans,index,rev,renamed_word]

theorem trans_index (x : V) (r : Bool) (v : V) :
    Index.cId (cls (trans x r v)) =
      index (Index.word (Index.vId x)) r (Index.word (Index.cId (cls v))) := by
  rw [trans_congr x r (Index.representative_cls (cls v)).symm,literal_index,
    Index.word_eq,Index.cId,Index.word_eq]

end Seven.MovePrice
