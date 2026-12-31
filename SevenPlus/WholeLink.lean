import SevenPlus.WholeSound
import SevenPlus.WholeMap

namespace Seven.WholeGate
open ClassTree Required MovePrice
private theorem bits_hit (f : Nat → Nat) (xs : List Nat) (j : Nat) :
    (bits f xs).testBit j = true ↔ ∃ i ∈ xs, f i = j := by
  induction xs <;> simp_all [bits,Nat.testBit_or]

theorem carried (mask : Nat) (a : List V)
    (key : ∀ c, mask.testBit (Index.cId c) = true ↔ hits cls a c)
    (x : V) (r : Bool) (c : K) :
    (image mask (Index.vId x) r).testBit (Index.cId c) = true ↔
      hits cls (a.map (trans x r)) c := by
  simp only [image,bits_hit,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,⟨hi,bit⟩,eq⟩
    obtain ⟨k,hk⟩ := Index.cId_surj i hi
    have hit := (key k).mp (by rwa [hk])
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hit
    refine List.mem_map.mpr ⟨trans x r v,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    apply Index.cId_inj
    rw [trans_index,e,hk,eq]
  · intro h
    obtain ⟨_,hv,e⟩ := List.mem_map.mp h
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp hv
    have bit := (key (cls v)).mpr (List.mem_map.mpr ⟨v,m,rfl⟩)
    exact ⟨Index.cId (cls v),⟨Index.cId_lt _,bit⟩,by rw [←trans_index,e]⟩

def suits (s : Shape) (c : Code) (flag : Bool) :=
  s.pieces = c.pieces ∧ s.rows = c.rows ∧ s.score = c.score ∧
    (if flag then c.allpos else c.mixed) = true

private theorem choose (book : Array Code) (w : Witness) (s : Shape)
    (flag : Bool) (ok : aligned book w s) :
    w.perm < 5040 ∧ ∃ (i : Nat) (c : Code), book[i]? = some c ∧
      c.mask = image s.mask w.perm w.rev ∧ suits s c flag := by
  unfold aligned at ok
  split at ok
  next h =>
    refine ⟨h,?_⟩
    cases h1 : book[w.mixed]? <;> cases h2 : book[w.allpos]? <;>
      simp only [h1,h2,decide_eq_true_eq,Bool.false_eq_true] at ok
    next a b =>
      obtain ⟨am,bp,ap1,ap2⟩ := ok
      cases flag
      · exact ⟨_,a,h1,ap1.2.2.2.symm,ap1.1,ap1.2.1,ap1.2.2.1,am⟩
      · exact ⟨_,b,h2,ap2.2.2.2.symm,ap2.1,ap2.2.1,ap2.2.2.1,bp⟩
  next h => contradiction

def ready (book : Array Code) := ∀ (i : Nat) c, book[i]? = some c → c.valid = true

theorem deliver (ok : ready book) (cov : matched book pick)
    (s : Shape) (mem : s ∈ singles ++ pairs) (P : Rename.Perm) (a : List V)
    (anchor : ∀ c, s.mask.testBit (Index.cId c) = true ↔ hits cls (a.map (Rename.state P)) c)
    (flag : Bool) :
    ∃ (c : Code) (p : K → Nat), suits s c flag ∧ c.valid = true ∧
      c.cap ≤ c.unit ∧ Payment.full p = c.total ∧ Test p a c.unit c.cap c.excess := by
  let w := pick s.mask
  have align := List.all_eq_true.mp cov s mem
  obtain ⟨sm,i,c,here,tgt,fits⟩ := choose book w s flag align
  obtain ⟨x,hx⟩ := Index.vId_surj w.perm sm
  have key : c.fixed ((a.map (Rename.state P)).map (trans x w.rev)) := by
    intro j
    rw [tgt,←hx]
    exact carried s.mask _ anchor x w.rev j
  have proof := ok i c here
  obtain ⟨cap,test⟩ := c.paid (Bool.and_eq_true_iff.mp proof).2 key
  obtain ⟨q,qsum,qd⟩ := transport_mapped x w.rev test
  obtain ⟨p,psum,pd⟩ := transport_perm P qd
  exact ⟨c,p,fits,proof,cap,psum.trans (qsum.trans c.full),pd⟩

end Seven.WholeGate
