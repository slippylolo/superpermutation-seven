import SevenPlus.LongWalk
import SevenPlus.Tagged
import SevenPlus.BridgeLimit

namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

def idAt (b : Bool) (v : V) := cls b (Index.vId v)
def ids (b : Bool) (rs : List Row) := (states rs).map (idAt b)
def cash (c : WholeGate.Code) (b : Bool) (rs : List Row) : Int :=
  ((ids b rs).map c.p).sum - (c.unit:Int)*rs.length

@[simp] theorem ids_nil (b) : ids b [] = [] := rfl
theorem ids_append (b) (xs ys) : ids b (xs++ys)=ids b xs ++ ids b ys := by
  simp [ids,states,List.flatMap_append]
theorem ids_cons (b) (r rs) : ids b (r::rs)=ids b [r] ++ ids b rs :=
  ids_append b [r] rs

theorem idsF (rs) : ids false rs = ((states rs).map Seven.cls).map Index.cId := by
  simp only [ids,List.map_map]
  congr 1
  funext v
  exact Index.cls_eq v

theorem idsB (sz : Sizes rs) : ids true (back rs) = (ids false rs).reverse := by
  have eq : idAt true ∘ rev = idAt false := by
    funext v
    change Index.cls (Index.reverse (Index.vId (rev v))) = Index.cls (Index.vId v)
    rw [Index.reverse_eq (rev v) (rev (rev v)) rfl,rev_rev]
  simp only [ids,states_back sz,List.map_map,List.map_reverse,eq]

theorem cashF (c rs) : cash c false rs = surplus (price c.p) c.unit rs := by
  unfold cash surplus
  rw [idsF,←sumValue]
  simp only [List.map_map,price]
  rfl

theorem cashB (c : WholeGate.Code) (sz : Sizes rs) : cash c true (back rs) = cash c false rs := by
  simp [cash,idsB sz,back_length]

theorem cash_cons (c b r rs) :
    cash c b (r::rs) = (((ids b [r]).map c.p).sum:Int)-c.unit+cash c b rs := by
  unfold cash
  rw [ids_cons,List.map_append,List.sum_append,List.length_cons]
  simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

theorem actual (c : WholeGate.Code) (b : Bool) (r : Row) (hr : sized r) :
    let f := (table c b).get (Index.vId r.1) r.2
    (∀ i, f.mask.testBit i = true ↔ i ∈ ids b [r]) ∧
    f.pay = ((ids b [r]).map c.p).sum ∧
    f.last = Index.vId (last r) ∧
    ((ids b [r]).Nodup → f.distinct = true) := by
  have ht : encoding.tag (cls b) (fun _ => 1) = idAt b := rfl
  have hp : encoding.pay (cls b) c.p = c.p ∘ idAt b := rfl
  have a := encoding.accurate (cls b) (fun _ => 1) r.1 r.2 hr.2
  have v := encoding.accurate (cls b) c.p r.1 r.2 hr.2
  simp only [ht] at a
  simp only [hp] at v
  simp only [ids,states,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map]
  exact ⟨a.1,v.2.1,a.2.2.1 hr.1,a.2.2.2⟩

theorem edge (v : Valid (r::t::ts)) :
    ∃ j<5, Index.next (Index.vId (last r)) j=Index.vId t.1 := by
  apply Index.next_eq _ _ _ (v.edges [] _ _ _ rfl)
  have a : last r ∈ visits r :=
    List.mem_map.mpr ⟨r.2-1,List.mem_range.mpr (by have := (v.sizes r (by simp)).1;omega),rfl⟩
  have b : t.1 ∈ visits t :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (v.sizes t (by simp)).1,rotate_zero _⟩
  have := v.simple
  simp only [ClassTree.simple,states_cons,List.map_append,List.nodup_append] at this
  exact this.2.2 _ (List.mem_map.mpr ⟨_,a,rfl⟩)
    _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,b,rfl⟩))
end Seven.LongScan
