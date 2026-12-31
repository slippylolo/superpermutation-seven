import SevenPlus.Budget
import SevenPlus.RenameDense
namespace Seven.Prices135
open ClassTree Dense Prefix

theorem seedSpec (e : Encoding) (idx : K → Nat)
    (id : ∀ v, Index.cls (e.vid v) = idx (cls v)) (inj : Function.Injective idx)
    (c : Cert) (rs : List Row) (sizes : Sizes rs) (eq : rs.map e.lift = c.seed) (a : K) :
    c.inSeed (idx a) ↔ hits cls (states rs) a := by
  have mask : ∀ r ∈ rs, (Fast.reference Index.cls (fun _ => 1) (e.vid r.1) r.2).mask.testBit
      (idx a) = true ↔ hits cls (visits r) a := by
    intro r hr
    have fact := (e.accurate Index.cls (fun _ => 1) r.1 r.2 (sizes r hr).2).1 (idx a)
    rw [fact]
    unfold hits
    simp only [List.mem_map,Encoding.tag,Fast.tag,id]
    constructor
    · rintro ⟨x,hx,h⟩; exact ⟨x,hx,inj h⟩
    · rintro ⟨x,hx,h⟩; exact ⟨x,hx,congrArg idx h⟩
  unfold Cert.inSeed
  rw [← eq]
  constructor
  · rintro ⟨_,hm,hb⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨v,hv,hc⟩ := List.mem_map.mp ((mask r hr).mp hb)
    exact List.mem_map.mpr ⟨v,List.mem_flatMap.mpr ⟨r,hr,hv⟩,hc⟩
  · intro h
    obtain ⟨v,hv,hc⟩ := List.mem_map.mp h
    obtain ⟨r,hr,visit⟩ := List.mem_flatMap.mp hv
    exact ⟨e.lift r,List.mem_map.mpr ⟨r,hr,rfl⟩,(mask r hr).mpr (List.mem_map.mpr ⟨v,visit,hc⟩)⟩

theorem universePerm (idx : K → Nat) (inj : Function.Injective idx) (bound : ∀ a, idx a < 720)
    (surj : ∀ i, i < 720 → ∃ a, idx a = i) :
    (catalogue.univ.map idx).Perm (List.range 720) := by
  have nd : (catalogue.univ.map idx).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) catalogue.nodup
  have nr : (List.range 720).Nodup := List.nodup_range
  apply List.perm_iff_count.mpr; intro a
  have e : a ∈ catalogue.univ.map idx ↔ a ∈ List.range 720 := by
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨v,_,rfl⟩; exact bound v
    · intro h; obtain ⟨v,hv⟩ := surj a h; exact ⟨v,catalogue.full v,hv⟩
  grind

theorem castSum {α : Type} (f : α → Nat) (xs : List α) :
    Payment.sum (fun i => (f i : Int)) xs = ((xs.map f).sum : Int) := by
  induction xs <;> simp_all

theorem total (idx : K → Nat) (p : Nat → Nat)
    (h : (catalogue.univ.map idx).Perm (List.range 720)) :
    Payment.full (p ∘ idx) = (((List.range 720).map p).sum : Int) := by
  rw [← castSum,← Payment.permSum _ h]
  simp only [Payment.full,Payment.sum,List.map_map]; rfl

theorem frontAt (c : Cert) (e : Encoding) (l : List Row) (r : Row)
    (sz : sized r) (eq : (l++[r]).map e.lift = c.seed) :
    e.vid (last r) = c.front := by
  have h := (e.accurate Index.cls c.price r.1 r.2 sz.2).2.2.1 sz.1
  have endSeed : c.seed.getLastD (0,0) = e.lift r := by
    rw [←eq,List.map_append]
    cases l with
    | nil => rfl
    | cons t ts =>
      change (((t::ts).map e.lift) ++ [e.lift r]).getLast _ = _
      rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl
  unfold Cert.front
  rw [endSeed]
  exact h.symm

end Seven.Prices135
