import SevenPlus.Obligations
import SevenPlus.RowInfo
import SevenPlus.Arms
import SevenPlus.PaymentString

namespace Seven.Prices135
open Dense Prefix ClassTree

theorem stateLength (rs : List Row) : (states rs).length = (rs.map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp_all [states,visits]

theorem heightOf (c : Cert) (e : Encoding) (a : List Row) (eq : a.map e.lift = c.seed) :
    c.height = (D a).toNat := by
  unfold Cert.height D
  rw [← eq,List.length_map,List.map_map,stateLength]
  change 3*(a.map Prod.snd).sum - 16*a.length = _
  omega

theorem armsDisjoint (l r : List Row) (h : Valid (l++r)) :
    ∀ c, hits cls (states l) c → ¬ hits cls (states r) c := by
  have := h.simple
  simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at this
  intro c a b; exact this.2.2 c a c b rfl

theorem boundary (e : Encoding) (l : List Row) (r t : Row) (ts : List Row)
    (h : Valid ((l++[r])++t::ts)) :
    ∃ i < 5, Index.next (e.vid (last r)) i = e.vid t.1 := by
  have d := h.edges l r t ts (by simp [List.append_assoc])
  obtain ⟨u,hu⟩ := rear r (h.sizes r (by simp)).1
  obtain ⟨v,hv,_⟩ := endpoints t (h.sizes t (by simp)).1
  apply e.edges _ _ _ d
  intro eq
  have seen : hits cls (states (l++[r])) (cls (last r)) := by simp [hits,states,hu]
  have fresh : hits cls (states (t::ts)) (cls t.1) := by simp [hits,states,hv]
  exact armsDisjoint _ _ h _ (eq ▸ seen) fresh

theorem payArm (e : Encoding) (f : Fast.Table) (mode gas d base : Nat)
    (l rs : List Row) (r : Row) (h : Valid ((l++[r])++rs))
    (start : e.vid (last r) = base)
    (ok : ∀ i < 5, Fast.scan f mode 720 (Index.next base i) (Fast.bit 720) gas d = true)
    (stop : rs = [] → gas ≤ f.m)
    (valid : Fast.valid f (rs.map e.lift))
    (drift : Fast.drift mode d (rs.map e.lift))
    (clear : ∀ t ∈ rs.map e.lift, Fast.bit 720 &&& (Fast.info f t).mask = 0)
    (later : Fast.suffixes f (rs.map e.lift)) :
    gas + Fast.payments f (rs.map e.lift) ≤ rs.length*f.unit+f.m := by
  cases rs with
  | nil => simpa [Fast.payments] using stop rfl
  | cons t ts =>
    obtain ⟨i,hi,link⟩ := boundary e l r t ts h
    rw [start] at link
    have scanned := ok i hi
    rw [link] at scanned
    have suffix : Fast.suffixes f (ts.map e.lift) := by
      intro xs z eq; exact later (e.lift t :: xs) z (by simp [eq])
    simpa using Fast.arm f mode 720 _ gas d (e.lift t) (ts.map e.lift)
      scanned valid drift clear suffix

end Seven.Prices135
