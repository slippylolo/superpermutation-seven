import SevenPlus.SwiftArms
import SevenPlus.SlabProof
import SevenPlus.LongMenuProof

namespace Seven.SwiftArms
open LongScan
open Slab (pack join_ok overlap_false)

theorem cached (t : Fast.Table) (r : Move) : lookup (cache t) r = pack r.mask := by
  unfold lookup
  dsimp only
  split
  · simp only [cache,Array.getElem_ofFn]
    split <;> simp_all
  · rfl

theorem marked (back : Bool) (r : Move) : addMark back r = ⟨r,pack r.mask⟩ := by
  cases back <;> simp [addMark,markedF,markedB,cached]

def contains (mask u : Nat) := ∀ k, u &&& k = 0 → mask &&& k = 0

theorem contains.more (h : contains mask u) (r : Nat) : contains mask (u ||| r) := by
  intro k cut
  rw [Nat.and_or_distrib_right,Nat.or_eq_zero_iff] at cut
  exact h _ cut.1

structure Matches (m : Plant) (a : Rule) (mm : Memo (List Move)) (st : Check) (mask : Nat) : Prop where
  rows : m.moves.read = (motions a.back mm).read
  need : m.need = a.need
  back : m.back = a.back
  low : m.low = a.low
  stop : ∀ u s x n y, contains mask u → m.stop (pack u) s x n y = true → st u s x n y = true

theorem march_ok (rel : Matches m a mm st mask) (cv : contains mask u)
    (ok : march m fuel (depth+1) (xs.map (addMark a.back)) (pack u) (a.need-s) x n y=true) :
    choose a (LongScan.search a mm st depth) u s x n y xs=true := by
  induction fuel generalizing depth xs s x u n y with
  | zero => simp [march] at ok
  | succ f ih =>
    cases xs with
    | nil => rfl
    | cons r xs =>
      by_cases skip : s+r.top < a.need
      · simp [choose,skip]
      simp only [List.map_cons,marked,march,show ¬r.top < a.need-s by omega,↓reduceIte,
        Bool.and_eq_true] at ok
      obtain ⟨head,tail⟩ := ok
      simp only [choose,skip,↓reduceIte,Bool.and_eq_true]
      refine ⟨?_,ih cv tail⟩
      by_cases nal : ¬a.allow (x+r.drift)=true
      · simp [nal]
      have al := Classical.not_not.mp nal
      by_cases dirty : ¬u &&& r.mask=0
      · simp [dirty]
      have fr := Classical.not_not.mp dirty
      have no : (if m.back then decide (x+r.drift>0 ∨ x+r.drift<m.low)
          else decide (x+r.drift≤0)) = false := by
        rw [rel.back,rel.low]
        unfold Rule.allow at al
        split <;> simp_all
      rw [no,overlap_false fr,join_ok,rel.need,
        show a.need-s-r.pay=a.need-(s+r.pay) by omega,
        show a.need-(a.need-(s+r.pay))=s+r.pay by omega] at head
      simp only [Bool.false_or,Bool.and_eq_true] at head
      have more := cv.more r.mask
      have first : (decide (s+r.pay<a.need) || st (u|||r.mask) (s+r.pay)
          (x+r.drift) (n+1) (min y (x+r.drift)))=true := by
        rcases Bool.or_eq_true_iff.mp head.1 with short|yes
        · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (by have := of_decide_eq_true short;omega)))
        · exact Bool.or_eq_true_iff.mpr (.inr (rel.stop _ _ _ _ _ more yes))
      apply Bool.or_eq_true_iff.mpr
      right
      cases depth with
      | zero => exact first
      | succ k =>
        rw [LongScan.search,Bool.and_eq_true]
        refine ⟨first,ih more ?_⟩
        have nxt := (Bool.or_eq_true_iff.mp head.2).resolve_left (by simp)
        simpa only [Nat.add_sub_cancel,rel.rows,motions,cache_eq] using nxt

theorem launch_ok (rel : Matches m a mm st mask) (cv : contains mask u)
    (ok : launch m v (pack u) s x n=true) : LongScan.search a mm st (136-n) v u s x n 0=true := by
  obtain ⟨here,next⟩ := Bool.and_eq_true_iff.mp ok
  have start : (decide (s<a.need) || st u s x n 0)=true := by
    rcases Bool.or_eq_true_iff.mp here with skip|yes
    · exact Bool.or_eq_true_iff.mpr (.inl (by simpa [rel.need] using skip))
    · exact Bool.or_eq_true_iff.mpr (.inr (rel.stop _ _ _ _ _ cv yes))
  cases eq : 136-n with
  | zero => exact start
  | succ d =>
    have h := (Bool.or_eq_true_iff.mp next).resolve_left (fun bad => by have := of_decide_eq_true bad;omega)
    rw [rel.need,rel.rows,motions,cache_eq,eq] at h
    exact Bool.and_eq_true_iff.mpr ⟨start,march_ok rel cv h⟩

end Seven.SwiftArms
