import SevenPlus.HighScore
import SevenPlus.PaymentCuts
namespace Seven.Cuts.Early
open ClassTree

def positivePair (l : Strings) (u v : List V) :=
  0 < score u ∧ 0 < score v ∧ ∃ rest, l.Perm (u::v::rest)

def samePart (ks ss ws : Strings) (u v : List V) :=
  positivePair ks u v ∨
    ∃ w ∈ ws, ∃ ts, CyclePartition w ts ∧ ts.Sublist ss ∧ positivePair ts u v

private theorem somePositive (xs : Strings) (h : 0 < total score xs) :
    ∃ v ∈ xs, 0 < score v := by
  induction xs with
  | nil => simp [total] at h
  | cons x xs ih =>
    by_cases pos : 0 < score x
    · exact ⟨x,.head _,pos⟩
    rw [total_cons] at h
    obtain ⟨v,m,yes⟩ := ih (by omega)
    exact ⟨v,.tail _ m,yes⟩

private theorem extract (xs : Strings) (u : List V) (m : u ∈ xs) :
    ∃ rest, xs.Perm (u::rest) := by
  obtain ⟨a,b,e⟩ := List.append_of_mem m
  exact ⟨a++b,by rw [e];exact List.perm_middle⟩

theorem onlyOne (xs : Strings) (cap : ∀ u ∈ xs, score u ≤ 3)
    (no : ∀ u v, ¬positivePair xs u v) :
    total score xs ≤ 3 ∧
    (total score xs = 3 → ∃ u ∈ xs, score u = 3) := by
  by_cases zero : total score xs ≤ 0
  · constructor
    · omega
    · intro h; omega
  obtain ⟨x,m,pos⟩ := somePositive xs (by omega)
  obtain ⟨ys,k⟩ := extract xs x m
  have eq := Payment.permSum score k
  change total score xs = total score (x::ys) at eq
  rw [total_cons] at eq
  have h := cap x m
  have hlo : total score ys ≤ 0 := by
    by_cases le : total score ys ≤ 0
    · exact le
    obtain ⟨y,n,h'⟩ := somePositive ys (by omega)
    obtain ⟨zs,p⟩ := extract ys y n
    exact False.elim (no x y ⟨pos,h',zs,k.trans (p.cons _)⟩)
  exact ⟨by omega,fun h => ⟨x,m,by omega⟩⟩

theorem cycleCap (h : Forest ws ss ps as)
    (cap : ∀ u ∈ ss, score u ≤ 3)
    (no : ∀ w ∈ ws, ∀ ts, CyclePartition w ts → ts.Sublist ss →
      ∀ u v, ¬positivePair ts u v) :
    total score ss ≤ 3*(as.length:Int) := by
  induction h with
  | nil => simp [total]
  | skip _ _ _ ih => exact ih cap (fun w m => no w (.tail _ m))
  | @take w ts ws ss ps as _ split _ ih =>
    have here := (onlyOne ts (fun x m => cap x (List.mem_append_left _ m))
       (no w (.head _) ts split (List.sublist_append_left ..))).1
    have rest := ih (fun x m => cap x (List.mem_append_right _ m))
      (fun w m t split sub => no w (.tail _ m) t split (sub.trans (List.sublist_append_right ..)))
    rw [total_append]
    simp only [List.length_cons]
    omega

private theorem jointInfo (pair : positivePair ts u v) (sub : ts.Sublist l)
    (sp : simple cls ts.flatten) :
    0 < score u ∧ 0 < score v ∧ simple cls (u++v) ∧
      ∃ rest, l.Perm ([u,v]++rest) := by
  obtain ⟨hu,hv,other,perm⟩ := pair
  obtain ⟨outside,k⟩ := sub.exists_perm_append
  have t : ts.flatten.Perm ((u++v)++other.flatten) := by
    simpa [List.append_assoc] using perm.flatten
  have ok : simple cls ((u++v)++other.flatten) := (t.map cls).nodup_iff.mp sp
  unfold simple at ok
  rw [List.map_append,List.nodup_append] at ok
  refine ⟨hu,hv,ok.1,other++outside,?_⟩
  exact k.trans (List.Perm.append_right outside perm)

theorem joint (h : Ledger p ws ks ss ps as)
    (sp : simple cls p) (tree : attaches cls (hits cls p) ws) (pair : samePart ks ss ws u v) :
    0 < score u ∧ 0 < score v ∧ simple cls (u++v) ∧
      ∃ rest, (ks++ss).Perm ([u,v]++rest) := by
  rcases pair with kern | ⟨w,m,ts,cp,sub,yes⟩
  · exact jointInfo kern (List.sublist_append_left ..) (by rw [h.kernel.flatten]; exact sp)
  · have info := Payment.cycleInfo _ _ tree w m
    have simpleW : simple cls ts.flatten := (cp.perm.map cls).nodup_iff.mpr info.1
    exact jointInfo yes (sub.trans (List.sublist_append_right ..)) simpleW

theorem uncharged (h : Forest ws ss ps as) (none : as = []) :
    ss=[] ∧ ws=ps ∧ (ws.length:Int) ≤ total cycleCost ps := by
  induction h with
  | nil => simp [total]
  | skip pass lb _ ih =>
    obtain ⟨a,eq,lo⟩ := ih none
    refine ⟨a,by simp [eq],?_⟩
    rw [total_cons]
    simp only [List.length_cons]
    omega
  | take _ _ _ _ => cases none

end Seven.Cuts.Early
