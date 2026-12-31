import SevenPlus.TerminalTrace
namespace Seven.Reflection
open ClassTree Prefix

def fives (rs : List Row) := (rs.filter (fun r => r.2 == 5)).length

private theorem collect (x : Config) (mn : x.minimal) (rs : List Row) (l : List V)
    (pk : packed rs) (eq : x.p = l ++ states rs)
    (entry : ∀ r ts, rs = r::ts → entrySeam l r.1) :
    ∃ hs : List Omission, hs.length = fives rs ∧ (∀ h ∈ hs, validOmission x h) ∧
      hs.Pairwise (disjointLosses x) ∧
      (∀ h ∈ hs, ∀ c, hits cls l c → hits cls h.1 c) := by
  induction rs generalizing l with
  | nil => exact ⟨[],rfl,by simp,by simp,by simp⟩
  | cons r rs ih =>
    have size := headSize r rs pk
    have tail : packed rs := by cases rs with
      | nil => trivial
      | cons t ts => exact pk.2.2
    have heavy : ∀ t ts, rs = t :: ts → 2 ≤ delta (last r) t.1 := by
      intro t ts e
      rw [e] at pk
      have d := pk.2.1
      unfold seam at d; omega
    have next : ∀ t ts, rs = t :: ts → entrySeam (l ++ visits r) t.1 := by
      intro t ts e ys y ep
      obtain ⟨front,endR⟩ := rear r size.1
      rw [endR,←List.append_assoc] at ep
      have same := congrArg List.reverse ep
      simp at same
      have := heavy t ts e
      grind
    have out : exitSeam (last r) (states rs) := by
      intro y ys ep
      cases rs with
      | nil => simp [states] at ep
      | cons t ts =>
        obtain ⟨u,eu,_⟩ := endpoints t (headSize t ts tail).1
        have := heavy t ts rfl
        simp [eu] at ep
        grind
    have all : x.p = l ++ visits r ++ states rs := by simpa [List.append_assoc] using eq
    obtain ⟨hs,len,valid,disjoint,contains⟩ := ih _ tail all next
    have smaller : ∀ h ∈ hs, ∀ c, hits cls l c → hits cls h.1 c := by
      intro h m c hc
      apply contains h m c
      simpa [hits] using Or.inl hc (b := hits cls (visits r) c)
    by_cases five : r.2 = 5
    · let item : Omission := (l ++ states rs,cls (omitted r))
      have ok := omission x mn l (states rs) r five all (entry _ _ rfl) out
      have sep : ∀ h ∈ hs, disjointLosses x item h := by
        intro h m c seen
        rw [all] at seen
        unfold hits at seen
        rw [List.map_append,List.mem_append] at seen
        rcases seen with seen | seen
        · exact .inr (contains h m c seen)
        · left; simp only [item,hits,List.map_append,List.mem_append]; exact .inr seen
      refine ⟨item::hs,by simp [fives,five,len],?_,List.pairwise_cons.mpr ⟨sep,disjoint⟩,?_⟩
      · intro h m
        rcases List.mem_cons.mp m with rfl|m
        · exact ok
        · exact valid h m
      · intro h m c seen
        rcases List.mem_cons.mp m with rfl|m
        · simp only [item,hits,List.map_append,List.mem_append]; exact .inl seen
        · exact smaller h m c seen
    · exact ⟨hs,by simp [fives,five,len],valid,disjoint,smaller⟩

theorem Profile.fivesCost (h : Profile x rs b) (mn : x.minimal) :
    (fives rs : Int) ≤ attached x := by
  obtain ⟨hs,len,v,d,_⟩ := collect x mn rs [] h.packedRows h.represents.symm
    (by simp [entrySeam])
  have t := omissionCost x hs v d
  rw [len] at t
  exact t

theorem Profile.traceFives (h : Profile x rs b) (mn : x.minimal)
    (long : 31 ≤ units (terminal rs)) :
    ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
    ∃ t z, (terminal rs).map (token f) = Beginnings.fixed :: t ∧
      28 ≤ t.length ∧ Beginnings.Trace Beginnings.root t z ∧
      38 + (t.filter (fun r => r.2 == 5)).length ≤ z.score ∧
      31 ≤ 1+t.length+z.heavy := by
  obtain ⟨f,inj,small,t,z,e,n,tr,w,c⟩ := h.traceExact long
  have all := h.fivesCost mn
  have limit := h.budget
  unfold slack at limit
  have eq := congrArg (fun ys : List Beginnings.Row =>
    (ys.filter (fun r => r.2 == 5)).length) e
  simp [List.filter_map,token,Function.comp_def,Beginnings.fixed] at eq
  have counts : fives rs = fives b + fives (terminal rs) := by
    have k := congrArg fives h.split
    simpa [fives,List.filter_append] using k
  unfold fives at counts all
  exact ⟨f,inj,small,t,z,e,n,tr,by omega,by omega⟩

end Seven.Reflection
