import SevenPlus.Rows
namespace Beginnings.ForestMasks

def words := (orders 6 [1,2,3,4,5,6]).map (0::·)
def codebook := words.toArray
def ids := Std.HashMap.ofList words.zipIdx

def mark (w : Word) : Nat :=
  let i := ids[w]?.getD 0
  if codebook[i]? == some w then 1 <<< i else 0

def marks : List Word → Nat
  | [] => 0
  | w::ws => mark w ||| marks ws

theorem mark_sound (h : (mark w).testBit i=true) : codebook[i]?=some w := by
  dsimp only [mark] at h
  split at h
  · rename_i e
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at h
    rw [←h]
    exact beq_iff_eq.mp e
  · simp at h

theorem marks_sound (h : (marks xs).testBit i=true) : ∃ w∈xs,codebook[i]?=some w := by
  induction xs with
  | nil => simp [marks] at h
  | cons x xs ih =>
    rw [marks,Nat.testBit_or] at h
    simp only [Bool.or_eq_true] at h
    rcases h with hit | later
    · exact ⟨x,.head _,mark_sound hit⟩
    · obtain ⟨w,m,e⟩ := ih later
      exact ⟨w,.tail _ m,e⟩

def Safe (seen : Nat) (s : State) :=
  ∀ i, seen.testBit i=true → ∃ w ∈ s.taken,codebook[i]?=some w

theorem initial (s : State) : Safe (marks s.taken.toList) s := by
  intro i h
  obtain ⟨w,m,e⟩ := marks_sound h
  exact ⟨w,by simpa using m,e⟩

theorem disjoint (h : Safe seen s) (fresh : xs.all (fun c=> !s.taken.contains c)=true) :
    seen &&& marks xs=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bit
  obtain ⟨x,hx,ex⟩ := h i (Bool.and_eq_true_iff.mp bit).1
  obtain ⟨w,m,e⟩ := marks_sound (Bool.and_eq_true_iff.mp bit).2
  have same := Option.some.inj (ex.symm.trans e)
  have f := List.all_eq_true.mp fresh w m
  simp [←same,Std.HashSet.mem_iff_contains.mp hx] at f

theorem advanced (h : Safe seen s) (e : Edge) :
    Safe (seen ||| marks (claims e.2)) (advance s e.1 e.2) := by
  intro i bit
  simp only [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with old | new
  · obtain ⟨w,m,eq⟩ := h _ old
    exact ⟨w,Std.HashSet.mem_insertMany_list.mpr (.inl m),eq⟩
  · obtain ⟨w,m,eq⟩ := marks_sound new
    exact ⟨w,Std.HashSet.mem_insertMany_list.mpr (.inr (List.contains_iff_mem.mpr m)),eq⟩

def remember (f : Word → α) : List Word → Std.HashMap Word α
  | [] => ∅
  | w::ws => (remember f ws).insert w (f w)

def fetch (f : Word → α) (t : Std.HashMap Word α) (w : Word) : α :=
  match t[w]? with
  | some x => x
  | none => f w

theorem fetch_eq (f : Word → α) (xs : List Word) (w : Word) :
    fetch f (remember f xs) w=f w := by
  induction xs with
  | nil => simp [remember,fetch]
  | cons x xs ih =>
    unfold fetch at ih ⊢
    rw [remember,Std.HashMap.getElem?_insert]
    by_cases e : x=w <;> simp [e,ih]

end Beginnings.ForestMasks
