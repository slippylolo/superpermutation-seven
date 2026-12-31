import SevenPlus.MicroCycle

namespace Seven.Micro
open ShortHoles Prefix ClassTree

def five : List Token :=
  [(⟨0,1,2,3,4,5,6⟩,6), (⟨1,2,3,4,0,5,6⟩,6),
   (⟨2,3,4,0,1,5,6⟩,6), (⟨3,4,0,1,2,5,6⟩,6), (⟨4,0,1,2,3,5,6⟩,6)]

private theorem forced (x : Word) (j : Fin 5)
    (d : ∀ y ∈ row 5 x, ∀ z ∈ row 5 (advance x (5,j)), Apart y z) : j = 0 := by
  have casesJ : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  have apart (i k : Nat) (hi : i=0 ∨ i=1) (hk : k=0 ∨ k=4) :
      Apart (iter tau i x) (iter tau k (advance x (5,j))) := by
    apply d
    · rcases hi with rfl|rfl <;> simp [iter,row]
    · rcases hk with rfl|rfl <;> simp [iter,row]
  rcases casesJ with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact False.elim (apart 1 0 (by decide) (by decide) 0 rfl)
  · exact False.elim (apart 0 0 (by decide) (by decide) 1 rfl)
  · exact False.elim (apart 1 4 (by decide) (by decide) 5 rfl)
  · exact False.elim (apart 0 4 (by decide) (by decide) 6 rfl)

def allFull : Word → Nat → List Token
  | _, 0 => []
  | x, n+1 => (x,6) :: allFull (advance x (5,0)) n

private theorem fullHead (p : Step) (ps : List Step) (h : holes (p::ps) = 0) :
    p.1 = 5 ∧ holes ps = 0 := by
  rw [holes] at h
  omega

theorem fullTokens (x : Word) (ps : List Step)
    (h : holes ps = 0) (sp : (trace x ps).Pairwise Apart) :
    tokens x ps = allFull x ps.length := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    have t := fullHead (i,j) ps h
    have eq : i=5 := t.1
    subst i
    cases ps with
    | nil => rfl
    | cons q qs =>
      have step := (fullHead q qs t.2).1
      obtain ⟨_,tail,d⟩ := List.pairwise_append.mp sp
      have eq : j = 0 := forced x j (by
        intro a ha b hb
        apply d a ha b
        apply List.mem_append_left
        rw [step]
        exact hb)
      subst j
      change (x,6) :: tokens _ _ = (x,6) :: allFull _ _
      rw [ih _ t.2 tail]

theorem classifyFive (r : Row) (rs : List Row) (n : (r::rs).length = 5)
    (m : (states (r::rs)).length = 30) (h : Seams r r rs)
    (sp : simple cls (states (r::rs))) :
    normalized r.1 (r::rs) = five ∧
      (r::rs).map token = five.map (rename (labels (asWord r.1))) := by
  have ne : rs ≠ [] := by intro e; simp [e] at n
  obtain ⟨ps,_,v,t⟩ := encodeRoute (closedRoute h sp ne)
  have sz : ps.length = 5 := by
    simpa only [tokens_length,List.length_map,n] using congrArg List.length t
  have h0 := count_holes ps (asWord r.1)
  rw [sz,v,List.length_map,m] at h0
  have apart := normalize _ _ (v.symm ▸ asWord_simple _ sp)
  have eq := fullTokens unit ps (by omega) apart
  rw [sz] at eq
  change tokens unit ps = five at eq
  constructor
  · rw [normalized,←t,←tokens_name,name_unit,eq]
  · rw [←t,←eq,←tokens_name]
    rfl

def loss (w : List V) : Int := 5*cycleCost w + 1 - w.length

def smallProfile (w : List V) :=
  (cycleCost w = 6 ∧ loss w = 1) ∨
  ((cycleCost w = 11 ∨ cycleCost w = 13) ∧ loss w = 2)

theorem smallCycle (r : Row) (rs : List Row) (h : Seams r r rs)
    (sp : simple cls (states (r::rs))) (prof : smallProfile (states (r::rs))) :
    ∃ a b y, r::rs = a++b ∧ Route y (b++a) y ∧
      normalized y (b++a) ∈ five :: prototypes ∧
      (b++a).map token = (normalized y (b++a)).map (rename (labels (asWord y))) ∧
      ((loss (states (r::rs)) = 1 ∧ normalized y (b++a) = five) ∨
       (loss (states (r::rs)) = 2 ∧ Rises (r::rs).length (b++a) ∧
         normalized y (b++a) ∈ prototypes)) := by
  have cost := costProfile h
  rcases prof with ⟨c,d⟩|⟨c,d⟩
  · have n : (r::rs).length = 5 := by omega
    have m : (states (r::rs)).length = 30 := by unfold loss at d; omega
    have ne : rs ≠ [] := by intro e; simp [e] at n
    obtain ⟨eq,recon⟩ := classifyFive r rs n m h sp
    refine ⟨[],r::rs,r.1,rfl,?_⟩
    rw [List.append_nil,eq]
    exact ⟨closedRoute h sp ne,by simp,recon,.inl ⟨d,rfl⟩⟩
  · have raw : ((states (r::rs)).length : Int)-5*(r::rs).length = 4 := by
      unfold loss at d
      omega
    obtain ⟨a,b,y,eq,route,rise,mem,recon⟩ := microCycle r rs (profileOfCost h c raw) h sp
    exact ⟨a,b,y,eq,route,List.mem_cons_of_mem _ mem,recon,.inr ⟨d,rise,mem⟩⟩

end Seven.Micro
