import OrbitBook
import OrbitRushProof
namespace Seven.PositiveBridge.High.Orbit

def valid (ok : Approval) := ∀ f, ok f=true → approved f=true

theorem noArrive {cards : List WholeGate.Code} (s : Gravity xs) (h : valid ok) : arrived ok cards xs=false := by
  unfold arrived
  rw [s.survived.possible,Bool.not_true,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro m
  obtain ⟨f,_,v⟩:=List.any_eq_true.mp m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  have payment:=spends (p:=xs) (t:=[]) (a:=[]) (b:=[]) (u:=[]) s (by simp) (h f v.2) v.1.1
  simp only [List.isEmpty_nil,↓reduceIte,Int.sub_zero,List.nil_append,
    show total f []=0 from rfl,Int.add_zero] at payment
  omega

theorem tuned (h : Terms w xs p t) : Terms (tune w k) xs p t :=
  ⟨h.partialPay,h.allPay⟩

theorem tune_grid (g : Field) (p t : Path) (f : WholeGate.Code) (fn : Path → Bool) (k : Nat) :
    (tune (priced g p t f fn k) k).grid=g := by simp only [tune,priced]

theorem conflict (h : valid ok) (z : Program) (nz : z.lead≠[])
    (s : Current ex w xs z.lead [] u a b seen band)
    (yes : script ok z w n a b seen band) : False := by
  induction n generalizing u a b seen band with
  | zero=>cases yes
  | succ n ih=>
    have endok:=noArrive (cards:=z.extra) s.gravity h
    have e : xs=(z.lead++a.more.reverse)++u++b.more := by simpa using s.split
    have someLead : z.lead++a.more.reverse≠[]:=by simp [nz]
    rw [script] at yes
    split at yes
    · obtain ⟨last,next⟩:=Bool.and_eq_true_iff.mp yes
      by_cases empty : u=[]
      · subst u;rw [close s] at last;cases last
      split at next
      · obtain bad|⟨l,x,eq⟩:=List.eq_nil_or_concat u
        · exact empty bad
        rw [List.concat_eq_append] at eq
        rw [eq] at s
        obtain ⟨j,m,k⟩:=currentRear s
        exact ih k (List.all_eq_true.mp next _ m)
      · cases u with
        | nil=>exact empty rfl
        | cons x l=>
          obtain ⟨j,m,k⟩:=currentFront s
          exact ih k (List.all_eq_true.mp next _ m)
    · exact run_reject (ex:=ex) s.gravity e someLead (by exact s.grid) (unpaid endok) yes
    · rename_i k c key
      obtain ⟨pre,run⟩:=Bool.and_eq_true_iff.mp yes
      obtain ⟨fit,approved⟩:=Bool.and_eq_true_iff.mp pre
      have applied : fits c (b.more++(z.lead++a.more.reverse)):=fit
      rw [charged_eq (c:=c) (w:=tune (priced w.grid (z.lead++a.more.reverse) b.more c (arrived ok z.extra) k) k) rfl] at run
      have pay:=paid (g:=w.grid) (mode:=k) s.gravity endok (h c approved) applied
      exact run_reject (ex:=ex) s.gravity e someLead ((tune_grid w.grid _ _ c _ k).trans s.grid) (tuned (k:=k) pay) run

theorem blocks (s : Gravity xs) (h : valid ok) (e : xs=z.lead++u)
    (pass : inspect ok (build ex) z) : False := by
  simp only [inspect,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at pass
  have nz : z.lead≠[] := by intro eq; rw [eq] at pass; cases pass.1
  have split : xs=z.lead++u++[] := by simp [e]
  have bit:=limits_ok (ex:=ex) s split
  obtain bad|go:=pass.2
  · exact notZero bit bad
  apply conflict h z nz (ex:=ex) (xs:=xs) (u:=u) _ go
  refine ⟨s,rfl,unpaid (noArrive s h),by simp [left,right,e],?_,?_,?_,?_,bit⟩
  · simpa only [left,right,endpoints] using segmentArc s.survived split nz
  · simp only [left,List.reverse_nil,List.append_nil]
    exact ⟨rfl,rfl,rfl,[],[],rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,[],[],rfl,rfl⟩
  · simpa only [List.append_nil] using clear s split

def secure (leads : List Path) := ∀ xs, Gravity xs → xs.take 20 ∈ leads → False

theorem reliable (h : valid ok) (m : test ok ex zs) : secure (zs.map Program.lead) := by
  intro xs s mem
  obtain ⟨z,i,eq⟩:=List.mem_map.mp mem
  have first : xs=z.lead++xs.drop 20 := by simp [eq]
  exact blocks s h first (List.all_eq_true.mp m _ i)

end Seven.PositiveBridge.High.Orbit
