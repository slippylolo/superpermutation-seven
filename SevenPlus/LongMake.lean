import SevenPlus.LongRoute
namespace Seven.LongScan
open Dense Prefix

def free (u : Nat) (xs : List Nat) := ∀ i ∈ xs, u.testBit i ≠ true
def covered (U u : Nat) (xs : List Nat) :=
  ∀ i, U.testBit i=true → u.testBit i=true ∨ i ∈ xs
def allowed (ok : Int → Bool) (x : Int) (rs : List Row) :=
  ∀ l r, rs=l++r → l≠[] → ok (x+Ends.D l)=true
def lower (y x Y : Int) (rs : List Row) :=
  Y ≤ y ∧ ∀ l r, rs=l++r → l≠[] → Y ≤ x+Ends.D l
def capped (c : WholeGate.Code) (b : Bool) (rs : List Row) :=
  ∀ l r, rs=l++r → cash c b r ≤ c.cap

theorem makePath (c : WholeGate.Code) (b : Bool) (rs : List Row)
    (v : Valid (prev::rs)) (nd : (ids b rs).Nodup)
    (f : free u (ids b rs)) (g : free c.mask (ids b rs))
    (accept : allowed ok x rs) (cap : capped c b rs) (y : Int) :
    ∃ U Y, covered U u (ids b rs) ∧ lower y x Y rs ∧
      Path (table c b) c.mask ok (Index.vId (last prev)) u x y rs.length U
        (cash c b rs) (x+Ends.D rs) Y := by
  induction rs generalizing prev u x y with
  | nil =>
    refine ⟨u,y,fun _ h => .inl h,⟨by omega,?_⟩,?_⟩
    · intro l r e ne
      cases l with
      | nil => contradiction
      | cons _ _ => cases e
    · simpa [cash,Ends.D,states] using Path.nil (t:=table c b) (mask:=c.mask) (ok:=ok)
        (Index.vId (last prev)) u x y
  | cons r rs ih =>
    let t := table c b
    let w := Index.vId r.1
    let info := t.get w r.2
    have okv := (Valid.parts (l:=[prev]) (r:=r::rs) v).2
    have sz := okv.sizes r (by simp)
    obtain ⟨j,hj,go⟩ := edge v
    obtain ⟨bits,pay,finish,distinct⟩ := actual c b r sz
    rw [ids_cons,List.nodup_append] at nd
    rw [ids_cons] at f g
    have fr (a : Nat) (h : free a (ids b [r] ++ ids b rs)) : fresh a info=true := by
      have dis := Fast.noMeet a info.mask (fun i hi hj =>
        h i (List.mem_append_left _ ((bits i).mp hj)) hi)
      have d : info.distinct=true := distinct nd.1
      simp [fresh,dis,d]
    have frees : free (u ||| info.mask) (ids b rs) := by
      intro i m h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim (f i (List.mem_append_right _ m)) (fun a => nd.2.2 _ ((bits i).mp a) _ m rfl)
    let X := x+4*(r.2:Int)-21
    have dEq (l) : x+Ends.D (r::l) = X+Ends.D l := by rw [Ends.D_cons];dsimp [X];omega
    have al := accept [r] rs rfl (by simp)
    rw [dEq,show Ends.D []=0 from rfl,Int.add_zero] at al
    have tailA : allowed ok X rs := by
      intro l p e _
      rw [←dEq]
      exact accept (r::l) p (by simp [e]) (by simp)
    have tailC : capped c b rs := fun l p e => cap (r::l) p (by simp [e])
    obtain ⟨U,Y,seen,low,next⟩ := ih okv nd.2.1 frees (fun i m=>g i (List.mem_append_right _ m))
      tailA tailC (min y X)
    refine ⟨U,Y,?_,⟨by have := low.1; omega,?_⟩,?_⟩
    · intro i h
      rw [ids_cons,List.mem_append]
      rcases seen i h with a|a
      · rw [Nat.testBit_or,Bool.or_eq_true] at a
        exact a.elim Or.inl (fun z => .inr (.inl ((bits i).mp z)))
      · exact .inr (.inr a)
    · intro l p e ne
      cases l with
      | nil => contradiction
      | cons z l =>
        obtain ⟨rfl,eqn⟩ := List.cons.inj (show r :: rs = z :: (l ++ p) from e)
        rw [dEq]
        by_cases a : l=[]
        · rw [a,show Ends.D []=0 from rfl];have := low.1;omega
        · exact low.2 l p eqn a
    · have h := cap [] (r::rs) rfl
      rw [cash_cons,←pay] at h ⊢
      rw [dEq,List.length_cons]
      rw [←finish] at next
      exact Path.step _ j _ hj sz.1 sz.2 w go info rfl (fr _ f) (fr _ g) al h next
end Seven.LongScan
