import SevenPlus.EndLift
import SevenPlus.EndCombine
import SevenPlus.SlabProof

namespace Seven.FlyEnd
open EndCost EndNames

theorem lazy_eq (n : Nat) (f : Nat → α) : (lazy n f).read=f := by
  funext i
  simp only [lazy,build_eq]
  simp only [LongScan.Memo.read,Array.size_empty,Nat.not_lt_zero,↓reduceDIte]
  rfl

theorem stored (n : Nat) (f : Nat → α) (b : Bool) :
    ((if b then lazy else build) n f).read = f := by
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,lazy_eq,build_eq]

theorem placed (r : Step) : place r=⟨r,Slab.pack r.mask⟩ := by
  simp only [place,marks,build_eq]
  split <;> simp_all

def cardRows (d : Code) (g : Graph) (h : Nat → Int) (b : Bool) (v : Nat) :=
  (((choices g v b).filter (fun r => decide ((r.five:Int) ≤ d.ceiling-38))).map (step g h b)).mergeSort desc

theorem pack_eq (d g h b v) : (packMenu d g h b).read v=(cardRows d g h b v).map place := by
  simp only [packMenu,stored,cardRows]

theorem sorted (d g h b v) : (cardRows d g h b v).Pairwise (fun x y => desc x y=true) := by
  apply List.pairwise_mergeSort
  · intro a b c; simp only [desc,decide_eq_true_eq];omega
  · intro a b; simp only [desc,Bool.or_eq_true,decide_eq_true_eq];omega

theorem placed_mem (h : Nat → Int) (mem : r ∈ choices g v b) (five : (r.five:Int) ≤ d.ceiling-38) :
    step g h b r ∈ cardRows d g h b v := by
  simp only [cardRows,List.mem_mergeSort,List.mem_map,List.mem_filter]
  exact ⟨r,⟨mem,decide_eq_true five⟩,rfl⟩

abbrev Continues (p : Plan) (must : Bool) (v u : Nat) (s D : Int) (n f : Nat) :=
  stop p.card n s D=true ∧
  ∃ k, (must=false → march p k (p.light.read v) (Slab.pack u) (p.threshold-s) D n f=true) ∧
    (p.threshold < s+p.split → march p k (p.heavy.read v) (Slab.pack u) (p.threshold-s) D n f=true)

theorem extract (p : Plan) {xs : List Step} {r : Step} (cap : p.cap=p.card.ceiling) (fi : p.fives=(p.cap-38).toNat)
    (la : p.last=(175-p.cap).toNat) (ok : march p k (xs.map place) (Slab.pack u) (p.threshold-s) D n f=true)
    (ord : xs.Pairwise (fun a b=>desc a b=true)) (hit : r∈xs)
    (free : u &&& r.mask=0) (up : p.threshold<s+r.top)
    (go : good p.card (n+r.cost) (f+r.five) (D+r.drift)=true) :
    Continues p false r.next (u|||r.mask) (s+r.cash) (D+r.drift) (n+r.cost) (f+r.five) := by
  induction xs generalizing k with
  | nil => simp at hit
  | cons t xs ih =>
    cases k with
    | zero => simp [march] at ok
    | succ k =>
      rw [List.pairwise_cons] at ord
      have ord' : ¬t.top ≤ p.threshold-s := by
        cases List.mem_cons.mp hit with
        | inl e => subst t;omega
        | inr m => have := of_decide_eq_true (ord.1 _ m);omega
      simp only [List.map_cons,placed,march,ord',↓reduceIte,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hit with h|h
      · subst t
        have pos := of_decide_eq_true go
        rw [show 137-(n+r.cost)-(f+r.five) = 137-(n+r.cost+(f+r.five)) by omega] at pos
        have hp := ok.1
        rw [Slab.overlap_false free,Slab.join_ok,
            show p.threshold-s-r.cash=p.threshold-(s+r.cash) by omega,
            show p.threshold-(p.threshold-(s+r.cash))=s+r.cash by omega] at hp
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false] at hp
        obtain impossible|yes := hp
        · omega
        obtain ⟨⟨stopper,lt⟩,hv⟩ := yes
        refine ⟨?_,k,fun _=>lt,fun e=>hv.resolve_left (by omega)⟩
        obtain early|passed := stopper
        · apply decide_eq_true; left; omega
        · exact passed
      · exact ih ok.2 ord.2 h

structure Fit (p : Plan) (g : Graph) (h : Nat → Int) : Prop where
  cap : p.cap=p.card.ceiling
  fi : p.fives=(p.cap-38).toNat
  la : p.last=(175-p.cap).toNat
  split : p.split=g.limit-g.unit
  lt : ∀ v, p.light.read v=(cardRows p.card g h false v).map place
  hv : ∀ v, p.heavy.read v=(cardRows p.card g h true v).map place


theorem usable (p : Plan) (g : Graph) (b : Bool) (fit : Fit p g h)
    (cont : Continues p must v u s D n f)
    (light : must=true → b=true)
    (gt : p.threshold < s+(step g h b r).top) :
    ∃ k,march p k ((cardRows p.card g h b v).map place) (Slab.pack u) (p.threshold-s) D n f=true := by
  obtain ⟨_,k,l,t⟩ := cont
  have ready : march p k ((cardRows p.card g h b v).map place) (Slab.pack u) (p.threshold-s) D n f=true := by
    cases b
    · rw [fit.lt] at l
      exact l (Bool.eq_false_iff.mpr (fun e=>Bool.noConfusion (light e)))
    · rw [fit.hv,fit.split] at t
      apply t
      simp only [step,↓reduceIte] at gt
      omega
  exact ⟨k,ready⟩

theorem pickMarch (p : Plan) (g : Graph) (b : Bool) (fit : Fit p g h)
    (cont : Continues p must v u s D n f)
    (light : must=true → b=true) (mem : r∈choices g v b)
    (free : u &&& r.mask=0)
    (go : good p.card (n+EndCost.weight b) (f+r.five) (D+drift b r)=true)
    (gt : p.threshold < s+(step g h b r).top) :
    Continues p false r.next (u|||r.mask)
      (s+(r.value-toll g b)) (D+drift b r) (n+EndCost.weight b) (f+r.five) := by
  let a := step g h b r
  have five : (r.five:Int) ≤ p.card.ceiling-38 := by have := of_decide_eq_true go;omega
  have hit := placed_mem h mem five
  obtain ⟨k,ready⟩ := usable p g b fit cont light gt
  have ok := extract p (r:=a) fit.cap fit.fi fit.la ready (sorted p.card g h b v) hit free gt go
  exact ok
theorem paid (p : Plan) (g : Graph) (fit : Fit p g (ceilings g 4).read) (gen : generic g=true)
    (nn : 0 ≤ L) (sm : A<6 → L=0) (way : route g v u xs)
    (w : within g.fixed u) (lim : xs.length ≤ 137)
    (l : live p.card A L must n f D xs)
    (gt : p.threshold < s+money g xs)
    (cont : Continues p must v u s D n f) :
    s+money g xs ≤ p.card.x-(p.card.c.excess:Int)*A := by
  induction xs generalizing must n f D s u v with
  | nil =>
    rw [money,Int.add_zero]
    exact stopped l nn sm cont.1
  | cons edge xs ih =>
    obtain ⟨b,r⟩ := edge
    have bound := top_bound (xs:=xs) gen (by simp only [List.length_cons] at lim;omega) w way 4
    have next := pickMarch p g b fit cont l.1 way.1 way.2.2.1 l.2.1 (by omega)
    rw [money] at gt ⊢
    simp only [List.length_cons] at lim
    have h := ih way.2.2.2 (w.more _) (by omega) l.2.2 (by omega) next
    omega

theorem start (p : Plan) (g : Graph) (ok : launch p g=true) :
    Continues p p.card.heavy (first p.card.label) g.fixed 0 (p.card.ceiling+p.card.offset)
      p.card.cost (count p.card.label) := by
  simp only [launch,Bool.and_eq_true,Bool.or_eq_true] at ok
  simp only [Continues,Int.sub_zero]
  exact ⟨ok.1.1,50000,fun h=>ok.1.2.resolve_left (by simp [h]),fun _=>ok.2⟩

theorem marked (r : Item) : mark r=⟨r.value,r.next,Slab.pack r.mask⟩ := by
  simp only [mark,marks,build_eq]
  split <;> simp_all

theorem positive_ok (g : Graph) {xs : List Item}
    (ok : positiveRun g.limit (pool g) k (xs.map mark) (Slab.pack u) s=true) (depth : Nat) :
    rises g (extend g (ordered g) depth) u s xs = true := by
  induction k generalizing u xs s depth with
  | zero => simp [positiveRun] at ok
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons r rs =>
      by_cases low : s+r.value ≤ 0
      · simp [rises, low]
      simp only [List.map_cons,marked,positiveRun,low,↓reduceIte,Bool.and_eq_true] at ok
      rw [rises,ite_eq_right low,Bool.and_eq_true]
      refine ⟨?_,ih ok.2 depth⟩
      by_cases free : u &&& r.mask=0
      · have yes := ok.1
        rw [Slab.overlap_false free,Slab.join_ok] at yes
        simp only [Bool.false_or,Bool.and_eq_true] at yes
        unfold EndCost.positive
        apply Bool.or_eq_true_iff.mpr
        right
        refine Bool.and_eq_true_iff.mpr ⟨yes.1,?_⟩
        cases depth with
        | zero => rfl
        | succ n =>
          have nxt := yes.2
          have eq : (pool g).read r.next=((ordered g).read r.next).map mark := by
            simp only [pool,ordered,build_eq]
          rw [eq] at nxt
          exact ih nxt n
      · simp [EndCost.positive,free]

theorem accepted (g : Graph) (ok : fastGeneric g=true) : generic g=true := by
  obtain ⟨base,all⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨base,List.all_eq_true.mpr ?_⟩
  intro z hit
  have go := List.all_eq_true.mp all z hit
  let a := g.rows.read z
  change EndCost.positive g _ _ _ a=true
  by_cases low : a.value ≤ 0
  · simp [EndCost.positive, low]
  have pass := (Bool.or_eq_true_iff.mp go).resolve_left (by exact fun e=>low (of_decide_eq_true e))
  have hh := positive_ok g (xs:=[a]) pass 137
  simpa only [rises,Int.zero_add,low,↓reduceIte,Bool.and_true] using hh

structure Shift (g h : Graph) (b : Nat) : Prop where
  row : ∀ z, h.rows.read z = bump b (g.rows.read z)
  moves : ∀ v side r, r∈choices g v side → bump b r∈choices h v side
  unit : h.unit=g.unit-b
  fixed : h.fixed=g.fixed

theorem sameUsed (F G : Memo Item) (eq : ∀ z, F.read z=bump b (G.read z)) (xs) :
    used F xs=used G xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih => simp only [used,eq,bump,ih]

theorem choice_eq (g : Graph) (sets : Bool → Memo (List Item))
    (l : g.light=sets false) (h : g.heavy=sets true) (v b) :
    choices g v b = (sets b).read v := by
  cases b <;> simp [choices,l,h]

theorem entries (G H : Memo Item) (fa fb : Nat) (eq : fb=fa)
    (row : ∀ z, H.read z=bump b (G.read z))
    (mem : r ∈ (offers G fa side).read v) : bump b r ∈ (offer H fb side).read v := by
  rw [offers,build_eq,List.mem_filterMap] at mem
  obtain ⟨k,hit,ok⟩ := mem
  rw [eq,offer,stored,List.mem_filterMap]
  refine ⟨k,hit,?_⟩
  simp only [row,bump]
  dsimp only at ok
  split at ok
  · have e := Option.some.inj ok;subst r;simp [*]
  · cases ok

theorem shifted_of (g h : Graph) (b : Nat)
    (row : ∀ z, h.rows.read z = bump b (g.rows.read z))
    (fix : h.fixed=g.fixed) (unit : h.unit=g.unit-b)
    (l : h.light=offer h.rows h.fixed false) (hv : h.heavy=offer h.rows h.fixed true)
    (l' : g.light=offers g.rows g.fixed false) (hv' : g.heavy=offers g.rows g.fixed true) :
    Shift g h b := by
  refine ⟨row,?_,unit,fix⟩
  intro v side r mem
  rw [choice_eq g (offers g.rows g.fixed) l' hv'] at mem
  rw [choice_eq h (offer h.rows h.fixed) l hv]
  exact entries _ _ _ _ fix row mem

theorem shifted (d : Code) (b : Nat) (lim : Int) : Shift (graph d) (higher d b lim) b := by
  have row : ∀ z, (higher d b lim).rows.read z=bump b ((graph d).rows.read z) := by
    intro z; simp only [graph,higher,build_eq]
  exact shifted_of _ _ b row (sameUsed _ _ row d.label) rfl rfl rfl rfl rfl

def augment (b : Nat) (xs : Path) : Path := xs.map (fun a => (a.1,bump b a.2))
theorem augmented (sh : Shift g h b) (way : route g v u xs) :
    route h v u (augment b xs) := by
  induction xs generalizing v u with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨side,r⟩ := a
    obtain ⟨mem,⟨z,sm,eq⟩,fr,nxt⟩ := way
    exact ⟨sh.moves v side r mem,⟨z,sm,(sh.row z).trans (congrArg (bump b) eq)⟩,fr,ih nxt⟩

theorem live_more (l : live d A L must n f D xs) (b : Nat) :
    live (raised d b) A L must n f D (augment b xs) := by
  induction xs generalizing must n f D with
  | nil => exact l
  | cons a xs ih =>
    obtain ⟨side,r⟩ := a
    exact ⟨l.1,l.2.1,ih l.2.2⟩

theorem money_more (sh : Shift g h b) (l : live d A L must n f D xs) :
    money h (augment b xs) = money g xs + (b:Int)*(137-A-n) := by
  induction xs generalizing must n f D with
  | nil =>
    have eq := l.1
    simp [money,augment,show 137-A-(n:Int)=0 by omega]
  | cons a xs ih =>
    obtain ⟨side,r⟩ := a
    change (r.value+(b:Int))-toll h side + money h (augment b xs) = _
    rw [ih l.2.2, money]
    rw [show 137-A-((n+EndCost.weight side:Nat):Int)=(137-A-n)-(EndCost.weight side:Int) by omega,Int.mul_sub]
    cases side <;> simp only [toll,EndCost.weight,Bool.false_eq_true,↓reduceIte,sh.unit] <;> omega

theorem plan_fits (d : Code) (g : Graph) : Fit (plan d g) g (ceilings g 4).read :=
  ⟨rfl,rfl,rfl,rfl,pack_eq _ _ _ false,pack_eq _ _ _ true⟩

theorem complete (d : Code) (g : Graph) (gen : generic g=true)
    (run : launch (plan d g) g=true)
    (nn : 0 ≤ L) (sm : A<6 → L=0) (aa : A ≤ d.ceiling-38)
    (len : xs.length ≤ 137) (way : route g (first d.label) g.fixed xs)
    (loc : live d A L d.heavy d.cost (count d.label) (d.ceiling+d.offset) xs) :
    money g xs ≤ d.x-(d.c.excess:Int)*A := by
  let p := plan d g
  by_cases gt : p.threshold < 0+money g xs
  · have res := paid p g (plan_fits d g) gen nn sm way (fun _ y=>y) len loc gt (start p g run)
    change 0+money g xs ≤ d.x-(d.c.excess:Int)*A at res
    omega
  · change ¬ d.x-(d.c.excess:Int)*(d.ceiling-38) < 0+money g xs at gt
    have le := Int.mul_le_mul_of_nonneg_left aa (show 0 ≤ (d.c.excess:Int) by omega)
    omega

theorem cancel (d : Code) (b : Nat) (A m : Int)
    (res : m+(b:Int)*(137-A-d.cost) ≤ (raised d b).x-((raised d b).c.excess:Int)*A) :
    m ≤ d.x-(d.c.excess:Int)*A := by
  simp only [raised,Int.natCast_add,Int.add_mul,Int.mul_sub] at res
  omega

theorem trial_ok (d : Code) (b : Nat) (lim : Int) (ok : trial d b lim=true) : Back d := by
  intro r a A L c
  let g := higher d b lim
  let e := raised d b
  obtain ⟨ge,run⟩ := Bool.and_eq_true_iff.mp ok
  have gen := accepted g ge
  obtain ⟨xs,len,pay,way,loc⟩ := routeStart c
  have tr := shifted d b lim
  have launchWay : route g (first e.label) g.fixed (augment b xs) := by
    rw [show g.fixed=(graph d).fixed from tr.fixed]
    exact augmented tr way
  have high := c.suffix (r++a) ⟨[],rfl⟩
  have ht := c.height
  have nn := c.nonneg
  have aa : A ≤ d.ceiling-38 := by omega
  have len' : (augment b xs).length ≤ 137 := by simpa only [augment,List.length_map] using len
  have res := complete e g gen run nn c.small aa len' launchWay (live_more loc b)
  change payment d r a ≤ _
  rw [←pay]
  apply cancel d b A
  rw [← money_more tr loc]
  exact res

theorem priced_ok (d : Code) (ok : priced d=true) : gate d=true ∧ Back d := by
  simp only [priced,Bool.and_eq_true,Bool.or_eq_true] at ok
  refine ⟨ok.1,?_⟩
  rcases ok.2 with ((a|b)|c)|d0
  · exact trial_ok _ _ _ a.2
  · exact trial_ok _ _ _ b.2
  · exact trial_ok _ _ _ c
  · exact EndCost.valid_ok d d0

theorem combine (xs ys : List Code) (x : xs.all priced=true) (y : ys.all priced=true) :
    (xs++ys).all priced=true := by simp only [List.all_append,x,y,Bool.true_and]

theorem allShort (ds : List Code) (labels : cover 30 ds=true)
    (ok : ds.all priced=true) : Reflection.ShortPrices := by
  have each : ∀ d ∈ ds, gate d=true ∧ Back d :=
    fun d hit => priced_ok d (List.all_eq_true.mp ok d hit)
  exact shortPrices ds labels (List.all_eq_true.mpr (fun d h => (each d h).1))
    (fun d h => (each d h).2)

end Seven.FlyEnd
