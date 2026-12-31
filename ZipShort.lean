import ZipFloorSound
namespace Seven.PositiveBridge.High.Zip
open WholeGate

def steady (c : Code) :=
  Sprint.payable c && c.excess == 0 && (c.score == 0 || Floor.verify c) &&
    decide ((137:Int)*c.unit + c.cap < (c.unit:Int)*(c.rows+1) + c.total + c.score)

theorem steady_ok (c : Code) (ok : steady c=true) : direct c=true := by
  simp only [steady,direct,Bool.and_eq_true] at *
  refine ⟨⟨ok.1.1,?_⟩,ok.2⟩
  by_cases e : c.score=0
  · simp [saves,e]
  have v := (Bool.or_eq_true_iff.mp ok.1.2).resolve_left (fun a=>e (eq_of_beq a))
  simp only [saves,e,↓reduceIte,Sole.stored_eq]
  exact Floor.valid c v

def steadyLow (cs : List Code) :=
  initial 142 27 27 (book cs) &&
    ((cs.map fun c=>Task.spawn (fun _=>steady c)).all fun t=>t.get)

theorem spawnedOK (cs : List α) (f : α → Bool) (c : α) (mem : c ∈ cs)
    (ok : ((cs.map fun x => Task.spawn (fun _=>f x)).all fun t => t.get)=true) : f c = true :=
  List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨c,mem,rfl⟩)

theorem fromSteady (ok : steadyLow cs=true) : lowTest cs=true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨walks (attempted a),List.all_eq_true.mpr ?_⟩
  intro c mem
  exact steady_ok c (spawnedOK cs steady c mem b)
end Seven.PositiveBridge.High.Zip
