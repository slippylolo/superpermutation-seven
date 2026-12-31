import OrbitData
namespace Seven.PositiveBridge.High.Orbit

def parallel (ok : Approval) (xs : List (List Chunk)) :=
  let grid:=build false
  (xs.map (fun ys=>Task.spawn fun _=>ys.all (fun z=>inspect ok grid (load z)))).all (fun t=>t.get)

theorem parallel_ok (h : parallel ok xs) : check ok xs.flatten := by
  apply List.all_eq_true.mpr
  intro z m
  obtain ⟨zs,hz,v⟩:=List.mem_flatten.mp m
  have pass : zs.all (fun y=>inspect ok (build false) (load y)) = true :=
    List.all_eq_true.mp h _ (List.mem_map.mpr ⟨zs,hz,rfl⟩)
  exact List.all_eq_true.mp pass _ v
end Seven.PositiveBridge.High.Orbit
