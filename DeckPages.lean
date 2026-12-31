import JointDeck
namespace Seven.Except
def deckPages : List (Unit → List WholeGate.Code) :=
  [@Tables.DataA00, @Tables.DataA01, @Tables.DataA02, @Tables.DataA03,
  @Tables.DataA04, @Tables.DataA05, @Tables.DataA06, @Tables.DataA07,
  @Tables.DataA08, @Tables.DataA09, @Tables.DataA10, @Tables.DataA11,
  @Tables.DataA12, @Tables.DataA13, @Tables.DataA14, @Tables.DataA15,
  @Tables.DataA16, @Tables.DataA17, @Tables.DataA18, @Tables.DataA19,
  @Tables.DataA20, @Tables.DataA21, @Tables.DataA22, @Tables.DataA23,
  @Tables.DataA24, @Tables.DataA25, @Tables.DataA26, @Tables.DataA27,
  @Tables.DataA28, @Tables.DataA29, @Tables.DataA30, @Tables.DataA31,
  @Tables.DataA32, @Tables.DataA33, @Tables.DataA34, @Tables.DataA35,
  @Tables.DataA36, @Tables.DataA37, @Tables.DataA38, @Tables.DataT00,
  @Tables.DataT01, @Tables.DataT02, @Tables.DataT03, @Tables.DataT04]

def workDeck (pages : List (Unit → List WholeGate.Code)) :=
  (pages.map (fun get => Task.spawn (fun _ => (get ()).all jointTest))).all Task.get

private theorem allPages (h : workDeck ws = true) :
    (ws.flatMap fun get => get ()).all jointTest = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨get, hg, mem⟩ := List.mem_flatMap.mp hc
  have one : (get ()).all jointTest = true :=
    List.all_eq_true.mp h _ (List.mem_map.mpr ⟨get,hg,rfl⟩)
  exact List.all_eq_true.mp one c mem

private theorem source : (deckPages.flatMap fun get => get ()) = Tables.allPaths := by
  simp only [deckPages,List.flatMap_cons,List.flatMap_nil,List.append_nil,Tables.allPaths,
    Tables.tableA,Tables.tableT,List.append_assoc]

theorem combined (h : workDeck deckPages = true) : Tables.allPaths.all jointTest=true := by
  rw [← source]
  exact allPages h
end Seven.Except
