import OrbitData
import OrbitBookProof
import OrbitSource
import FluxCover
import FluxRun
import Check29
import Check33
namespace Seven.PositiveBridge.High.Orbit

theorem grade_valid : valid grade := by
  intro f h
  simp only [grade,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  unfold approved
  simp only [h.1.1.1,Bool.false_eq_true,↓reduceIte,payable,Bool.and_eq_true,beq_iff_eq,
    saves,h.1.1.2]
  exact ⟨⟨Sprint.sound f h.2,h.1.2⟩,True.intro⟩

theorem chunk_done (h : valid ok) (m : check ok zs) : secure (names zs) := by
  intro xs s mem
  obtain ⟨z,i,eq⟩:=List.mem_map.mp mem
  have first : xs=(load z).lead++xs.drop 20 := by simp [load,eq]
  exact blocks s h first (List.all_eq_true.mp m _ i)

theorem join {x y : List Path} (a : secure x) (b : secure y) : secure (x++y) :=
  fun xs h k=>(List.mem_append.mp k).elim (a xs h) (b xs h)

def listedAll (ys : List Path) :=
  let lookup:=Std.HashSet.ofList ys
  stems.toList.all lookup.contains

theorem verified (block : secure ys) (pass : listedAll ys) : DenseTests := by
  intro q cfg j m pos _ _ d _ _ rs y op
  have budget:=Twin.improved cfg (Flux.sharpen cfg Flux.paid.1 Flux.complete) Twin.ok33 Twin.ok29
  have s:=source cfg budget m pos d op
  have h:=List.all_eq_true.mp pass _ (Std.HashSet.mem_toList.mpr s.survived.prefix20)
  have k:=Std.HashSet.mem_ofList.mp (Std.HashSet.contains_iff_mem.mp h)
  exact (block _ s (List.contains_iff_mem.mp k)).elim

end Seven.PositiveBridge.High.Orbit
