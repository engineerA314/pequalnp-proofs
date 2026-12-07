import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.FullProfiles_aux
open PEqualNP.CircuitLowerBounds
def row : List Nat := [186,115,79,208,11,223,168,51]
def table (i j : Fin 8) : Bool := (row.getD i.val 0).testBit j.val
def gateList : List Gate := [
  ⟨.or,[2,5]⟩,
  ⟨.and,[10,16]⟩,
  ⟨.or,[2,3]⟩,
  ⟨.or,[1,5]⟩,
  ⟨.or,[18,19]⟩,
  ⟨.and,[14,20]⟩,
  ⟨.or,[0,3]⟩,
  ⟨.or,[5,6]⟩,
  ⟨.or,[22,23]⟩,
  ⟨.and,[15,24]⟩,
  ⟨.or,[2,4]⟩,
  ⟨.or,[0,26]⟩,
  ⟨.or,[23,27]⟩,
  ⟨.and,[11,28]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[5,30]⟩,
  ⟨.or,[22,31]⟩,
  ⟨.and,[12,32]⟩,
  ⟨.or,[26,31]⟩,
  ⟨.and,[8,34]⟩,
  ⟨.or,[27,31]⟩,
  ⟨.and,[9,36]⟩,
  ⟨.or,[6,30]⟩,
  ⟨.or,[0,38]⟩,
  ⟨.and,[13,39]⟩,
  ⟨.or,[17,21]⟩,
  ⟨.or,[25,41]⟩,
  ⟨.or,[29,42]⟩,
  ⟨.or,[33,43]⟩,
  ⟨.or,[35,44]⟩,
  ⟨.or,[37,45]⟩,
  ⟨.or,[40,46]⟩]
def circuit : Circuit := ⟨gateList,47⟩
theorem witness_size : circuit.size = 32 := by decide
end PEqualNP.Outside.FullProfiles_aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.FullProfiles : PEqualNP.Represents.RepSizeAtMost PEqualNP.Outside.FullProfiles_aux.table 32 := by
  refine ⟨PEqualNP.Outside.FullProfiles_aux.circuit, ?_, ?_, ?_⟩
  · intro gate hg
    simp only [PEqualNP.Outside.FullProfiles_aux.circuit, PEqualNP.Outside.FullProfiles_aux.gateList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
