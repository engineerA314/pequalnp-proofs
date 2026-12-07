import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.Crown_aux
open PEqualNP.CircuitLowerBounds
def row : List Nat := [254,253,251,247,239,223,191,127]
def table (i j : Fin 8) : Bool := (row.getD i.val 0).testBit j.val
def gateList : List Gate := [
  ⟨.or,[0,8]⟩,
  ⟨.or,[1,9]⟩,
  ⟨.or,[2,10]⟩,
  ⟨.or,[3,11]⟩,
  ⟨.or,[4,12]⟩,
  ⟨.or,[5,13]⟩,
  ⟨.or,[6,14]⟩,
  ⟨.or,[7,15]⟩,
  ⟨.and,[16,17]⟩,
  ⟨.or,[16,17]⟩,
  ⟨.and,[18,19]⟩,
  ⟨.or,[18,19]⟩,
  ⟨.and,[20,21]⟩,
  ⟨.or,[20,21]⟩,
  ⟨.and,[22,23]⟩,
  ⟨.or,[22,23]⟩,
  ⟨.and,[25,27]⟩,
  ⟨.or,[24,26]⟩,
  ⟨.or,[32,33]⟩,
  ⟨.or,[25,27]⟩,
  ⟨.and,[29,31]⟩,
  ⟨.or,[28,30]⟩,
  ⟨.or,[36,37]⟩,
  ⟨.or,[29,31]⟩,
  ⟨.and,[35,39]⟩,
  ⟨.or,[34,38]⟩,
  ⟨.or,[40,41]⟩]
def circuit : Circuit := ⟨gateList,42⟩
theorem witness_size : circuit.size = 27 := by decide
end PEqualNP.Outside.Crown_aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.Crown : PEqualNP.Represents.RepSizeAtMost PEqualNP.Outside.Crown_aux.table 32 := by
  refine ⟨PEqualNP.Outside.Crown_aux.circuit, ?_, ?_, ?_⟩
  · intro gate hg
    simp only [PEqualNP.Outside.Crown_aux.circuit, PEqualNP.Outside.Crown_aux.gateList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
