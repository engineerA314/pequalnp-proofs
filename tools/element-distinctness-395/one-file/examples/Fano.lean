import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.Fano_aux
open PEqualNP.CircuitLowerBounds
def row : List Nat := [11,22,44,88,49,98,69,128]
def table (i j : Fin 8) : Bool := (row.getD i.val 0).testBit j.val
def gateList : List Gate := [
  ⟨.or,[0,2]⟩,
  ⟨.or,[3,16]⟩,
  ⟨.and,[11,17]⟩,
  ⟨.or,[1,4]⟩,
  ⟨.or,[3,19]⟩,
  ⟨.and,[12,20]⟩,
  ⟨.or,[0,1]⟩,
  ⟨.or,[5,22]⟩,
  ⟨.and,[9,23]⟩,
  ⟨.or,[2,4]⟩,
  ⟨.or,[5,25]⟩,
  ⟨.and,[13,26]⟩,
  ⟨.or,[1,2]⟩,
  ⟨.or,[6,28]⟩,
  ⟨.and,[10,29]⟩,
  ⟨.or,[0,4]⟩,
  ⟨.or,[6,31]⟩,
  ⟨.and,[8,32]⟩,
  ⟨.or,[3,6]⟩,
  ⟨.or,[5,34]⟩,
  ⟨.and,[14,35]⟩,
  ⟨.and,[7,15]⟩,
  ⟨.or,[18,21]⟩,
  ⟨.or,[24,38]⟩,
  ⟨.or,[27,39]⟩,
  ⟨.or,[30,40]⟩,
  ⟨.or,[33,41]⟩,
  ⟨.or,[36,42]⟩,
  ⟨.or,[37,43]⟩]
def circuit : Circuit := ⟨gateList,44⟩
theorem witness_size : circuit.size = 29 := by decide
end PEqualNP.Outside.Fano_aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.Fano : PEqualNP.Represents.RepSizeAtMost PEqualNP.Outside.Fano_aux.table 32 := by
  refine ⟨PEqualNP.Outside.Fano_aux.circuit, ?_, ?_, ?_⟩
  · intro gate hg
    simp only [PEqualNP.Outside.Fano_aux.circuit, PEqualNP.Outside.Fano_aux.gateList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
