import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.FiveDistinct_aux
open PEqualNP.CircuitLowerBounds
def row : List Nat := [38,250,81,156,71,81,38,250]
def table (i j : Fin 8) : Bool := (row.getD i.val 0).testBit j.val
def gateList : List Gate := [
  ⟨.or,[11,15]⟩,
  ⟨.or,[0,6]⟩,
  ⟨.or,[9,10]⟩,
  ⟨.or,[13,18]⟩,
  ⟨.and,[17,19]⟩,
  ⟨.or,[8,14]⟩,
  ⟨.or,[18,21]⟩,
  ⟨.and,[4,22]⟩,
  ⟨.or,[2,5]⟩,
  ⟨.or,[12,21]⟩,
  ⟨.and,[24,25]⟩,
  ⟨.or,[10,16]⟩,
  ⟨.or,[12,27]⟩,
  ⟨.and,[3,28]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.or,[12,16]⟩,
  ⟨.or,[9,32]⟩,
  ⟨.or,[31,33]⟩,
  ⟨.and,[30,34]⟩,
  ⟨.or,[20,23]⟩,
  ⟨.or,[26,36]⟩,
  ⟨.or,[29,37]⟩,
  ⟨.or,[35,38]⟩]
def circuit : Circuit := ⟨gateList,39⟩
theorem witness_size : circuit.size = 24 := by decide
end PEqualNP.Outside.FiveDistinct_aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.FiveDistinct : PEqualNP.Represents.RepSizeAtMost PEqualNP.Outside.FiveDistinct_aux.table 32 := by
  refine ⟨PEqualNP.Outside.FiveDistinct_aux.circuit, ?_, ?_, ?_⟩
  · intro gate hg
    simp only [PEqualNP.Outside.FiveDistinct_aux.circuit, PEqualNP.Outside.FiveDistinct_aux.gateList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
