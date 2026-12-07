import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.InnerProduct_aux
open PEqualNP.CircuitLowerBounds
def row : List Nat := [0,170,204,102,240,90,60,150]
def table (i j : Fin 8) : Bool := (row.getD i.val 0).testBit j.val
def gateList : List Gate := [
  ⟨.or,[3,5]⟩,
  ⟨.or,[2,4]⟩,
  ⟨.or,[16,17]⟩,
  ⟨.and,[14,18]⟩,
  ⟨.or,[3,6]⟩,
  ⟨.or,[1,4]⟩,
  ⟨.or,[20,21]⟩,
  ⟨.and,[13,22]⟩,
  ⟨.or,[5,6]⟩,
  ⟨.or,[1,2]⟩,
  ⟨.or,[24,25]⟩,
  ⟨.and,[11,26]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[2,28]⟩,
  ⟨.or,[4,29]⟩,
  ⟨.and,[15,30]⟩,
  ⟨.or,[16,28]⟩,
  ⟨.and,[9,32]⟩,
  ⟨.or,[2,7]⟩,
  ⟨.or,[20,34]⟩,
  ⟨.and,[10,35]⟩,
  ⟨.or,[4,7]⟩,
  ⟨.or,[24,37]⟩,
  ⟨.and,[12,38]⟩,
  ⟨.or,[19,23]⟩,
  ⟨.or,[27,40]⟩,
  ⟨.or,[31,41]⟩,
  ⟨.or,[33,42]⟩,
  ⟨.or,[36,43]⟩,
  ⟨.or,[39,44]⟩]
def circuit : Circuit := ⟨gateList,45⟩
theorem witness_size : circuit.size = 30 := by decide
end PEqualNP.Outside.InnerProduct_aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.InnerProduct : PEqualNP.Represents.RepSizeAtMost PEqualNP.Outside.InnerProduct_aux.table 32 := by
  refine ⟨PEqualNP.Outside.InnerProduct_aux.circuit, ?_, ?_, ?_⟩
  · intro gate hg
    simp only [PEqualNP.Outside.InnerProduct_aux.circuit, PEqualNP.Outside.InnerProduct_aux.gateList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
