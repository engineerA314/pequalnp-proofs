import CircuitAdapter
import CircuitLowerBound

namespace OpenGoat395
open PEqualNP.CircuitLowerBounds

private def inputAt (C : Circuit) {n : ℕ} (hn : 0 < n) (j slot : ℕ) : Fin (n + j) :=
  if hj : j < C.gates.length then
    ⟨pin C.gates[j] (n + j) slot, source_lt (by omega) _⟩
  else ⟨0, by omega⟩

/-- Preserve every original wire number. Append one constant-false gate for an absent output. -/
def toBinary (C : Circuit) {n : ℕ} (hn : 0 < n) : CircuitLowerBound.Circuit n where
  size := C.size + 1
  op j := if hj : j.val < C.gates.length then table C.gates[j.val] (n + j.val)
    else fun _ _ => false
  src₁ j := inputAt C hn j.val 0
  src₂ j := inputAt C hn j.val 1
  out := ⟨outWire C n, by unfold outWire; split <;> omega⟩

theorem toBinary_eval (C : Circuit) {n : ℕ} (hn : 0 < n)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) (x : Fin n → Bool) :
    (toBinary C hn).eval x = C.eval (List.ofFn x) := by
  let B := toBinary C hn
  change B.val x (outWire C n) = _
  apply output_eq C n x (B.val x) hfan
  · intro i hi
    rw [CircuitLowerBound.Circuit.val, dite_eq_left hi]
  · intro j hj
    rw [CircuitLowerBound.Circuit.val, dite_eq_right (by omega : ¬n + j < n)]
    have hs : n + j - n < B.size := by
      change n + j - n < C.gates.length + 1
      omega
    rw [dite_eq_left hs]
    simp [B, toBinary, inputAt, hj]
  · rw [CircuitLowerBound.Circuit.val, dite_eq_right (by omega : ¬n + C.size < n)]
    have hs : n + C.size - n < B.size := by change n + C.size - n < C.size + 1; omega
    rw [dite_eq_left hs]
    simp [B, toBinary, Circuit.size]

end OpenGoat395
