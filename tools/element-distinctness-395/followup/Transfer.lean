import PEqualNP.Outside.L_clb_395
import PEqualNP.Research395.Wiring
import PEqualNP.Research395.Problem

namespace OpenGoat395.Research
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

/-- A uniform lower bound for any target admitting a shared, promise-preserving encoding.
The target length `m`, its promise, and the encoder may all depend on the width. -/
theorem transfer (a b c : ℕ) :
    ∃ w0, ∀ w ≥ w0, ∀ (m : ℕ) (A C : Circuit) (p : Fin m → Fin (bits w + A.size))
      (care target : List Bool → Prop),
      m ≤ a * bits w → A.size ≤ b * bits w → FanInTwo A → FanInTwo C →
      (∀ x : List Bool, x.length = bits w →
        let y := select p (A.wires x)
        care y ∧ (target y ↔ ED w x)) →
      DecidesOn C m care target → c * m < C.size := by
  obtain ⟨w0, hw⟩ := PEqualNP.Outside.L_clb_395 (c*a+b)
  refine ⟨w0, ?_⟩
  intro w hlarge m A C p care target hm ha hfa hfc henc hdec
  have hg := hw w hlarge (splice (bits w) m A C p) (splice_fan p hfa hfc) (by
    intro x
    have hx : (List.ofFn x).length = bits w := List.length_ofFn
    obtain ⟨hcare, htarget⟩ := henc (List.ofFn x) hx
    rw [splice_eval A C p _ hx]
    exact (hdec _ (by simp [select]) hcare).trans htarget)
  change (c*a+b) * bits w < (splice (bits w) m A C p).size at hg
  rw [splice_size, Nat.add_mul] at hg
  have hcm : c*m ≤ c*a*bits w := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left c hm
  omega

/-- Direct access to each selected input, including repeated references to the same gate. -/
theorem get_select {m k : ℕ} (p : Fin m → Fin k) (s : List Bool) (i : Fin m) :
    (select p s).getD i.val false = s.getD (p i).val false := by
  simp [select, List.getD_eq_getElem?_getD, i.isLt]


end OpenGoat395.Research
