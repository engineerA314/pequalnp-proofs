import PEqualNP.Research395.Incidence
import PEqualNP.Research395.Bridge
import PEqualNP.Research395.Wiring

/-! These results require only Mathlib and the original OpenGoat definitions. -/
namespace OpenGoat395.Research.Native
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

/-- Candidate statement using only existing OpenGoat and Mathlib names. -/
theorem shared_wiring (n m : ℕ) (A C : Circuit) (p : Fin m → Fin (n+A.size))
    (ha : FanInTwo A) (hc : FanInTwo C) :
    ∃ D : Circuit, FanInTwo D ∧ D.size = A.size + C.size ∧
      ∀ x : List Bool, x.length = n →
        D.eval x = C.eval (List.ofFn (fun i => (A.wires x).getD (p i).val false)) :=
  ⟨splice n m A C p, splice_fan p ha hc, splice_size n m A C p, splice_eval A C p⟩

/-- Candidate statement of the rank lemma in Mathlib's own types. -/
theorem inequality_matrix (k t : ℕ) (ht : 2 ≤ t) :
    (Matrix.of (fun f g : Fin k → Fin t => if (∀ i, f i ≠ g i) then (1 : ℚ) else 0)).rank = t^k := by
  have hh : Matrix.of (fun f g : Fin k → Fin t => if (∀ i, f i ≠ g i) then (1 : ℚ) else 0) =
      DisjointRank.mat k t := by
    ext f g
    exact (DisjointRank.mat_apply f g).symm
  rw [hh, DisjointRank.full_rank k t ht]

end OpenGoat395.Research.Native
