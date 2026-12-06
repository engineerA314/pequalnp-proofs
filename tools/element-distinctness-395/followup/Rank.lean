import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Full rational rank of the matrix of coordinatewise inequality. -/

namespace OpenGoat395.Research.DisjointRank
open scoped BigOperators

private def off {t : ℕ} (a b : Fin t) : ℚ := 1 - (if a = b then 1 else 0)
private def invEntry {t : ℕ} (a b : Fin t) : ℚ :=
  1 / ((t : ℚ) - 1) - (if a = b then 1 else 0)

private theorem inverse_one {t : ℕ} (ht : 2 ≤ t) (a c : Fin t) :
    ∑ j, off a j * invEntry j c = if a = c then 1 else 0 := by
  classical
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have nz : (t : ℚ) - 1 ≠ 0 := by linarith
  have hsum : (∑ j, invEntry j c) = (t : ℚ) * (1 / ((t : ℚ)-1)) - 1 := by
    simp [invEntry, Finset.sum_sub_distrib]
  simp_rw [off, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, hsum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases he : a=c <;> simp [invEntry, he] <;> field_simp [nz]
  ring

abbrev Index (k t : ℕ) := Fin k → Fin t

def mat (k t : ℕ) : Matrix (Index k t) (Index k t) ℚ :=
  Matrix.of fun f g => ∏ i, off (f i) (g i)

private def inverse (k t : ℕ) : Matrix (Index k t) (Index k t) ℚ :=
  Matrix.of fun f g => ∏ i, invEntry (f i) (g i)

private theorem right_inverse (k t : ℕ) (ht : 2 ≤ t) : mat k t * inverse k t = 1 := by
  classical
  ext f g
  change (∑ z : Index k t, (∏ i, off (f i) (z i)) * (∏ i, invEntry (z i) (g i))) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin t) => off (f i) j * invEntry j (g i))]
  simp_rw [inverse_one ht]
  by_cases he : f=g
  · subst g
    simp
  · have hne : ∃ i, f i ≠ g i := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i,hi⟩ := hne
    rw [Matrix.one_apply, ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem full_rank (k t : ℕ) (ht : 2 ≤ t) : (mat k t).rank = t^k := by
  have h := Matrix.rank_mul_le_left (mat k t) (inverse k t)
  rw [right_inverse k t ht, Matrix.rank_one] at h
  exact le_antisymm (by simpa [Index] using Matrix.rank_le_card_width (mat k t))
    (by simpa [Index] using h)

theorem mat_apply {k t : ℕ} (f g : Index k t) :
    mat k t f g = if (∀ i, f i ≠ g i) then 1 else 0 := by
  classical
  change (∏ i, off (f i) (g i)) = _
  by_cases h : ∀ i, f i ≠ g i
  · simp [off, fun i => h i]
  · obtain ⟨i,hi⟩ : ∃ i, f i = g i := by simpa using h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [off,hi])

end OpenGoat395.Research.DisjointRank
