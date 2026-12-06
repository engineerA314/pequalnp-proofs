import WeisPort

theorem PEqualNP.Outside.L_clb_395 :
∀ c : ℕ, ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin (2 * w * 2 ^ w) → Bool,
    (C.eval (List.ofFn x) = true ↔
      ∀ i j : ℕ, i < 2 ^ w → j < 2 ^ w → i ≠ j →
        ∃ b : ℕ, b < 2 * w ∧
          (List.ofFn x).getD (i * (2 * w) + b) false ≠ (List.ofFn x).getD (j * (2 * w) + b) false)) →
  c * (2 * w * 2 ^ w) < C.size := by
  intro c
  obtain ⟨w0, hw⟩ := Filter.eventually_atTop.1 (CircuitLowerBound.superlinear ((c + 1 : ℕ) : ℝ))
  refine ⟨max w0 1, ?_⟩
  intro w hlarge C hfan hdec
  have hw1 : 0 < w := by omega
  have hn : 0 < 2 ^ w * (2 * w) := by positivity
  let B := OpenGoat395.toBinary C hn
  rw [Nat.mul_comm (2 * w) (2 ^ w)] at hdec
  have hed : ∀ x, B.eval x = Cslib.Circuits.Boolean.elementDistinctness (2 ^ w) (2 * w) x := by
    intro x
    rw [OpenGoat395.toBinary_eval C hn hfan x]
    apply Bool.eq_iff_iff.mpr
    change C.eval (List.ofFn x) = true ↔ decide (Function.Injective (Cslib.BitString.block x)) = true
    rw [decide_eq_true_eq]
    exact (hdec x).trans (OpenGoat395.flat_distinct x).symm
  have h := hw w (by omega) (CircuitLowerBound.layout w) B (CircuitLowerBound.computes_of_ed B hed)
  have hgate : (c + 1) * (2 * w * 2 ^ w) < C.size + 1 := by
    exact_mod_cast h
  have hbits : 0 < 2 * w * 2 ^ w := by positivity
  rw [Nat.add_mul, Nat.one_mul] at hgate
  omega
