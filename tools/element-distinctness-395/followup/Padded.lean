import PEqualNP.Research395.Transfer
import Mathlib.Data.Nat.Find

/-! A total language with a bound at every sufficiently large integer input length. -/

namespace OpenGoat395.Research.Padded
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

/-- Read the largest complete canonical instance that fits. Extra bits are ignored. -/
def width (n : ℕ) := Nat.findGreatest (fun w => bits w ≤ n) n

def language : Language Bool := {x | ED (width x.length) x}

theorem width_fits (n : ℕ) : bits (width n) ≤ n :=
  Nat.findGreatest_spec (P := fun w => bits w ≤ n) (m := 0) (Nat.zero_le n) (Nat.zero_le n)

private theorem w_le_bits (w : ℕ) : w ≤ bits w := by
  have h := Nat.le_mul_of_pos_right (2*w) (Nat.two_pow_pos w)
  unfold bits
  omega

theorem le_width {w n : ℕ} (h : bits w ≤ n) : w ≤ width n :=
  Nat.le_findGreatest (le_trans (w_le_bits w) h) h

theorem next_too_large (n : ℕ) : n < bits (width n + 1) := by
  by_contra! h
  have := le_width h
  omega

theorem successive_ratio {w : ℕ} (hw : 0 < w) : bits (w+1) ≤ 4 * bits w := by
  unfold bits
  rw [pow_succ]
  have h : w+1 ≤ 2*w := by omega
  calc
    _ ≤ 2*(2*w)*(2^w*2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)
    _ = _ := by ring

private def empty : Circuit := ⟨[], 0⟩

private def pins (s n : ℕ) (hs : 0 < s) (i : Fin n) : Fin (s + empty.size) :=
  if hi : i.val < s then ⟨i.val, by omega⟩ else ⟨0, by omega⟩

private theorem agrees {s n : ℕ} (hs : 0 < s) (hn : s ≤ n) (x : List Bool)
    (i : ℕ) (hi : i < s) :
    (select (pins s n hs) (empty.wires x)).getD i false = x.getD i false := by
  rw [get_select _ _ (⟨i,by omega⟩ : Fin n)]
  simp [pins, hi, empty, Circuit.wires]

/-- Every bit length beyond one threshold has a lower bound in terms of the entire input,
including the ignored suffix. -/
theorem all_lengths (c : ℕ) :
    ∃ n0, ∀ n ≥ n0, ∀ C : Circuit, FanInTwo C →
      C.Decides language n → c*n < C.size := by
  obtain ⟨w0, hw⟩ := transfer 4 0 c
  refine ⟨bits (max w0 1), ?_⟩
  intro n hn C hc hd
  let w := width n
  have hmax : max w0 1 ≤ w := le_width hn
  have hpos : 0 < w := by omega
  have hs : 0 < bits w := by unfold bits; positivity
  have hr : n ≤ 4*bits w := (next_too_large n).le.trans (successive_ratio hpos)
  apply hw w (by omega) n empty C (pins (bits w) n hs) (fun _ => True) (fun y => y ∈ language)
    hr (by simp [empty, Circuit.size]) (by intro g hg; simp [empty] at hg) hc _ _
  · intro x _
    let y := select (pins (bits w) n hs) (empty.wires x)
    have hl : y.length = n := by simp [y, select]
    refine ⟨trivial, ?_⟩
    change ED (width y.length) y ↔ ED w x
    rw [hl]
    exact ED_congr (w := w) (fun i hi => agrees hs (width_fits n) x i hi)
  · exact fun y hy _ => hd y hy

theorem not_linear_SIZE (c : ℕ) : language ∉ SIZE (fun n => c*n) := by
  intro h
  obtain ⟨n0, hn⟩ := all_lengths c
  obtain ⟨C, hf, hs, hd⟩ := h n0
  exact (Nat.not_lt_of_ge hs) (hn n0 le_rfl C hf hd)

end OpenGoat395.Research.Padded
