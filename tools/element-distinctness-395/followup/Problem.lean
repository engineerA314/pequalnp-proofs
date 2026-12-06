import PEqualNP.Defs.MetaComplexity

/-! The recorded native bit layout and predicates, independent of the lower-bound proof. -/
namespace OpenGoat395.Research
open PEqualNP.CircuitLowerBounds

def bits (w : ℕ) := 2 * w * 2^w

def ED (w : ℕ) (x : List Bool) : Prop :=
  ∀ i j : ℕ, i < 2^w → j < 2^w → i ≠ j → ∃ b : ℕ, b < 2*w ∧
    x.getD (i*(2*w)+b) false ≠ x.getD (j*(2*w)+b) false

def DecidesOn (C : Circuit) (m : ℕ) (care target : List Bool → Prop) : Prop :=
  ∀ y : List Bool, y.length = m → care y → (C.eval y = true ↔ target y)

/-- Bits beyond a complete list have no effect on distinctness. -/
theorem ED_congr {w : ℕ} {x y : List Bool}
    (h : ∀ i, i < bits w → x.getD i false = y.getD i false) : ED w x ↔ ED w y := by
  have addr (i b : ℕ) (hi : i < 2^w) (hb : b < 2*w) : i*(2*w)+b < bits w := by
    calc
      _ < (i+1)*(2*w) := by rw [Nat.succ_mul i (2*w)]; exact Nat.add_lt_add_left hb _
      _ ≤ (2^w)*(2*w) := Nat.mul_le_mul_right _ hi
      _ = _ := Nat.mul_comm _ _
  have go (X Y : List Bool) (he : ∀ i, i < bits w → X.getD i false = Y.getD i false)
      (H : ED w X) : ED w Y := by
    intro i j hi hj hij
    obtain ⟨b,hb,hd⟩ := H i j hi hj hij
    exact ⟨b,hb,by rwa [← he _ (addr i b hi hb), ← he _ (addr j b hj hb)]⟩
  exact ⟨go x y h, go y x (fun i hi => (h i hi).symm)⟩

namespace Table

def key (w : ℕ) (s : List Bool) (i : Fin (2^w)) (b : Fin (2*w)) : Bool :=
  s.getD (i.val*(2*w)+b.val) false

theorem ed_iff_keys (w : ℕ) (x : List Bool) : ED w x ↔ Function.Injective (key w x) := by
  constructor
  · intro h i j he
    apply Fin.ext
    by_contra hne
    obtain ⟨b, hb, hd⟩ := h i j i.isLt j.isLt hne
    exact hd (congrFun he ⟨b,hb⟩)
  · intro h i j hi hj hij
    by_contra! hbits
    have he : key w x ⟨i,hi⟩ = key w x ⟨j,hj⟩ := funext fun b => hbits b b.isLt
    exact hij (congrArg Fin.val (h he))

end Table
end OpenGoat395.Research
