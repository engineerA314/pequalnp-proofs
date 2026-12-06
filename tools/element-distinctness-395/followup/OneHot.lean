import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! A width obstruction for two separately computed one-hot indices. -/

namespace OpenGoat395.Research.Separate

def Cross {I A : Type*} (x y : I → A) : Prop := ∀ i j, x i ≠ y j

/-- On halves without internal duplicates, whole-list distinctness is cross-disjointness. -/
theorem injective_sum {I A : Type*} (x y : I → A) :
    Function.Injective (Sum.elim x y) ↔ Function.Injective x ∧ Function.Injective y ∧ Cross x y := by
  constructor
  · intro h
    exact ⟨fun _ _ he => Sum.inl.inj (h (a₁ := Sum.inl _) (a₂ := Sum.inl _) he),
      fun _ _ he => Sum.inr.inj (h (a₁ := Sum.inr _) (a₂ := Sum.inr _) he),
      fun i j he => by cases h (a₁ := Sum.inl i) (a₂ := Sum.inr j) he⟩
  · rintro ⟨hl, hr, h⟩ (i | i) (j | j) he
    · exact congrArg Sum.inl (hl he)
    · exact (h i j he).elim
    · exact (h j i he.symm).elim
    · exact congrArg Sum.inr (hr he)

private def rows {k t : ℕ} {A : Type*} (E : (Fin k × Bool × Fin t) ↪ A)
    (f : Fin k → Fin t) (i : Fin k) := E (i, false, f i)

private def probe {k t : ℕ} {A : Type*} (E : (Fin k × Bool × Fin t) ↪ A)
    (i : Fin k) (a : Fin t) (j : Fin k) := E (j, decide (j ≠ i), a)

private theorem rows_inj {k t : ℕ} {A : Type*} (E : (Fin k × Bool × Fin t) ↪ A)
    (f : Fin k → Fin t) : Function.Injective (rows E f) := by
  intro i j h
  exact congrArg Prod.fst (E.injective h)

private theorem probe_inj {k t : ℕ} {A : Type*} (E : (Fin k × Bool × Fin t) ↪ A)
    (i : Fin k) (a : Fin t) : Function.Injective (probe E i a) := by
  intro u v h
  exact congrArg Prod.fst (E.injective h)

private theorem cross_probe {k t : ℕ} {A : Type*} (E : (Fin k × Bool × Fin t) ↪ A)
    (f : Fin k → Fin t) (i : Fin k) (a : Fin t) :
    Cross (rows E f) (probe E i a) ↔ f i ≠ a := by
  constructor
  · intro h he
    apply h i i
    simp [rows, probe, he]
  · intro h u v he
    have hp := E.injective he
    have huv : u = v := congrArg Prod.fst hp
    subst v
    by_cases hui : u = i
    · subst u
      exact h (congrArg (fun z : Fin k × Bool × Fin t => z.2.2) hp)
    · have hb := congrArg (fun z : Fin k × Bool × Fin t => z.2.1) hp
      simp [hui] at hb

/-- The decoder is arbitrary. Its inputs are the separately selected locations in the
two one-hot blocks. The hypothesis requires correctness only on internally distinct halves. -/
theorem left_width {k t : ℕ} {A L R : Type*} [Fintype L]
    (E : (Fin k × Bool × Fin t) ↪ A)
    (left : (Fin k → A) → L) (right : (Fin k → A) → R) (dec : L → R → Prop)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      (dec (left x) (right y) ↔ Cross x y)) : t ^ k ≤ Fintype.card L := by
  have hin : Function.Injective (fun f => left (rows E f)) := by
    intro f g he
    funext i
    by_contra hne
    let y := probe E i (f i)
    have hg := (ok (rows E g) y (rows_inj E g) (probe_inj E i (f i))).2
      ((cross_probe E g i (f i)).2 (Ne.symm hne))
    change left (rows E f) = left (rows E g) at he
    rw [← he] at hg
    exact (cross_probe E f i (f i)).1 ((ok _ _ (rows_inj E f) (probe_inj E i (f i))).1 hg) rfl
  simpa using Fintype.card_le_of_injective _ hin

private theorem cross_comm {I A : Type*} (x y : I → A) : Cross x y ↔ Cross y x :=
  ⟨fun h i j => Ne.symm (h j i), fun h i j => Ne.symm (h j i)⟩

/-- At word width `2*(v+1)` there are `2^v` words on each side. Each one-hot
width is at least `2^((v+1)*2^v)`, even with unlimited local preprocessing. -/
theorem oneHot_width (v l r : ℕ)
    (left : (Fin (2 ^ v) → Fin (2 * (v+1)) → Bool) → Fin l)
    (right : (Fin (2 ^ v) → Fin (2 * (v+1)) → Bool) → Fin r) (dec : Fin l → Fin r → Prop)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      (dec (left x) (right y) ↔ Function.Injective (Sum.elim x y))) :
    2 ^ ((v+1) * 2 ^ v) ≤ l ∧ 2 ^ ((v+1) * 2 ^ v) ≤ r := by
  let E : (Fin (2^v) × Bool × Fin (2^(v+1))) ≃ (Fin (2*(v+1)) → Bool) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_bool]
      simp only [show 2*(v+1) = v + 1 + (v+1) by omega, pow_add, pow_one]
      ac_rfl)
  have h x y (hx : Function.Injective x) (hy : Function.Injective y) :
      dec (left x) (right y) ↔ Cross x y := by
    rw [ok x y hx hy, injective_sum]
    simp [hx, hy]
  have l' := left_width E.toEmbedding left right dec h
  have r' := left_width E.toEmbedding right left (fun j i => dec i j)
    (fun x y hx hy => (h y x hy hx).trans (cross_comm y x))
  simpa [← Nat.pow_mul] using And.intro l' r'

end OpenGoat395.Research.Separate
