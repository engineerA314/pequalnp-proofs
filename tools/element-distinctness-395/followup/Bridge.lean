import PEqualNP.Research395.Front
import PEqualNP.Research395.Problem
import Mathlib.Logic.Equiv.Fin.Basic

namespace OpenGoat395.Research.Front
open Communication
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

private theorem addr {m k : ℕ} (i : Fin m) (b : Fin k) : i.val*k+b.val < m*k := by
  calc
    _ < (i.val+1)*k := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left b.isLt _
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

private theorem half_at (v : ℕ) (x : Half v) (i : Fin (2^v)) (b : Fin (2*(v+1))) :
    (halfBits v x).getD (i.val * (2*(v+1)) + b.val) false = x i b := by
  have hl (z : Fin (2^v*(2*(v+1)))) :
      (halfBits v x).getD z.val false =
        x (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 := by
    simp [halfBits,List.getD_eq_getElem?_getD,z.isLt]
  have hh : i.val*(2*(v+1))+b.val = (finProdFinEquiv (i,b)).val := by
    change _ = b.val + (2*(v+1))*i.val
    ac_rfl
  rw [hh, hl (finProdFinEquiv (i,b))]
  simp

/-- The split used by the communication model is the actual row-major bit layout of the desk. -/
theorem split_ED (v : ℕ) (x y : Half v) :
    ED (v+1) (input v x y) ↔ Function.Injective (Sum.elim x y) := by
  have hs : 2^v+2^v = 2^(v+1) := by rw [pow_succ]; omega
  let e : Fin (2^v) ⊕ Fin (2^v) ≃ Fin (2^(v+1)) := finSumFinEquiv.trans (finCongr hs)
  let K := Table.key (v+1) (input v x y)
  have he : K ∘ e = Sum.elim x y := by
    funext z b
    cases z with
    | inl i =>
      change (halfBits v x ++ halfBits v y).getD (i.val*(2*(v+1))+b.val) false = x i b
      have h : i.val*(2*(v+1))+b.val < (halfBits v x).length := by simpa [halfBits] using addr i b
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append, h] using half_at v x i b
    | inr i =>
      change (halfBits v x ++ halfBits v y).getD ((2^v+i.val)*(2*(v+1))+b.val) false = y i b
      have hl : (halfBits v x).length = 2^v*(2*(v+1)) := by simp [halfBits]
      rw [Nat.add_mul,Nat.add_assoc]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append,hl] using half_at v y i b
  rw [Table.ed_iff_keys, ← he]
  constructor
  · exact fun h => h.comp e.injective
  · intro h i j hij
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    exact congrArg e (h hij)

/-- Gate bound stated against the exact native distinctness predicate. The shared circuit
sees the whole input and may have arbitrary fan-out. -/
theorem native_shared_lower (v l r s : ℕ) (A : Circuit) (hf : FanInTwo A)
    (left : Half v → List Bool → Fin l) (right : Half v → List Bool → Fin r)
    (out : Fin l → Fin r → Bool)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      let z := gateValues A (input v x y)
      out (left x z) (right y z) = true ↔ ED (v+1) (input v x y))
    (hs : min l r ≤ 2^s) :
    (v+2)*2^v ≤ 2*A.size+s :=
  shared_gates v l r s A hf left right out
    (fun x y hx hy => (ok x y hx hy).trans (split_ED v x y)) hs

end OpenGoat395.Research.Front
