import PEqualNP.Research395.Incidence
import PEqualNP.Research395.Transfer

/-! Lower bounds on the complete encoder into a named one-hot table, obtained by
composing that encoder with a small decoder for the listed edges or nonedges. -/

namespace OpenGoat395.Research.Incidence
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

/-- If the final one-hot table has a list of q edges or a list of q nonedges,
the shared encoder and 2q+2 gates together must exceed every linear bound.
There is no restriction at all on the number of isolated or unlisted labels. -/
theorem incidence_cost (c : ℕ) :
    ∃ w0, ∀ w ≥ w0, ∀ (l r : ℕ) (es : List (Fin l × Fin r)) (b : Bool) (A : Circuit)
      (p : Fin (l+r) → Fin (bits w + A.size)), FanInTwo A →
      (∀ x : List Bool, x.length = bits w → ∃ (i : Fin l) (j : Fin r),
        select p (A.wires x) = code i j ∧
        ((if b then !(decide ((i,j) ∈ es)) else decide ((i,j) ∈ es)) = true ↔ ED w x)) →
      c * bits w < A.size + 2 * es.length + 2 := by
  obtain ⟨w0,hw⟩ := PEqualNP.Outside.L_clb_395 c
  refine ⟨w0, ?_⟩
  intro w hlarge l r es b A p hf henc
  let C := decoder (pairs es) b
  have h := hw w hlarge (splice (bits w) (l+r) A C p) (splice_fan p hf (decoder_fan _ _)) (by
    intro x
    have hx : (List.ofFn x).length = bits w := List.length_ofFn
    obtain ⟨i,j,he,hok⟩ := henc (List.ofFn x) hx
    rw [splice_eval A C p _ hx,he]
    have len : (code i j).length = l+r := by simp [code]
    rw [show C.eval (code i j) = _ from decoder_eval (pairs es) b (code i j) len,hit_code]
    exact hok)
  change c * bits w < (splice (bits w) (l+r) A C p).size at h
  rw [splice_size,show C.size = _ from decoder_size (pairs es) b] at h
  simp only [pairs,List.length_map] at h
  cases b <;> simp at h <;> omega

private def diagonal (m : ℕ) : List (Fin m × Fin m) := (List.finRange m).map fun i => (i,i)

private theorem mem_diag {m : ℕ} (i j : Fin m) : (i,j) ∈ diagonal m ↔ i = j := by
  simp [diagonal,Prod.ext_iff]

/-- The crown is the complete bipartite graph minus the matching (i,i).
At width m = O(N), every circuit outputting *both* one-hot vectors for an
answer-preserving reduction on all ED inputs has superlinear size in N. -/
theorem crown_encoder_lower (a c : ℕ) :
    ∃ w0, ∀ w ≥ w0, ∀ (m : ℕ) (A : Circuit) (p : Fin (m+m) → Fin (bits w + A.size)),
      m ≤ a * bits w → FanInTwo A →
      (∀ x : List Bool, x.length = bits w → ∃ (i j : Fin m),
        select p (A.wires x) = code i j ∧ (i ≠ j ↔ ED w x)) →
      c * bits w < A.size := by
  obtain ⟨w0,hw⟩ := incidence_cost (c+2*a+2)
  refine ⟨max w0 1, ?_⟩
  intro w hw' m A p hm hf he
  have h := hw w (by omega) m m (diagonal m) true A p hf (by
    intro x hx
    obtain ⟨i,j,hcode,hok⟩ := he x hx
    exact ⟨i,j,hcode,by simpa [mem_diag] using hok⟩)
  have hpos : 0 < bits w := by
    have : 0 < w := by omega
    unfold bits
    positivity
  simp only [diagonal,List.length_map,List.length_finRange,Nat.add_mul,Nat.mul_assoc] at h
  omega

end OpenGoat395.Research.Incidence
