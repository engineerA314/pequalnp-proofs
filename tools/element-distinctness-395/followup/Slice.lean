import PEqualNP.Research395.Transfer

/-! Dual-rail encoding on a single fixed Hamming layer. -/
namespace OpenGoat395.Research.Slice
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

def code (x : List Bool) := x ++ x.map Bool.not

def covers (lo hi : List Bool) : Prop := ∀ i, lo.getD i false = true → hi.getD i false = true

/-- The monotone closure of accepted dual-rail words. -/
def target (w : ℕ) (y : List Bool) : Prop :=
  ∃ x : List Bool, x.length = bits w ∧ ED w x ∧ covers (code x) y

theorem monotone {w : ℕ} {y z : List Bool} (h : covers y z) : target w y → target w z := by
  rintro ⟨x,hx,hed,hxy⟩
  exact ⟨x,hx,hed, fun i hi => h i (hxy i hi)⟩

theorem code_weight (x : List Bool) : (code x).count true = x.length := by
  have aux (s : List Bool) : s.count true + (s.map Bool.not).count true = s.length := by
    induction s with
    | nil => simp
    | cons b s ih => cases b <;> simp at * <;> omega
  simpa [code] using aux x

private theorem first (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (code x).getD i false = x[i] := by
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_append,hi]

private theorem second (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (code x).getD (x.length+i) false = !x[i] := by
  simp [code,List.getD_eq_getElem?_getD,hi]

theorem antichain {x y : List Bool} (hlen : x.length = y.length) (h : covers (code x) (code y)) :
    x=y := by
  apply List.ext_getElem hlen
  intro i hi hj
  have h1 := h i
  have h2 := h (x.length+i)
  rw [first x i hi,first y i hj] at h1
  rw [second x i hi,hlen,second y i hj] at h2
  cases he : x[i] <;> cases hf : y[i] <;> simp_all

theorem target_code {w : ℕ} {x : List Bool} (hx : x.length = bits w) :
    target w (code x) ↔ ED w x := by
  constructor
  · rintro ⟨z,hz,he,h⟩
    exact antichain (hz.trans hx.symm) h ▸ he
  · exact fun h => ⟨x,hx,h,fun _ hh => hh⟩

private def negGate (i : ℕ) : Gate := ⟨.not,[i]⟩
private def encoder (n : ℕ) : Circuit := ⟨(List.range n).map negGate,0⟩

private theorem enc_size (n : ℕ) : (encoder n).size = n := by simp [encoder,Circuit.size]
private theorem enc_fan (n : ℕ) : FanInTwo (encoder n) := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  simp [negGate]

private theorem wires (x : List Bool) (k : ℕ) (hk : k ≤ x.length) :
    (encoder k).wires x = x ++ (x.take k).map Bool.not := by
  induction k with
  | zero => simp [encoder,Circuit.wires]
  | succ k ih =>
    have h := ih (by omega)
    have hi : k < x.length := by omega
    have step : (encoder (k+1)).wires x = (encoder k).wires x ++
        [!((encoder k).wires x).getD k false] := by
      simp [encoder,Circuit.wires,List.range_succ,List.foldl_append,negGate,GateOp.eval]
    rw [step, h, List.take_succ_eq_append_getElem hi, List.map_append]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi,List.append_assoc]

private def pins (n : ℕ) : Fin (2*n) → Fin (n+(encoder n).size) :=
  Fin.cast (by rw [enc_size, two_mul])

private theorem selected (n : ℕ) (x : List Bool) (hx : x.length = n) :
    select (pins n) ((encoder n).wires x) = code x := by
  have hw : (encoder n).wires x = code x := by simpa [code,← hx] using wires x n hx.ge
  rw [hw]
  apply List.ext_getElem
  · simp [select,code,hx,two_mul]
  · intro i hi hj
    simp only [select, List.getElem_ofFn]
    simp [pins,List.getD_eq_getElem?_getD,hj]

/-- A monotone target with a superlinear lower bound even when correctness is required
only on the middle layer. The conclusion holds for the full fan-in-two AND/OR/NOT basis. -/
theorem middle_lower (c : ℕ) :
    ∃ w0, ∀ w ≥ w0, ∀ C : Circuit, FanInTwo C →
      DecidesOn C (2*bits w) (fun y => y.count true = bits w) (target w) →
      c*(2*bits w) < C.size := by
  obtain ⟨w0,hw⟩ := transfer 2 1 c
  refine ⟨w0,?_⟩
  intro w h C hf hd
  apply hw w h _ (encoder (bits w)) C (pins (bits w)) _ _ le_rfl (by simp [enc_size])
    (enc_fan _) hf _ hd
  intro x hx
  rw [selected _ x hx]
  exact ⟨(code_weight x).trans hx,target_code hx⟩

end OpenGoat395.Research.Slice
