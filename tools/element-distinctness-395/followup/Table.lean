import PEqualNP.Research395.Transfer

/-! Circuit lower bounds for checking a functional dependency on a binary table. -/

namespace OpenGoat395.Research.Table
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

/-- Two contiguous row-major columns. There are `2^w` keys of width `2*w`, then
`2^w` payloads of width `w`. Bit zero of each payload is its least significant bit. -/
def length (w : ℕ) := bits w + (2^w)*w

def value (w : ℕ) (s : List Bool) (i : Fin (2^w)) (b : Fin w) : Bool :=
  s.getD (bits w + (i.val*w+b.val)) false

def canonical (w : ℕ) (s : List Bool) : Prop :=
  ∀ i b, value w s i b = i.val.testBit b.val

def functional (w : ℕ) (s : List Bool) : Prop :=
  ∀ i j, key w s i = key w s j → value w s i = value w s j

theorem canonical_injective {w : ℕ} {s : List Bool} (hs : canonical w s) :
    Function.Injective (value w s) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · exact (hs i ⟨b,hb⟩).symm.trans ((congrFun h ⟨b,hb⟩).trans (hs j ⟨b,hb⟩))
  · have hp : 2^w ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hp), Nat.testBit_lt_two_pow (j.isLt.trans_le hp)]

/-- Two shared constants supply every bit in the payload column. -/
def constants : Circuit := ⟨[⟨.or, []⟩, ⟨.and, []⟩], 0⟩

private theorem constants_fan : FanInTwo constants := by
  intro g hg
  simp [constants] at hg
  rcases hg with rfl | rfl <;> simp

private def fill (n : ℕ) (v : Bool) : Fin (n + constants.size) :=
  ⟨if v then n+1 else n, by change _ < n+2; cases v <;> simp⟩

private def pins (w : ℕ) (z : Fin (length w)) : Fin (bits w + constants.size) :=
  if h : z.val < bits w then ⟨z.val, by omega⟩ else
    fill (bits w) (((z.val - bits w) / w).testBit ((z.val - bits w) % w))

private theorem const_wires (x : List Bool) :
    constants.wires x = (x ++ [false]) ++ [true] := rfl

private theorem get_fill (x : List Bool) (v : Bool) :
    (constants.wires x).getD (fill x.length v).val false = v := by
  cases v <;> simp [fill, const_wires, List.getD_eq_getElem?_getD]

private theorem coord_lt {k r : ℕ} (i : Fin r) (b : Fin k) : i.val*k+b.val < r*k := by
  calc
    _ < (i.val+1)*k := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right k i.isLt

private def encode (w : ℕ) (x : List Bool) := select (pins w) (constants.wires x)

private theorem key_encode {w : ℕ} {x : List Bool} (hx : x.length = bits w) :
    key w (encode w x) = key w x := by
  funext i b
  let k := i.val*(2*w)+b.val
  have hk : k < bits w := by simpa [bits, Nat.mul_comm (2*w) (2^w)] using coord_lt i b
  have hz : k < length w := by unfold length; omega
  change (select (pins w) (constants.wires x)).getD k false = x.getD k false
  rw [get_select _ _ (⟨k,hz⟩ : Fin (length w))]
  have hkx : k < x.length := hx ▸ hk
  simp [pins, hk, const_wires, List.getD_eq_getElem?_getD, List.getElem?_append, hkx]

private theorem canonical_encode {w : ℕ} {x : List Bool} (hx : x.length = bits w) :
    canonical w (encode w x) := by
  intro i b
  let u := i.val*w+b.val
  have hz : bits w+u < length w := Nat.add_lt_add_left (coord_lt i b) _
  change (select (pins w) (constants.wires x)).getD (bits w+u) false = _
  rw [get_select _ _ (⟨bits w+u,hz⟩ : Fin (length w))]
  have hd : u / w = i.val := by
    change (i.val*w+b.val)/w = i.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := b.isLt; omega), Nat.div_eq_of_lt b.isLt,
      Nat.zero_add]
  have hm : u % w = b.val := by simp [u, Nat.mod_eq_of_lt b.isLt]
  have he : pins w ⟨bits w+u,hz⟩ = fill (bits w) (i.val.testBit b.val) := by
    simp [pins, hd, hm]
  rw [he, ← hx, get_fill]

private theorem encoded_iff {w : ℕ} {x : List Bool} (hx : x.length = bits w) :
    functional w (encode w x) ↔ ED w x := by
  let y := encode w x
  have hv := canonical_injective (canonical_encode hx)
  have hk := key_encode hx
  rw [ed_iff_keys]
  constructor
  · intro h i j he
    exact hv (h i j (hk.symm ▸ he))
  · intro h i j he
    have hij : i = j := h (hk ▸ he)
    rw [hij]

/-- Even if a checker is required to work only on the single canonical payload column,
it needs superlinear size in the total number of key and payload bits. -/
theorem canonical_lower (c : ℕ) :
    ∃ w0, ∀ w ≥ w0, ∀ C : Circuit, FanInTwo C →
      DecidesOn C (length w) (canonical w) (functional w) → c * length w < C.size := by
  obtain ⟨w0, hw⟩ := transfer 2 2 c
  refine ⟨max w0 1, ?_⟩
  intro w hw' C hf hd
  apply hw w (by omega) (length w) constants C (pins w) _ _ _ _ constants_fan hf _ hd
  · unfold length bits
    rw [Nat.mul_comm (2^w) w]
    ring_nf
    omega
  · change 2 ≤ 2 * bits w
    have hwpos : 0 < w := by omega
    have h : 0 < bits w := by unfold bits; positivity
    omega
  · intro x hx
    exact ⟨canonical_encode hx, encoded_iff hx⟩

/-- The usual unpromised functional-dependency problem. -/
theorem total_lower (c : ℕ) :
    ∃ w0, ∀ w ≥ w0, ∀ C : Circuit, FanInTwo C →
      DecidesOn C (length w) (fun _ => True) (functional w) → c * length w < C.size := by
  obtain ⟨w0, hw⟩ := canonical_lower c
  exact ⟨w0, fun w h C hf hd => hw w h C hf (fun y hl _ => hd y hl trivial)⟩

end OpenGoat395.Research.Table
