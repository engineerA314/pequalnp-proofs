import PEqualNP.Defs.MetaComplexity
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Semantics of reading OpenGoat gates using two wires in an acyclic binary circuit.
A missing or forward wire reads false, including when it is the circuit output.
-/

namespace OpenGoat395
open PEqualNP.CircuitLowerBounds

/-- Pick a valid fallback source. Its value is ignored for an unavailable wire. -/
def source (bound i : ℕ) : ℕ := if i < bound then i else 0

def masked (bound i : ℕ) (bit : Bool) : Bool := if i < bound then bit else false

def table (g : Gate) (bound : ℕ) (a b : Bool) : Bool :=
  match g.inputs with
  | [] => g.op.eval []
  | [i] => g.op.eval [masked bound i a]
  | i :: j :: _ => g.op.eval [masked bound i a, masked bound j b]

def pin (g : Gate) (bound j : ℕ) : ℕ := source bound (g.inputs.getD j 0)

theorem source_lt {bound : ℕ} (h : 0 < bound) (i : ℕ) : source bound i < bound := by
  by_cases hi : i < bound <;> simp [source, hi, h]

/-- The gate appended after the original program supplies a false output when needed. -/
def outWire (C : Circuit) (n : ℕ) : ℕ :=
  if C.output < n + C.size then C.output else n + C.size

def Agrees (u : ℕ → Bool) (bits : List Bool) : Prop :=
  ∀ i (hi : i < bits.length), u i = bits[i]

private theorem masked_source (u : ℕ → Bool) (bits : List Bool) (h : Agrees u bits) (i : ℕ) :
    masked bits.length i (u (source bits.length i)) = bits.getD i false := by
  by_cases hi : i < bits.length
  · simp [masked, source, hi, h i hi, List.getD_eq_getElem?_getD]
  · simp [masked, hi, List.getD_eq_getElem?_getD]

private theorem table_eval (u : ℕ → Bool) (bits : List Bool) (h : Agrees u bits)
    (g : Gate) (hg : g.inputs.length ≤ 2) :
    table g bits.length (u (pin g bits.length 0)) (u (pin g bits.length 1)) =
      g.op.eval (g.inputs.map (fun i => bits.getD i false)) := by
  obtain ⟨op, ins⟩ := g
  cases ins with
  | nil => rfl
  | cons i rest =>
    cases rest with
    | nil => simp [table, pin, masked_source u bits h]
    | cons j rest =>
      cases rest with
      | nil => simp [table, pin, masked_source u bits h]
      | cons k rest => simp at hg

private def step (bits : List Bool) (g : Gate) : List Bool :=
  bits ++ [g.op.eval (g.inputs.map fun i => bits.getD i false)]

private theorem agrees_snoc {u : ℕ → Bool} {bits : List Bool} (h : Agrees u bits)
    {v : Bool} (hv : u bits.length = v) : Agrees u (bits ++ [v]) := by
  intro i hi
  by_cases hb : i < bits.length
  · simpa [List.getElem_append_left hb] using h i hb
  · have he : i = bits.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      omega
    subst i
    simpa using hv

private theorem agrees_run (u : ℕ → Bool) (gs : List Gate) (bits : List Bool)
    (hb : Agrees u bits) (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hg : ∀ j (hj : j < gs.length),
      u (bits.length + j) = table gs[j] (bits.length + j)
        (u (pin gs[j] (bits.length + j) 0)) (u (pin gs[j] (bits.length + j) 1))) :
    Agrees u (gs.foldl step bits) := by
  induction gs generalizing bits with
  | nil => exact hb
  | cons g gs ih =>
    apply ih
    · apply agrees_snoc hb
      have he := hg 0 (by simp)
      simpa using he.trans (by
        simpa using table_eval u bits hb g (hfan g (by simp)))
    · intro a ha
      exact hfan a (List.mem_cons_of_mem _ ha)
    · intro j hj
      have he := hg (j + 1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at he
      simpa [step, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he

private theorem run_length (gs : List Gate) (bits : List Bool) :
    (gs.foldl step bits).length = bits.length + gs.length := by
  induction gs generalizing bits with
  | nil => simp
  | cons g gs ih => simp [ih, step, Nat.add_left_comm, Nat.add_comm]

/-- Any valuation satisfying the gate equations agrees with the OpenGoat circuit on all inputs. -/
theorem output_eq (C : Circuit) (n : ℕ) (x : Fin n → Bool) (u : ℕ → Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hin : ∀ i (hi : i < n), u i = x ⟨i, hi⟩)
    (hg : ∀ j (hj : j < C.gates.length),
      u (n + j) = table C.gates[j] (n + j)
        (u (pin C.gates[j] (n + j) 0)) (u (pin C.gates[j] (n + j) 1)))
    (hfalse : u (n + C.size) = false) :
    u (outWire C n) = C.eval (List.ofFn x) := by
  have hx : Agrees u (List.ofFn x) := by
    intro i hi
    simpa using hin i (by simpa using hi)
  have hw : Agrees u (C.wires (List.ofFn x)) :=
    agrees_run u C.gates _ hx (fun g hm => (hfan g hm).2) (by simpa using hg)
  have hl : (C.wires (List.ofFn x)).length = n + C.size := by
    change (C.gates.foldl step (List.ofFn x)).length = n + C.gates.length
    rw [run_length, List.length_ofFn]
  unfold Circuit.eval outWire
  by_cases ho : C.output < n + C.size
  · have hi : C.output < (C.wires (List.ofFn x)).length := hl ▸ ho
    simp [ho, List.getD_eq_getElem?_getD, hi, hw _ hi]
  · have hi : (C.wires (List.ofFn x)).length ≤ C.output := by omega
    simp [ho, hfalse, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem flat_bit {m k : ℕ} (x : Fin (m * k) → Bool) (i : Fin m) (b : Fin k) :
    (List.ofFn x).getD (i.val * k + b.val) false = x (finProdFinEquiv (i, b)) := by
  have hi : i.val * k + b.val = (finProdFinEquiv (i, b)).val := by
    change i.val * k + b.val = b.val + k * i.val
    ac_rfl
  have lookup (t : Fin (m * k)) : (List.ofFn x).getD t.val false = x t := by
    simp [List.getD_eq_getElem?_getD, t.isLt]
  rw [hi]
  exact lookup _

/-- Row-major bit addresses express exactly injectivity of the list of words. -/
theorem flat_distinct {m k : ℕ} (x : Fin (m * k) → Bool) :
    Function.Injective (fun (i : Fin m) (b : Fin k) => x (finProdFinEquiv (i, b))) ↔
      ∀ i j : ℕ, i < m → j < m → i ≠ j → ∃ b : ℕ, b < k ∧
        (List.ofFn x).getD (i * k + b) false ≠ (List.ofFn x).getD (j * k + b) false := by
  classical
  constructor
  · intro hinj i j hi hj hij
    by_contra! h
    apply hij
    have he : (fun b : Fin k => x (finProdFinEquiv ((⟨i, hi⟩ : Fin m), b))) =
          (fun b : Fin k => x (finProdFinEquiv ((⟨j, hj⟩ : Fin m), b))) := by
      funext b
      exact (flat_bit x ⟨i, hi⟩ b).symm.trans ((h b b.isLt).trans (flat_bit x ⟨j, hj⟩ b))
    exact congrArg Fin.val (hinj he)
  · intro h i j he
    apply Fin.ext
    by_contra hne
    obtain ⟨b, hb, hbad⟩ := h i j i.isLt j.isLt hne
    apply hbad
    exact (flat_bit x i ⟨b, hb⟩).trans ((congrFun he ⟨b, hb⟩).trans (flat_bit x j ⟨b, hb⟩).symm)

end OpenGoat395
