import PEqualNP.Defs.MetaComplexity

/-! Composition of a shared multi-output front end and an OpenGoat circuit. -/

namespace OpenGoat395.Research
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

/-- Wire numbers below `m` select an output of the first circuit. All other numbers
keep their offset from the first gate of the second circuit. -/
def rewire {m k : ℕ} (p : Fin m → Fin k) (i : ℕ) : ℕ :=
  if h : i < m then (p ⟨i, h⟩).val else k + (i - m)

private def moved {m k : ℕ} (p : Fin m → Fin k) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (rewire p)⟩

/-- Run `A` once. Each input of `C` may select any input or gate wire of `A`,
with repetitions. The designated single output of `A` is immaterial. -/
def splice (n m : ℕ) (A C : Circuit) (p : Fin m → Fin (n + A.size)) : Circuit :=
  ⟨A.gates ++ C.gates.map (moved p), rewire p C.output⟩

theorem splice_size (n m : ℕ) (A C : Circuit) (p : Fin m → Fin (n + A.size)) :
    (splice n m A C p).size = A.size + C.size := by simp [splice, Circuit.size]

theorem splice_fan {n m : ℕ} {A C : Circuit} (p : Fin m → Fin (n + A.size))
    (ha : FanInTwo A) (hc : FanInTwo C) : FanInTwo (splice n m A C p) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
    simpa [moved] using hc g' hg'

private def gateVal (s : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => s.getD i false)
private def step (s : List Bool) (g : Gate) := s ++ [gateVal s g]

private theorem len_fold (gs : List Gate) (s : List Bool) :
    (gs.foldl step s).length = s.length + gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => simp [ih, step, Nat.add_comm, Nat.add_left_comm]

theorem wires_length (A : Circuit) (x : List Bool) :
    (A.wires x).length = x.length + A.size := len_fold _ _

/-- The input observed by the back circuit. -/
def select {m k : ℕ} (p : Fin m → Fin k) (s : List Bool) : List Bool :=
  List.ofFn (fun i => s.getD (p i).val false)

private theorem get_rewire {m k : ℕ} (p : Fin m → Fin k) (s tail : List Bool)
    (hs : s.length = k) (i : ℕ) :
    (s ++ tail).getD (rewire p i) false = (select p s ++ tail).getD i false := by
  by_cases hi : i < m
  · have hlt : (p ⟨i, hi⟩).val < s.length := hs ▸ (p ⟨i, hi⟩).isLt
    simp [rewire, hi, select, List.getD_eq_getElem?_getD, List.getElem?_append, hlt]
  · simp [rewire, hi, select, List.getD_eq_getElem?_getD, List.getElem?_append, hs]

private theorem val_rewire {m k : ℕ} (p : Fin m → Fin k) (s tail : List Bool)
    (hs : s.length = k) (g : Gate) :
    gateVal (s ++ tail) (moved p g) = gateVal (select p s ++ tail) g := by
  unfold gateVal moved
  simp only [List.map_map, Function.comp_def, get_rewire p s tail hs]

private theorem run_rewire {m k : ℕ} (p : Fin m → Fin k) (s : List Bool) (hs : s.length = k)
    (gs : List Gate) (tail : List Bool) :
    ∃ t, (gs.map (moved p)).foldl step (s ++ tail) = s ++ t ∧
      gs.foldl step (select p s ++ tail) = select p s ++ t := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    simpa only [List.map_cons, List.foldl_cons, step, val_rewire p s tail hs, List.append_assoc]
      using ih (tail ++ [gateVal (select p s ++ tail) g])

theorem splice_eval {n m : ℕ} (A C : Circuit) (p : Fin m → Fin (n + A.size))
    (x : List Bool) (hx : x.length = n) :
    (splice n m A C p).eval x = C.eval (select p (A.wires x)) := by
  have hs : (A.wires x).length = n + A.size := by rw [wires_length, hx]
  obtain ⟨t, ht, hu⟩ := run_rewire p (A.wires x) hs C.gates []
  simp only [List.append_nil] at ht hu
  change ((A.gates ++ C.gates.map (moved p)).foldl step x).getD _ false =
    (C.gates.foldl step _).getD _ false
  rw [List.foldl_append]
  change ((C.gates.map (moved p)).foldl step (A.wires x)).getD (rewire p C.output) false = _
  rw [ht, hu, get_rewire p _ t hs]

end OpenGoat395.Research
