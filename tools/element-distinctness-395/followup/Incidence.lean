import PEqualNP.Research395.Wiring

/-! A list of exceptional row/column pairs gives a small native one-hot decoder.
The decoder tests whether any pair has both bits active, even off the promise. -/

namespace OpenGoat395.Research.Incidence
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem step_and (w : List Bool) (i j : ℕ) :
    step w ⟨.and,[i,j]⟩ = w ++ [w.getD i false && w.getD j false] := by
  simp [step,GateOp.eval]

private theorem step_or (w : List Bool) (i j : ℕ) :
    step w ⟨.or,[i,j]⟩ = w ++ [w.getD i false || w.getD j false] := by
  simp [step,GateOp.eval]

private theorem keepsInput (gs : List Gate) (x : List Bool) :
    ∃ t, gs.foldl step x = x ++ t := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (step x g)
    exact ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ t, by
      simpa [step,List.append_assoc] using ht⟩

private theorem raw (C : Circuit) {x : List Bool} {i : ℕ} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  obtain ⟨t,ht⟩ := keepsInput C.gates x
  change (C.gates.foldl step x).getD i false = _
  simp [ht,List.getD_eq_getElem?_getD,List.getElem?_append,hi]

private def scan {n : ℕ} : List (Fin n × Fin n) → Circuit
  | [] => ⟨[⟨.or,[]⟩], n⟩
  | (i,j)::es =>
      let C := scan es
      ⟨C.gates ++ [⟨.and,[i.val,j.val]⟩, ⟨.or,[C.output,n+C.size]⟩],
        n+C.size+1⟩

private theorem scan_size {n : ℕ} (es : List (Fin n × Fin n)) :
    (scan es).size = 2*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    change ( (scan es).gates ++ [_,_]).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    change (scan es).size + _ = _
    omega

private theorem scan_fan {n : ℕ} (es : List (Fin n × Fin n)) : FanInTwo (scan es) := by
  induction es with
  | nil =>
    intro g hg
    simp [scan] at hg
    subst g
    simp
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    intro g hg
    change g ∈ (scan es).gates ++ [_,_] at hg
    rcases List.mem_append.mp hg with h | h
    · exact ih g h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp

/-- On arbitrary bit vectors, at least one listed pair has both endpoint bits set. -/
def hit {n : ℕ} (es : List (Fin n × Fin n)) (x : List Bool) : Bool :=
  es.any fun e => x.getD e.1.val false && x.getD e.2.val false

private theorem scan_eval {n : ℕ} (es : List (Fin n × Fin n)) (x : List Bool)
    (hx : x.length = n) : (scan es).eval x = hit es x := by
  induction es with
  | nil =>
    change (x ++ [false]).getD n false = false
    simp [List.getD_eq_getElem?_getD,hx]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    let C := scan es
    let w := C.wires x
    have wl : w.length = n+C.size := by simp [w,wires_length,hx]
    have ir : w.getD i.val false = x.getD i.val false := raw C (hx ▸ i.isLt)
    have jr : w.getD j.val false = x.getD j.val false := raw C (hx ▸ j.isLt)
    have old : C.output < w.length := by
      cases es with
      | nil => simp [C,scan,wl,Circuit.size]
      | cons e es =>
        obtain ⟨a,b⟩ := e
        simp [C,scan,wl,Circuit.size]
        omega
    let v := x.getD i.val false && x.getD j.val false
    have lookold : (w++[v]).getD C.output false = hit es x := by
      have h : w.getD C.output false = hit es x := ih
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append,old] using h
    have newv : (w++[v]).getD (n+C.size) false = v := by
      rw [←wl]
      simp [List.getD_eq_getElem?_getD]
    change ((C.gates ++ ([⟨.and,[i.val,j.val]⟩,⟨.or,[C.output,n+C.size]⟩] : List Gate)).foldl step x).getD
      (n+C.size+1) false = _
    rw [List.foldl_append]
    change (List.foldl step w ([⟨.and,[i.val,j.val]⟩,⟨.or,[C.output,n+C.size]⟩] : List Gate)).getD _ false = _
    simp only [List.foldl_cons,List.foldl_nil,step_and,step_or,ir,jr]
    change ((w++[v]) ++ [((w++[v]).getD C.output false || (w++[v]).getD (n+C.size) false)]).getD
      (n+C.size+1) false = _
    rw [lookold,newv,←wl]
    have aux : (w++[v]).length = w.length+1 := by simp
    rw [←aux]
    simp [List.getD_eq_getElem?_getD,hit,v,Bool.or_comm]

/-- Use listed pairs as edges, or as nonedges when 'complement' is true. -/
def decoder {n : ℕ} (es : List (Fin n × Fin n)) (complement : Bool) : Circuit :=
  let C := scan es
  if complement then ⟨C.gates ++ [⟨.not,[C.output]⟩], n+C.size⟩ else C

theorem decoder_size {n : ℕ} (es : List (Fin n × Fin n)) (b : Bool) :
    (decoder es b).size = 2*es.length+1+(if b then 1 else 0) := by
  cases b
  · simpa [decoder] using scan_size es
  · change ((scan es).gates ++ [_]).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    change (scan es).size+1 = _
    simp [scan_size]

theorem decoder_fan {n : ℕ} (es : List (Fin n × Fin n)) (b : Bool) :
    FanInTwo (decoder es b) := by
  cases b
  · exact scan_fan es
  · intro g hg
    change g ∈ (scan es).gates ++ [_] at hg
    rcases List.mem_append.mp hg with h | h
    · exact scan_fan es g h
    · simp only [List.mem_singleton] at h
      subst g
      simp

theorem decoder_eval {n : ℕ} (es : List (Fin n × Fin n)) (b : Bool) (x : List Bool)
    (hx : x.length = n) :
    (decoder es b).eval x = (if b then !(hit es x) else hit es x) := by
  cases b
  · exact scan_eval es x hx
  · let C := scan es
    have wl : (C.wires x).length = n + C.size := by simp [wires_length,hx]
    change ((C.gates ++ ([⟨.not,[C.output]⟩] : List Gate)).foldl step x).getD (n+C.size) false = _
    rw [List.foldl_append]
    change (C.wires x ++ [!(C.eval x)]).getD (n+C.size) false = _
    rw [←wl]
    simp [List.getD_eq_getElem?_getD,C,scan_eval es x hx]

/-- Row bits followed by column bits in the one-hot representation. -/
def code {l r : ℕ} (i : Fin l) (j : Fin r) : List Bool :=
  List.ofFn (fun k : Fin l => decide (k = i)) ++ List.ofFn (fun k : Fin r => decide (k = j))

private def rowWire {l r : ℕ} (i : Fin l) : Fin (l+r) := ⟨i.val, by omega⟩
private def colWire {l r : ℕ} (j : Fin r) : Fin (l+r) := ⟨l + j.val, by omega⟩

/-- Convert table locations to native wire pairs. -/
def pairs {l r : ℕ} (es : List (Fin l × Fin r)) : List (Fin (l+r) × Fin (l+r)) :=
  es.map fun e => (rowWire e.1,colWire e.2)

theorem hit_code {l r : ℕ} (es : List (Fin l × Fin r)) (i : Fin l) (j : Fin r) :
    hit (pairs es) (code i j) = decide ((i,j) ∈ es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change (((code i j).getD a.val false && (code i j).getD (l+b.val) false) ||
      hit (pairs es) (code i j)) = _
    rw [ih]
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [code,List.getD_eq_getElem?_getD,List.getElem?_append,a.isLt,b.isLt,ha,hb,
        eq_comm]

end OpenGoat395.Research.Incidence
