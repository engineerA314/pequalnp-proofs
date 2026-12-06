import PEqualNP.Research395.Protocol
import PEqualNP.Defs.MetaComplexity
import Mathlib.Data.Fintype.EquivFin

/-! Cost of a shared OpenGoat front end on two lists.
All intermediate gate values may be reused by both parties for free. -/

namespace OpenGoat395.Research.Front
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open Communication

def reads (A : Circuit) (n : ℕ) : Finset ℕ :=
  (A.gates.flatMap Gate.inputs).toFinset.filter (· < n)

theorem reads_le (A : Circuit) (n : ℕ) (hf : FanInTwo A) : (reads A n).card ≤ 2*A.size := by
  have count (gs : List Gate) (h : ∀ g ∈ gs, g.inputs.length ≤ 2) :
      (gs.flatMap Gate.inputs).length ≤ 2 * gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have h1 := h g (by simp)
      have h2 := ih (fun t ht => h t (by simp [ht]))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((A.gates.flatMap Gate.inputs).toFinset_card_le.trans (count _ (fun g hg => (hf g hg).2)))

/-- Outputs of all gates in evaluation order. Direct input wires are excluded. -/
def gateValues (A : Circuit) (x : List Bool) : List Bool := (A.wires x).drop x.length

private def step (s : List Bool) (g : Gate) :=
  s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]

private theorem same_gates (gs : List Gate) (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i ∈ gs.flatMap Gate.inputs, i < x.length → x.getD i false = y.getD i false)
    (t : List Bool) :
    ∃ u, gs.foldl step (x++t) = x++u ∧ gs.foldl step (y++t) = y++u := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    have look (i : ℕ) (hi : i ∈ g.inputs) :
        (x++t).getD i false = (y++t).getD i false := by
      by_cases hix : i < x.length
      · have hiy : i < y.length := hl ▸ hix
        have hh := h i (by simp [hi]) hix
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hix, hiy] using hh
      · have hiy : ¬i < y.length := hl ▸ hix
        simp [List.getD_eq_getElem?_getD, List.getElem?_append, hiy, hl]
    have maps : g.inputs.map (fun i => (x++t).getD i false) =
        g.inputs.map (fun i => (y++t).getD i false) := List.map_congr_left look
    have rest :=  ih (fun i hi => h i (by simp [hi])) (t ++ [g.op.eval (g.inputs.map fun i => (y++t).getD i false)])
    simpa only [List.foldl_cons, step, maps, List.append_assoc] using rest

theorem values_congr (A : Circuit) {x y : List Bool} (hl : x.length = y.length)
    (h : ∀ i ∈ reads A x.length, x.getD i false = y.getD i false) :
    gateValues A x = gateValues A y := by
  obtain ⟨u,hx,hy⟩ := same_gates A.gates x y hl
    (fun i hi hi' => h i (by simp [reads,hi,hi'])) []
  simp only [List.append_nil] at hx hy
  unfold gateValues
  change (A.gates.foldl step x).drop x.length = (A.gates.foldl step y).drop y.length
  simp [hx,hy]

private abbrev Query (X Y : Type*) := (X → Bool) ⊕ (Y → Bool)

private def answer {X Y : Type*} (q : Query X Y) (x : X) (y : Y) : Bool :=
  q.elim (fun q => q x) (fun q => q y)

private def collect {X Y : Type*} {l r : ℕ} :
    (d : ℕ) → (Fin d → Query X Y) → ((Fin d → Bool) → Tree X Y l r) → Tree X Y l r
  | 0, _, last => last Fin.elim0
  | d+1, q, last =>
    let next (b : Bool) := collect d (fun i => q i.succ) (fun z => last (Fin.cons b z))
    match q 0 with
    | .inl f => .leftBit f (next true) (next false)
    | .inr f => .rightBit f (next true) (next false)

private theorem collect_eval {X Y : Type*} {l r : ℕ} (d : ℕ) (q : Fin d → Query X Y)
    (last : (Fin d → Bool) → Tree X Y l r) (x : X) (y : Y) :
    (collect d q last).eval x y = (last (fun i => answer (q i) x y)).eval x y := by
  induction d with
  | zero =>
    have hh : (Fin.elim0 : Fin 0 → Bool) = fun i => answer (q i) x y :=
      funext fun i => i.elim0
    simp [collect,hh]
  | succ d ih =>
    have eq : Fin.cons (answer (q 0) x y) (fun i : Fin d => answer (q i.succ) x y) =
        fun i => answer (q i) x y := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    cases h : q 0 with
    | inl f => cases hb : f x <;> simpa [collect,h,Tree.eval,hb,ih,answer] using
        congrArg (fun z => (last z).eval x y) eq
    | inr f => cases hb : f y <;> simpa [collect,h,Tree.eval,hb,ih,answer] using
        congrArg (fun z => (last z).eval x y) eq

private theorem collect_depth {X Y : Type*} {l r : ℕ} (d : ℕ) (q : Fin d → Query X Y)
    (last : (Fin d → Bool) → Tree X Y l r) (h : ∀ z, (last z).depth = 0) :
    (collect d q last).depth = d := by
  induction d with
  | zero => exact h _
  | succ d ih =>
    cases he : q 0 <;> simp [collect,he,Tree.depth,ih _ _ (fun z => h _)]

def halfBits (v : ℕ) (x : Half v) : List Bool :=
  List.ofFn fun j : Fin (2^v*(2*(v+1))) =>
    let z := finProdFinEquiv.symm j
    x z.1 z.2

def input (v : ℕ) (x y : Half v) : List Bool := halfBits v x ++ halfBits v y

def halfLength (v : ℕ) := 2^v*(2*(v+1))

theorem input_length (v : ℕ) (x y : Half v) :
    (input v x y).length = 2 * halfLength v := by simp [input,halfBits,halfLength,two_mul]

/-- After the shared circuit has run, each party can use its own raw input and
*all* shared gate values to choose its one-hot location. The final relation is arbitrary.
Reading a raw bit repeatedly is charged once in the first bound. -/
theorem shared_reads (v l r s : ℕ) (A : Circuit)
    (left : Half v → List Bool → Fin l) (right : Half v → List Bool → Fin r)
    (out : Fin l → Fin r → Bool)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      let z := gateValues A (input v x y)
      out (left x z) (right y z) = true ↔ Function.Injective (Sum.elim x y))
    (hs : min l r ≤ 2^s) :
    (v+2)*2^v ≤ (reads A (2 * halfLength v)).card + s := by
  classical
  let n := 2 * halfLength v
  let S := reads A n
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let q (i : Fin S.card) : Query (Half v) (Half v) :=
    let j := (e.symm i).val
    if j < halfLength v then .inl (fun x => (halfBits v x).getD j false)
    else .inr (fun y => (halfBits v y).getD (j-halfLength v) false)
  let reconstructed (z : Fin S.card → Bool) := List.ofFn fun j : Fin n =>
    if h : j.val ∈ S then z (e ⟨j.val,h⟩) else false
  let last (z : Fin S.card → Bool) : Tree (Half v) (Half v) l r :=
    let vals := gateValues A (reconstructed z)
    .leaf (fun x => left x vals) (fun y => right y vals) out
  let p := collect S.card q last
  have corr (x y : Half v) :
      gateValues A (reconstructed (fun i => answer (q i) x y)) = gateValues A (input v x y) := by
    apply values_congr
    · simp [reconstructed,input_length,n]
    · intro j hj
      have hjS : j ∈ S := by simpa [reconstructed,n,S] using hj
      have hjn : j < n := (Finset.mem_filter.mp hjS).2
      have atj (z : Fin S.card → Bool) :
          (reconstructed z).getD j false = z (e ⟨j,hjS⟩) := by
        simp [reconstructed,List.getD_eq_getElem?_getD,hjn,hjS]
      rw [atj (fun i : Fin S.card => answer (q i) x y)]
      have hlen : (halfBits v x).length = halfLength v := by simp [halfBits,halfLength]
      by_cases hleft : j < halfLength v <;>
        simp [q,answer,input,List.getD_eq_getElem?_getD,List.getElem?_append,hlen,hleft]
  have hp : p.depth = S.card := collect_depth _ _ _ (fun _ => rfl)
  have h := interaction_bits v l r s p (by
    intro x y hx hy
    change (collect S.card q last).eval x y = true ↔ _
    rw [collect_eval]
    change out (left x _) (right y _) = true ↔ _
    rw [corr]
    exact ok x y hx hy) hs
  rwa [hp] at h

theorem shared_gates (v l r s : ℕ) (A : Circuit) (hf : FanInTwo A)
    (left : Half v → List Bool → Fin l) (right : Half v → List Bool → Fin r)
    (out : Fin l → Fin r → Bool)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      let z := gateValues A (input v x y)
      out (left x z) (right y z) = true ↔ Function.Injective (Sum.elim x y))
    (hs : min l r ≤ 2^s) :
    (v+2)*2^v ≤ 2*A.size+s :=
  (shared_reads v l r s A left right out ok hs).trans (Nat.add_le_add_right (reads_le A _ hf) s)

end OpenGoat395.Research.Front
