import PEqualNP.Research395.Rank
import PEqualNP.Research395.OneHot

/-! A communication bound for preprocessed one-hot tables.
Each branch communicates one deterministic bit. Each leaf has its own unrestricted
local index functions and its own arbitrary Boolean table of the terminal widths. -/

namespace OpenGoat395.Research.Communication
open scoped BigOperators
open DisjointRank

inductive Tree (X Y : Type*) (l r : ℕ) where
  | leaf (left : X → Fin l) (right : Y → Fin r) (out : Fin l → Fin r → Bool)
  | leftBit (q : X → Bool) (yes no : Tree X Y l r)
  | rightBit (q : Y → Bool) (yes no : Tree X Y l r)

namespace Tree
variable {X Y : Type*} {l r : ℕ}

def eval : Tree X Y l r → X → Y → Bool
  | .leaf a b t, x, y => t (a x) (b y)
  | .leftBit q a b, x, y => if q x then a.eval x y else b.eval x y
  | .rightBit q a b, x, y => if q y then a.eval x y else b.eval x y

def depth : Tree X Y l r → ℕ
  | .leaf _ _ _ => 0
  | .leftBit _ a b | .rightBit _ a b => max a.depth b.depth + 1

def leaves : Tree X Y l r → ℕ
  | .leaf _ _ _ => 1
  | .leftBit _ a b | .rightBit _ a b => a.leaves + b.leaves

theorem leaves_le (p : Tree X Y l r) : p.leaves ≤ 2^p.depth := by
  have step {na nb da db : ℕ} (ha : na ≤ 2^da) (hb : nb ≤ 2^db) :
      na+nb ≤ 2^(max da db + 1) := by
    have a := ha.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left da db))
    have b := hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right da db))
    rw [pow_succ]
    omega
  induction p with
  | leaf => simp [leaves, depth]
  | leftBit q a b ha hb => exact step ha hb
  | rightBit q a b ha hb => exact step ha hb

private def bit (b : Bool) : ℚ := if b then 1 else 0

private def Factors (f : X → Y → Bool) (s : ℕ) : Prop :=
  ∃ (a : X → Fin s → ℚ) (b : Fin s → Y → ℚ), ∀ x y, bit (f x y) = ∑ i, a x i * b i y

private theorem terminal (a : X → Fin l) (b : Y → Fin r) (t : Fin l → Fin r → Bool) :
    Factors (fun x y => t (a x) (b y)) (min l r) := by
  classical
  by_cases h : l ≤ r
  · rw [Nat.min_eq_left h]
    refine ⟨fun x i => if i = a x then 1 else 0, fun i y => bit (t i (b y)), ?_⟩
    intro x y
    simp [ite_mul]
  · rw [Nat.min_eq_right (by omega)]
    refine ⟨fun x j => bit (t (a x) j), fun j y => if j = b y then 1 else 0, ?_⟩
    intro x y
    simp [mul_ite]

private theorem chooseLeft {f g : X → Y → Bool} {s t : ℕ} (q : X → Bool)
    (hf : Factors f s) (hg : Factors g t) :
    Factors (fun x y => if q x then f x y else g x y) (s+t) := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,d,hcd⟩ := hg
  refine ⟨fun x => Fin.addCases (fun i => if q x then a x i else 0)
    (fun j => if q x then 0 else c x j), fun i y => Fin.addCases (fun j => b j y) (fun j => d j y) i, ?_⟩
  intro x y
  cases h : q x <;> simp [Fin.sum_univ_add, h, hab, hcd]

private theorem chooseRight {f g : X → Y → Bool} {s t : ℕ} (q : Y → Bool)
    (hf : Factors f s) (hg : Factors g t) :
    Factors (fun x y => if q y then f x y else g x y) (s+t) := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,d,hcd⟩ := hg
  refine ⟨fun x => Fin.addCases (a x) (c x), fun i y => Fin.addCases
    (fun j => if q y then b j y else 0) (fun j => if q y then 0 else d j y) i, ?_⟩
  intro x y
  cases h : q y <;> simp [Fin.sum_univ_add, h, hab, hcd]

private theorem factors (p : Tree X Y l r) : Factors p.eval (p.leaves * min l r) := by
  induction p with
  | leaf a b t => simpa [leaves, eval] using terminal a b t
  | leftBit q a b ha hb => simpa [leaves, eval, Nat.add_mul] using chooseLeft q ha hb
  | rightBit q a b ha hb => simpa [leaves, eval, Nat.add_mul] using chooseRight q ha hb

/-- Each transcript leaf can contribute at most the smaller terminal width to the rank. -/
theorem rank_budget {k t : ℕ} (ht : 2 ≤ t) (p : Tree X Y l r)
    (u : Index k t → X) (v : Index k t → Y)
    (ok : ∀ f g, p.eval (u f) (v g) = true ↔ ∀ i, f i ≠ g i) :
    t^k ≤ p.leaves * min l r := by
  classical
  obtain ⟨a,b,hab⟩ := factors p
  let A : Matrix (Index k t) (Fin (p.leaves * min l r)) ℚ := Matrix.of fun f i => a (u f) i
  let B : Matrix (Fin (p.leaves * min l r)) (Index k t) ℚ := Matrix.of fun i g => b i (v g)
  have he : mat k t = A*B := by
    ext f g
    rw [mat_apply, Matrix.mul_apply]
    change (if (∀ i, f i ≠ g i) then 1 else 0) = ∑ i, a (u f) i * b i (v g)
    rw [← hab]
    by_cases h : ∀ i, f i ≠ g i
    · simp [h, bit, (ok f g).2 h]
    · have hn : p.eval (u f) (v g) ≠ true := fun he => h ((ok f g).1 he)
      simp [h, bit, hn]
  have h := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [← he, full_rank k t ht] at h
  simpa using h

end Tree

abbrev Half (v : ℕ) := Fin (2^v) → Fin (2*(v+1)) → Bool

/-- The two halves may each be promised internally distinct. For lists of `2^(v+1)`
words of width `2*(v+1)`, interaction and the smaller one-hot width must pay this product. -/
theorem interaction_width (v l r : ℕ) (p : Tree (Half v) (Half v) l r)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      (p.eval x y = true ↔ Function.Injective (Sum.elim x y))) :
    2^((v+2)*2^v) ≤ 2^p.depth * min l r := by
  let E : (Fin (2^v) × Fin (2^(v+2))) ≃ (Fin (2*(v+1)) → Bool) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_bool]
      rw [show 2*(v+1) = v+(v+2) by omega, pow_add 2 v (v+2)])
  let u (f : Index (2^v) (2^(v+2))) : Half v := fun i => E (i,f i)
  have inj (f) : Function.Injective (u f) :=
    fun _ _ h => congrArg Prod.fst (E.injective h)
  have hxy (f g) : Separate.Cross (u f) (u g) ↔ ∀ i, f i ≠ g i := by
    constructor
    · intro h i he
      apply h i i
      simp [u, he]
    · intro h i j he
      have hh := E.injective he
      have hij : i = j := congrArg Prod.fst hh
      subst j
      exact h i (congrArg Prod.snd hh)
  have h := p.rank_budget (t := 2^(v+2)) (by have := Nat.two_pow_pos v; simp [pow_succ]; omega) u u
    (fun f g => by rw [ok _ _ (inj f) (inj g), Separate.injective_sum]
                   simp [inj, hxy f g])
  exact (by simpa [← Nat.pow_mul] using h.trans (Nat.mul_le_mul_right (min l r) p.leaves_le))

/-- A terminal alphabet of at most `2^s` on either side leaves a linear bit deficit
that the communication must cover. -/
theorem interaction_bits (v l r s : ℕ) (p : Tree (Half v) (Half v) l r)
    (ok : ∀ x y, Function.Injective x → Function.Injective y →
      (p.eval x y = true ↔ Function.Injective (Sum.elim x y))) (hs : min l r ≤ 2^s) :
    (v+2)*2^v ≤ p.depth+s := by
  have h := (interaction_width v l r p ok).trans (Nat.mul_le_mul_left (2^p.depth) hs)
  rw [← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end OpenGoat395.Research.Communication
