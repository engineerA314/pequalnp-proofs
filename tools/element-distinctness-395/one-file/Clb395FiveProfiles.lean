import PEqualNP.Defs.Represents
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! One-hot tables on eight rows and eight columns. Five different row or column
patterns suffice for a fan-in-two AND/OR circuit with at most 31 gates.
The public theorem at the end only uses the house definition of representation. -/

namespace PEqualNP.Outside.Clb395FiveProfiles_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Mask := Fin 8 → Fin 8 → Bool
def bor (f g : Mask) : Mask := fun i j => f i j || g i j
def band (f g : Mask) : Mask := fun i j => f i j && g i j
def zm : Mask := fun _ _ => false
def row (i : Fin 8) : Mask := fun u _ => decide (i = u)
def col (i : Fin 8) : Mask := fun _ v => decide (i = v)
private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def wires (gs : List Gate) (u v : Fin 8) := gs.foldl step (oneEach u v)
private theorem wlen_aux (gs : List Gate) (s : List Bool) :
    (gs.foldl step s).length = s.length + gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_left_comm,Nat.add_comm]
private theorem wlen (gs : List Gate) (u v : Fin 8) : (wires gs u v).length = 16 + gs.length := by
  simp [wires,wlen_aux,oneEach]

structure Pool where
  gs : List Gate
  ok : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def Has (S : Pool) (m : Mask) : Prop :=
  ∃ i, i < 16+S.gs.length ∧ ∀ u v, (wires S.gs u v).getD i false = m u v
structure Ext (S T : Pool) (k : ℕ) : Prop where
  cost : T.gs.length ≤ S.gs.length+k
  keep : ∀ {m}, Has S m → Has T m
private theorem cat {S T U : Pool} {k l : ℕ} (h : Ext S T k) (t : Ext T U l) :
    Ext S U (k+l) := ⟨by have := h.cost; have := t.cost; omega,fun ha => t.keep (h.keep ha)⟩

private theorem empty : ∃ S : Pool, S.gs.length = 0 ∧ (∀ i, Has S (row i)) ∧ (∀ j, Has S (col j)) := by
  let S : Pool := ⟨[],by simp⟩
  refine ⟨S,rfl,?_,?_⟩
  · intro i
    refine ⟨i.val,by have := i.isLt; change _ < 16+0; omega,?_⟩
    intro u v
    fin_cases i <;> rfl
  · intro j
    refine ⟨8+j.val,by have := j.isLt; change _ < 16+0; omega,?_⟩
    intro u v
    fin_cases j <;> rfl

private theorem appendGate (S : Pool) (g : Gate)
    (hg : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (m : Mask) (h : ∀ u v, g.op.eval (g.inputs.map fun i => (wires S.gs u v).getD i false) = m u v) :
    ∃ T : Pool, Ext S T 1 ∧ Has T m := by
  let T : Pool := ⟨S.gs++[g], by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact S.ok _ hh
    · simpa [List.mem_singleton.mp hh] using hg⟩
  have eqw (u v : Fin 8) : wires T.gs u v = wires S.gs u v ++ [m u v] := by
    change ((S.gs++[g]).foldl step (oneEach u v)) = _
    rw [List.foldl_append]
    change wires S.gs u v ++ [_] = _
    rw [← h u v]
    rfl
  refine ⟨T,⟨by simp [T],?_⟩, ?_⟩
  · rintro f ⟨i,hi,hf⟩
    refine ⟨i,by simp [T]; omega,?_⟩
    intro u v
    have hl : i < (wires S.gs u v).length := by simpa [wlen] using hi
    rw [eqw]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,hl] using hf u v
  · refine ⟨16+S.gs.length,by simp [T],?_⟩
    intro u v
    rw [eqw,← wlen S.gs u v]
    simp [List.getD_eq_getElem?_getD]

private theorem addOr {S : Pool} {f g : Mask} (hf : Has S f) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ Has T (bor f g) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  apply appendGate S ⟨.or,[i,j]⟩ (by simp)
  intro u v
  simp only [List.getD_eq_getElem?_getD] at hi hj
  simp [GateOp.eval,bor,hi,hj]
private theorem addAnd {S : Pool} {f g : Mask} (hf : Has S f) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ Has T (band f g) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  apply appendGate S ⟨.and,[i,j]⟩ (by simp)
  intro u v
  simp only [List.getD_eq_getElem?_getD] at hi hj
  simp [GateOp.eval,band,hi,hj]
private theorem addZero (S : Pool) : ∃ T : Pool, Ext S T 1 ∧ Has T zm :=
  appendGate S ⟨.or,[]⟩ (by simp) zm (by intros; rfl)

def update (f : Fin 5 → Mask) (slot : Fin 5) (g : Mask) (i : Fin 5) : Mask :=
  if i=slot then bor (f i) g else f i
private theorem addGroup {S : Pool} (f : Fin 5 → Mask) (slot : Fin 5) (g : Mask)
    (hf : ∀ i, Has S (f i)) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ ∀ i, Has T (update f slot g i) := by
  obtain ⟨T,h,hr⟩ := addOr (hf slot) hg
  refine ⟨T,h,?_⟩
  intro i
  by_cases hi : i=slot
  · subst i; simpa [update] using hr
  · simpa [update,hi] using h.keep (hf i)

def first (i : Fin 5) : Fin 8 := ⟨i.val,by omega⟩
def extras (g : Fin 3 → Fin 5) (i : Fin 8) : Fin 5 :=
  if h : i.val < 5 then ⟨i.val,h⟩ else g ⟨i.val-5,by omega⟩
def tag (f : Fin 8 → Fin 5) (s : ℕ) : Mask := fun u _ => s.testBit (f u).val
private theorem update_eval (f : Fin 5 → Mask) (s i : Fin 5) (π : Fin 8 ≃ Fin 8) (a z v : Fin 8) :
    update f s (row (π a)) i (π z) v = (f i (π z) v || (decide (i=s) && decide (a=z))) := by
  by_cases h : i=s <;> simp [update,h,bor,row]

/-- Merge the three nonrepresentative row wires into their chosen classes. -/
private theorem rows5 (π : Fin 8 ≃ Fin 8) (g : Fin 3 → Fin 5) :
    ∃ S : Pool, S.gs.length ≤ 3 ∧ (∀ i : Fin 5, Has S (tag (fun u => extras g (π.symm u)) (2^i.val))) ∧
      (∀ j, Has S (col j)) := by
  obtain ⟨S,hs,hr,hc⟩ := empty
  let a := fun i => row (π (first i))
  let b := update a (g 0) (row (π 5))
  let c := update b (g 1) (row (π 6))
  obtain ⟨T,e1,h1⟩ := addGroup a (g 0) _ (fun i => hr (π (first i))) (hr (π 5))
  obtain ⟨U,e2,h2⟩ := addGroup b (g 1) _ h1 (e1.keep (hr (π 6)))
  obtain ⟨V,e3,h3⟩ := addGroup c (g 2) _ h2 (e2.keep (e1.keep (hr (π 7))))
  refine ⟨V,by have := (cat (cat e1 e2) e3).cost; omega,?_,fun j => e3.keep (e2.keep (e1.keep (hc j)))⟩
  intro i
  have eq : update c (g 2) (row (π 7)) i = tag (fun u => extras g (π.symm u)) (2^i.val) := by
    funext u v
    obtain ⟨z,rfl⟩ := π.surjective u
    simp only [b,c,update_eval,a,row,Equiv.apply_eq_iff_eq,tag,Equiv.symm_apply_apply,Nat.testBit_two_pow]
    fin_cases z <;> fin_cases i <;> simp [first,extras,Fin.ext_iff,eq_comm]
  exact eq ▸ h3 i

private theorem addMask {S : Pool} {f : Fin 8 → Fin 5} {a b : ℕ}
    (ha : Has S (tag f a)) (hb : Has S (tag f b)) :
    ∃ T, Ext S T 1 ∧ Has T (tag f (a ||| b)) := by
  obtain ⟨T,e,h⟩ := addOr ha hb
  have he : bor (tag f a) (tag f b) = tag f (a ||| b) := by
    funext u v
    simp [tag,bor,Nat.testBit_or]
  exact ⟨T,e,he ▸ h⟩

def Ready (S : Pool) (f : Fin 8 → Fin 5) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → Has S (tag f k.val)) ∧
  (∀ k : Fin 8, k ≠ 0 → Has S (tag f (4*k.val))) ∧ ∀ j, Has S (col j)

/-- Share the three nontrivial pair masks and triple mask on the three-label side,
and the pair on the two-label side. Zero masks need no stored wire here. -/
private theorem prep (π : Fin 8 ≃ Fin 8) (g : Fin 3 → Fin 5) :
    ∃ S, S.gs.length ≤ 8 ∧ Ready S (fun u => extras g (π.symm u)) := by
  let f := fun u => extras g (π.symm u)
  obtain ⟨A,ha,hin,hcol⟩ := rows5 π g
  let B := A
  have eb : Ext A B 0 := ⟨by simp [B],fun h => h⟩
  obtain ⟨C,ec,h3⟩ := addMask (eb.keep (hin 0)) (eb.keep (hin 1))
  obtain ⟨D,ed,h12⟩ := addMask (ec.keep (eb.keep (hin 2))) (ec.keep (eb.keep (hin 3)))
  obtain ⟨E,ee,h20⟩ := addMask (ed.keep (ec.keep (eb.keep (hin 2)))) (ed.keep (ec.keep (eb.keep (hin 4))))
  obtain ⟨F,ef,h24⟩ := addMask (ee.keep (ed.keep (ec.keep (eb.keep (hin 3))))) (ee.keep (ed.keep (ec.keep (eb.keep (hin 4)))))
  obtain ⟨G,eg,h28⟩ := addMask (ef.keep (ee.keep h12)) (ef.keep (ee.keep (ed.keep (ec.keep (eb.keep (hin 4))))))
  have bg := cat ec (cat ed (cat ee (cat ef eg)))
  have ag := cat eb bg
  refine ⟨G,by have := ag.cost; omega,?_,?_,fun j => ag.keep (hcol j)⟩
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · exact ag.keep (hin 0)
    · exact ag.keep (hin 1)
    · exact (cat ed (cat ee (cat ef eg))).keep h3
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · exact ag.keep (hin 2)
    · exact ag.keep (hin 3)
    · exact (cat ee (cat ef eg)).keep h12
    · exact ag.keep (hin 4)
    · exact (cat ef eg).keep h20
    · exact eg.keep h24
    · exact h28

private theorem ready_ext {S T : Pool} {f : Fin 8 → Fin 5} {k : ℕ} (e : Ext S T k) (h : Ready S f) : Ready T f :=
  ⟨fun i hi => e.keep (h.1 i hi),fun i hi => e.keep (h.2.1 i hi),fun i => e.keep (h.2.2 i)⟩

def lo (m : Fin 32) : Fin 4 := ⟨m.val % 4,by omega⟩
def hi (m : Fin 32) : Fin 8 := ⟨m.val / 4,by omega⟩
private theorem splitMask : ∀ m : Fin 32, ((lo m).val ||| (4*(hi m).val)) = m.val := by decide

def term (f : Fin 8 → Fin 5) (M : Fin 8 → Fin 32) (j : Fin 8) := band (tag f (M j).val) (col j)
private theorem buildTerm {S : Pool} {f : Fin 8 → Fin 5} (ready : Ready S f)
    (M : Fin 8 → Fin 32) (j : Fin 8) : ∃ T, Ext S T 2 ∧ Has T (term f M j) := by
  have weak {T} (e : Ext S T 1) : Ext S T 2 := ⟨by have := e.cost; omega,e.keep⟩
  have eq := splitMask (M j)
  by_cases hl : lo (M j) = 0
  · by_cases hh : hi (M j) = 0
    · have hz : (M j).val = 0 := by simpa [hl,hh] using eq.symm
      obtain ⟨T,e,hz'⟩ := addZero S
      have ht : term f M j = zm := by funext u v; simp [term,band,tag,hz,zm]
      exact ⟨T,weak e,ht ▸ hz'⟩
    · have hval : 4*(hi (M j)).val = (M j).val := by simpa [hl] using eq
      have hm := ready.2.1 _ hh
      rw [hval] at hm
      obtain ⟨T,e,ht⟩ := addAnd hm (ready.2.2 j)
      exact ⟨T,weak e,ht⟩
  · by_cases hh : hi (M j) = 0
    · have hval : (lo (M j)).val = (M j).val := by simpa [hh] using eq
      have hm := ready.1 _ hl
      rw [hval] at hm
      obtain ⟨T,e,ht⟩ := addAnd hm (ready.2.2 j)
      exact ⟨T,weak e,ht⟩
    · obtain ⟨T,e,hm⟩ := addMask (ready.1 _ hl) (ready.2.1 _ hh)
      rw [splitMask] at hm
      obtain ⟨U,h,ht⟩ := addAnd hm (e.keep (ready.2.2 j))
      exact ⟨U,cat e h,ht⟩

def remTerms (f : Fin 8 → Fin 5) (M : Fin 8 → Fin 32) (acc : Mask) : List (Fin 8) → Mask
  | [] => acc
  | j :: js => remTerms f M (bor acc (term f M j)) js
private theorem extendTerms {S : Pool} {f : Fin 8 → Fin 5} (M : Fin 8 → Fin 32)
    (js : List (Fin 8)) (ready : Ready S f) {acc : Mask} (ha : Has S acc) :
    ∃ T, Ext S T (3 * js.length) ∧ Has T (remTerms f M acc js) := by
  induction js generalizing S acc with
  | nil => exact ⟨S,⟨by simp, fun h => h⟩,ha⟩
  | cons j js ih =>
    obtain ⟨A,ea,ht⟩ := buildTerm ready M j
    obtain ⟨B,eb,hb⟩ := addOr (ea.keep ha) ht
    have ab := cat ea eb
    obtain ⟨T,e,fHas⟩ := ih (ready_ext ab ready) hb
    have eq : 2+1+3*js.length = 3*(j::js).length := by simp; omega
    exact ⟨T,eq ▸ cat ab e,fHas⟩

def family (π : Fin 8 ≃ Fin 8) (g : Fin 3 → Fin 5) (M : Fin 8 → Fin 32) : Mask :=
  fun u v => (M v).val.testBit (extras g (π.symm u)).val

theorem family_circuit (π : Fin 8 ≃ Fin 8) (g : Fin 3 → Fin 5) (M : Fin 8 → Fin 32) :
    RepSizeAtMost (family π g M) 31 := by
  let f := fun u => extras g (π.symm u)
  obtain ⟨S,hs,hready⟩ := prep π g
  obtain ⟨T,et,ht⟩ := buildTerm hready M 0
  let js : List (Fin 8) := [1,2,3,4,5,6,7]
  obtain ⟨U,eu,hu⟩ := extendTerms M js (ready_ext et hready) ht
  obtain ⟨out,_,hout⟩ := hu
  refine ⟨⟨U.gs,out⟩,U.ok,?_,?_⟩
  · change U.gs.length ≤ 31
    have e := (cat et eu).cost
    change U.gs.length ≤ S.gs.length + (2+3*7) at e
    omega
  · intro u v
    change (wires U.gs u v).getD out false = _
    rw [hout u v]
    fin_cases v <;> simp [js,remTerms,term,bor,band,col,tag,family]


/-- Pick one representative of each row, augment to exactly five indices,
and use a permutation to move those indices to the front. -/
private theorem representatives (A : Mask) (h : (Finset.univ.image A).card ≤ 5) :
    ∃ π : Fin 8 ≃ Fin 8, ∀ u, ∃ k : Fin 5, A (π (first k)) = A u := by
  classical
  let im := Finset.univ.image A
  have pre (v : ↥im) : ∃ i, A i = v.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp v.property
    exact ⟨i,hi⟩
  let pick (v : ↥im) := (pre v).choose
  let chosen := Finset.univ.image pick
  have hchosen : chosen.card ≤ 5 := calc
    _ ≤ Fintype.card ↥im := by simpa [chosen] using (Finset.card_image_le (f:=pick) (s:=Finset.univ))
    _ = im.card := Fintype.card_coe _
    _ ≤ _ := h
  obtain ⟨all,hsub,_,h5⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ chosen) hchosen (show 5 ≤ (Finset.univ : Finset (Fin 8)).card by decide)
  let a : Fin 5 ≃ {i : Fin 8 // i ∈ all} := (Fintype.equivFinOfCardEq (by simpa using h5)).symm
  let b : Fin 3 ≃ {i : Fin 8 // i ∉ all} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i : Fin 8 => i ∈ all)]
    simp [h5])).symm
  let e : Fin 5 ⊕ Fin 3 ≃ Fin 8 := (a.sumCongr b).trans (Equiv.sumCompl (fun i => i ∈ all))
  let π : Fin 8 ≃ Fin 8 := finSumFinEquiv.symm.trans e
  have hp (k : Fin 5) : π (first k) = (a k).val := by
    change e (finSumFinEquiv.symm (Fin.castAdd 3 k)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  refine ⟨π,?_⟩
  intro u
  let v : ↥im := ⟨A u,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hm : pick v ∈ all := hsub (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  let z : ↥all := ⟨pick v,hm⟩
  exact ⟨a.symm z,by rw [hp,a.apply_symm_apply]; exact (pre v).choose_spec⟩

private theorem mask_exists : ∀ bs : Fin 5 → Bool,
    ∃ m : Fin 32, ∀ i : Fin 5, m.val.testBit i.val = bs i := by decide

theorem smallRows (A : Mask) (hm : (Finset.univ.image A).card ≤ 5) : RepSizeAtMost A 31 := by
  classical
  obtain ⟨π,hπ⟩ := representatives A hm
  let g (j : Fin 3) := (hπ (π (Fin.natAdd 5 j))).choose
  have hg (j : Fin 3) : A (π (first (g j))) = A (π (Fin.natAdd 5 j)) := (hπ _).choose_spec
  let bs (v : Fin 8) (i : Fin 5) := A (π (first i)) v
  let M (v : Fin 8) := (mask_exists (bs v)).choose
  have hM (v : Fin 8) (i : Fin 5) : (M v).val.testBit i.val = A (π (first i)) v :=
    (mask_exists (bs v)).choose_spec i
  have he : family π g M = A := by
    funext u v
    obtain ⟨z,rfl⟩ := π.surjective u
    simp only [family,Equiv.symm_apply_apply,hM]
    by_cases hz : z.val < 5
    · have hf : first (extras g z) = z := Fin.ext (by simp [first,extras,hz])
      rw [hf]
    · let j : Fin 3 := ⟨z.val-5,by omega⟩
      have hj : Fin.natAdd 5 j = z := Fin.ext (by simp [j]; omega)
      have ha : extras g z = g j := by simp [extras,hz,j]
      rw [ha,hg,hj]
  exact he ▸ family_circuit π g M


private def flipWire (i : ℕ) := if i<8 then i+8 else if i<16 then i-8 else i
private def flipGate (g : Gate) : Gate := ⟨g.op,g.inputs.map flipWire⟩
private theorem flip_read (u v : Fin 8) (s : List Bool) (i : ℕ) :
    (oneEach v u ++ s).getD (flipWire i) false = (oneEach u v ++ s).getD i false := by
  by_cases h : i < 16
  · have small (j : Fin 16) :
        (oneEach v u ++ s).getD (flipWire j.val) false = (oneEach u v ++ s).getD j.val false := by
      fin_cases j <;> rfl
    exact small ⟨i,h⟩
  · have h8 : ¬ i<8 := by omega
    have hlen (a b : Fin 8) : (oneEach a b).length = 16 := by simp [oneEach]
    simp [flipWire,h,h8,List.getD_eq_getElem?_getD,List.getElem?_append,hlen]

private theorem flip_run (gs : List Gate) (u v : Fin 8) (s : List Bool) :
    ∃ t, (gs.map flipGate).foldl step (oneEach v u ++ s) = oneEach v u ++ t ∧
      gs.foldl step (oneEach u v ++ s) = oneEach u v ++ t := by
  induction gs generalizing s with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun i => (oneEach u v ++ s).getD i false)
    have hval : g.op.eval ((g.inputs.map flipWire).map fun i => (oneEach v u ++ s).getD i false) = z := by
      simp only [List.map_map,Function.comp_def,flip_read]
      rfl
    obtain ⟨t,ht,hu⟩ := ih (s++[z])
    refine ⟨t,?_,?_⟩
    · simpa only [List.map_cons,List.foldl_cons,step,flipGate,hval,List.append_assoc] using ht
    · simpa only [List.foldl_cons,step,z,List.append_assoc] using hu

theorem transpose {A : Mask} {k : ℕ} (h : RepSizeAtMost A k) :
    RepSizeAtMost (fun i j => A j i) k := by
  obtain ⟨C,hf,hs,hr⟩ := h
  let D : Circuit := ⟨C.gates.map flipGate,flipWire C.output⟩
  refine ⟨D,?_,by simpa [D,Circuit.size] using hs,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    simpa [flipGate] using hf x hx
  · intro i j
    obtain ⟨t,ht,hu⟩ := flip_run C.gates j i []
    simp only [List.append_nil] at ht hu
    have hh : D.eval (oneEach i j) = C.eval (oneEach j i) := by
      change ((C.gates.map flipGate).foldl step _).getD _ false = (C.gates.foldl step _).getD _ false
      rw [ht,hu,flip_read]
    exact hh.trans (hr j i)

end PEqualNP.Outside.Clb395FiveProfiles_aux

/-- A counterexample to the 32-gate question must have six or more distinct
row patterns and six or more distinct column patterns. -/
theorem PEqualNP.Outside.Clb395FiveProfiles (A : Fin 8 → Fin 8 → Bool)
    (h : (Finset.univ.image A).card ≤ 5 ∨
         (Finset.univ.image (fun j i => A i j)).card ≤ 5) :
    PEqualNP.Represents.RepSizeAtMost A 31 := by
  rcases h with hr | hc
  · exact PEqualNP.Outside.Clb395FiveProfiles_aux.smallRows A hr
  · exact PEqualNP.Outside.Clb395FiveProfiles_aux.transpose
      (PEqualNP.Outside.Clb395FiveProfiles_aux.smallRows (fun j i => A i j) hc)
