module

public import PaperLib.Optimization.Qubo.Posiform
public import PaperLib.Optimization.Qubo.RhysLP

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Roof Duality, Continuous Posiform Linearization, and Rhys LP Persistency

Domain-agnostic Layer 3 optimization infrastructure connecting quadratic posiform representations
(`Optimization.Qubo.Posiform`) and the Rhys LP / McCormick relaxation (`Optimization.Qubo.RhysLP`)
via affine Farkas duality (`Matrix.farkas_affine`), establishing the Hammer–Hansen–Simeone strong
roof duality theorem, complementary slackness, induced autarkies on integral coordinates, and
Rhys LP persistency (partial optimality).

## Main declarations

- **Bridge between `rhysObj` and `evalQuadForm`**: `rhysObj_rhysProdLift_eq_evalQuadForm`,
  `rhysObj_eq_evalQuadForm_of_isBinaryVec`, `rhysOptVal_le_evalQuadForm`.
- **Linearized posiform terms and continuous posiform expansion**: `evalRhysTerm`,
  `evalRhysTerm_empty`, `evalRhysTerm_single_false`, `evalRhysTerm_single_true`,
  `evalRhysTerm_pair_ff`, `evalRhysTerm_pair_ft`, `evalRhysTerm_pair_tf`, `evalRhysTerm_pair_tt`,
  `evalRhysTerm_rhysProdLift`, `evalRhysTerm_nonneg`, `rhysObj_posiformToQuad`,
  `rhysObj_eq_sum_evalRhysTerm`, `rhysObj_eq_continuous_posiform`.
- **Weak and strong roof duality & complementary slackness**: `posiformConst_le_rhysObj`,
  `posiformConst_le_rhysOptVal`, `roofDualBound_le_rhysOptVal`,
  `exists_isPosiformRep_const_eq_rhysOptVal`, `roofDualBound_eq_rhysOptVal`
  (Hammer–Hansen–Simeone strong roof duality), `exists_isRoofDualOptimal`,
  `IsRhysOptimal.rhysObj_eq_roofDualBound`, `IsRhysOptimal.sum_nonempty_evalRhysTerm_eq_zero`,
  `IsRhysOptimal.mul_evalRhysTerm_eq_zero`, `IsRhysOptimal.evalRhysTerm_eq_zero_of_ne_zero`.
- **Autarky and Rhys LP persistency**: `IsRhysOptimal.isAutarky_integralAssign`,
  `IsRhysOptimal.integralDomain_subset_maxAutarkyDomain`,
  `IsRhysOptimal.integralDomain_subset_allPosiformAutarkyDomain`,
  `IsRhysOptimal.isPartiallyOptimal` (Hammer–Hansen–Simeone Rhys LP persistency).
- **Nontrivial `Fin 2` witnesses**: `roofDualBound_eq_rhysOptVal_fin_two_witness` and
  `isRhysOptimal_persistency_fin_two_witness`.
-/

@[expose] public section

namespace Optimization.Qubo

/-! ### Bridge between `rhysObj` and `evalQuadForm` -/

section QuadBridge

variable {V : Type*} [Fintype V]

/-- Evaluating the Rhys LP objective on the product lift `(x, rhysProdLift x)` recovers
`evalQuadForm c x`. -/
theorem rhysObj_rhysProdLift_eq_evalQuadForm (c : QuadIndex V → ℝ) (x : V → ℝ) :
    rhysObj c x (rhysProdLift x) = evalQuadForm c x := by
  rw [rhysObj_rhysProdLift, evalQuadForm_def]

/-- On any Rhys-feasible pair `(x, y)` with binary `x`, `rhysObj c x y` equals
`evalQuadForm c x`. -/
theorem rhysObj_eq_evalQuadForm_of_isBinaryVec (c : QuadIndex V → ℝ)
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    rhysObj c x y = evalQuadForm c x := by
  rw [rhysObj_eq_of_isBinaryVec c h hx, evalQuadForm_def]

/-- The Rhys LP optimal value lower-bounds `evalQuadForm c x` on every binary vector
`x ∈ {0, 1}^V`. -/
theorem rhysOptVal_le_evalQuadForm (c : QuadIndex V → ℝ)
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    rhysOptVal c ≤ evalQuadForm c x := by
  rw [← rhysObj_rhysProdLift_eq_evalQuadForm c x]
  exact rhysOptVal_le_of_isRhysFeasible c (isRhysFeasible_of_isBinaryVec hx)

end QuadBridge

/-! ### Linearized posiform terms and continuous posiform expansion -/

section LinearizedPosiform

variable {V : Type*}

/-- Evaluate the McCormick-linearized form of a quadratic posiform term `t : PosiformTerm V` at
`(x, y)`, obtained by evaluating `rhysObj` on the multilinear expansion coefficients
`termQuadCoeff t`. -/
noncomputable def evalRhysTerm [Fintype V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) (t : PosiformTerm V) : ℝ :=
  rhysObj (termQuadCoeff t) x y

lemma evalRhysTerm_def [Fintype V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) (t : PosiformTerm V) :
    evalRhysTerm x y t = rhysObj (termQuadCoeff t) x y := rfl

private lemma termQuadCoeff_empty [DecidableEq V] (S : QuadIndex V) :
    termQuadCoeff PosiformTerm.empty S = if S.1 = ∅ then 1 else 0 := by
  rw [termQuadCoeff_def]
  simp only [PosiformTerm.val_empty, Finset.filter_empty, Finset.image_empty, Finset.empty_subset,
    true_and, Finset.subset_empty]
  split_ifs with h
  · simp [h]
  · rfl

private lemma termQuadCoeff_single_false [DecidableEq V] (v : V) (S : QuadIndex V) :
    termQuadCoeff (PosiformTerm.single v false) S =
      if S.1 ⊆ {v} then (-1 : ℝ) ^ S.1.card else 0 := by
  rw [termQuadCoeff_def]
  have hfilt : ((PosiformTerm.single v false).1.filter fun p ↦ p.2 = true) = ∅ := by
    simp [PosiformTerm.val_single]
  rw [hfilt]
  simp only [Finset.image_empty, Finset.empty_subset, true_and, PosiformTerm.val_single,
    Finset.image_singleton, Finset.card_empty, Nat.sub_zero]

private lemma termQuadCoeff_single_true [DecidableEq V] (v : V) (S : QuadIndex V) :
    termQuadCoeff (PosiformTerm.single v true) S = if S.1 = {v} then 1 else 0 := by
  rw [termQuadCoeff_def]
  have hfilt : ((PosiformTerm.single v true).1.filter fun p ↦ p.2 = true) = {(v, true)} := by
    simp [PosiformTerm.val_single]
  rw [hfilt]
  simp only [Finset.image_singleton, PosiformTerm.val_single, Finset.card_singleton]
  by_cases h : S.1 = {v}
  · simp [h]
  · have hne : ¬ ({v} ⊆ S.1 ∧ S.1 ⊆ {v}) := fun h' ↦ h (Finset.Subset.antisymm h'.2 h'.1)
    simp only [hne, h, ↓reduceIte]

private lemma termQuadCoeff_pair_ff [DecidableEq V] {u v : V} (huv : u ≠ v) (S : QuadIndex V) :
    termQuadCoeff (PosiformTerm.pair huv false false) S =
      if S.1 ⊆ {u, v} then (-1 : ℝ) ^ S.1.card else 0 := by
  rw [termQuadCoeff_def]
  have hfilt : ((PosiformTerm.pair huv false false).1.filter fun p ↦ p.2 = true) = ∅ := by
    simp [PosiformTerm.val_pair]
  rw [hfilt]
  simp only [Finset.image_empty, Finset.empty_subset, true_and, PosiformTerm.val_pair,
    Finset.image_insert, Finset.image_singleton, Finset.card_empty, Nat.sub_zero]

private lemma termQuadCoeff_pair_ft [DecidableEq V] {u v : V} (huv : u ≠ v) (S : QuadIndex V) :
    termQuadCoeff (PosiformTerm.pair huv false true) S =
      if {v} ⊆ S.1 ∧ S.1 ⊆ {u, v} then (-1 : ℝ) ^ (S.1.card - 1) else 0 := by
  rw [termQuadCoeff_def]
  have hfilt : ((PosiformTerm.pair huv false true).1.filter fun p ↦ p.2 = true) = {(v, true)} := by
    ext ⟨w, b⟩
    simp only [PosiformTerm.val_pair, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hb⟩
      · cases hb
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
  rw [hfilt]
  simp only [Finset.image_singleton, PosiformTerm.val_pair, Finset.image_insert,
    Finset.card_singleton]

private lemma termQuadCoeff_pair_tt [DecidableEq V] {u v : V} (huv : u ≠ v) (S : QuadIndex V) :
    termQuadCoeff (PosiformTerm.pair huv true true) S = if S.1 = {u, v} then 1 else 0 := by
  rw [termQuadCoeff_def]
  have hfilt : ((PosiformTerm.pair huv true true).1.filter fun p ↦ p.2 = true) =
      {(u, true), (v, true)} := by
    ext ⟨w, b⟩
    simp only [PosiformTerm.val_pair, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
  rw [hfilt]
  simp only [PosiformTerm.val_pair, Finset.image_insert, Finset.image_singleton]
  by_cases h : S.1 = {u, v}
  · simp [h]
  · have hne : ¬ ({u, v} ⊆ S.1 ∧ S.1 ⊆ {u, v}) := fun h' ↦ h (Finset.Subset.antisymm h'.2 h'.1)
    simp [h, hne]

private lemma sum_card_two_ite_eq [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    (g : {S : Finset V // S.card = 2} → ℝ) :
    (∑ S : {S : Finset V // S.card = 2}, if S.1 = {u, v} then g S else 0) =
      g ⟨{u, v}, Finset.card_pair huv⟩ := by
  rw [Finset.sum_eq_single ⟨{u, v}, Finset.card_pair huv⟩]
  · simp
  · intro S _ hne
    have hne' : S.1 ≠ {u, v} := fun h ↦ hne (Subtype.ext h)
    simp [hne']
  · intro hm; exact absurd (Finset.mem_univ _) hm

@[simp, grind =]
theorem evalRhysTerm_empty [Fintype V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) :
    evalRhysTerm x y PosiformTerm.empty = 1 := by
  classical
  rw [evalRhysTerm_def, rhysObj_apply]
  simp only [termQuadCoeff_empty, Finset.singleton_ne_empty, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, add_zero]
  have h2 : ∑ S : {S : Finset V // S.card = 2}, (if S.1 = ∅ then (1 : ℝ) else 0) * y S = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hne : S.1 ≠ ∅ := fun h ↦ by have := S.2; simp [h] at this
    simp [hne]
  rw [h2, add_zero]

@[simp, grind =]
theorem evalRhysTerm_single_false [Fintype V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) (v : V) :
    evalRhysTerm x y (PosiformTerm.single v false) = 1 - x v := by
  classical
  rw [evalRhysTerm_def, rhysObj_apply]
  simp only [termQuadCoeff_single_false, Finset.empty_subset, ↓reduceIte, Finset.card_empty,
    pow_zero, Finset.singleton_subset_iff, Finset.mem_singleton, Finset.card_singleton, pow_one]
  have h1 : (∑ w : V, (if w = v then (-1 : ℝ) else 0) * x w) = -x v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∑ S : {S : Finset V // S.card = 2},
      (if S.1 ⊆ {v} then (-1 : ℝ) ^ S.1.card else 0) * y S = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hns : ¬ S.1 ⊆ {v} := fun hsub ↦ by have := Finset.card_le_card hsub; simp [S.2] at this
    simp [hns]
  rw [h1, h2]; ring

@[simp, grind =]
theorem evalRhysTerm_single_true [Fintype V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) (v : V) :
    evalRhysTerm x y (PosiformTerm.single v true) = x v := by
  classical
  rw [evalRhysTerm_def, rhysObj_apply]
  simp only [termQuadCoeff_single_true, (Finset.singleton_ne_empty v).symm, ↓reduceIte,
    Finset.singleton_inj, zero_add]
  have h1 : (∑ w : V, (if w = v then (1 : ℝ) else 0) * x w) = x v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∑ S : {S : Finset V // S.card = 2}, (if S.1 = {v} then (1 : ℝ) else 0) * y S = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hne : S.1 ≠ {v} := fun h ↦ by have := S.2; simp [h] at this
    simp [hne]
  rw [h1, h2, add_zero]

@[simp, grind =]
theorem evalRhysTerm_pair_ff [Fintype V] [DecidableEq V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) {u v : V} (huv : u ≠ v) :
    evalRhysTerm x y (PosiformTerm.pair huv false false) =
      1 - x u - x v + y ⟨{u, v}, Finset.card_pair huv⟩ := by
  rw [evalRhysTerm_def, rhysObj_apply]
  simp only [termQuadCoeff_pair_ff, Finset.empty_subset, ↓reduceIte, Finset.card_empty, pow_zero,
    Finset.singleton_subset_iff, Finset.card_singleton, pow_one]
  have h1 : (∑ w : V, (if w ∈ ({u, v} : Finset V) then (-1 : ℝ) else 0) * x w) = -x u - x v := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun w _ hw ↦ by simp [hw]),
      Finset.sum_pair huv]
    simp; ring
  have h2 : (∑ S : {S : Finset V // S.card = 2},
      (if S.1 ⊆ {u, v} then (-1 : ℝ) ^ S.1.card else 0) * y S) =
      y ⟨{u, v}, Finset.card_pair huv⟩ := by
    have hrew : ∀ S : {S : Finset V // S.card = 2},
        (if S.1 ⊆ {u, v} then (-1 : ℝ) ^ S.1.card else 0) * y S =
          if S.1 = {u, v} then y S else 0 := fun S ↦ by
      by_cases h : S.1 = {u, v}
      · simp [h, Finset.card_pair huv]
      · have hns : ¬ S.1 ⊆ {u, v} := fun hsub ↦
          h (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, Finset.card_pair huv]))
        simp [h, hns]
    simp_rw [hrew]
    exact sum_card_two_ite_eq huv y
  rw [h1, h2]; ring

@[simp, grind =]
theorem evalRhysTerm_pair_ft [Fintype V] [DecidableEq V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) {u v : V} (huv : u ≠ v) :
    evalRhysTerm x y (PosiformTerm.pair huv false true) =
      x v - y ⟨{u, v}, Finset.card_pair huv⟩ := by
  rw [evalRhysTerm_def, rhysObj_apply]
  simp only [termQuadCoeff_pair_ft, Finset.subset_empty, Finset.singleton_ne_empty, false_and,
    ↓reduceIte, zero_add, Finset.singleton_subset_iff, Finset.mem_singleton, Finset.card_singleton,
    Nat.sub_self, pow_zero]
  have h1 : (∑ w : V, (if v = w ∧ w ∈ ({u, v} : Finset V) then (1 : ℝ) else 0) * x w) = x v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (∑ S : {S : Finset V // S.card = 2},
      (if v ∈ S.1 ∧ S.1 ⊆ {u, v} then (-1 : ℝ) ^ (S.1.card - 1) else 0) * y S) =
      -y ⟨{u, v}, Finset.card_pair huv⟩ := by
    have hrew : ∀ S : {S : Finset V // S.card = 2},
        (if v ∈ S.1 ∧ S.1 ⊆ {u, v} then (-1 : ℝ) ^ (S.1.card - 1) else 0) * y S =
          if S.1 = {u, v} then -y S else 0 := fun S ↦ by
      by_cases h : S.1 = {u, v}
      · simp [h, Finset.card_pair huv]
      · have hns : ¬ S.1 ⊆ {u, v} := fun hsub ↦
          h (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, Finset.card_pair huv]))
        simp [h, hns]
    simp_rw [hrew]
    exact sum_card_two_ite_eq huv (fun S ↦ -y S)
  rw [h1, h2]; ring

@[simp, grind =]
theorem evalRhysTerm_pair_tf [Fintype V] [DecidableEq V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) {u v : V} (huv : u ≠ v) :
    evalRhysTerm x y (PosiformTerm.pair huv true false) =
      x u - y ⟨{u, v}, Finset.card_pair huv⟩ := by
  rw [PosiformTerm.pair_comm huv true false, evalRhysTerm_pair_ft]
  have hpair : (⟨{v, u}, Finset.card_pair huv.symm⟩ : {S : Finset V // S.card = 2}) =
      ⟨{u, v}, Finset.card_pair huv⟩ := Subtype.ext (Finset.pair_comm v u)
  rw [hpair]

@[simp, grind =]
theorem evalRhysTerm_pair_tt [Fintype V] [DecidableEq V] (x : V → ℝ)
    (y : {S : Finset V // S.card = 2} → ℝ) {u v : V} (huv : u ≠ v) :
    evalRhysTerm x y (PosiformTerm.pair huv true true) =
      y ⟨{u, v}, Finset.card_pair huv⟩ := by
  rw [evalRhysTerm_def, rhysObj_apply]
  simp only [termQuadCoeff_pair_tt, (Finset.insert_ne_empty u {v}).symm, ↓reduceIte, zero_add]
  have h1 : ∑ w : V, (if ({w} : Finset V) = {u, v} then (1 : ℝ) else 0) * x w = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : ({w} : Finset V) ≠ {u, v} := fun h ↦ by
      have hc := congrArg Finset.card h; simp [Finset.card_pair huv] at hc
    simp [hne]
  have h2 : (∑ S : {S : Finset V // S.card = 2},
      (if S.1 = {u, v} then (1 : ℝ) else 0) * y S) =
      y ⟨{u, v}, Finset.card_pair huv⟩ := by
    have hrew : ∀ S : {S : Finset V // S.card = 2},
        (if S.1 = {u, v} then (1 : ℝ) else 0) * y S = if S.1 = {u, v} then y S else 0 := fun S ↦ by
      split_ifs <;> ring
    simp_rw [hrew]
    exact sum_card_two_ite_eq huv y
  rw [h1, h2, zero_add]

/-- Evaluating `evalRhysTerm` on the product lift `(x, rhysProdLift x)` recovers the literal
product `∏ p ∈ t.1, evalLiteral x p`. -/
theorem evalRhysTerm_rhysProdLift [Fintype V] (x : V → ℝ) (t : PosiformTerm V) :
    evalRhysTerm x (rhysProdLift x) t = ∏ p ∈ t.1, evalLiteral x p := by
  classical
  have h1 : evalRhysTerm x (rhysProdLift x) t = evalQuadForm (termQuadCoeff t) x := by
    rw [evalRhysTerm_def, rhysObj_rhysProdLift_eq_evalQuadForm]
  have h2 : posiformToQuad (fun s : PosiformTerm V ↦ if s = t then (1 : ℝ) else 0) =
      termQuadCoeff t := by
    ext S; rw [posiformToQuad_apply]; simp
  rw [h1, ← h2, evalQuadForm_posiformToQuad, evalPosiform_def]; simp

/-- Every linearized posiform term `evalRhysTerm x y t` is nonnegative on the Rhys LP feasible
polytope `IsRhysFeasible x y`. -/
theorem evalRhysTerm_nonneg [Fintype V] {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (t : PosiformTerm V) : 0 ≤ evalRhysTerm x y t := by
  classical
  rcases PosiformTerm.eq_empty_or_single_or_pair t with rfl | ⟨v, b, rfl⟩ | ⟨u, v, huv, a, b, rfl⟩
  · rw [evalRhysTerm_empty]; exact zero_le_one
  · cases b
    · rw [evalRhysTerm_single_false]; linarith [h.le_one_x v]
    · rw [evalRhysTerm_single_true]; exact h.nonneg_x v
  · have hu : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
    have hv : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    cases a <;> cases b
    · rw [evalRhysTerm_pair_ff]; exact h.one_sub_add_nonneg hu hv huv
    · rw [evalRhysTerm_pair_ft]; exact h.sub_nonneg hv
    · rw [evalRhysTerm_pair_tf]; exact h.sub_nonneg hu
    · rw [evalRhysTerm_pair_tt]; exact h.nonneg_y _

/-- Exact linearity identity expanding `rhysObj (posiformToQuad β) x y` as the weighted sum of
linearized posiform terms `evalRhysTerm x y t`. -/
theorem rhysObj_posiformToQuad [Fintype V] [DecidableEq V] (β : PosiformTerm V → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    rhysObj (posiformToQuad β) x y = ∑ t : PosiformTerm V, β t * evalRhysTerm x y t := by
  simp only [rhysObj_apply, evalRhysTerm_def, posiformToQuad_apply, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (v : V) (t : PosiformTerm V) ↦
        β t * termQuadCoeff t ⟨{v}, by simp⟩ * x v),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (S : {S : Finset V // S.card = 2}) (t : PosiformTerm V) ↦
        β t * termQuadCoeff t ⟨S.1, S.2.le⟩ * y S)]
  simp only [mul_assoc]

/-- For any quadratic posiform representation `β ∈ P_2(c)`, the Rhys LP objective equals the sum of
weighted linearized posiform terms `∑ t, β t * evalRhysTerm x y t`. -/
theorem rhysObj_eq_sum_evalRhysTerm [Fintype V] [DecidableEq V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} (hβ : IsPosiformRep c β)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    rhysObj c x y = ∑ t : PosiformTerm V, β t * evalRhysTerm x y t := by
  have hq : posiformToQuad β = c := ((isPosiformRep_iff_posiformToQuad_eq c β).mp hβ).2
  rw [← hq, rhysObj_posiformToQuad]

/-- **Continuous posiform expansion**: for any posiform representation `β ∈ P_2(c)`, the Rhys LP
objective `rhysObj c x y` expands explicitly into its constant offset, unary literal terms, and
linearized four-term McCormick pairwise combinations. -/
theorem rhysObj_eq_continuous_posiform [Fintype V] [DecidableEq V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} (hβ : IsPosiformRep c β)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    rhysObj c x y =
      β PosiformTerm.empty +
        ∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
          β (PosiformTerm.single v true) * x v) +
        (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
          β (PosiformTerm.pair h false false) *
            (1 - x u - x v + y ⟨{u, v}, Finset.card_pair h⟩) +
          β (PosiformTerm.pair h false true) * (x v - y ⟨{u, v}, Finset.card_pair h⟩) +
          β (PosiformTerm.pair h true false) * (x u - y ⟨{u, v}, Finset.card_pair h⟩) +
          β (PosiformTerm.pair h true true) * y ⟨{u, v}, Finset.card_pair h⟩) / 2 := by
  let γ : PosiformTerm V → ℝ := fun t ↦ (2 : ℝ) ^ t.1.card * (β t * evalRhysTerm x y t)
  have hhalf : ∀ p : V × Bool, evalLiteral (fun _ : V ↦ (1 / 2 : ℝ)) p = 1 / 2 := fun p ↦ by
    rcases p with ⟨_, _ | _⟩
    · simp only [evalLiteral_false]; norm_num
    · exact evalLiteral_true _ _
  have hsum : ∑ t : PosiformTerm V, β t * evalRhysTerm x y t =
      evalPosiform γ (fun _ : V ↦ (1 / 2 : ℝ)) := by
    rw [evalPosiform_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hprod : ∏ p ∈ t.1, evalLiteral (fun _ : V ↦ (1 / 2 : ℝ)) p = (1 / 2 : ℝ) ^ t.1.card := by
      rw [Finset.prod_congr rfl fun p _ ↦ hhalf p, Finset.prod_const]
    rw [hprod]
    dsimp only [γ]
    rw [mul_right_comm, ← mul_pow]
    norm_num
  rw [rhysObj_eq_sum_evalRhysTerm hβ, hsum, evalPosiform_eq_split_pair]
  have h0 : γ PosiformTerm.empty = β PosiformTerm.empty := by simp [γ]
  have h1 : ∀ v : V,
      γ (PosiformTerm.single v false) * (1 - (1 / 2 : ℝ)) +
        γ (PosiformTerm.single v true) * (1 / 2 : ℝ) =
      β (PosiformTerm.single v false) * (1 - x v) + β (PosiformTerm.single v true) * x v := by
    intro v; simp [γ]; ring
  have h2 : ∀ u v : V,
      (if h : u = v then (0 : ℝ) else
        γ (PosiformTerm.pair h false false) * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) +
        γ (PosiformTerm.pair h false true) * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) +
        γ (PosiformTerm.pair h true false) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) +
        γ (PosiformTerm.pair h true true) * (1 / 2 : ℝ) * (1 / 2 : ℝ)) =
      if h : u = v then (0 : ℝ) else
        β (PosiformTerm.pair h false false) *
          (1 - x u - x v + y ⟨{u, v}, Finset.card_pair h⟩) +
        β (PosiformTerm.pair h false true) * (x v - y ⟨{u, v}, Finset.card_pair h⟩) +
        β (PosiformTerm.pair h true false) * (x u - y ⟨{u, v}, Finset.card_pair h⟩) +
        β (PosiformTerm.pair h true true) * y ⟨{u, v}, Finset.card_pair h⟩ := by
    intro u v
    by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceDIte, γ, PosiformTerm.val_pair, evalRhysTerm_pair_ff,
        evalRhysTerm_pair_ft, evalRhysTerm_pair_tf, evalRhysTerm_pair_tt]
      have hcard : ∀ a b : Bool, ({(u, a), (v, b)} : Finset (V × Bool)).card = 2 := fun a b ↦
        Finset.card_pair (fun hp ↦ h (congrArg Prod.fst hp))
      simp only [hcard]
      ring
  rw [h0]
  simp only [h1, h2]

end LinearizedPosiform

/-! ### Weak and strong roof duality and complementary slackness -/

section RoofDuality

variable {V : Type*} [Fintype V]

/-- **Weak roof duality (pointwise)**: the constant term `β_∅` of any quadratic posiform
representation `β ∈ P_2(c)` lower-bounds `rhysObj c x y` at every Rhys-feasible `(x, y)`. -/
theorem posiformConst_le_rhysObj {c : QuadIndex V → ℝ} {β : PosiformTerm V → ℝ}
    (hβ : IsPosiformRep c β) {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (hxy : IsRhysFeasible x y) :
    β PosiformTerm.empty ≤ rhysObj c x y := by
  classical
  rw [rhysObj_eq_sum_evalRhysTerm hβ,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ PosiformTerm.empty),
    evalRhysTerm_empty, mul_one]
  have hnn : 0 ≤ ∑ t ∈ Finset.univ.erase PosiformTerm.empty, β t * evalRhysTerm x y t :=
    Finset.sum_nonneg fun t ht ↦
      mul_nonneg (hβ.isPosiformNonneg t (Finset.ne_of_mem_erase ht)) (evalRhysTerm_nonneg hxy t)
  linarith

/-- The constant term `β_∅` of any quadratic posiform representation `β ∈ P_2(c)` is at most the
Rhys LP optimal value `rhysOptVal c`. -/
theorem posiformConst_le_rhysOptVal {c : QuadIndex V → ℝ} {β : PosiformTerm V → ℝ}
    (hβ : IsPosiformRep c β) :
    β PosiformTerm.empty ≤ rhysOptVal c := by
  obtain ⟨x, y, hopt⟩ := exists_isRhysOptimal c
  rw [← hopt.rhysObj_eq_rhysOptVal]
  exact posiformConst_le_rhysObj hβ hopt.isRhysFeasible

/-- **Weak roof duality**: `roofDualBound c ≤ rhysOptVal c`. -/
theorem roofDualBound_le_rhysOptVal (c : QuadIndex V → ℝ) :
    roofDualBound c ≤ rhysOptVal c := by
  obtain ⟨β₀, hβ₀⟩ := exists_isPosiformRep c
  rw [roofDualBound_def]
  exact csSup_le ⟨β₀ PosiformTerm.empty, β₀, hβ₀, rfl⟩
    fun _ ⟨_, hβ, hr⟩ ↦ hr ▸ posiformConst_le_rhysOptVal hβ

/-- **Attainment of strong roof duality**: via affine Farkas duality on the McCormick constraints,
every QUBO instance `c` admits a quadratic posiform representation `β ∈ P_2(c)` whose constant
offset equals `rhysOptVal c`. -/
theorem exists_isPosiformRep_const_eq_rhysOptVal (c : QuadIndex V → ℝ) :
    ∃ β, IsPosiformRep c β ∧ β PosiformTerm.empty = rhysOptVal c := by
  classical
  let m := {t : PosiformTerm V // t ≠ PosiformTerm.empty}
  let n := V ⊕ {S : Finset V // S.card = 2}
  let colIdx : n → QuadIndex V := Sum.elim QuadIndex.single (fun S ↦ ⟨S.1, S.2.le⟩)
  let A : Matrix m n ℝ := Matrix.of fun t j ↦ -termQuadCoeff t.1 (colIdx j)
  let b : m → ℝ := fun t ↦ termQuadCoeff t.1 QuadIndex.empty
  let d : n → ℝ := fun j ↦ -c (colIdx j)
  let δ : ℝ := c QuadIndex.empty - rhysOptVal c
  have hsingle_eq : ∀ v : V, (⟨{v}, by simp⟩ : QuadIndex V) = QuadIndex.single v := fun v ↦
    Subtype.ext (QuadIndex.val_single v).symm
  have hempty_eq : (⟨∅, Nat.zero_le 2⟩ : QuadIndex V) = QuadIndex.empty :=
    Subtype.ext QuadIndex.val_empty.symm
  have hrow : ∀ (w : n → ℝ) (t : m),
      b t - A.mulVec w t = evalRhysTerm (fun v ↦ w (Sum.inl v)) (fun S ↦ w (Sum.inr S)) t.1 := by
    intro w t
    rw [evalRhysTerm_def, rhysObj_apply, hempty_eq]
    simp only [b, A, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
      hsingle_eq]
    rw [Fintype.sum_sum_type (f := fun j : V ⊕ {S : Finset V // S.card = 2} ↦
      termQuadCoeff t.1 (colIdx j) * w j)]
    simp only [colIdx, Sum.elim_inl, Sum.elim_inr]
    ring
  have hfeas_iff : ∀ w : n → ℝ,
      A.mulVec w ≤ b ↔ IsRhysFeasible (fun v ↦ w (Sum.inl v)) (fun S ↦ w (Sum.inr S)) := by
    intro w
    constructor
    · intro hAw
      rw [isRhysFeasible_iff_pair]
      have hterm : ∀ (t : PosiformTerm V) (ht : t ≠ PosiformTerm.empty),
          0 ≤ evalRhysTerm (fun v ↦ w (Sum.inl v)) (fun S ↦ w (Sum.inr S)) t := fun t ht ↦ by
        have hle := hAw ⟨t, ht⟩
        rw [← hrow w ⟨t, ht⟩]
        linarith
      refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v huv ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · simpa only [evalRhysTerm_single_true] using
          hterm (PosiformTerm.single v true) (PosiformTerm.single_ne_empty v true)
      · have h1 := hterm (PosiformTerm.single v false) (PosiformTerm.single_ne_empty v false)
        rw [evalRhysTerm_single_false] at h1
        linarith
      · have hff := hterm (PosiformTerm.pair huv false false)
          (PosiformTerm.pair_ne_empty huv false false)
        rw [evalRhysTerm_pair_ff] at hff
        linarith
      · have htf := hterm (PosiformTerm.pair huv true false)
          (PosiformTerm.pair_ne_empty huv true false)
        rw [evalRhysTerm_pair_tf] at htf
        linarith
      · have hft := hterm (PosiformTerm.pair huv false true)
          (PosiformTerm.pair_ne_empty huv false true)
        rw [evalRhysTerm_pair_ft] at hft
        linarith
      · simpa only [evalRhysTerm_pair_tt] using
          hterm (PosiformTerm.pair huv true true) (PosiformTerm.pair_ne_empty huv true true)
    · intro hfeas t
      have hnn := evalRhysTerm_nonneg hfeas t.1
      rw [← hrow w t] at hnn
      linarith
  have hne : ∃ w : n → ℝ, A.mulVec w ≤ b := ⟨0, (hfeas_iff 0).mpr isRhysFeasible_zero⟩
  have hvalid : ∀ w : n → ℝ, A.mulVec w ≤ b → d ⬝ᵥ w ≤ δ := by
    intro w hAw
    have hfeas := (hfeas_iff w).mp hAw
    have hle := rhysOptVal_le_of_isRhysFeasible c hfeas
    have hobj : rhysObj c (fun v ↦ w (Sum.inl v)) (fun S ↦ w (Sum.inr S)) =
        c QuadIndex.empty - d ⬝ᵥ w := by
      rw [rhysObj_apply, hempty_eq]
      simp only [d, dotProduct, neg_mul, Finset.sum_neg_distrib, hsingle_eq]
      rw [Fintype.sum_sum_type (f := fun j : V ⊕ {S : Finset V // S.card = 2} ↦
        c (colIdx j) * w j)]
      simp only [colIdx, Sum.elim_inl, Sum.elim_inr]
      ring
    rw [hobj] at hle
    dsimp only [δ]
    linarith
  obtain ⟨u, hu, hAu, hub⟩ := (Matrix.farkas_affine hne d δ).mp hvalid
  let β : PosiformTerm V → ℝ := fun t ↦
    if ht : t = PosiformTerm.empty then
      c QuadIndex.empty - ∑ s : m, u s * termQuadCoeff s.1 QuadIndex.empty
    else
      u ⟨t, ht⟩
  have hnn : IsPosiformNonneg β := fun t ht ↦ by
    simp only [β, ht, ↓reduceDIte]
    exact hu ⟨t, ht⟩
  have hsum_erase : ∀ S : QuadIndex V,
      ∑ t ∈ Finset.univ.erase PosiformTerm.empty, β t * termQuadCoeff t S =
        ∑ s : m, u s * termQuadCoeff s.1 S := fun S ↦ by
    refine Finset.sum_bij (fun (t : PosiformTerm V) ht ↦ ⟨t, Finset.ne_of_mem_erase ht⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
      (fun t ht ↦ ?_)
    have hne' : t ≠ PosiformTerm.empty := Finset.ne_of_mem_erase ht
    simp only [β, hne', ↓reduceDIte]
  have hcoord : ∀ j : n, ∑ s : m, u s * termQuadCoeff s.1 (colIdx j) = c (colIdx j) := by
    intro j
    have hj := congrFun hAu j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply, d,
      neg_mul, Finset.sum_neg_distrib] at hj
    have hcomm : ∑ s : m, u s * termQuadCoeff s.1 (colIdx j) =
        ∑ s : m, termQuadCoeff s.1 (colIdx j) * u s :=
      Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    linarith
  have hquad : posiformToQuad β = c := by
    ext S
    rw [posiformToQuad_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ PosiformTerm.empty),
      hsum_erase S]
    rcases QuadIndex.eq_empty_or_single_or_pair S with rfl | ⟨v, rfl⟩ | ⟨u', v', huv', rfl⟩
    · rw [termQuadCoeff_empty, QuadIndex.val_empty]
      simp only [β, ↓reduceDIte, ↓reduceIte, mul_one]
      ring
    · rw [termQuadCoeff_empty, QuadIndex.val_single]
      simp only [Finset.singleton_ne_empty, ↓reduceIte, mul_zero, zero_add]
      exact hcoord (Sum.inl v)
    · rw [termQuadCoeff_empty, QuadIndex.val_pair]
      simp only [Finset.insert_ne_empty, ↓reduceIte, mul_zero, zero_add]
      have hj := hcoord (Sum.inr ⟨{u', v'}, Finset.card_pair huv'⟩)
      have hpair : colIdx (Sum.inr ⟨{u', v'}, Finset.card_pair huv'⟩) = QuadIndex.pair huv' :=
        Subtype.ext (QuadIndex.val_pair huv').symm
      rwa [hpair] at hj
  have hrep : IsPosiformRep c β := (isPosiformRep_iff_posiformToQuad_eq c β).mpr ⟨hnn, hquad⟩
  refine ⟨β, hrep, le_antisymm (posiformConst_le_rhysOptVal hrep) ?_⟩
  have hdot : u ⬝ᵥ b = ∑ s : m, u s * termQuadCoeff s.1 QuadIndex.empty := rfl
  simp only [β, ↓reduceDIte]
  dsimp only [δ] at hub
  linarith

/-- **Hammer–Hansen–Simeone Strong Roof Duality Theorem**: the roof-dual bound `roofDualBound c`
equals the Rhys LP optimal value `rhysOptVal c`. -/
theorem roofDualBound_eq_rhysOptVal (c : QuadIndex V → ℝ) :
    roofDualBound c = rhysOptVal c := by
  refine le_antisymm (roofDualBound_le_rhysOptVal c) ?_
  obtain ⟨β, hβ, hconst⟩ := exists_isPosiformRep_const_eq_rhysOptVal c
  rw [← hconst]
  exact posiformConst_le_roofDualBound hβ

/-- Every QUBO instance `c` on a finite vertex set admits a roof-dual-optimal quadratic posiform
representation `β ∈ P_2(c)`. -/
theorem exists_isRoofDualOptimal (c : QuadIndex V → ℝ) :
    ∃ β, IsRoofDualOptimal c β := by
  obtain ⟨β, hβ, hconst⟩ := exists_isPosiformRep_const_eq_rhysOptVal c
  exact ⟨β, (isRoofDualOptimal_iff c β).mpr ⟨hβ, hconst.trans (roofDualBound_eq_rhysOptVal c).symm⟩⟩

/-- Every Rhys LP optimal solution attains objective value equal to `roofDualBound c`. -/
theorem IsRhysOptimal.rhysObj_eq_roofDualBound {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} (hxy : IsRhysOptimal c x y) :
    rhysObj c x y = roofDualBound c := by
  rw [hxy.rhysObj_eq_rhysOptVal, roofDualBound_eq_rhysOptVal]

/-- Sum-form complementary slackness: for any Rhys LP optimal `(x, y)` and roof-dual-optimal
posiform `β`, the sum of all non-constant weighted linearized terms vanishes. -/
theorem IsRhysOptimal.sum_nonempty_evalRhysTerm_eq_zero [DecidableEq V] {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} {β : PosiformTerm V → ℝ}
    (hxy : IsRhysOptimal c x y) (hβ : IsRoofDualOptimal c β) :
    ∑ t ∈ Finset.univ.erase PosiformTerm.empty, β t * evalRhysTerm x y t = 0 := by
  obtain ⟨hrep, hconst⟩ := (isRoofDualOptimal_iff c β).mp hβ
  have hobj := hxy.rhysObj_eq_roofDualBound
  rw [rhysObj_eq_sum_evalRhysTerm hrep,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ PosiformTerm.empty),
    evalRhysTerm_empty, mul_one, hconst] at hobj
  linarith

/-- **Complementary slackness**: for any Rhys LP optimal `(x, y)`, roof-dual-optimal posiform `β`,
and non-empty posiform term `t ≠ ∅`, the product `β t * evalRhysTerm x y t` vanishes. -/
theorem IsRhysOptimal.mul_evalRhysTerm_eq_zero {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} {β : PosiformTerm V → ℝ}
    (hxy : IsRhysOptimal c x y) (hβ : IsRoofDualOptimal c β)
    {t : PosiformTerm V} (ht : t ≠ PosiformTerm.empty) :
    β t * evalRhysTerm x y t = 0 := by
  classical
  have hsum := hxy.sum_nonempty_evalRhysTerm_eq_zero hβ
  have hrep : IsPosiformRep c β := ((isRoofDualOptimal_iff c β).mp hβ).1
  have hnn : ∀ s ∈ Finset.univ.erase PosiformTerm.empty, 0 ≤ β s * evalRhysTerm x y s :=
    fun s hs ↦ mul_nonneg (hrep.isPosiformNonneg s (Finset.ne_of_mem_erase hs))
      (evalRhysTerm_nonneg hxy.isRhysFeasible s)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum t
    (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)

/-- For any Rhys LP optimal `(x, y)` and roof-dual-optimal posiform `β`, every non-empty active
term (`β t ≠ 0`) has vanishing linearized evaluation `evalRhysTerm x y t = 0`. -/
theorem IsRhysOptimal.evalRhysTerm_eq_zero_of_ne_zero {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} {β : PosiformTerm V → ℝ}
    (hxy : IsRhysOptimal c x y) (hβ : IsRoofDualOptimal c β)
    {t : PosiformTerm V} (ht : t ≠ PosiformTerm.empty) (hβt : β t ≠ 0) :
    evalRhysTerm x y t = 0 :=
  (mul_eq_zero.mp (hxy.mul_evalRhysTerm_eq_zero hβ ht)).resolve_left hβt

end RoofDuality

/-! ### Autarky and Hammer–Hansen–Simeone Rhys LP persistency -/

section Persistency

variable {V : Type*} [Fintype V]

private lemma exists_falsified_of_evalLiteral_eq_zero {x : V → ℝ} {p : V × Bool}
    (hp : evalLiteral x p = 0) :
    ∃ hmem : p.1 ∈ integralDomain x, integralAssign x ⟨p.1, hmem⟩ ≠ p.2 := by
  rcases p with ⟨w, _ | _⟩
  · rw [evalLiteral_false] at hp
    have hw1 : x w = 1 := by linarith
    have hmem : w ∈ integralDomain x := (mem_integralDomain_iff x w).mpr (Or.inr hw1)
    refine ⟨hmem, ?_⟩
    rw [(integralAssign_eq_true_iff x ⟨w, hmem⟩).mpr hw1]
    exact Bool.false_ne_true.symm
  · rw [evalLiteral_true] at hp
    have hmem : w ∈ integralDomain x := (mem_integralDomain_iff x w).mpr (Or.inl hp)
    refine ⟨hmem, ?_⟩
    rw [(integralAssign_eq_false_iff x ⟨w, hmem⟩).mpr hp]
    exact Bool.false_ne_true

/-- **Complementary slackness to autarky**: for any Rhys LP optimal solution `(x, y)` and any
roof-dual-optimal quadratic posiform `β`, the induced Boolean assignment `integralAssign x` on the
integral domain `integralDomain x` is an autarky of `β`. -/
theorem IsRhysOptimal.isAutarky_integralAssign {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} {β : PosiformTerm V → ℝ}
    (hxy : IsRhysOptimal c x y) (hβ : IsRoofDualOptimal c β) :
    IsAutarky β (integralDomain x) (integralAssign x) := by
  classical
  rw [isAutarky_iff]
  intro t
  by_cases hβt : β t = 0
  · exact Or.inl hβt
  · by_cases hdisj : ∀ p ∈ t.1, p.1 ∉ integralDomain x
    · exact Or.inr (Or.inl hdisj)
    · push Not at hdisj
      obtain ⟨p₀, hp₀_mem, hp₀_int⟩ := hdisj
      have ht : t ≠ PosiformTerm.empty := fun h ↦ by
        rw [h, PosiformTerm.val_empty] at hp₀_mem
        exact Finset.notMem_empty p₀ hp₀_mem
      have heval0 : evalRhysTerm x y t = 0 := hxy.evalRhysTerm_eq_zero_of_ne_zero hβ ht hβt
      refine Or.inr (Or.inr ?_)
      rcases PosiformTerm.eq_empty_or_single_or_pair t with
          rfl | ⟨v, b, rfl⟩ | ⟨u, v, huv, a, b, rfl⟩
      · exact absurd rfl ht
      · have hlit0 : evalLiteral x (v, b) = 0 := by
          cases b
          · rwa [evalRhysTerm_single_false] at heval0
          · rwa [evalRhysTerm_single_true] at heval0
        obtain ⟨hmem, hne⟩ := exists_falsified_of_evalLiteral_eq_zero hlit0
        exact ⟨(v, b), by simp, hmem, hne⟩
      · have hu_mem : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
        have hv_mem : v ∈ ({u, v} : Finset V) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have huv_int : u ∈ integralDomain x ∨ v ∈ integralDomain x := by
          simp only [PosiformTerm.val_pair, Finset.mem_insert, Finset.mem_singleton] at hp₀_mem
          rcases hp₀_mem with rfl | rfl
          · exact Or.inl hp₀_int
          · exact Or.inr hp₀_int
        have hy_mul : y ⟨{u, v}, Finset.card_pair huv⟩ = x u * x v := by
          rcases huv_int with hu | hv
          · exact hxy.isRhysFeasible.pair_eq_mul_of_binary hu_mem hv_mem huv
              ((mem_integralDomain_iff x u).mp hu)
          · rw [mul_comm]
            exact hxy.isRhysFeasible.pair_eq_mul_of_binary hv_mem hu_mem huv.symm
              ((mem_integralDomain_iff x v).mp hv)
        have hprod0 : evalLiteral x (u, a) * evalLiteral x (v, b) = 0 := by
          cases a <;> cases b
          · rw [evalRhysTerm_pair_ff, hy_mul] at heval0
            simp only [evalLiteral_false]; linarith
          · rw [evalRhysTerm_pair_ft, hy_mul] at heval0
            simp only [evalLiteral_false, evalLiteral_true]; linarith
          · rw [evalRhysTerm_pair_tf, hy_mul] at heval0
            simp only [evalLiteral_true, evalLiteral_false]; linarith
          · rw [evalRhysTerm_pair_tt, hy_mul] at heval0
            simp only [evalLiteral_true]; exact heval0
        rcases mul_eq_zero.mp hprod0 with hua0 | hvb0
        · obtain ⟨hmem, hne⟩ := exists_falsified_of_evalLiteral_eq_zero hua0
          exact ⟨(u, a), by simp, hmem, hne⟩
        · obtain ⟨hmem, hne⟩ := exists_falsified_of_evalLiteral_eq_zero hvb0
          exact ⟨(v, b), by simp, hmem, hne⟩

/-- The integral domain of any Rhys LP optimal solution is contained in the maximal autarky domain
of every roof-dual-optimal posiform `β`. -/
theorem IsRhysOptimal.integralDomain_subset_maxAutarkyDomain {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} {β : PosiformTerm V → ℝ}
    (hxy : IsRhysOptimal c x y) (hβ : IsRoofDualOptimal c β) :
    integralDomain x ⊆ maxAutarkyDomain β :=
  subset_maxAutarkyDomain_of_isAutarky (hxy.isAutarky_integralAssign hβ)

/-- The integral domain of any Rhys LP optimal solution is contained in the union
`allPosiformAutarkyDomain c` of all posiform autarky domains for `c`. -/
theorem IsRhysOptimal.integralDomain_subset_allPosiformAutarkyDomain {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (hxy : IsRhysOptimal c x y) :
    integralDomain x ⊆ allPosiformAutarkyDomain c := by
  obtain ⟨β, hβ⟩ := exists_isRoofDualOptimal c
  exact (hxy.integralDomain_subset_maxAutarkyDomain hβ).trans
    (maxAutarkyDomain_subset_allPosiformAutarkyDomain ((isRoofDualOptimal_iff c β).mp hβ).1)

/-- **Hammer–Hansen–Simeone Rhys LP Persistency Theorem**: for any Rhys LP optimal solution
`(x, y)`, the partial Boolean assignment `integralAssign x` on `integralDomain x` is partially
optimal for `c` (extends to some global QUBO minimizer `x^*` of `evalQuadForm c`). -/
theorem IsRhysOptimal.isPartiallyOptimal {c : QuadIndex V → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (hxy : IsRhysOptimal c x y) :
    IsPartiallyOptimal c (integralDomain x) (integralAssign x) := by
  obtain ⟨β, hβ⟩ := exists_isRoofDualOptimal c
  exact (hxy.isAutarky_integralAssign hβ).isPartiallyOptimal
    ((isRoofDualOptimal_iff c β).mp hβ).1

end Persistency

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private def finTwoFullPair : {S : Finset (Fin 2) // S.card = 2} :=
  ⟨Finset.univ, by decide⟩

private lemma eq_finTwoFullPair (S : {S : Finset (Fin 2) // S.card = 2}) :
    S = finTwoFullPair :=
  Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using S.2))

private lemma sum_finTwoPair (f : {S : Finset (Fin 2) // S.card = 2} → ℝ) :
    ∑ S : {S : Finset (Fin 2) // S.card = 2}, f S = f finTwoFullPair := by
  have huniv : (Finset.univ : Finset {S : Finset (Fin 2) // S.card = 2}) = {finTwoFullPair} := by
    ext S; simp [eq_finTwoFullPair S]
  rw [huniv, Finset.sum_singleton]

/-- Nontrivial `Fin 2` strong roof duality witness: for `-x 0 - x 1 + 2 * x 0 * x 1`, both
`roofDualBound` and `rhysOptVal` equal `-1`, attained at the strictly fractional Rhys LP solution
`((1/2, 1/2), 0)`. -/
theorem roofDualBound_eq_rhysOptVal_fin_two_witness :
    let c : QuadIndex (Fin 2) → ℝ :=
      fun S ↦ if S.1.card = 1 then (-1 : ℝ) else if S.1.card = 2 then 2 else 0
    roofDualBound c = -1 ∧ rhysOptVal c = -1 ∧
      rhysObj c (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 = -1 := by
  intro c
  have hopt : IsRhysOptimal c (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 := isRhysOptimal_fin_two_witness
  have hobj : rhysObj c (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 = -1 := by
    rw [rhysObj_apply, sum_finTwoPair, Fin.sum_univ_two]
    simp only [c, finTwoFullPair, Finset.card_empty, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, Pi.zero_apply]
    norm_num
  have hval : rhysOptVal c = -1 := by
    rw [← hopt.rhysObj_eq_rhysOptVal, hobj]
  exact ⟨(roofDualBound_eq_rhysOptVal c).trans hval, hval, hobj⟩

/-- Nontrivial `Fin 2` Rhys LP persistency witness: for the quadratic objective
`-2 * x 0 - x 1 + x 0 * x 1`, the partially integral pair `(![1, 1/2], fun _ ↦ 1/2)` is
Rhys-optimal with nonempty proper integral domain `{0}` (`0 ∈ integralDomain`,
`1 ∉ integralDomain`), and Rhys persistency yields a global QUBO minimizer `x^*` with
`x^* 0 = 1`. -/
theorem isRhysOptimal_persistency_fin_two_witness :
    let c : QuadIndex (Fin 2) → ℝ := fun S ↦
      if S = QuadIndex.single 0 then -2
      else if S = QuadIndex.single 1 then -1
      else if S.1.card = 2 then 1 else 0
    let x : Fin 2 → ℝ := ![(1 : ℝ), 1 / 2]
    let y : {S : Finset (Fin 2) // S.card = 2} → ℝ := fun _ ↦ 1 / 2
    IsRhysOptimal c x y ∧
      (0 : Fin 2) ∈ integralDomain x ∧
      (1 : Fin 2) ∉ integralDomain x ∧
      IsPartiallyOptimal c (integralDomain x) (integralAssign x) ∧
      ∃ xStar, IsQuadMinSol c xStar ∧ xStar 0 = 1 := by
  intro c x y
  have h01 : QuadIndex.single (0 : Fin 2) ≠ QuadIndex.single 1 := fun h ↦ by
    have := QuadIndex.single_injective h; norm_num at this
  have hpair_ne_single : ∀ v : Fin 2,
      (⟨finTwoFullPair.1, finTwoFullPair.2.le⟩ : QuadIndex (Fin 2)) ≠ QuadIndex.single v :=
    fun v h ↦ by
      have hc := congrArg (fun S : QuadIndex (Fin 2) ↦ S.1.card) h
      simp [finTwoFullPair] at hc
  have hobj : ∀ (x' : Fin 2 → ℝ) (y' : {S : Finset (Fin 2) // S.card = 2} → ℝ),
      rhysObj c x' y' = -2 * x' 0 - x' 1 + y' finTwoFullPair := by
    intro x' y'
    rw [rhysObj_apply, sum_finTwoPair, Fin.sum_univ_two]
    have hc_empty : c ⟨∅, Nat.zero_le 2⟩ = 0 := by
      have h0e : (⟨∅, Nat.zero_le 2⟩ : QuadIndex (Fin 2)) ≠ QuadIndex.single 0 :=
        (QuadIndex.single_ne_empty 0).symm
      have h1e : (⟨∅, Nat.zero_le 2⟩ : QuadIndex (Fin 2)) ≠ QuadIndex.single 1 :=
        (QuadIndex.single_ne_empty 1).symm
      simp [c, h0e, h1e]
    have hc_s0 : c ⟨{0}, by simp⟩ = -2 := by
      have hs0 : (⟨{0}, by simp⟩ : QuadIndex (Fin 2)) = QuadIndex.single 0 :=
        Subtype.ext (QuadIndex.val_single 0).symm
      simp [c, hs0]
    have hc_s1 : c ⟨{1}, by simp⟩ = -1 := by
      have hs1 : (⟨{1}, by simp⟩ : QuadIndex (Fin 2)) = QuadIndex.single 1 :=
        Subtype.ext (QuadIndex.val_single 1).symm
      simp [c, hs1, h01.symm]
    have hc_pair : c ⟨finTwoFullPair.1, finTwoFullPair.2.le⟩ = 1 := by
      simp only [c, hpair_ne_single 0, hpair_ne_single 1, finTwoFullPair.2, ↓reduceIte]
    rw [hc_empty, hc_s0, hc_s1, hc_pair]
    ring
  have hfeas : IsRhysFeasible x y := by
    rw [isRhysFeasible_iff]
    refine ⟨fun i ↦ ?_, fun S ↦ ?_⟩
    · fin_cases i <;> norm_num [x]
    · rw [eq_finTwoFullPair S]
      simp only [finTwoFullPair, Fin.sum_univ_two, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by norm_num, fun i _ ↦ ?_, by norm_num⟩
      fin_cases i <;> norm_num
  have hopt : IsRhysOptimal c x y := by
    rw [isRhysOptimal_iff]
    refine ⟨hfeas, fun x' y' h' ↦ ?_⟩
    rw [hobj x y, hobj x' y']
    have hlb := h'.ge_sum_sub_one finTwoFullPair
    have hub := h'.le_of_mem (S := finTwoFullPair) (v := (1 : Fin 2)) (Finset.mem_univ 1)
    simp only [finTwoFullPair, Fin.sum_univ_two, x, y, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hlb hub ⊢
    linarith
  have h0_mem : (0 : Fin 2) ∈ integralDomain x :=
    (mem_integralDomain_iff x 0).mpr (Or.inr rfl)
  have h1_notMem : (1 : Fin 2) ∉ integralDomain x := by
    intro h
    rcases (mem_integralDomain_iff x 1).mp h with h0 | h1
    · norm_num [x] at h0
    · norm_num [x] at h1
  have hpart : IsPartiallyOptimal c (integralDomain x) (integralAssign x) :=
    hopt.isPartiallyOptimal
  obtain ⟨xStar, hmin, hagree⟩ := (isPartiallyOptimal_iff c _ _).mp hpart
  have hxStar0 : xStar 0 = 1 := by
    have h0 := hagree ⟨0, h0_mem⟩
    rw [ite_integralAssign_eq x ⟨0, h0_mem⟩] at h0
    exact h0
  exact ⟨hopt, h0_mem, h1_notMem, hpart, ⟨xStar, hmin, hxStar0⟩⟩

end Witnesses

end Optimization.Qubo
