module

public import PaperLib.Optimization.IntegerProgramming.LovaszSchrijver
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams Lift-and-Project Hierarchy

Reusable optimization infrastructure for the Sherali–Adams multilinear lift-and-project hierarchy
over `ℝ` on half-space polyhedra `A.halfspacePolyhedron b = {x : ι → ℝ | A *ᵥ x ≤ b}`:

- **Evaluators and relaxations**: `Optimization.saFactorEval`, `Optimization.saVecIneqEval`,
  `Optimization.saIneqEval`, `Optimization.saRelaxation`, and `Optimization.saProj`, with
  branching identities, downward nonnegativity, `[0, 1]` bounds, convexity, antitone nesting,
  and level-`0` coincidence with `A.halfspacePolyhedron b ∩ {x | IsUnitIntervalVec x}`.
- **Conditioning and characterization**: `Optimization.saCond` and `Optimization.saCondNorm`,
  cancellation, partition-of-unity summation, self-similarity, and
  `Optimization.mem_saRelaxation_iff_cond`.
- **Valid inequalities and polyhedral invariance**: `Optimization.saVecIneqEval_nonneg_of_valid`
  (via `Matrix.farkas_affine`), emptiness propagation, row append invariance, and
  `Optimization.saRelaxation_eq_of_halfspacePolyhedron_eq`.
- **Permutation invariance**: `Optimization.permSA`, equivariance, preservation of `saRelaxation`,
  and `Optimization.feasSymSubgroup_le_saProj`.
- **Hierarchy inclusions and finite rank**: `Optimization.integerHull_subset_saProj`,
  `Optimization.saProj_subset_lsIter`, and `Optimization.saProj_card_eq_integerHull`.
- **Nontrivial `Fin 2 → ℝ` witnesses**: `Optimization.sa_fin2_cropped_square_witness` and
  `Optimization.sa_fin2_empty_hull_witness`.
-/

public section

open Set PaperLib.Optimization
open scoped Matrix

namespace Optimization

section Helpers

private lemma sum_powerset_insert {ι : Type*} [DecidableEq ι] {j : ι} {S : Finset ι}
    (hj : j ∉ S) (g : Finset ι → ℝ) :
    ∑ H ∈ (insert j S).powerset, g H = ∑ H ∈ S.powerset, (g H + g (insert j H)) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.sum_add_distrib]
  · intro A hA B hB hAB
    have hA' : j ∉ A := fun h ↦ hj (Finset.mem_powerset.mp hA h)
    have hB' : j ∉ B := fun h ↦ hj (Finset.mem_powerset.mp hB h)
    exact (Finset.erase_insert hA').symm.trans
      ((congrArg (·.erase j) hAB).trans (Finset.erase_insert hB'))
  · exact Finset.disjoint_left.mpr fun T hT hIm ↦ by
      rcases Finset.mem_image.mp hIm with ⟨A, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hT (Finset.mem_insert_self j A))

private lemma downward_eval_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → Finset ι → ℝ)
    (hbranch : ∀ J₀ J₁ : Finset ι, ∀ j : ι, j ∉ J₀ ∪ J₁ →
      f (insert j J₀) J₁ + f J₀ (insert j J₁) = f J₀ J₁)
    {M : ℕ} (hM : M ≤ Fintype.card ι)
    (htop : ∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = M → 0 ≤ f J₀ J₁)
    {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁) (hCard : (J₀ ∪ J₁).card ≤ M) :
    0 ≤ f J₀ J₁ := by
  suffices ∀ d : ℕ, ∀ A₀ A₁ : Finset ι,
      Disjoint A₀ A₁ → (A₀ ∪ A₁).card + d = M → 0 ≤ f A₀ A₁ from
    this (M - (J₀ ∪ J₁).card) J₀ J₁ hDisj (Nat.add_sub_cancel' hCard)
  intro d; induction d with
  | zero => intro A₀ A₁ hD hC; exact htop A₀ A₁ hD (by omega)
  | succ d ih =>
    intro A₀ A₁ hD hC
    have hlt : (A₀ ∪ A₁).card < Fintype.card ι := by omega
    obtain ⟨j, hj⟩ : ∃ j : ι, j ∉ A₀ ∪ A₁ := by
      by_contra hnone; push Not at hnone
      rw [Finset.eq_univ_iff_forall.mpr hnone, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
    rw [← hbranch A₀ A₁ j hj]
    exact add_nonneg
      (ih _ _ (Finset.disjoint_insert_left.mpr ⟨fun h ↦ hj (Finset.mem_union_right _ h), hD⟩)
        (by rw [Finset.insert_union, Finset.card_insert_of_notMem hj]; omega))
      (ih _ _ (Finset.disjoint_insert_right.mpr ⟨fun h ↦ hj (Finset.mem_union_left _ h), hD⟩)
        (by rw [Finset.union_insert, Finset.card_insert_of_notMem hj]; omega))

end Helpers

/-! ### 1. Multilinear Sherali–Adams evaluators, relaxation, and projection -/

section EvaluatorsAndRelaxation

variable {κ ι : Type*}

/-- Multilinear Sherali–Adams factor evaluation `saFactorEval J₀ J₁ y`, representing the lifted
value of `(∏ j ∈ J₀, (1 - x j)) * ∏ i ∈ J₁, x i`. -/
def saFactorEval [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) : ℝ :=
  ∑ H ∈ J₀.powerset, (-1 : ℝ) ^ H.card * y (J₁ ∪ H)

/-- Definitional equality for `Optimization.saFactorEval`. -/
lemma saFactorEval_def [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saFactorEval J₀ J₁ y = ∑ H ∈ J₀.powerset, (-1 : ℝ) ^ H.card * y (J₁ ∪ H) := by rfl

/-- Evaluating `saFactorEval` with empty negated index set `J₀ = ∅` returns `y J₁`. -/
@[simp] lemma saFactorEval_empty_left [DecidableEq ι] (J₁ : Finset ι) (y : Finset ι → ℝ) :
    saFactorEval ∅ J₁ y = y J₁ := by simp [saFactorEval_def]

/-- Evaluating `saFactorEval` on `(∅, ∅)` returns `y ∅`. -/
lemma saFactorEval_empty_empty [DecidableEq ι] (y : Finset ι → ℝ) :
    saFactorEval ∅ ∅ y = y ∅ := by simp

/-- Evaluating `saFactorEval` on a singleton `{j}` gives `y J₁ - y (insert j J₁)`. -/
lemma saFactorEval_singleton_left [DecidableEq ι] (j : ι) (J₁ : Finset ι) (y : Finset ι → ℝ) :
    saFactorEval {j} J₁ y = y J₁ - y (insert j J₁) := by
  have hpow : ({j} : Finset ι).powerset = {∅, {j}} := by ext S; simp [Finset.subset_singleton_iff]
  rw [saFactorEval_def, hpow, Finset.sum_pair (Finset.empty_ne_singleton j)]
  simp [Finset.union_singleton, sub_eq_add_neg]

/-- `saFactorEval J₀ J₁ y` is additive in `y`. -/
lemma saFactorEval_add [DecidableEq ι] (J₀ J₁ : Finset ι) (y₁ y₂ : Finset ι → ℝ) :
    saFactorEval J₀ J₁ (y₁ + y₂) = saFactorEval J₀ J₁ y₁ + saFactorEval J₀ J₁ y₂ := by
  simp only [saFactorEval_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `saFactorEval J₀ J₁ y` is homogeneous in `y`. -/
lemma saFactorEval_smul [DecidableEq ι] (J₀ J₁ : Finset ι) (a : ℝ) (y : Finset ι → ℝ) :
    saFactorEval J₀ J₁ (a • y) = a * saFactorEval J₀ J₁ y := by
  simp only [saFactorEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- If `j ∈ J₀` and `j ∈ J₁`, then `saFactorEval J₀ J₁ y = 0`. -/
theorem saFactorEval_eq_zero_of_mem [DecidableEq ι] {J₀ J₁ : Finset ι} {j : ι}
    (hj₀ : j ∈ J₀) (hj₁ : j ∈ J₁) (y : Finset ι → ℝ) : saFactorEval J₀ J₁ y = 0 := by
  rw [saFactorEval_def, ← Finset.insert_erase hj₀, sum_powerset_insert (Finset.notMem_erase j J₀)]
  refine Finset.sum_eq_zero fun H hH ↦ ?_
  have hjH : j ∉ H := fun h ↦ Finset.notMem_erase j J₀ (Finset.mem_powerset.mp hH h)
  have hunion : J₁ ∪ insert j H = J₁ ∪ H := by
    rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left H hj₁)]
  rw [Finset.card_insert_of_notMem hjH, hunion, pow_succ]; ring

/-- Whenever `J₀` and `J₁` are not disjoint, `saFactorEval J₀ J₁ y = 0`. -/
theorem saFactorEval_eq_zero_of_not_disjoint [DecidableEq ι] {J₀ J₁ : Finset ι}
    (h : ¬ Disjoint J₀ J₁) (y : Finset ι → ℝ) : saFactorEval J₀ J₁ y = 0 := by
  rcases Finset.not_disjoint_iff.mp h with ⟨j, hj₀, hj₁⟩
  exact saFactorEval_eq_zero_of_mem hj₀ hj₁ y

/-- Pascal branching identity for `saFactorEval` at `j ∉ J₀`. -/
theorem saFactorEval_insert_left [DecidableEq ι] {J₀ J₁ : Finset ι} {j : ι} (hj : j ∉ J₀)
    (y : Finset ι → ℝ) :
    saFactorEval (insert j J₀) J₁ y + saFactorEval J₀ (insert j J₁) y = saFactorEval J₀ J₁ y := by
  rw [saFactorEval_def (insert j J₀), sum_powerset_insert hj, Finset.sum_add_distrib,
    ← saFactorEval_def]
  suffices ∑ H ∈ J₀.powerset, (-1 : ℝ) ^ (insert j H).card * y (J₁ ∪ insert j H) =
      -saFactorEval J₀ (insert j J₁) y by linarith
  rw [saFactorEval_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [Finset.card_insert_of_notMem fun h ↦ hj (Finset.mem_powerset.mp hH h),
    Finset.union_insert, ← Finset.insert_union, pow_succ]; ring

/-- On `I ↦ ∏ i ∈ I, x i` for disjoint `J₀, J₁`, `saFactorEval` equals
`(∏ j ∈ J₀, (1 - x j)) * ∏ i ∈ J₁, x i`. -/
theorem saFactorEval_prod [DecidableEq ι] {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁)
    (x : ι → ℝ) :
    saFactorEval J₀ J₁ (fun I ↦ ∏ i ∈ I, x i) = (∏ j ∈ J₀, (1 - x j)) * ∏ i ∈ J₁, x i := by
  induction J₀ using Finset.induction_on generalizing J₁ with
  | empty => simp
  | @insert j J₀ hj ih =>
    have hj₁ : j ∉ J₁ := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self j J₀)
    have hD' : Disjoint J₀ J₁ := hDisj.mono_left (Finset.subset_insert j J₀)
    have hbr := saFactorEval_insert_left hj (J₁ := J₁) (fun I ↦ ∏ i ∈ I, x i)
    rw [ih hD', ih (Finset.disjoint_insert_right.mpr ⟨hj, hD'⟩), Finset.prod_insert hj₁] at hbr
    rw [Finset.prod_insert hj]; linarith

/-- Multilinear Sherali–Adams evaluation of `c ⬝ᵥ x ≤ δ` multiplied by
`(∏ j ∈ J₀, (1 - x j)) * ∏ i ∈ J₁, x i`. -/
def saVecIneqEval [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) : ℝ :=
  δ * saFactorEval J₀ J₁ y -
    (∑ j ∈ J₁, c j * saFactorEval J₀ J₁ y +
      ∑ j ∈ Finset.univ \ (J₀ ∪ J₁), c j * saFactorEval J₀ (insert j J₁) y)

/-- Definitional equality for `Optimization.saVecIneqEval`. -/
lemma saVecIneqEval_def [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval c δ J₀ J₁ y = δ * saFactorEval J₀ J₁ y -
      (∑ j ∈ J₁, c j * saFactorEval J₀ J₁ y +
        ∑ j ∈ Finset.univ \ (J₀ ∪ J₁), c j * saFactorEval J₀ (insert j J₁) y) := by rfl

/-- Evaluating `saVecIneqEval` on `(∅, ∅)` gives `δ * y ∅ - ∑ j, c j * y {j}`. -/
lemma saVecIneqEval_zero_zero [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (y : Finset ι → ℝ) : saVecIneqEval c δ ∅ ∅ y = δ * y ∅ - ∑ j : ι, c j * y {j} := by
  simp [saVecIneqEval_def]

/-- `saVecIneqEval` vanishes whenever `J₀` and `J₁` are not disjoint. -/
theorem saVecIneqEval_eq_zero_of_not_disjoint [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    {J₀ J₁ : Finset ι} (h : ¬ Disjoint J₀ J₁) (y : Finset ι → ℝ) :
    saVecIneqEval c δ J₀ J₁ y = 0 := by
  rcases Finset.not_disjoint_iff.mp h with ⟨i, hi₀, hi₁⟩
  rw [saVecIneqEval_def, saFactorEval_eq_zero_of_mem hi₀ hi₁ y]
  have hsum : ∑ j ∈ Finset.univ \ (J₀ ∪ J₁), c j * saFactorEval J₀ (insert j J₁) y = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [saFactorEval_eq_zero_of_mem hi₀ (Finset.mem_insert_of_mem hi₁) y, mul_zero]
  simp [hsum]

/-- Branching identity for `saVecIneqEval` at `j ∉ J₀ ∪ J₁`. -/
theorem saVecIneqEval_insert_left [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    {J₀ J₁ : Finset ι} {j : ι} (hj : j ∉ J₀ ∪ J₁) (y : Finset ι → ℝ) :
    saVecIneqEval c δ (insert j J₀) J₁ y + saVecIneqEval c δ J₀ (insert j J₁) y =
      saVecIneqEval c δ J₀ J₁ y := by
  have hj₀ : j ∉ J₀ := fun h ↦ hj (Finset.mem_union_left J₁ h)
  have hj₁ : j ∉ J₁ := fun h ↦ hj (Finset.mem_union_right J₀ h)
  have hfac := saFactorEval_insert_left hj₀ (J₁ := J₁) y
  have hdiff : Finset.univ \ insert j (J₀ ∪ J₁) = (Finset.univ \ (J₀ ∪ J₁)).erase j := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, not_or]
  have h1 : ∑ i ∈ J₁, c i * saFactorEval (insert j J₀) J₁ y +
      ∑ i ∈ insert j J₁, c i * saFactorEval J₀ (insert j J₁) y =
      c j * saFactorEval J₀ (insert j J₁) y + ∑ i ∈ J₁, c i * saFactorEval J₀ J₁ y := by
    rw [Finset.sum_insert hj₁, add_left_comm, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_add, hfac]
  have h2 : ∑ i ∈ Finset.univ \ (insert j J₀ ∪ J₁),
        c i * saFactorEval (insert j J₀) (insert i J₁) y +
      ∑ i ∈ Finset.univ \ (J₀ ∪ insert j J₁),
        c i * saFactorEval J₀ (insert i (insert j J₁)) y =
      ∑ i ∈ (Finset.univ \ (J₀ ∪ J₁)).erase j, c i * saFactorEval J₀ (insert i J₁) y := by
    rw [Finset.insert_union, Finset.union_insert, hdiff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.insert_comm i j J₁, ← mul_add, saFactorEval_insert_left hj₀]
  rw [saVecIneqEval_def, saVecIneqEval_def, saVecIneqEval_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)]
  linarith [show δ * saFactorEval (insert j J₀) J₁ y + δ * saFactorEval J₀ (insert j J₁) y =
    δ * saFactorEval J₀ J₁ y by rw [← mul_add, hfac], h1, h2]

/-- `saVecIneqEval` at `(0, 0)` vanishes identically. -/
lemma saVecIneqEval_zero_coeff [Fintype ι] [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval (0 : ι → ℝ) 0 J₀ J₁ y = 0 := by simp [saVecIneqEval_def]

/-- `saVecIneqEval` is additive in `(c, δ)`. -/
lemma saVecIneqEval_add_coeff [Fintype ι] [DecidableEq ι] (c₁ c₂ : ι → ℝ) (δ₁ δ₂ : ℝ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval (c₁ + c₂) (δ₁ + δ₂) J₀ J₁ y =
      saVecIneqEval c₁ δ₁ J₀ J₁ y + saVecIneqEval c₂ δ₂ J₀ J₁ y := by
  simp only [saVecIneqEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- `saVecIneqEval` is homogeneous in `(c, δ)`. -/
lemma saVecIneqEval_smul_coeff [Fintype ι] [DecidableEq ι] (a : ℝ) (c : ι → ℝ) (δ : ℝ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval (a • c) (a * δ) J₀ J₁ y = a * saVecIneqEval c δ J₀ J₁ y := by
  simp only [saVecIneqEval_def, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, Finset.mul_sum,
    mul_assoc]

/-- `saVecIneqEval` commutes with finite linear combinations of inequalities. -/
lemma saVecIneqEval_sum_coeff {α : Type*} [Fintype ι] [DecidableEq ι] (S : Finset α)
    (u : α → ℝ) (c : α → ι → ℝ) (δ : α → ℝ) (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval (∑ a ∈ S, u a • c a) (∑ a ∈ S, u a * δ a) J₀ J₁ y =
      ∑ a ∈ S, u a * saVecIneqEval (c a) (δ a) J₀ J₁ y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [saVecIneqEval_zero_coeff]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha, saVecIneqEval_add_coeff, saVecIneqEval_smul_coeff, ih]

/-- Shifting `δ` by `r` adds `r * saFactorEval J₀ J₁ y`. -/
lemma saVecIneqEval_add_rhs [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ r : ℝ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval c (δ + r) J₀ J₁ y = saVecIneqEval c δ J₀ J₁ y + r * saFactorEval J₀ J₁ y := by
  simp only [saVecIneqEval_def, add_mul]; ring

/-- `saVecIneqEval` is additive in the moment vector `y`. -/
lemma saVecIneqEval_add_y [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (J₀ J₁ : Finset ι) (y₁ y₂ : Finset ι → ℝ) :
    saVecIneqEval c δ J₀ J₁ (y₁ + y₂) =
      saVecIneqEval c δ J₀ J₁ y₁ + saVecIneqEval c δ J₀ J₁ y₂ := by
  simp only [saVecIneqEval_def, saFactorEval_add, mul_add, Finset.sum_add_distrib]; ring

/-- `saVecIneqEval` is homogeneous in the moment vector `y`. -/
lemma saVecIneqEval_smul_y [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (J₀ J₁ : Finset ι) (a : ℝ) (y : Finset ι → ℝ) :
    saVecIneqEval c δ J₀ J₁ (a • y) = a * saVecIneqEval c δ J₀ J₁ y := by
  simp only [saVecIneqEval_def, saFactorEval_smul, mul_sub, mul_add, Finset.mul_sum]
  simp_rw [mul_left_comm (c _) a]; rw [mul_left_comm δ a]

/-- On the product moment vector of a binary vector `x`, `saVecIneqEval` factors as
`(δ - c ⬝ᵥ x) * saFactorEval J₀ J₁ (fun I ↦ ∏ i ∈ I, x i)`. -/
theorem saVecIneqEval_prod_of_isBinaryVec [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁) {x : ι → ℝ} (hx : IsBinaryVec x) :
    saVecIneqEval c δ J₀ J₁ (fun I ↦ ∏ i ∈ I, x i) =
      (δ - c ⬝ᵥ x) * saFactorEval J₀ J₁ (fun I ↦ ∏ i ∈ I, x i) := by
  let f : Finset ι → ℝ := fun I ↦ ∏ i ∈ I, x i
  have hfac := saFactorEval_prod hDisj x
  have h0 (j : ι) (hj₀ : j ∈ J₀) : x j * saFactorEval J₀ J₁ f = 0 := by
    rw [hfac, ← Finset.mul_prod_erase J₀ (fun i ↦ 1 - x i) hj₀]; rcases hx j with h | h <;> simp [h]
  have h1 (j : ι) (hj₁ : j ∈ J₁) : x j * saFactorEval J₀ J₁ f = saFactorEval J₀ J₁ f := by
    rw [hfac, ← Finset.mul_prod_erase J₁ x hj₁]; rcases hx j with h | h <;> simp [h]
  have hpart : (c ⬝ᵥ x) * saFactorEval J₀ J₁ f = ∑ j ∈ J₁, c j * saFactorEval J₀ J₁ f +
      ∑ j ∈ Finset.univ \ (J₀ ∪ J₁), c j * saFactorEval J₀ (insert j J₁) f := by
    rw [dotProduct, Finset.sum_mul, ← Finset.sum_sdiff (Finset.subset_univ (J₀ ∪ J₁)),
      add_comm, Finset.sum_union hDisj,
      Finset.sum_eq_zero fun j hj₀ ↦ by rw [mul_assoc, h0 j hj₀, mul_zero], zero_add]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j hj₁ ↦ by rw [mul_assoc, h1 j hj₁])
      (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj' : j ∉ J₀ ∪ J₁ := (Finset.mem_sdiff.mp hj).2
    have hD' : Disjoint J₀ (insert j J₁) :=
      Finset.disjoint_insert_right.mpr ⟨fun h ↦ hj' (Finset.mem_union_left J₁ h), hDisj⟩
    rw [mul_assoc, saFactorEval_prod hD',
      Finset.prod_insert fun h ↦ hj' (Finset.mem_union_right J₀ h), hfac]; ring
  rw [saVecIneqEval_def]; change δ * saFactorEval J₀ J₁ f - _ = _; linarith [hpart]

/-- Multilinear Sherali–Adams evaluation of the `r`-th constraint `A r ⬝ᵥ x ≤ b r`. -/
def saIneqEval [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) (r : κ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) : ℝ := saVecIneqEval (A r) (b r) J₀ J₁ y

/-- Definitional equality for `Optimization.saIneqEval`. -/
lemma saIneqEval_def [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) (r : κ)
    (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saIneqEval A b r J₀ J₁ y = b r * saFactorEval J₀ J₁ y -
      (∑ j ∈ J₁, A r j * saFactorEval J₀ J₁ y +
        ∑ j ∈ Finset.univ \ (J₀ ∪ J₁), A r j * saFactorEval J₀ (insert j J₁) y) := by rfl

/-- `saIneqEval` expressed directly via `saVecIneqEval`. -/
lemma saIneqEval_eq_saVecIneqEval [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (r : κ) (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saIneqEval A b r J₀ J₁ y = saVecIneqEval (A r) (b r) J₀ J₁ y := by rfl

/-- Evaluating `saIneqEval` on `(∅, ∅)` gives `b r * y ∅ - ∑ j, A r j * y {j}`. -/
lemma saIneqEval_zero_zero [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (r : κ) (y : Finset ι → ℝ) : saIneqEval A b r ∅ ∅ y = b r * y ∅ - ∑ j : ι, A r j * y {j} :=
  saVecIneqEval_zero_zero (A r) (b r) y

/-- `saIneqEval` vanishes whenever `J₀` and `J₁` are not disjoint. -/
theorem saIneqEval_eq_zero_of_not_disjoint [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (r : κ) {J₀ J₁ : Finset ι} (h : ¬ Disjoint J₀ J₁) (y : Finset ι → ℝ) :
    saIneqEval A b r J₀ J₁ y = 0 := saVecIneqEval_eq_zero_of_not_disjoint (A r) (b r) h y

/-- Branching identity for `saIneqEval` at `j ∉ J₀ ∪ J₁`. -/
theorem saIneqEval_insert_left [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (r : κ) {J₀ J₁ : Finset ι} {j : ι} (hj : j ∉ J₀ ∪ J₁) (y : Finset ι → ℝ) :
    saIneqEval A b r (insert j J₀) J₁ y + saIneqEval A b r J₀ (insert j J₁) y =
      saIneqEval A b r J₀ J₁ y := saVecIneqEval_insert_left (A r) (b r) hj y

/-- Level-`k` Sherali–Adams lifted relaxation `saRelaxation k A b ⊆ (Finset ι → ℝ)` of
`A.halfspacePolyhedron b`. -/
def saRelaxation [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Set (Finset ι → ℝ) :=
  {y | y ∅ = 1 ∧
    (∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = min (k + 1) (Fintype.card ι) →
      0 ≤ saFactorEval J₀ J₁ y) ∧
    (∀ r : κ, ∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = min k (Fintype.card ι) →
      0 ≤ saIneqEval A b r J₀ J₁ y)}

/-- Definitional equality for `Optimization.saRelaxation`. -/
lemma saRelaxation_def [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    saRelaxation k A b = {y | y ∅ = 1 ∧
      (∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = min (k + 1) (Fintype.card ι) →
        0 ≤ saFactorEval J₀ J₁ y) ∧
      (∀ r : κ, ∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = min k (Fintype.card ι) →
        0 ≤ saIneqEval A b r J₀ J₁ y)} := by rfl

/-- Membership characterization for `Optimization.saRelaxation`. -/
@[simp, grind =]
lemma mem_saRelaxation_iff [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {y : Finset ι → ℝ} :
    y ∈ saRelaxation k A b ↔ y ∅ = 1 ∧
      (∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = min (k + 1) (Fintype.card ι) →
        0 ≤ saFactorEval J₀ J₁ y) ∧
      (∀ r : κ, ∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → (J₀ ∪ J₁).card = min k (Fintype.card ι) →
        0 ≤ saIneqEval A b r J₀ J₁ y) := by exact Iff.rfl

/-- `saRelaxation k A b` is convex in `Finset ι → ℝ`. -/
theorem convex_saRelaxation [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Convex ℝ (saRelaxation k A b) := by
  intro y₁ hy₁ y₂ hy₂ a b' ha hb' hab
  rw [mem_saRelaxation_iff] at hy₁ hy₂ ⊢
  refine ⟨by simp [hy₁.1, hy₂.1, hab], fun J₀ J₁ hD hC ↦ ?_, fun r J₀ J₁ hD hC ↦ ?_⟩
  · rw [saFactorEval_add, saFactorEval_smul, saFactorEval_smul]
    exact add_nonneg (mul_nonneg ha (hy₁.2.1 J₀ J₁ hD hC)) (mul_nonneg hb' (hy₂.2.1 J₀ J₁ hD hC))
  · rw [saIneqEval_eq_saVecIneqEval, saVecIneqEval_add_y, saVecIneqEval_smul_y,
      saVecIneqEval_smul_y]
    exact add_nonneg (mul_nonneg ha (hy₁.2.2 r J₀ J₁ hD hC))
      (mul_nonneg hb' (hy₂.2.2 r J₀ J₁ hD hC))

private lemma saFactorEval_congr_on [DecidableEq ι] {J₀ J₁ : Finset ι} {m : ℕ}
    (hm : (J₀ ∪ J₁).card ≤ m) {y₁ y₂ : Finset ι → ℝ}
    (hy : ∀ I : Finset ι, I.card ≤ m → y₁ I = y₂ I) :
    saFactorEval J₀ J₁ y₁ = saFactorEval J₀ J₁ y₂ := by
  rw [saFactorEval_def, saFactorEval_def]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hsub : J₁ ∪ H ⊆ J₀ ∪ J₁ := Finset.union_subset Finset.subset_union_right
    ((Finset.mem_powerset.mp hH).trans Finset.subset_union_left)
  rw [hy (J₁ ∪ H) ((Finset.card_le_card hsub).trans hm)]

/-- Membership in `saRelaxation k A b` depends only on coordinates `y I` with `I.card ≤ k + 1`. -/
theorem saRelaxation_congr [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {y₁ y₂ : Finset ι → ℝ} (hy : ∀ I : Finset ι, I.card ≤ k + 1 → y₁ I = y₂ I) :
    y₁ ∈ saRelaxation k A b ↔ y₂ ∈ saRelaxation k A b := by
  have heq_fac (J₀ J₁ : Finset ι) (hC : (J₀ ∪ J₁).card ≤ k + 1) :
      saFactorEval J₀ J₁ y₁ = saFactorEval J₀ J₁ y₂ := saFactorEval_congr_on hC hy
  have heq_ineq (r : κ) (J₀ J₁ : Finset ι) (hC : (J₀ ∪ J₁).card ≤ k) :
      saIneqEval A b r J₀ J₁ y₁ = saIneqEval A b r J₀ J₁ y₂ := by
    rw [saIneqEval_def, saIneqEval_def, heq_fac J₀ J₁ (hC.trans (Nat.le_succ k))]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [heq_fac J₀ (insert j J₁) (by
      rw [Finset.union_insert, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2]; omega)]
  simp only [mem_saRelaxation_iff]
  refine and_congr (by rw [hy ∅ (Nat.zero_le _)]) (and_congr
    (forall₂_congr fun J₀ J₁ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hC ↦ by
      rw [heq_fac J₀ J₁ (hC ▸ min_le_left _ _)])
    (forall₃_congr fun r J₀ J₁ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hC ↦ by
      rw [heq_ineq r J₀ J₁ (hC ▸ min_le_left _ _)]))

/-- Downward nonnegativity of `saFactorEval` for `y ∈ saRelaxation k A b` and
`(J₀ ∪ J₁).card ≤ k + 1`. -/
theorem saFactorEval_nonneg_of_mem_saRelaxation [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b)
    {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁) (hCard : (J₀ ∪ J₁).card ≤ k + 1) :
    0 ≤ saFactorEval J₀ J₁ y :=
  downward_eval_nonneg (fun A₀ A₁ ↦ saFactorEval A₀ A₁ y)
    (fun _ A₁ _ hj ↦ saFactorEval_insert_left (fun h ↦ hj (Finset.mem_union_left A₁ h)) y)
    (min_le_right _ _) (mem_saRelaxation_iff.mp hy).2.1 hDisj
    (le_min hCard (Finset.card_le_univ _))

/-- Downward nonnegativity of `saIneqEval` for `y ∈ saRelaxation k A b` and
`(J₀ ∪ J₁).card ≤ k`. -/
theorem saIneqEval_nonneg_of_mem_saRelaxation [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b)
    (r : κ) {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁) (hCard : (J₀ ∪ J₁).card ≤ k) :
    0 ≤ saIneqEval A b r J₀ J₁ y :=
  downward_eval_nonneg (fun A₀ A₁ ↦ saIneqEval A b r A₀ A₁ y)
    (fun _ _ _ hj ↦ saIneqEval_insert_left A b r hj y) (min_le_right _ _)
    ((mem_saRelaxation_iff.mp hy).2.2 r) hDisj (le_min hCard (Finset.card_le_univ _))

/-- `k ↦ saRelaxation k A b` is antitone in the Sherali–Adams level `k`. -/
theorem saRelaxation_antitone [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Antitone (fun k ↦ saRelaxation k A b) := fun _ _ hk _ hy ↦
  mem_saRelaxation_iff.mpr ⟨(mem_saRelaxation_iff.mp hy).1,
    fun _ _ hD hC ↦ saFactorEval_nonneg_of_mem_saRelaxation hy hD
      ((hC ▸ min_le_left _ _).trans (Nat.succ_le_succ hk)),
    fun r _ _ hD hC ↦ saIneqEval_nonneg_of_mem_saRelaxation hy r hD
      ((hC ▸ min_le_left _ _).trans hk)⟩

/-- One-step nesting `saRelaxation (k + 1) A b ⊆ saRelaxation k A b`. -/
theorem saRelaxation_succ_subset [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : saRelaxation (k + 1) A b ⊆ saRelaxation k A b :=
  saRelaxation_antitone A b (Nat.le_succ k)

/-- Extending `J₁` by a disjoint set `K₁` within level `k + 1` cannot increase `saFactorEval`. -/
theorem saFactorEval_union_right_le_of_mem_saRelaxation [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b)
    {J₀ J₁ K₁ : Finset ι} (hDisjJ : Disjoint J₀ J₁) (hDisjK : Disjoint J₀ K₁)
    (hCard : (J₀ ∪ (J₁ ∪ K₁)).card ≤ k + 1) :
    saFactorEval J₀ (J₁ ∪ K₁) y ≤ saFactorEval J₀ J₁ y := by
  induction K₁ using Finset.induction_on with
  | empty => simp
  | @insert j K₁ hj ih =>
    have hj₀ : j ∉ J₀ := Finset.disjoint_right.mp hDisjK (Finset.mem_insert_self j K₁)
    have hDisjK' : Disjoint J₀ K₁ := hDisjK.mono_right (Finset.subset_insert j K₁)
    have hCard' : (J₀ ∪ (J₁ ∪ K₁)).card ≤ k + 1 :=
      (Finset.card_le_card (Finset.union_subset_union_right
        (Finset.union_subset_union_right (Finset.subset_insert j K₁)))).trans hCard
    by_cases hjJ₁ : j ∈ J₁
    · rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left K₁ hjJ₁)]
      exact ih hDisjK' hCard'
    · have hbr := saFactorEval_insert_left hj₀ (J₁ := J₁ ∪ K₁) y
      have hnn : 0 ≤ saFactorEval (insert j J₀) (J₁ ∪ K₁) y :=
        saFactorEval_nonneg_of_mem_saRelaxation hy
          (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_union.mpr ⟨hjJ₁, hj⟩,
            Finset.disjoint_union_right.mpr ⟨hDisjJ, hDisjK'⟩⟩)
          (by have heq : insert j J₀ ∪ (J₁ ∪ K₁) = J₀ ∪ (J₁ ∪ insert j K₁) := by
                ext i; simp only [Finset.mem_insert, Finset.mem_union]; tauto
              rwa [heq])
      rw [Finset.union_insert]; linarith [ih hDisjK' hCard']

/-- Subset-antitonicity of `y` in `saRelaxation k A b` up to cardinality `k + 1`. -/
theorem saRelaxation_anti_finset [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b) {I J : Finset ι} (hIJ : I ⊆ J)
    (hCard : J.card ≤ k + 1) : y J ≤ y I := by
  have h := saFactorEval_union_right_le_of_mem_saRelaxation hy (J₀ := ∅) (J₁ := I) (K₁ := J \ I)
    (Finset.disjoint_empty_left I) (Finset.disjoint_empty_left (J \ I))
    (by rwa [Finset.empty_union, Finset.union_sdiff_of_subset hIJ])
  rwa [Finset.union_sdiff_of_subset hIJ, saFactorEval_empty_left, saFactorEval_empty_left] at h

/-- Every entry `y I` of `y ∈ saRelaxation k A b` with `I.card ≤ k + 1` lies in `[0, 1]`. -/
theorem saRelaxation_bounds [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b) {I : Finset ι} (hCard : I.card ≤ k + 1) :
    0 ≤ y I ∧ y I ≤ 1 :=
  ⟨by rw [← saFactorEval_empty_left I y]
      exact saFactorEval_nonneg_of_mem_saRelaxation hy (Finset.disjoint_empty_left I) (by simpa),
   by rw [← (mem_saRelaxation_iff.mp hy).1]
      exact saRelaxation_anti_finset hy (Finset.empty_subset I) hCard⟩

/-- The singleton vector `i ↦ y {i}` of any `y ∈ saRelaxation k A b` lies in `[0, 1]^ι`. -/
theorem isUnitIntervalVec_of_mem_saRelaxation [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b) :
    IsUnitIntervalVec (fun i ↦ y {i}) := fun i ↦ saRelaxation_bounds hy (by simp)

/-- Exact characterization of level-`0` Sherali–Adams membership. -/
theorem mem_saRelaxation_zero_iff [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {y : Finset ι → ℝ} :
    y ∈ saRelaxation 0 A b ↔
      y ∅ = 1 ∧ IsUnitIntervalVec (fun i ↦ y {i}) ∧
        (fun i ↦ y {i}) ∈ A.halfspacePolyhedron b := by
  constructor
  · intro hy
    refine ⟨(mem_saRelaxation_iff.mp hy).1, isUnitIntervalVec_of_mem_saRelaxation hy, fun r ↦ ?_⟩
    have hi := saIneqEval_nonneg_of_mem_saRelaxation hy r
      (J₀ := ∅) (J₁ := ∅) (Finset.disjoint_empty_left ∅) (by simp)
    rw [saIneqEval_zero_zero, (mem_saRelaxation_iff.mp hy).1, mul_one] at hi
    change (A r ⬝ᵥ fun i ↦ y {i}) ≤ b r; rw [dotProduct]; linarith
  · rintro ⟨hy0, hUnit, hPoly⟩
    refine mem_saRelaxation_iff.mpr ⟨hy0, fun J₀ J₁ hD hC ↦ ?_, fun r J₀ J₁ hD hC ↦ ?_⟩
    · have hsum : J₀.card + J₁.card ≤ 1 := by
        rw [← Finset.card_union_of_disjoint hD, hC]; exact min_le_left 1 _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_trans (Nat.le_add_right _ _) hsum) with
        h0 | h1
      · have hJ₀ := Finset.card_eq_zero.mp h0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : J₁.card ≤ 1) with h10 | h11
        · rw [hJ₀, Finset.card_eq_zero.mp h10, saFactorEval_empty_empty, hy0]; exact zero_le_one
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h11
          rw [hJ₀, saFactorEval_empty_left]; exact (hUnit j).1
      · have hJ₁ := Finset.card_eq_zero.mp (by omega : J₁.card = 0)
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
        rw [hJ₁, saFactorEval_singleton_left, hy0]; exact sub_nonneg.mpr (hUnit j).2
    · obtain ⟨hJ₀, hJ₁⟩ := Finset.union_eq_empty.mp
        (Finset.card_eq_zero.mp (hC ▸ Nat.eq_zero_of_le_zero (min_le_left 0 _)))
      rw [hJ₀, hJ₁, saIneqEval_zero_zero, hy0, mul_one]
      have hr : (A r ⬝ᵥ fun i ↦ y {i}) ≤ b r := hPoly r; rw [dotProduct] at hr; linarith

/-- Projected level-`k` Sherali–Adams relaxation in `ι → ℝ`. -/
def saProj [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) : Set (ι → ℝ) :=
  {x | ∃ y ∈ saRelaxation k A b, ∀ i, y {i} = x i}

/-- Definitional equality for `Optimization.saProj`. -/
lemma saProj_def [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    saProj k A b = {x | ∃ y ∈ saRelaxation k A b, ∀ i, y {i} = x i} := by rfl

/-- Membership characterization for `Optimization.saProj`. -/
@[simp, grind =]
lemma mem_saProj_iff [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {x : ι → ℝ} :
    x ∈ saProj k A b ↔ ∃ y ∈ saRelaxation k A b, ∀ i, y {i} = x i := by exact Iff.rfl

/-- `saProj k A b` is convex for every `k : ℕ`. -/
theorem convex_saProj [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Convex ℝ (saProj k A b) := by
  intro x₁ hx₁ x₂ hx₂ a b' ha hb' hab
  rcases mem_saProj_iff.mp hx₁ with ⟨y₁, hy₁, hxy₁⟩
  rcases mem_saProj_iff.mp hx₂ with ⟨y₂, hy₂, hxy₂⟩
  exact mem_saProj_iff.mpr ⟨a • y₁ + b' • y₂, convex_saRelaxation k A b hy₁ hy₂ ha hb' hab,
    fun i ↦ by simp [hxy₁ i, hxy₂ i]⟩

/-- `k ↦ saProj k A b` is antitone in the Sherali–Adams level `k`. -/
theorem saProj_antitone [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Antitone (fun k ↦ saProj k A b) := fun _ _ hk _ hx ↦ by
  rcases mem_saProj_iff.mp hx with ⟨y, hy, hxy⟩
  exact mem_saProj_iff.mpr ⟨y, saRelaxation_antitone A b hk hy, hxy⟩

/-- One-step nesting `saProj (k + 1) A b ⊆ saProj k A b`. -/
theorem saProj_succ_subset [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    saProj (k + 1) A b ⊆ saProj k A b := saProj_antitone A b (Nat.le_succ k)

/-- Every point of `saProj k A b` lies in the unit hypercube `[0, 1]^ι`. -/
theorem saProj_subset_unitInterval [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : saProj k A b ⊆ {x | IsUnitIntervalVec x} := fun _ hx i ↦ by
  rcases mem_saProj_iff.mp hx with ⟨y, hy, hxy⟩
  rw [← hxy i]; exact isUnitIntervalVec_of_mem_saRelaxation hy i

/-- Every point of `saProj k A b` lies in `A.halfspacePolyhedron b`. -/
theorem saProj_subset_halfspacePolyhedron [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : saProj k A b ⊆ A.halfspacePolyhedron b := fun _ hx ↦ by
  rcases mem_saProj_iff.mp (saProj_antitone A b (Nat.zero_le k) hx) with ⟨y, hy, hxy⟩
  rw [← funext hxy]; exact (mem_saRelaxation_zero_iff.mp hy).2.2

/-- At level `0`, `saProj 0 A b = A.halfspacePolyhedron b ∩ {x | IsUnitIntervalVec x}`. -/
theorem saProj_zero_eq [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    saProj 0 A b = A.halfspacePolyhedron b ∩ {x | IsUnitIntervalVec x} :=
  Set.Subset.antisymm
    (Set.subset_inter (saProj_subset_halfspacePolyhedron 0 A b)
      (saProj_subset_unitInterval 0 A b))
    fun x ⟨hxP, hxUnit⟩ ↦ mem_saProj_iff.mpr ⟨fun I ↦ ∏ i ∈ I, x i, by
      have hsing : (fun i ↦ ∏ j ∈ ({i} : Finset ι), x j) = x := funext fun i ↦ by simp
      exact mem_saRelaxation_zero_iff.mpr (by rw [hsing]; exact ⟨by simp, hxUnit, hxP⟩),
      fun i ↦ by simp⟩

/-- When `A.halfspacePolyhedron b ⊆ [0, 1]^ι`, `saProj 0 A b = A.halfspacePolyhedron b`. -/
theorem saProj_zero_eq_of_subset [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hUnit : ∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x) :
    saProj 0 A b = A.halfspacePolyhedron b := by
  rw [saProj_zero_eq]; exact Set.inter_eq_left.mpr hUnit

end EvaluatorsAndRelaxation

/-! ### 2. Conditioning operator and exact multi-level characterization -/

section ConditioningAndCharacterization

variable {κ ι : Type*}

/-- Sherali–Adams conditioning operator `saCond J₀ J₁ y I`, evaluating the conditional moment at
`I` after fixing coordinates in `J₀` to `0` and coordinates in `J₁` to `1`. -/
def saCond [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ H ∈ J₀.powerset, (-1 : ℝ) ^ H.card * y (J₁ ∪ I ∪ H)

/-- Definitional equality for `Optimization.saCond`. -/
lemma saCond_def [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saCond J₀ J₁ y = fun I ↦ ∑ H ∈ J₀.powerset, (-1 : ℝ) ^ H.card * y (J₁ ∪ I ∪ H) := by rfl

/-- Evaluation of `Optimization.saCond`. -/
@[simp, grind =]
lemma saCond_apply [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) (I : Finset ι) :
    saCond J₀ J₁ y I = ∑ H ∈ J₀.powerset, (-1 : ℝ) ^ H.card * y (J₁ ∪ I ∪ H) := by rfl

/-- `saCond J₀ J₁ y I` coincides with `saFactorEval J₀ (J₁ ∪ I) y`. -/
lemma saCond_eq_saFactorEval [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ)
    (I : Finset ι) : saCond J₀ J₁ y I = saFactorEval J₀ (J₁ ∪ I) y := by
  rw [saCond_apply, saFactorEval_def]

/-- Evaluating `saCond J₀ J₁ y` at `∅` recovers `saFactorEval J₀ J₁ y`. -/
lemma saCond_empty_right [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saCond J₀ J₁ y ∅ = saFactorEval J₀ J₁ y := by rw [saCond_eq_saFactorEval, Finset.union_empty]

/-- Cancellation identity: if `j ∈ J₀` and `j ∈ I`, then `saCond J₀ J₁ y I = 0`. -/
theorem saCond_eq_zero_of_mem_left [DecidableEq ι] {J₀ J₁ I : Finset ι} {j : ι}
    (hj₀ : j ∈ J₀) (hjI : j ∈ I) (y : Finset ι → ℝ) : saCond J₀ J₁ y I = 0 := by
  rw [saCond_eq_saFactorEval]
  exact saFactorEval_eq_zero_of_mem hj₀ (Finset.mem_union_right J₁ hjI) y

/-- Branching identity for `saCond` at `j ∉ J₀`. -/
theorem saCond_insert_left [DecidableEq ι] {J₀ J₁ : Finset ι} {j : ι} (hj : j ∉ J₀)
    (y : Finset ι → ℝ) (I : Finset ι) :
    saCond (insert j J₀) J₁ y I + saCond J₀ (insert j J₁) y I = saCond J₀ J₁ y I := by
  rw [saCond_eq_saFactorEval, saCond_eq_saFactorEval, saCond_eq_saFactorEval, Finset.insert_union]
  exact saFactorEval_insert_left hj (J₁ := J₁ ∪ I) y

/-- Partition-of-unity summation: `∑ J₁ ∈ S.powerset, saCond (S \ J₁) J₁ y I = y I`. -/
theorem saCond_add_partition [DecidableEq ι] (S : Finset ι) (y : Finset ι → ℝ) (I : Finset ι) :
    ∑ J₁ ∈ S.powerset, saCond (S \ J₁) J₁ y I = y I := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [sum_powerset_insert hj]
    refine (Finset.sum_congr rfl fun J₁ hJ₁ ↦ ?_).trans ih
    have hs1 : insert j S \ J₁ = insert j (S \ J₁) :=
      Finset.insert_sdiff_of_notMem _ fun h ↦ hj (Finset.mem_powerset.mp hJ₁ h)
    have hs2 : insert j S \ insert j J₁ = S \ J₁ := by
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert,
        Finset.erase_eq_of_notMem fun h ↦ hj (Finset.sdiff_subset h)]
    rw [hs1, hs2]; exact saCond_insert_left (fun h ↦ hj (Finset.mem_sdiff.mp h).1) y I

/-- `saFactorEval` of `saCond J₀ J₁ y` shifts the index sets by `(J₀ ∪ ·, J₁ ∪ ·)`. -/
theorem saFactorEval_saCond [DecidableEq ι] (J₀ J₁ K₀ K₁ : Finset ι) (y : Finset ι → ℝ) :
    saFactorEval K₀ K₁ (saCond J₀ J₁ y) = saFactorEval (J₀ ∪ K₀) (J₁ ∪ K₁) y := by
  induction K₀ using Finset.induction_on generalizing K₁ with
  | empty => rw [saFactorEval_empty_left, saCond_eq_saFactorEval, Finset.union_empty]
  | @insert j K₀ hj ih =>
    have hbr := saFactorEval_insert_left hj (J₁ := K₁) (saCond J₀ J₁ y)
    rw [ih K₁, ih (insert j K₁)] at hbr
    by_cases hj₀ : j ∈ J₀
    · rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left K₀ hj₀)]
      have hz := saFactorEval_eq_zero_of_mem (Finset.mem_union_left K₀ hj₀)
        (Finset.mem_union_right J₁ (Finset.mem_insert_self j K₁)) y
      linarith
    · have hbr' := saFactorEval_insert_left (Finset.notMem_union.mpr ⟨hj₀, hj⟩) (J₁ := J₁ ∪ K₁) y
      rw [Finset.union_insert] at hbr; rw [Finset.union_insert]; linarith

/-- `saVecIneqEval` of `saCond J₀ J₁ y` shifts the index sets by `(J₀ ∪ ·, J₁ ∪ ·)`. -/
theorem saVecIneqEval_saCond [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (J₀ J₁ K₀ K₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval c δ K₀ K₁ (saCond J₀ J₁ y) = saVecIneqEval c δ (J₀ ∪ K₀) (J₁ ∪ K₁) y := by
  by_cases hDisj : Disjoint (J₀ ∪ K₀) (J₁ ∪ K₁)
  · have hJ : Disjoint J₀ J₁ := hDisj.mono Finset.subset_union_left Finset.subset_union_left
    have hKJ : Disjoint K₀ J₁ := hDisj.mono Finset.subset_union_right Finset.subset_union_left
    let A := Finset.univ \ ((J₀ ∪ K₀) ∪ (J₁ ∪ K₁))
    let B := J₁ \ K₁
    let C := J₀ \ (K₀ ∪ K₁)
    have hpart : Finset.univ \ (K₀ ∪ K₁) = A ∪ (B ∪ C) := by
      ext j; simp only [A, B, C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
      have hjKJ : j ∈ K₀ → j ∉ J₁ := fun h ↦ Finset.disjoint_left.mp hKJ h
      tauto
    have hAB : Disjoint A (B ∪ C) := Finset.disjoint_left.mpr fun j hA hBC ↦ by
      simp only [A, B, C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and] at hA hBC
      tauto
    have hBC : Disjoint B C := Finset.disjoint_left.mpr fun j hB hC ↦
      Finset.disjoint_left.mp hJ (Finset.mem_sdiff.mp hC).1 (Finset.mem_sdiff.mp hB).1
    have hC0 : ∑ j ∈ C, c j * saFactorEval (J₀ ∪ K₀) (insert j (J₁ ∪ K₁)) y = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [saFactorEval_eq_zero_of_mem (Finset.mem_union_left K₀ (Finset.mem_sdiff.mp hj).1)
          (Finset.mem_insert_self j _) y, mul_zero]
    have hBeq : ∑ j ∈ B, c j * saFactorEval (J₀ ∪ K₀) (insert j (J₁ ∪ K₁)) y =
        ∑ j ∈ B, c j * saFactorEval (J₀ ∪ K₀) (J₁ ∪ K₁) y := Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.insert_eq_of_mem (Finset.mem_union_left K₁ (Finset.mem_sdiff.mp hj).1)]
    have hJ1 : ∑ j ∈ J₁ ∪ K₁, c j * saFactorEval (J₀ ∪ K₀) (J₁ ∪ K₁) y =
        ∑ j ∈ K₁, c j * saFactorEval (J₀ ∪ K₀) (J₁ ∪ K₁) y +
          ∑ j ∈ B, c j * saFactorEval (J₀ ∪ K₀) (J₁ ∪ K₁) y := by
      rw [show J₁ ∪ K₁ = K₁ ∪ B by ext j; simp only [B, Finset.mem_union, Finset.mem_sdiff]; tauto]
      rw [Finset.sum_union disjoint_sdiff_self_right]
    rw [saVecIneqEval_def, saVecIneqEval_def, saFactorEval_saCond]
    have hrest : ∑ j ∈ Finset.univ \ (K₀ ∪ K₁),
        c j * saFactorEval K₀ (insert j K₁) (saCond J₀ J₁ y) =
        ∑ j ∈ A ∪ (B ∪ C), c j * saFactorEval (J₀ ∪ K₀) (insert j (J₁ ∪ K₁)) y := by
      rw [← hpart]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [saFactorEval_saCond, Finset.union_insert]
    rw [hrest, Finset.sum_union hAB, Finset.sum_union hBC, hBeq, hC0, add_zero, hJ1]
    change _ - (_ + (_ + _)) = _ - (_ + _); ring
  · rw [saVecIneqEval_eq_zero_of_not_disjoint c δ hDisj]
    rcases Finset.not_disjoint_iff.mp hDisj with ⟨i, hi₀, hi₁⟩
    rw [saVecIneqEval_def, saFactorEval_saCond, saFactorEval_eq_zero_of_mem hi₀ hi₁ y]
    have hsum : ∑ j ∈ Finset.univ \ (K₀ ∪ K₁),
        c j * saFactorEval K₀ (insert j K₁) (saCond J₀ J₁ y) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [saFactorEval_saCond, saFactorEval_eq_zero_of_mem hi₀
          (Finset.union_subset_union_right (Finset.subset_insert j K₁) hi₁) y, mul_zero]
    simp [hsum]

/-- `saIneqEval` of `saCond J₀ J₁ y` shifts the index sets by `(J₀ ∪ ·, J₁ ∪ ·)`. -/
theorem saIneqEval_saCond [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) (r : κ)
    (J₀ J₁ K₀ K₁ : Finset ι) (y : Finset ι → ℝ) :
    saIneqEval A b r K₀ K₁ (saCond J₀ J₁ y) = saIneqEval A b r (J₀ ∪ K₀) (J₁ ∪ K₁) y :=
  saVecIneqEval_saCond (A r) (b r) J₀ J₁ K₀ K₁ y

/-- Vanishing propagation under conditioning for `y ∈ saRelaxation k A b`. -/
theorem saCond_eq_zero_of_zero [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {y : Finset ι → ℝ} (hy : y ∈ saRelaxation k A b) {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁)
    (hCardJ : (J₀ ∪ J₁).card ≤ k) (hzero : saCond J₀ J₁ y ∅ = 0) {I : Finset ι}
    (hCardI : I.card ≤ k - (J₀ ∪ J₁).card + 1) : saCond J₀ J₁ y I = 0 := by
  by_cases hDisjI : Disjoint J₀ I
  · have hEq : saCond J₀ J₁ y I = saFactorEval J₀ (J₁ ∪ (I \ J₁)) y := by
      rw [saCond_eq_saFactorEval, Finset.union_sdiff_self_eq_union]
    have hDisjK : Disjoint J₀ (I \ J₁) := hDisjI.mono_right Finset.sdiff_subset
    have hCard_tot : (J₀ ∪ (J₁ ∪ (I \ J₁))).card ≤ k + 1 := by
      have hsub : J₀ ∪ (J₁ ∪ (I \ J₁)) ⊆ (J₀ ∪ J₁) ∪ I := fun i hi ↦ by
        simp only [Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le (J₀ ∪ J₁) I)
      omega
    have hnn := saFactorEval_nonneg_of_mem_saRelaxation hy
      (Finset.disjoint_union_right.mpr ⟨hDisj, hDisjK⟩) hCard_tot
    have hle := saFactorEval_union_right_le_of_mem_saRelaxation hy hDisj hDisjK hCard_tot
    rw [saCond_empty_right] at hzero; rw [hEq]; linarith
  · rcases Finset.not_disjoint_iff.mp hDisjI with ⟨j, hj₀, hjI⟩
    exact saCond_eq_zero_of_mem_left hj₀ hjI y

/-- Normalized Sherali–Adams conditional moment vector `saCondNorm J₀ J₁ y`. -/
noncomputable def saCondNorm [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ)
    (I : Finset ι) : ℝ :=
  if 0 < saCond J₀ J₁ y ∅ then saCond J₀ J₁ y I / saCond J₀ J₁ y ∅ else saCond J₀ J₁ y I

/-- Definitional equality for `Optimization.saCondNorm`. -/
lemma saCondNorm_def [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saCondNorm J₀ J₁ y = fun I ↦
      if 0 < saCond J₀ J₁ y ∅ then saCond J₀ J₁ y I / saCond J₀ J₁ y ∅ else saCond J₀ J₁ y I := by
  rfl

/-- Evaluation of `Optimization.saCondNorm`. -/
@[simp, grind =]
lemma saCondNorm_apply [DecidableEq ι] (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) (I : Finset ι) :
    saCondNorm J₀ J₁ y I =
      if 0 < saCond J₀ J₁ y ∅ then saCond J₀ J₁ y I / saCond J₀ J₁ y ∅ else saCond J₀ J₁ y I := by
  rfl

/-- Evaluation of `saCondNorm` when `0 < saCond J₀ J₁ y ∅`. -/
lemma saCondNorm_apply_of_pos [DecidableEq ι] {J₀ J₁ : Finset ι} {y : Finset ι → ℝ}
    (hpos : 0 < saCond J₀ J₁ y ∅) (I : Finset ι) :
    saCondNorm J₀ J₁ y I = saCond J₀ J₁ y I / saCond J₀ J₁ y ∅ := by
  rw [saCondNorm_apply, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- When `0 < saCond J₀ J₁ y ∅`, `saCondNorm J₀ J₁ y ∅ = 1`. -/
lemma saCondNorm_empty_right_of_pos [DecidableEq ι] {J₀ J₁ : Finset ι} {y : Finset ι → ℝ}
    (hpos : 0 < saCond J₀ J₁ y ∅) : saCondNorm J₀ J₁ y ∅ = 1 := by
  rw [saCondNorm_apply_of_pos hpos, div_self hpos.ne']

private lemma saCondNorm_eq_smul_of_pos [DecidableEq ι] {J₀ J₁ : Finset ι} {y : Finset ι → ℝ}
    (hpos : 0 < saCond J₀ J₁ y ∅) :
    saCondNorm J₀ J₁ y = (saCond J₀ J₁ y ∅)⁻¹ • saCond J₀ J₁ y := by
  ext I; rw [saCondNorm_apply_of_pos hpos, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

private lemma cond_split_of_subset [DecidableEq ι] {L₀ L₁ : Finset ι} (hDisjL : Disjoint L₀ L₁)
    {d : ℕ} (hdL : d ≤ (L₀ ∪ L₁).card) :
    ∃ S J₀ J₁ K₀ K₁ : Finset ι, S.card = d ∧ Disjoint J₀ J₁ ∧ J₀ ∪ J₁ = S ∧
      Disjoint K₀ K₁ ∧ J₀ ∪ K₀ = L₀ ∧ J₁ ∪ K₁ = L₁ ∧
      (K₀ ∪ K₁).card = (L₀ ∪ L₁).card - d := by
  obtain ⟨S, hSL, hScard⟩ := Finset.exists_subset_card_eq hdL
  refine ⟨S, L₀ ∩ S, L₁ ∩ S, L₀ \ S, L₁ \ S, hScard,
    hDisjL.mono Finset.inter_subset_left Finset.inter_subset_left,
    by rw [← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hSL],
    hDisjL.mono Finset.sdiff_subset Finset.sdiff_subset,
    by ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto,
    by ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto, ?_⟩
  rw [show (L₀ \ S) ∪ (L₁ \ S) = (L₀ ∪ L₁) \ S by ext i; simp; tauto,
    Finset.card_sdiff_of_subset hSL, hScard]

private lemma saFactorEval_eq_zero_of_vanish [DecidableEq ι] {m : ℕ} {z : Finset ι → ℝ}
    (hz : ∀ I : Finset ι, I.card ≤ m → z I = 0) {K₀ K₁ : Finset ι}
    (hK : (K₀ ∪ K₁).card ≤ m) : saFactorEval K₀ K₁ z = 0 := by
  rw [saFactorEval_def]; refine Finset.sum_eq_zero fun H hH ↦ ?_
  have hsub : K₁ ∪ H ⊆ K₀ ∪ K₁ := Finset.union_subset Finset.subset_union_right
    ((Finset.mem_powerset.mp hH).trans Finset.subset_union_left)
  rw [hz (K₁ ∪ H) ((Finset.card_le_card hsub).trans hK), mul_zero]

private lemma saIneqEval_eq_zero_of_vanish [Fintype ι] [DecidableEq ι] {m : ℕ}
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (r : κ) {z : Finset ι → ℝ}
    (hz : ∀ I : Finset ι, I.card ≤ m + 1 → z I = 0) {K₀ K₁ : Finset ι}
    (hK : (K₀ ∪ K₁).card ≤ m) : saIneqEval A b r K₀ K₁ z = 0 := by
  rw [saIneqEval_def, saFactorEval_eq_zero_of_vanish hz (hK.trans (Nat.le_succ m))]
  have hsum2 : ∑ j ∈ Finset.univ \ (K₀ ∪ K₁), A r j * saFactorEval K₀ (insert j K₁) z = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [saFactorEval_eq_zero_of_vanish hz (by
        rw [Finset.union_insert, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2]
        exact Nat.succ_le_succ hK), mul_zero]
  rw [hsum2]; simp

/-- Sufficient multi-level conditioning criterion for membership in `saRelaxation k A b`. -/
theorem mem_saRelaxation_of_cond [Fintype ι] [DecidableEq ι] {k d : ℕ} (hk : d ≤ k)
    (hdn : d ≤ Fintype.card ι) {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ} (hy0 : y ∅ = 1)
    (hCond : ∀ S : Finset ι, S.card = d → ∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → J₀ ∪ J₁ = S →
      (saCond J₀ J₁ y ∅ = 0 ∧ ∀ I : Finset ι, I.card ≤ k - d + 1 → saCond J₀ J₁ y I = 0) ∨
        (0 < saCond J₀ J₁ y ∅ ∧ saCondNorm J₀ J₁ y ∈ saRelaxation (k - d) A b)) :
    y ∈ saRelaxation k A b := by
  refine mem_saRelaxation_iff.mpr ⟨hy0, fun L₀ L₁ hDisjL hCardL ↦ ?_,
    fun r L₀ L₁ hDisjL hCardL ↦ ?_⟩
  · obtain ⟨S, J₀, J₁, K₀, K₁, hScard, hDisjJ, hJU, hDisjK, hL₀, hL₁, hKcard⟩ :=
      cond_split_of_subset hDisjL (hCardL ▸ le_min (hk.trans (Nat.le_succ k)) hdn)
    have hKle : (K₀ ∪ K₁).card ≤ k - d + 1 := by
      have := min_le_left (k + 1) (Fintype.card ι); omega
    rw [← hL₀, ← hL₁, ← saFactorEval_saCond]
    rcases hCond S hScard J₀ J₁ hDisjJ hJU with ⟨_, hzero⟩ | ⟨hpos, hmem⟩
    · exact (saFactorEval_eq_zero_of_vanish hzero hKle).symm.le
    · have hnn := saFactorEval_nonneg_of_mem_saRelaxation hmem hDisjK hKle
      rw [saCondNorm_eq_smul_of_pos hpos, saFactorEval_smul] at hnn
      have hmul := mul_nonneg hpos.le hnn
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  · obtain ⟨S, J₀, J₁, K₀, K₁, hScard, hDisjJ, hJU, hDisjK, hL₀, hL₁, hKcard⟩ :=
      cond_split_of_subset hDisjL (hCardL ▸ le_min hk hdn)
    have hKle : (K₀ ∪ K₁).card ≤ k - d := by have := min_le_left k (Fintype.card ι); omega
    rw [← hL₀, ← hL₁, ← saIneqEval_saCond]
    rcases hCond S hScard J₀ J₁ hDisjJ hJU with ⟨_, hzero⟩ | ⟨hpos, hmem⟩
    · exact (saIneqEval_eq_zero_of_vanish A b r hzero hKle).symm.le
    · have hnn := saIneqEval_nonneg_of_mem_saRelaxation hmem r hDisjK hKle
      rw [saIneqEval_eq_saVecIneqEval, saCondNorm_eq_smul_of_pos hpos, saVecIneqEval_smul_y,
        ← saIneqEval_eq_saVecIneqEval] at hnn
      have hmul := mul_nonneg hpos.le hnn
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Exact multi-level conditioning characterization of `saRelaxation k A b`. -/
theorem mem_saRelaxation_iff_cond [Fintype ι] [DecidableEq ι] {k d : ℕ} (hk : d ≤ k)
    (hdn : d ≤ Fintype.card ι) {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ} :
    y ∈ saRelaxation k A b ↔
      y ∅ = 1 ∧
      ∀ S : Finset ι, S.card = d →
        (∀ J₀ J₁ : Finset ι, Disjoint J₀ J₁ → J₀ ∪ J₁ = S →
          ((saCond J₀ J₁ y ∅ = 0 ∧ ∀ I : Finset ι, I.card ≤ k - d + 1 → saCond J₀ J₁ y I = 0) ∨
            (0 < saCond J₀ J₁ y ∅ ∧ saCondNorm J₀ J₁ y ∈ saRelaxation (k - d) A b))) ∧
        (∀ I : Finset ι, I.card ≤ k - d + 1 →
          y I = ∑ J₁ ∈ S.powerset, saCond (S \ J₁) J₁ y ∅ * saCondNorm (S \ J₁) J₁ y I) := by
  constructor
  · intro hy
    refine ⟨(mem_saRelaxation_iff.mp hy).1, fun S hScard ↦ ⟨fun J₀ J₁ hDisj hJU ↦ ?_,
      fun I hCardI ↦ ?_⟩⟩
    · have hJcard : (J₀ ∪ J₁).card = d := hJU ▸ hScard
      have hnn0 : 0 ≤ saCond J₀ J₁ y ∅ := by
        rw [saCond_empty_right]; exact saFactorEval_nonneg_of_mem_saRelaxation hy hDisj (by omega)
      rcases hnn0.eq_or_lt with hzero | hpos
      · left; exact ⟨hzero.symm, fun I hCardI ↦
          saCond_eq_zero_of_zero hy hDisj (by omega) hzero.symm (by omega)⟩
      · have hcu (K₀ K₁ : Finset ι) : (J₀ ∪ K₀ ∪ (J₁ ∪ K₁)).card ≤ d + (K₀ ∪ K₁).card := by
          have heq : J₀ ∪ K₀ ∪ (J₁ ∪ K₁) = (J₀ ∪ J₁) ∪ (K₀ ∪ K₁) := by ext i; simp; tauto
          exact (heq ▸ Finset.card_union_le (J₀ ∪ J₁) (K₀ ∪ K₁)).trans_eq (by rw [hJcard])
        right; refine ⟨hpos, mem_saRelaxation_iff.mpr ⟨saCondNorm_empty_right_of_pos hpos,
          fun K₀ K₁ _ hCardK ↦ ?_, fun r K₀ K₁ _ hCardK ↦ ?_⟩⟩
        · rw [saCondNorm_eq_smul_of_pos hpos, saFactorEval_smul, saFactorEval_saCond]
          refine mul_nonneg (inv_nonneg.mpr hpos.le) ?_
          by_cases hDJK : Disjoint (J₀ ∪ K₀) (J₁ ∪ K₁)
          · have := (hCardK ▸ min_le_left (k - d + 1) (Fintype.card ι) : (K₀ ∪ K₁).card ≤ _)
            exact saFactorEval_nonneg_of_mem_saRelaxation hy hDJK ((hcu K₀ K₁).trans (by omega))
          · rw [saFactorEval_eq_zero_of_not_disjoint hDJK y]
        · rw [saIneqEval_eq_saVecIneqEval, saCondNorm_eq_smul_of_pos hpos, saVecIneqEval_smul_y,
            saVecIneqEval_saCond, ← saIneqEval_eq_saVecIneqEval]
          refine mul_nonneg (inv_nonneg.mpr hpos.le) ?_
          by_cases hDJK : Disjoint (J₀ ∪ K₀) (J₁ ∪ K₁)
          · have := (hCardK ▸ min_le_left (k - d) (Fintype.card ι) : (K₀ ∪ K₁).card ≤ _)
            exact saIneqEval_nonneg_of_mem_saRelaxation hy r hDJK ((hcu K₀ K₁).trans (by omega))
          · rw [saIneqEval_eq_zero_of_not_disjoint A b r hDJK y]
    · rw [← saCond_add_partition S y I]
      refine Finset.sum_congr rfl fun J₁ hJ₁ ↦ ?_
      have hJU : (S \ J₁) ∪ J₁ = S := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hJ₁)
      have hDisj : Disjoint (S \ J₁) J₁ := disjoint_sdiff_self_left
      have hCardJ : ((S \ J₁) ∪ J₁).card ≤ k := by rw [hJU, hScard]; exact hk
      have hnn0 : 0 ≤ saCond (S \ J₁) J₁ y ∅ := by
        rw [saCond_empty_right]
        exact saFactorEval_nonneg_of_mem_saRelaxation hy hDisj (hCardJ.trans (Nat.le_succ k))
      rcases hnn0.eq_or_lt with hzero | hpos
      · rw [← hzero, zero_mul, saCond_eq_zero_of_zero hy hDisj hCardJ hzero.symm
          (by rwa [hJU, hScard])]
      · rw [saCondNorm_apply_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
  · rintro ⟨hy0, hCond⟩; exact mem_saRelaxation_of_cond hk hdn hy0 (fun S hS ↦ (hCond S hS).1)

/-- At depth `d = k`, every positive conditional branch projects into
`A.halfspacePolyhedron b ∩ {x | IsUnitIntervalVec x}`. -/
theorem saCondNorm_mem_halfspacePolyhedron_of_mem_saRelaxation [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) {A : Matrix κ ι ℝ} {b : κ → ℝ} {y : Finset ι → ℝ}
    (hy : y ∈ saRelaxation k A b) {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁)
    (hCard : (J₀ ∪ J₁).card = k) (hpos : 0 < saCond J₀ J₁ y ∅) :
    (fun i ↦ saCondNorm J₀ J₁ y {i}) ∈ A.halfspacePolyhedron b ∩ {x | IsUnitIntervalVec x} := by
  have hmem := (mem_saRelaxation_iff_cond (d := k) le_rfl hk).mp hy
  rcases (hmem.2 (J₀ ∪ J₁) hCard).1 J₀ J₁ hDisj rfl with ⟨h0, _⟩ | ⟨_, hrel⟩
  · exfalso; linarith
  · rw [Nat.sub_self, mem_saRelaxation_zero_iff] at hrel; exact ⟨hrel.2.2, hrel.2.1⟩

end ConditioningAndCharacterization

/-! ### 3. Valid inequalities, row additions, and polyhedral invariance -/

section ValidInequalitiesAndInvariance

variable {κ κ₁ κ₂ ι : Type*}

/-- If `A.halfspacePolyhedron b = ∅`, then `saRelaxation k A b = ∅`. -/
theorem saRelaxation_eq_empty_of_halfspacePolyhedron_eq_empty [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ} (hEmpty : A.halfspacePolyhedron b = ∅) :
    saRelaxation k A b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ by
  have h0 := (mem_saRelaxation_zero_iff.mp (saRelaxation_antitone A b (Nat.zero_le k) hy)).2.2
  rw [hEmpty] at h0; exact h0

/-- If `A.halfspacePolyhedron b = ∅`, then `saProj k A b = ∅`. -/
theorem saProj_eq_empty_of_halfspacePolyhedron_eq_empty [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Matrix κ ι ℝ} {b : κ → ℝ} (hEmpty : A.halfspacePolyhedron b = ∅) :
    saProj k A b = ∅ :=
  Set.eq_empty_of_subset_empty ((saProj_subset_halfspacePolyhedron k A b).trans hEmpty.subset)

/-- Every valid linear inequality `c ⬝ᵥ x ≤ δ` on `A.halfspacePolyhedron b` gives
`0 ≤ saVecIneqEval c δ J₀ J₁ y` for `y ∈ saRelaxation k A b` and `(J₀ ∪ J₁).card ≤ k`. -/
theorem saVecIneqEval_nonneg_of_valid [Finite κ] [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {c : ι → ℝ} {δ : ℝ}
    (hValid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) {y : Finset ι → ℝ}
    (hy : y ∈ saRelaxation k A b) {J₀ J₁ : Finset ι} (hDisj : Disjoint J₀ J₁)
    (hCard : (J₀ ∪ J₁).card ≤ k) : 0 ≤ saVecIneqEval c δ J₀ J₁ y := by
  by_cases hne : (A.halfspacePolyhedron b).Nonempty
  · let _ : Fintype κ := Fintype.ofFinite κ
    obtain ⟨u, hu, hAu, hub⟩ := (Matrix.farkas_affine hne c δ).mp hValid
    let row : κ → ι → ℝ := fun a j ↦ A a j
    have hc : c = ∑ a ∈ Finset.univ, u a • row a := by
      ext j; rw [← hAu]; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, row, mul_comm]
    have hδ : δ = (∑ a ∈ Finset.univ, u a * b a) + (δ - u ⬝ᵥ b) := by simp [dotProduct]
    rw [hc, hδ, saVecIneqEval_add_rhs, saVecIneqEval_sum_coeff Finset.univ u row b J₀ J₁ y]
    exact add_nonneg
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu a)
        (saIneqEval_nonneg_of_mem_saRelaxation hy a hDisj hCard))
      (mul_nonneg (sub_nonneg.mpr hub)
        (saFactorEval_nonneg_of_mem_saRelaxation hy hDisj (hCard.trans (Nat.le_succ k))))
  · exfalso
    rw [saRelaxation_eq_empty_of_halfspacePolyhedron_eq_empty (k := k)
      (Set.not_nonempty_iff_eq_empty.mp hne)] at hy
    exact hy

/-- Inclusion of half-space polyhedra induces inclusion of `saRelaxation k` when the tighter
presentation has finitely many rows. -/
theorem saRelaxation_mono_rows [Finite κ₁] [Fintype ι] [DecidableEq ι] (k : ℕ)
    {A₁ : Matrix κ₁ ι ℝ} {b₁ : κ₁ → ℝ} {A₂ : Matrix κ₂ ι ℝ} {b₂ : κ₂ → ℝ}
    (hSub : A₁.halfspacePolyhedron b₁ ⊆ A₂.halfspacePolyhedron b₂) :
    saRelaxation k A₁ b₁ ⊆ saRelaxation k A₂ b₂ := fun _ hy ↦
  mem_saRelaxation_iff.mpr ⟨(mem_saRelaxation_iff.mp hy).1, (mem_saRelaxation_iff.mp hy).2.1,
    fun r _ _ hD hC ↦ saVecIneqEval_nonneg_of_valid (fun _ hx ↦ hSub hx r) hy hD
      (hC ▸ min_le_left _ _)⟩

/-- Inclusion of half-space polyhedra induces inclusion of `saProj k` when the tighter
presentation has finitely many rows. -/
theorem saProj_mono_rows [Finite κ₁] [Fintype ι] [DecidableEq ι] (k : ℕ)
    {A₁ : Matrix κ₁ ι ℝ} {b₁ : κ₁ → ℝ} {A₂ : Matrix κ₂ ι ℝ} {b₂ : κ₂ → ℝ}
    (hSub : A₁.halfspacePolyhedron b₁ ⊆ A₂.halfspacePolyhedron b₂) :
    saProj k A₁ b₁ ⊆ saProj k A₂ b₂ := fun _ hx ↦ by
  rcases mem_saProj_iff.mp hx with ⟨y, hy, hxy⟩
  exact mem_saProj_iff.mpr ⟨y, saRelaxation_mono_rows k hSub hy, hxy⟩

/-- Polyhedral invariance of `saRelaxation` across finite-row presentations. -/
theorem saRelaxation_eq_of_halfspacePolyhedron_eq [Finite κ₁] [Finite κ₂] [Fintype ι]
    [DecidableEq ι] (k : ℕ) {A₁ : Matrix κ₁ ι ℝ} {b₁ : κ₁ → ℝ} {A₂ : Matrix κ₂ ι ℝ} {b₂ : κ₂ → ℝ}
    (hEq : A₁.halfspacePolyhedron b₁ = A₂.halfspacePolyhedron b₂) :
    saRelaxation k A₁ b₁ = saRelaxation k A₂ b₂ :=
  Set.Subset.antisymm (saRelaxation_mono_rows k hEq.subset)
    (saRelaxation_mono_rows k hEq.symm.subset)

/-- Polyhedral invariance of `saProj` across finite-row presentations. -/
theorem saProj_eq_of_halfspacePolyhedron_eq [Finite κ₁] [Finite κ₂] [Fintype ι] [DecidableEq ι]
    (k : ℕ) {A₁ : Matrix κ₁ ι ℝ} {b₁ : κ₁ → ℝ} {A₂ : Matrix κ₂ ι ℝ} {b₂ : κ₂ → ℝ}
    (hEq : A₁.halfspacePolyhedron b₁ = A₂.halfspacePolyhedron b₂) :
    saProj k A₁ b₁ = saProj k A₂ b₂ :=
  Set.Subset.antisymm (saProj_mono_rows k hEq.subset) (saProj_mono_rows k hEq.symm.subset)

/-- Appending a valid inequality `c ⬝ᵥ x ≤ δ` leaves `saRelaxation k` unchanged. -/
theorem saRelaxation_append_row_eq [Finite κ] [Fintype ι] [DecidableEq ι] (k : ℕ)
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {c : ι → ℝ} {δ : ℝ}
    (hValid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) :
    saRelaxation k (Matrix.of (Sum.elim A fun _ : Unit ↦ c)) (Sum.elim b fun _ : Unit ↦ δ) =
      saRelaxation k A b := by
  refine saRelaxation_eq_of_halfspacePolyhedron_eq k ?_
  ext x; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, Matrix.mulVec,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hValid x h⟩⟩

/-- Appending a valid inequality `c ⬝ᵥ x ≤ δ` leaves `saProj k` unchanged. -/
theorem saProj_append_row_eq [Finite κ] [Fintype ι] [DecidableEq ι] (k : ℕ)
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {c : ι → ℝ} {δ : ℝ}
    (hValid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) :
    saProj k (Matrix.of (Sum.elim A fun _ : Unit ↦ c)) (Sum.elim b fun _ : Unit ↦ δ) =
      saProj k A b := by
  ext x; simp only [mem_saProj_iff, saRelaxation_append_row_eq k hValid]

end ValidInequalitiesAndInvariance

/-! ### 4. Permutation action on lifted space and symmetry invariance -/

section SymmetryAction

variable {κ ι : Type*}

/-- Left coordinate-permutation action on lifted Sherali–Adams moment vectors `Finset ι → ℝ`. -/
def permSA (σ : Equiv.Perm ι) (y : Finset ι → ℝ) : Finset ι → ℝ :=
  fun I ↦ y (I.map σ.symm.toEmbedding)

/-- Definitional equality for `Optimization.permSA`. -/
lemma permSA_def (σ : Equiv.Perm ι) (y : Finset ι → ℝ) :
    permSA σ y = fun I ↦ y (I.map σ.symm.toEmbedding) := by rfl

/-- Evaluation of `Optimization.permSA`. -/
@[simp, grind =] lemma permSA_apply (σ : Equiv.Perm ι) (y : Finset ι → ℝ) (I : Finset ι) :
    permSA σ y I = y (I.map σ.symm.toEmbedding) := by rfl

/-- Evaluating `permSA σ y` via `Finset.image`. -/
lemma permSA_apply_image [DecidableEq ι] (σ : Equiv.Perm ι) (y : Finset ι → ℝ) (I : Finset ι) :
    permSA σ y I = y (I.image σ.symm) := by rw [permSA_apply, Finset.map_eq_image]; rfl

/-- The identity permutation acts trivially on lifted moment vectors. -/
@[simp, grind =] lemma permSA_one (y : Finset ι → ℝ) : permSA (1 : Equiv.Perm ι) y = y := by
  ext I; rw [permSA_apply]; congr 1; ext x; simp

/-- `permSA` defines a left group action on lifted moment vectors. -/
theorem permSA_mul (σ τ : Equiv.Perm ι) (y : Finset ι → ℝ) :
    permSA (σ * τ) y = permSA σ (permSA τ y) := by
  ext I; simp only [permSA_apply, Finset.map_map]; congr 2

/-- Applying `permSA σ⁻¹` after `permSA σ` recovers `y`. -/
@[simp, grind =] lemma permSA_inv_apply_self (σ : Equiv.Perm ι) (y : Finset ι → ℝ) :
    permSA σ⁻¹ (permSA σ y) = y := by rw [← permSA_mul, inv_mul_cancel, permSA_one]

/-- Applying `permSA σ` after `permSA σ⁻¹` recovers `y`. -/
@[simp, grind =] lemma permSA_apply_inv_self (σ : Equiv.Perm ι) (y : Finset ι → ℝ) :
    permSA σ (permSA σ⁻¹ y) = y := by rw [← permSA_mul, mul_inv_cancel, permSA_one]

/-- On singletons `{i}`, `permSA σ y {i} = y {σ.symm i}`. -/
lemma permSA_singleton (σ : Equiv.Perm ι) (y : Finset ι → ℝ) (i : ι) :
    permSA σ y {i} = y {σ.symm i} := by simp [permSA_apply]

/-- Equivariance of `saFactorEval` under `permSA`. -/
theorem saFactorEval_permSA [DecidableEq ι] (σ : Equiv.Perm ι) (J₀ J₁ : Finset ι)
    (y : Finset ι → ℝ) :
    saFactorEval J₀ J₁ (permSA σ y) =
      saFactorEval (J₀.map σ.symm.toEmbedding) (J₁.map σ.symm.toEmbedding) y := by
  rw [saFactorEval_def, saFactorEval_def]
  refine Finset.sum_bij (fun H _ ↦ H.map σ.symm.toEmbedding)
    (fun H hH ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hH)))
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun K hK ↦ ⟨K.map σ.toEmbedding,
      Finset.mem_powerset.mpr fun i hi ↦ by
        rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_powerset.mp hK hk) with ⟨a, ha, rfl⟩
        simpa using ha,
      by ext k; simp⟩) (fun H _ ↦ by rw [Finset.card_map, permSA_apply, Finset.map_union])

/-- Equivariance of `saVecIneqEval` under `permSA` and `permVec`. -/
theorem saVecIneqEval_permSA [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ)
    (σ : Equiv.Perm ι) (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saVecIneqEval c δ J₀ J₁ (permSA σ y) =
      saVecIneqEval (permVec σ⁻¹ c) δ
        (J₀.map σ.symm.toEmbedding) (J₁.map σ.symm.toEmbedding) y := by
  let e : ι ↪ ι := σ.symm.toEmbedding
  have hc (j : ι) : c j = permVec σ⁻¹ c (e j) := by
    rw [permVec_apply]; change c j = c (σ (σ.symm j)); simp
  have h1 : ∑ j ∈ J₁, c j * saFactorEval J₀ J₁ (permSA σ y) =
      ∑ k ∈ J₁.map e, permVec σ⁻¹ c k * saFactorEval (J₀.map e) (J₁.map e) y := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← hc j, saFactorEval_permSA]
  have hmap : (Finset.univ \ (J₀ ∪ J₁)).map e = Finset.univ \ (J₀.map e ∪ J₁.map e) := by
    ext k; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      true_and, e, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩ h
      exact hj (h.elim (fun ⟨a, ha, hae⟩ ↦ Or.inl (σ.symm.injective hae ▸ ha))
        (fun ⟨a, ha, hae⟩ ↦ Or.inr (σ.symm.injective hae ▸ ha)))
    · intro hk
      exact ⟨σ k, fun h ↦ hk (h.elim (fun ha ↦ Or.inl ⟨σ k, ha, by simp⟩)
        fun ha ↦ Or.inr ⟨σ k, ha, by simp⟩), by simp⟩
  have h2 : ∑ j ∈ Finset.univ \ (J₀ ∪ J₁), c j * saFactorEval J₀ (insert j J₁) (permSA σ y) =
      ∑ k ∈ Finset.univ \ (J₀.map e ∪ J₁.map e),
        permVec σ⁻¹ c k * saFactorEval (J₀.map e) (insert k (J₁.map e)) y := by
    rw [← hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [saFactorEval_permSA, Finset.map_insert, ← hc j]
  rw [saVecIneqEval_def, saVecIneqEval_def, h1, h2, saFactorEval_permSA]

/-- Equivariance of `saIneqEval` under `permSA`. -/
theorem saIneqEval_permSA [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) (r : κ)
    (σ : Equiv.Perm ι) (J₀ J₁ : Finset ι) (y : Finset ι → ℝ) :
    saIneqEval A b r J₀ J₁ (permSA σ y) =
      saVecIneqEval (permVec σ⁻¹ (A r)) (b r)
        (J₀.map σ.symm.toEmbedding) (J₁.map σ.symm.toEmbedding) y :=
  saVecIneqEval_permSA (A r) (b r) σ J₀ J₁ y

/-- Permutation symmetries of `A.halfspacePolyhedron b` preserve `saRelaxation k A b`. -/
theorem permSA_mem_saRelaxation [Finite κ] [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {σ : Equiv.Perm ι}
    (hσ : σ ∈ feasSymSubgroup (A.halfspacePolyhedron b)) {y : Finset ι → ℝ}
    (hy : y ∈ saRelaxation k A b) : permSA σ y ∈ saRelaxation k A b := by
  have hσ_mem := mem_feasSymSubgroup_iff.mp hσ
  refine mem_saRelaxation_iff.mpr ⟨by simp [permSA_apply, (mem_saRelaxation_iff.mp hy).1],
    fun J₀ J₁ hD hC ↦ ?_, fun r J₀ J₁ hD hC ↦ ?_⟩
  · rw [saFactorEval_permSA]
    refine saFactorEval_nonneg_of_mem_saRelaxation hy ((Finset.disjoint_map _).mpr hD) ?_
    rw [← Finset.map_union, Finset.card_map, hC]; exact min_le_left _ _
  · rw [saIneqEval_permSA]
    refine saVecIneqEval_nonneg_of_valid (fun x hx ↦ ?_) hy ((Finset.disjoint_map _).mpr hD) ?_
    · rw [← dotProduct_permVec σ (A r) x]; exact (hσ_mem x).mp hx r
    · rw [← Finset.map_union, Finset.card_map, hC]; exact min_le_left _ _

/-- Permutation symmetries of `A.halfspacePolyhedron b` preserve `saProj k A b`. -/
theorem permVec_mem_saProj [Finite κ] [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {σ : Equiv.Perm ι}
    (hσ : σ ∈ feasSymSubgroup (A.halfspacePolyhedron b)) {x : ι → ℝ} (hx : x ∈ saProj k A b) :
    permVec σ x ∈ saProj k A b := by
  rcases mem_saProj_iff.mp hx with ⟨y, hy, hxy⟩
  exact mem_saProj_iff.mpr ⟨permSA σ y, permSA_mem_saRelaxation hσ hy,
    fun i ↦ by rw [permSA_singleton, hxy, permVec_apply]⟩

/-- `feasSymSubgroup (A.halfspacePolyhedron b) ≤ feasSymSubgroup (saProj k A b)`. -/
theorem feasSymSubgroup_le_saProj [Finite κ] [Fintype ι] [DecidableEq ι] (k : ℕ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    feasSymSubgroup (A.halfspacePolyhedron b) ≤ feasSymSubgroup (saProj k A b) :=
  fun _ hσ ↦ mem_feasSymSubgroup_iff.mpr fun _ ↦
    ⟨permVec_mem_saProj hσ, fun hx ↦ by
      have h2 := permVec_mem_saProj ((feasSymSubgroup (A.halfspacePolyhedron b)).inv_mem hσ) hx
      rwa [permVec_inv_apply_self] at h2⟩

end SymmetryAction

/-! ### 5. Hierarchy inclusions and finite-rank collapse -/

section HierarchyInclusions

variable {κ ι : Type*}

private lemma isBinaryVec_of_unit_intPoints {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) {x : ι → ℝ} (hxP : x ∈ P) (hxZ : x ∈ intPoints ι) :
    IsBinaryVec x := fun i ↦ by
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ i
  have hz_bounds : 0 ≤ z ∧ z ≤ 1 := by exact_mod_cast (hz.symm ▸ hUnit x hxP i)
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simpa using hz.symm

/-- Every binary point of `A.halfspacePolyhedron b` belongs to `saProj k A b` for all `k`. -/
theorem inter_binary_subset_saProj [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : A.halfspacePolyhedron b ∩ {x | IsBinaryVec x} ⊆ saProj k A b := by
  rintro x ⟨hxP, hxBin⟩
  let y : Finset ι → ℝ := fun I ↦ ∏ i ∈ I, x i
  refine mem_saProj_iff.mpr ⟨y, mem_saRelaxation_iff.mpr ⟨by simp [y], fun J₀ J₁ hD _ ↦ ?_,
    fun r J₀ J₁ hD _ ↦ ?_⟩, fun i ↦ by simp [y]⟩
  · rw [saFactorEval_prod hD x]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hxBin.isUnitIntervalVec j).2)
      (Finset.prod_nonneg fun i _ ↦ (hxBin.isUnitIntervalVec i).1)
  · rw [saIneqEval_eq_saVecIneqEval, saVecIneqEval_prod_of_isBinaryVec (A r) (b r) hD hxBin,
      saFactorEval_prod hD x]
    refine mul_nonneg (sub_nonneg.mpr (hxP r)) (mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hxBin.isUnitIntervalVec j).2)
      (Finset.prod_nonneg fun i _ ↦ (hxBin.isUnitIntervalVec i).1))

/-- Unconditionally, `integerHull (saProj 0 A b) ⊆ saProj k A b` for every `k : ℕ`. -/
theorem integerHull_subset_saProj_zero [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : integerHull (saProj 0 A b) ⊆ saProj k A b := by
  rw [integerHull_def]
  exact convexHull_min (fun x ⟨hx0, hxZ⟩ ↦ inter_binary_subset_saProj k A b
    ⟨saProj_subset_halfspacePolyhedron 0 A b hx0,
      isBinaryVec_of_unit_intPoints (fun _ hx ↦ saProj_subset_unitInterval 0 A b hx) hx0 hxZ⟩)
    (convex_saProj k A b)

/-- When `A.halfspacePolyhedron b ⊆ [0, 1]^ι`, `integerHull (A.halfspacePolyhedron b)` is
contained in `saProj k A b`. -/
theorem integerHull_subset_saProj [Fintype ι] [DecidableEq ι] (k : ℕ) {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hUnit : ∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x) :
    integerHull (A.halfspacePolyhedron b) ⊆ saProj k A b := by
  rw [← saProj_zero_eq_of_subset hUnit]; exact integerHull_subset_saProj_zero k A b

/-- One-step Sherali–Adams projection satisfies
`saProj (k + 1) A b ⊆ lsClosure (saProj k A b)`. -/
theorem saProj_succ_subset_lsClosure [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : saProj (k + 1) A b ⊆ lsClosure (saProj k A b) := by
  intro x hx; rcases mem_saProj_iff.mp hx with ⟨y, hy, hxy⟩
  have hx_k : x ∈ saProj k A b := saProj_succ_subset k A b hx
  have hy0 : y ∅ = 1 := (mem_saRelaxation_iff.mp hy).1
  let Y : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun r c ↦ match r, c with
    | none, none => 1 | none, some i => y {i}
    | some i, none => y {i} | some i, some j => y {i, j}
  have hSymm : Y.IsSymm := Matrix.IsSymm.ext fun r c ↦ by
    rcases r with _ | i <;> rcases c with _ | j <;> simp [Y, Finset.pair_comm]
  have hcone (i : ι) (J₀ J₁ : Finset ι) (hD : Disjoint J₀ J₁) (hU : J₀ ∪ J₁ = {i})
      (v : Option ι → ℝ) (hv0 : saCond J₀ J₁ y ∅ = v none)
      (hv1 : ∀ j, saCond J₀ J₁ y {j} = v (some j)) : v ∈ homogCone (saProj k A b) := by
    have hmem := (mem_saRelaxation_iff_cond (d := 1) (Nat.succ_pos k)
      (Fintype.card_pos_iff.mpr ⟨i⟩)).mp hy
    rcases (hmem.2 {i} (Finset.card_singleton i)).1 J₀ J₁ hD hU with ⟨h0, hz⟩ | ⟨hpos, hrel⟩
    · rw [show v = 0 from funext fun r ↦ by
        rcases r with _ | j
        · exact hv0.symm.trans h0
        · exact (hv1 j).symm.trans (hz {j} (by simp))]
      exact zero_mem_homogCone ⟨x, hx_k⟩
    · refine mem_homogCone_iff.mpr ⟨saCond J₀ J₁ y ∅, fun j ↦ saCondNorm J₀ J₁ y {j}, hpos.le,
        mem_saProj_iff.mpr ⟨saCondNorm J₀ J₁ y, hrel, fun _ ↦ rfl⟩, funext fun r ↦ by
          rcases r with _ | j
          · exact hv0.symm
          · dsimp; rw [saCondNorm_apply_of_pos hpos, mul_div_cancel₀ _ hpos.ne', hv1 j]⟩
  refine mem_lsClosure_iff.mpr ⟨Y, hSymm, isLS0Matrix_iff.mpr ⟨rfl, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_⟩⟩
  · refine ⟨hxy i, hxy i, ?_⟩; change y {i, i} = x i; rw [Finset.pair_eq_singleton, hxy i]
  · refine hcone i ∅ {i} (Finset.disjoint_empty_left _) (Finset.empty_union _) _
      (by rw [saCond_empty_right, saFactorEval_empty_left]; rfl) fun j ↦ ?_
    rw [saCond_eq_saFactorEval, saFactorEval_empty_left]
    simp [Finset.pair_comm, Y]
  · refine hcone i {i} ∅ (Finset.disjoint_empty_right _) (Finset.union_empty _) _
      (by rw [saCond_empty_right, saFactorEval_singleton_left, hy0]; rfl) fun j ↦ ?_
    rw [saCond_eq_saFactorEval, Finset.empty_union, saFactorEval_singleton_left, Finset.pair_comm]
    rfl

/-- `saProj k A b` is contained in `lsIter k (saProj 0 A b)`. -/
theorem saProj_subset_lsIter [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    saProj k A b ⊆ lsIter k (saProj 0 A b) := by
  induction k with
  | zero => rw [lsIter_zero]
  | succ k ih =>
    rw [lsIter_succ]; exact (saProj_succ_subset_lsClosure k A b).trans (lsClosure_mono ih)

/-- When `A.halfspacePolyhedron b ⊆ [0, 1]^ι`, `saProj k A b` is contained in
`lsIter k (A.halfspacePolyhedron b)`. -/
theorem saProj_subset_lsIter_of_unitInterval [Fintype ι] [DecidableEq ι] (k : ℕ)
    {A : Matrix κ ι ℝ} {b : κ → ℝ} (hUnit : ∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x) :
    saProj k A b ⊆ lsIter k (A.halfspacePolyhedron b) := by
  rw [← saProj_zero_eq_of_subset hUnit]; exact saProj_subset_lsIter k A b

/-- Finite-rank collapse: `saProj (Fintype.card ι) A b = integerHull (saProj 0 A b)`. -/
theorem saProj_card_eq_integerHull_saProj_zero [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ)
    (b : κ → ℝ) : saProj (Fintype.card ι) A b = integerHull (saProj 0 A b) :=
  Set.Subset.antisymm
    ((saProj_subset_lsIter (Fintype.card ι) A b).trans
      (lsIter_card_eq_integerHull (convex_saProj 0 A b)
        (fun _ hx ↦ saProj_subset_unitInterval 0 A b hx)).le)
    (integerHull_subset_saProj_zero (Fintype.card ι) A b)

/-- Sherali–Adams finite-rank theorem: when `A.halfspacePolyhedron b ⊆ [0, 1]^ι`,
`saProj (Fintype.card ι) A b = integerHull (A.halfspacePolyhedron b)`. -/
theorem saProj_card_eq_integerHull [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hUnit : ∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x) :
    saProj (Fintype.card ι) A b = integerHull (A.halfspacePolyhedron b) := by
  rw [saProj_card_eq_integerHull_saProj_zero, saProj_zero_eq_of_subset hUnit]

end HierarchyInclusions

/-! ### 6. Nontrivial witnesses and separation on `Fin 2 → ℝ` -/

section Witnesses

private lemma fin2_cropped_unit :
    let A : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun r c ↦ match r, c with
      | 0, 0 => -1 | 1, 1 => -1 | 2, 0 => 1 | 3, 1 => 1 | 4, 0 => 1 | 4, 1 => 1 | _, _ => 0
    let b : Fin 5 → ℝ := fun r ↦ match r with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 3 / 2
    (∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x ∧ x 0 + x 1 ≤ 3 / 2) ∧
    (∀ x : Fin 2 → ℝ, IsUnitIntervalVec x → x 0 + x 1 ≤ 3 / 2 → x ∈ A.halfspacePolyhedron b) := by
  intro A b
  have hmul (x : Fin 2 → ℝ) (r : Fin 5) : (A *ᵥ x) r = A r 0 * x 0 + A r 1 * x 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun x hx ↦ ?_, fun x hx hsum r ↦ ?_⟩
  · have h0 : -1 * x 0 + 0 * x 1 ≤ 0 := (hmul x 0) ▸ hx 0
    have h1 : 0 * x 0 + -1 * x 1 ≤ 0 := (hmul x 1) ▸ hx 1
    have h2 : 1 * x 0 + 0 * x 1 ≤ 1 := (hmul x 2) ▸ hx 2
    have h3 : 0 * x 0 + 1 * x 1 ≤ 1 := (hmul x 3) ▸ hx 3
    have h4 : 1 * x 0 + 1 * x 1 ≤ 3 / 2 := (hmul x 4) ▸ hx 4
    refine ⟨fun i ↦ ?_, by linarith⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      exact ⟨by linarith, by linarith⟩
  · rw [hmul]; fin_cases r
    · exact show -1 * x 0 + 0 * x 1 ≤ 0 by linarith [(hx 0).1]
    · exact show 0 * x 0 + -1 * x 1 ≤ 0 by linarith [(hx 1).1]
    · exact show 1 * x 0 + 0 * x 1 ≤ 1 by linarith [(hx 0).2]
    · exact show 0 * x 0 + 1 * x 1 ≤ 1 by linarith [(hx 1).2]
    · exact show 1 * x 0 + 1 * x 1 ≤ 3 / 2 by linarith

/-- Nontrivial witness on `Fin 2 → ℝ`: on `{x ∈ [0, 1]^2 | x 0 + x 1 ≤ 3 / 2}`,
`(2 / 3, 2 / 3) ∈ saProj 1 \ integerHull`, `(3 / 4, 3 / 4) ∈ saProj 0 \ saProj 1`,
`saProj 2 = integerHull`, and `Equiv.swap 0 1 ∈ feasSymSubgroup (saProj 1 A b)`. -/
theorem sa_fin2_cropped_square_witness :
    let A : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun r c ↦ match r, c with
      | 0, 0 => -1 | 1, 1 => -1 | 2, 0 => 1 | 3, 1 => 1 | 4, 0 => 1 | 4, 1 => 1 | _, _ => 0
    let b : Fin 5 → ℝ := fun r ↦ match r with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 3 / 2
    let xFrac : Fin 2 → ℝ := fun _ ↦ 2 / 3
    let xOut : Fin 2 → ℝ := fun _ ↦ 3 / 4
    (xFrac ∈ saProj 1 A b ∧ xFrac ∉ integerHull (A.halfspacePolyhedron b)) ∧
      (xOut ∈ saProj 0 A b ∧ xOut ∉ saProj 1 A b) ∧
      (saProj 0 A b = A.halfspacePolyhedron b ∧
        saProj 2 A b = integerHull (A.halfspacePolyhedron b) ∧ xFrac ∉ saProj 2 A b) ∧
      Equiv.swap (0 : Fin 2) 1 ∈ feasSymSubgroup (saProj 1 A b) := by
  classical
  intro A b xFrac xOut
  have ⟨hPoly, hCheck⟩ := fin2_cropped_unit
  have hUnit : ∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x := fun x hx ↦ (hPoly x hx).1
  have hProj0 : saProj 0 A b = A.halfspacePolyhedron b := saProj_zero_eq_of_subset hUnit
  have hProj2 : saProj 2 A b = integerHull (A.halfspacePolyhedron b) := by
    simpa using saProj_card_eq_integerHull hUnit
  let y : Finset (Fin 2) → ℝ := fun I ↦
    if I.card = 0 then 1 else if I.card = 1 then 2 / 3 else 1 / 3
  have hy_empty : y ∅ = 1 := by simp [y]
  have hy_sing (i : Fin 2) : y {i} = 2 / 3 := by simp [y]
  have hy_pair {a c : Fin 2} (hac : a ≠ c) : y {a, c} = 1 / 3 := by simp [y, Finset.card_pair hac]
  have mk0 (J₀ J₁ : Finset (Fin 2)) (hp : 0 < saCond J₀ J₁ y ∅)
      (hunit : ∀ j : Fin 2, 0 ≤ saCondNorm J₀ J₁ y {j} ∧ saCondNorm J₀ J₁ y {j} ≤ 1)
      (hsum : saCondNorm J₀ J₁ y {0} + saCondNorm J₀ J₁ y {1} ≤ 3 / 2) :
      0 < saCond J₀ J₁ y ∅ ∧ saCondNorm J₀ J₁ y ∈ saRelaxation 0 A b :=
    ⟨hp, mem_saRelaxation_zero_iff.mpr
      ⟨saCondNorm_empty_right_of_pos hp, hunit, hCheck _ hunit hsum⟩⟩
  have hy1 : y ∈ saRelaxation 1 A b := by
    refine mem_saRelaxation_of_cond (d := 1) le_rfl (by decide) hy_empty
      fun S hScard J₀ J₁ hD hJU ↦ ?_
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard
    rcases Finset.subset_singleton_iff.mp (hJU ▸ Finset.subset_union_left) with rfl | rfl
    · have hJ₁ : J₁ = {i} := by rwa [Finset.empty_union] at hJU
      subst hJ₁; refine Or.inr ?_
      have hp : 0 < saCond ∅ {i} y ∅ := by simp [hy_sing i]
      have hv (j : Fin 2) : saCondNorm ∅ {i} y {j} = if j = i then 1 else 1 / 2 := by
        rw [saCondNorm_apply_of_pos hp, saCond_eq_saFactorEval, saFactorEval_empty_left,
          saCond_empty_right, saFactorEval_empty_left]
        by_cases hji : j = i
        · subst hji; simp [hy_sing j]
        · simp only [hji, ↓reduceIte, Finset.union_singleton]; rw [hy_pair hji, hy_sing i]; norm_num
      refine mk0 _ _ hp (fun j ↦ by rw [hv j]; split_ifs <;> norm_num) ?_
      rw [hv 0, hv 1]; fin_cases i <;> norm_num
    · have hJ₁ : J₁ = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
        Finset.disjoint_right.mp hD hj (hJU ▸ Finset.mem_union_right {i} hj)
      subst hJ₁; refine Or.inr ?_
      have hp : 0 < saCond {i} ∅ y ∅ := by
        rw [saCond_empty_right, saFactorEval_singleton_left, hy_empty,
          show y (insert i ∅) = 2 / 3 from hy_sing i]; norm_num
      have hv (j : Fin 2) : saCondNorm {i} ∅ y {j} = if j = i then 0 else 1 := by
        rw [saCondNorm_apply_of_pos hp, saCond_eq_saFactorEval, Finset.empty_union,
          saFactorEval_singleton_left, saCond_empty_right, saFactorEval_singleton_left,
          hy_empty, show y (insert i ∅) = 2 / 3 from hy_sing i]
        by_cases hji : j = i
        · subst hji; simp
        · simp only [hji, ↓reduceIte]
          rw [hy_sing j, hy_pair (Ne.symm hji)]; norm_num
      refine mk0 _ _ hp (fun j ↦ by rw [hv j]; split_ifs <;> norm_num) ?_
      rw [hv 0, hv 1]; fin_cases i <;> norm_num
  have hxFrac_sa1 : xFrac ∈ saProj 1 A b := mem_saProj_iff.mpr ⟨y, hy1, fun i ↦ hy_sing i⟩
  have hxFrac_not_int : xFrac ∉ integerHull (A.halfspacePolyhedron b) := fun h ↦ by
    have hConvLe : Convex ℝ {z : Fin 2 → ℝ | z 0 + z 1 ≤ 1} := fun u hu v hv _ _ _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢; nlinarith
    have hBound : ∀ z ∈ integerHull (A.halfspacePolyhedron b), z 0 + z 1 ≤ 1 := by
      rw [integerHull_def]; refine convexHull_min ?_ hConvLe
      rintro z ⟨hzP, hzZ⟩
      have hzBin := isBinaryVec_of_unit_intPoints hUnit hzP hzZ
      change z 0 + z 1 ≤ 1
      rcases hzBin 0 with h0 | h0 <;> rcases hzBin 1 with h1 | h1 <;> rw [h0, h1]
      · norm_num
      · norm_num
      · norm_num
      · have := (hPoly z hzP).2; rw [h0, h1] at this; norm_num at this
    have := hBound xFrac h; norm_num [xFrac] at this
  have hxOut_sa0 : xOut ∈ saProj 0 A b := by
    rw [hProj0]; exact hCheck xOut (fun _ ↦ by norm_num [xOut]) (by norm_num [xOut])
  have hxOut_not_sa1 : xOut ∉ saProj 1 A b := fun h ↦ by
    rcases mem_saProj_iff.mp h with ⟨y', hy', hxy'⟩
    have hfac := saFactorEval_nonneg_of_mem_saRelaxation hy'
      (J₀ := {0, 1}) (J₁ := ∅) (Finset.disjoint_empty_right _) (by simp)
    have hbr1 := saFactorEval_insert_left (J₀ := {1}) (J₁ := ∅) (j := (0 : Fin 2)) (by decide) y'
    rw [saFactorEval_singleton_left, saFactorEval_singleton_left] at hbr1
    change saFactorEval {0, 1} ∅ y' + (y' {0} - y' {1, 0}) = y' ∅ - y' {1} at hbr1
    rw [Finset.pair_comm (1 : Fin 2) 0, (mem_saRelaxation_iff.mp hy').1, hxy' 0, hxy' 1] at hbr1
    have hineq := saIneqEval_nonneg_of_mem_saRelaxation hy' 4
      (J₀ := ∅) (J₁ := {0}) (Finset.disjoint_empty_left _) (by simp)
    have hdiff : Finset.univ \ (∅ ∪ ({0} : Finset (Fin 2))) = {1} := by decide
    rw [saIneqEval_def, saFactorEval_empty_left, hdiff, Finset.sum_singleton,
      Finset.sum_singleton, saFactorEval_empty_left] at hineq
    change 3 / 2 * y' {0} - (1 * y' {0} + 1 * y' {1, 0}) ≥ 0 at hineq
    rw [hxy' 0, Finset.pair_comm] at hineq; norm_num [xOut] at hbr1 hineq hfac; linarith
  have hSwapMem : Equiv.swap (0 : Fin 2) 1 ∈ feasSymSubgroup (saProj 1 A b) := by
    refine feasSymSubgroup_le_saProj 1 A b (mem_feasSymSubgroup_iff.mpr fun x ↦ ?_)
    have hsym (z : Fin 2 → ℝ) (hz : z ∈ A.halfspacePolyhedron b) :
        permVec (Equiv.swap (0 : Fin 2) 1) z ∈ A.halfspacePolyhedron b :=
      hCheck _ (isUnitIntervalVec_permVec _ (hUnit z hz))
        (by simp [permVec_apply]; linarith [(hPoly z hz).2])
    exact ⟨hsym x, fun h ↦ by
      have h2 := hsym _ h; rwa [← permVec_mul, Equiv.swap_mul_self, permVec_one] at h2⟩
  exact ⟨⟨hxFrac_sa1, hxFrac_not_int⟩, ⟨hxOut_sa0, hxOut_not_sa1⟩,
    ⟨hProj0, hProj2, hProj2 ▸ hxFrac_not_int⟩, hSwapMem⟩

/-- Nontrivial empty-relaxation separation witness on `Fin 2 → ℝ`: on `[1 / 4, 3 / 4]^2`,
`(1 / 2, 1 / 2) ∈ saProj 0 A b = A.halfspacePolyhedron b`, whereas `saRelaxation 1 A b`,
`saProj 1 A b`, and `integerHull (A.halfspacePolyhedron b)` are empty. -/
theorem sa_fin2_empty_hull_witness :
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun r c ↦ match r, c with
      | 0, 0 => -1 | 1, 0 => 1 | 2, 1 => -1 | 3, 1 => 1 | _, _ => 0
    let b : Fin 4 → ℝ := fun r ↦ match r with
      | 0 => -1 / 4 | 1 => 3 / 4 | 2 => -1 / 4 | 3 => 3 / 4
    let xMid : Fin 2 → ℝ := fun _ ↦ 1 / 2
    saProj 0 A b = A.halfspacePolyhedron b ∧ xMid ∈ saProj 0 A b ∧
      saRelaxation 1 A b = ∅ ∧ saProj 1 A b = ∅ ∧
      integerHull (A.halfspacePolyhedron b) = ∅ := by
  intro A b xMid
  have hmul (x : Fin 2 → ℝ) (r : Fin 4) : (A *ᵥ x) r = A r 0 * x 0 + A r 1 * x 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBox (x : Fin 2 → ℝ) (hx : x ∈ A.halfspacePolyhedron b) :
      (1 / 4 ≤ x 0 ∧ x 0 ≤ 3 / 4) ∧ (1 / 4 ≤ x 1 ∧ x 1 ≤ 3 / 4) := by
    have h0 : -1 * x 0 + 0 * x 1 ≤ -1 / 4 := (hmul x 0) ▸ hx 0
    have h1 : 1 * x 0 + 0 * x 1 ≤ 3 / 4 := (hmul x 1) ▸ hx 1
    have h2 : 0 * x 0 + -1 * x 1 ≤ -1 / 4 := (hmul x 2) ▸ hx 2
    have h3 : 0 * x 0 + 1 * x 1 ≤ 3 / 4 := (hmul x 3) ▸ hx 3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hUnit : ∀ x ∈ A.halfspacePolyhedron b, IsUnitIntervalVec x := fun x hx i ↦ by
    have h := hBox x hx
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      exact ⟨by linarith, by linarith⟩
  have hProj0 : saProj 0 A b = A.halfspacePolyhedron b := saProj_zero_eq_of_subset hUnit
  have hxMid : xMid ∈ saProj 0 A b := by
    rw [hProj0]; intro r; rw [hmul]; fin_cases r
    · exact show -1 * xMid 0 + 0 * xMid 1 ≤ -1 / 4 by norm_num [xMid]
    · exact show 1 * xMid 0 + 0 * xMid 1 ≤ 3 / 4 by norm_num [xMid]
    · exact show 0 * xMid 0 + -1 * xMid 1 ≤ -1 / 4 by norm_num [xMid]
    · exact show 0 * xMid 0 + 1 * xMid 1 ≤ 3 / 4 by norm_num [xMid]
  have hRel1 : saRelaxation 1 A b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    have hi0 := saIneqEval_nonneg_of_mem_saRelaxation hy 0
      (J₀ := {0}) (J₁ := ∅) (Finset.disjoint_empty_right _) (by simp)
    have hi1 := saIneqEval_nonneg_of_mem_saRelaxation hy 1
      (J₀ := ∅) (J₁ := {0}) (Finset.disjoint_empty_left _) (by simp)
    have hd : Finset.univ \ ({0} ∪ (∅ : Finset (Fin 2))) = {1} := by decide
    have hd' : Finset.univ \ (∅ ∪ ({0} : Finset (Fin 2))) = {1} := by decide
    rw [saIneqEval_def, saFactorEval_singleton_left, (mem_saRelaxation_iff.mp hy).1,
      show insert (0 : Fin 2) ∅ = ({0} : Finset (Fin 2)) from rfl, hd, Finset.sum_empty,
      zero_add, Finset.sum_singleton, show A 0 1 = 0 from rfl, show b 0 = -1 / 4 from rfl,
      zero_mul, sub_zero] at hi0
    rw [saIneqEval_def, saFactorEval_empty_left, hd', Finset.sum_singleton, Finset.sum_singleton,
      saFactorEval_empty_left, show A 1 0 = 1 from rfl, show A 1 1 = 0 from rfl,
      show b 1 = 3 / 4 from rfl, zero_mul, add_zero, one_mul] at hi1
    linarith
  have hProj1 : saProj 1 A b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    rcases mem_saProj_iff.mp hx with ⟨y, hy, _⟩; rw [hRel1] at hy; exact hy
  have hInt : integerHull (A.halfspacePolyhedron b) = ∅ := by
    have hinter : A.halfspacePolyhedron b ∩ intPoints (Fin 2) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxP, hxZ⟩ ↦ by
        have h0 := (hBox x hxP).1
        rcases isBinaryVec_of_unit_intPoints hUnit hxP hxZ 0 with h | h <;> linarith
    rw [integerHull_def, hinter, convexHull_empty]
  exact ⟨hProj0, hxMid, hRel1, hProj1, hInt⟩

end Witnesses

end Optimization
