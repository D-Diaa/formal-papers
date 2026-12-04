/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Pearson Multinomial Chi-Squared Distribution and Stratified Block Independence

Multinomial covariance matrices, Pearson's chi-squared quadratic form, support cardinality, exact
$\chi^2_{k - 1}$ distributional law under centered multinomial Gaussian limits, and block-diagonal
independence and degrees-of-freedom additivity across independent strata. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Statistics.multinomialCov`: multinomial covariance matrix
  $\Sigma(p)_{s, t} = \mathbf{1}_{s = t} p_s - p_s p_t$.
* `Statistics.pearsonQuadraticForm`: Pearson chi-squared quadratic form
  $Q_p(x) = \sum_t x_t^2 / p_t$ on `EuclideanSpace ℝ T`.
* `Statistics.multinomialSupportCard`: strictly positive cell support cardinality
  $|\{t : p_t > 0\}|$.
* `Statistics.blockMultinomialCov`: block-diagonal multinomial covariance matrix across
  independent strata `B`.

## Main results

* `Statistics.isSymm_multinomialCov`, `Statistics.posSemidef_multinomialCov`,
  `Statistics.one_le_multinomialSupportCard`: symmetry, positive semidefiniteness on the
  probability simplex, and positive support lower bound $1 \le |\{t : p_t > 0\}|$.
* `Statistics.pearsonQuadraticForm_zero`, `Statistics.pearsonQuadraticForm_nonneg`,
  `Statistics.continuous_pearsonQuadraticForm`: basic regularity and nonnegativity of $Q_p$.
* `Statistics.isSymm_blockMultinomialCov`, `Statistics.posSemidef_blockMultinomialCov`: symmetry
  and positive semidefiniteness of the stratified block-diagonal multinomial covariance matrix.
* `Statistics.map_pearsonQuadraticForm_multivariateGaussian`,
  `Statistics.hasLaw_pearsonQuadraticForm_multivariateGaussian`: Pearson's theorem identifying the
  law of `pearsonQuadraticForm p (Z ω)` with `chiSquaredMeasure (multinomialSupportCard p - 1)`
  for `Z ~ multivariateGaussian 0 (multinomialCov p)`.
* `Statistics.iIndepFun_pearsonQuadraticForm_blockDiag`,
  `Statistics.hasLaw_block_pearsonQuadraticForm_blockDiag`,
  `Statistics.hasLaw_sum_pearsonQuadraticForm_blockDiag`: mutual independence, marginal chi-squared
  laws, and summed chi-squared law with $\sum_b |\mathrm{supp}(p_b)| - |B|$ degrees of freedom
  across stratified blocks.

## References

* K. Pearson, *X. On the criterion that a given system of deviations from the probable in the case
  of a correlated system of variables is such that it can be reasonably supposed to have arisen
  from random sampling*, Philos. Mag. (5) **50** (1900), 157–175,
  `doi:10.1080/14786440009463897`.
* A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley, 2002,
  `doi:10.1002/0471249688`.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005,
  `doi:10.1007/0-387-27605-x`.

## Tags

statistics, goodness of fit, Pearson chi-squared, multinomial covariance, stratified blocks
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Finset Matrix RealInnerProductSpace

namespace Statistics

/-! ### Multinomial Covariance, Pearson Quadratic Form, and Support Cardinality -/

section MultinomialDefinitions

/-- Multinomial covariance matrix $\Sigma(p)_{s, t} = \mathbf{1}_{s = t} p_s - p_s p_t$ for
cell probabilities `p : T → ℝ`. -/
@[expose] def multinomialCov {T : Type*} [DecidableEq T] (p : T → ℝ) : Matrix T T ℝ :=
  Matrix.of fun s t ↦ if s = t then p s - p s * p t else -(p s * p t)

/-- Unfolding lemma for `Statistics.multinomialCov`. -/
lemma multinomialCov_def {T : Type*} [DecidableEq T] (p : T → ℝ) :
    multinomialCov p = Matrix.of fun s t ↦ if s = t then p s - p s * p t else -(p s * p t) :=
  rfl

/-- Entrywise evaluation of `Statistics.multinomialCov`. -/
@[simp, grind =]
lemma multinomialCov_apply {T : Type*} [DecidableEq T] (p : T → ℝ) (s t : T) :
    multinomialCov p s t = if s = t then p s - p s * p t else -(p s * p t) :=
  rfl

/-- Symmetry of `Statistics.multinomialCov`. -/
theorem isSymm_multinomialCov {T : Type*} [DecidableEq T] (p : T → ℝ) :
    (multinomialCov p).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply, multinomialCov_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h, Ne.symm h, mul_comm]

/-- Positive semidefiniteness of `Statistics.multinomialCov` on the probability simplex:
$x^{\top} \Sigma(p) x = \sum_t p_t (x_t - \sum_s p_s x_s)^2 \ge 0$. -/
theorem posSemidef_multinomialCov {T : Type*} [Fintype T] [DecidableEq T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    (multinomialCov p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_multinomialCov p) fun x ↦ ?_
  let μ : ℝ := ∑ s : T, p s * x s
  have hquad : star x ⬝ᵥ ((multinomialCov p) *ᵥ x) = ∑ t : T, p t * (x t - μ) ^ 2 := by
    -- Step 1: Expand `xᵀ Σ(p) x = ∑ t, p t * x t ^ 2 - μ ^ 2`.
    have hlhs : star x ⬝ᵥ ((multinomialCov p) *ᵥ x) = ∑ t : T, p t * x t ^ 2 - μ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, multinomialCov_apply]
      have hrow (s : T) :
          (∑ t : T, (if s = t then p s - p s * p t else -(p s * p t)) * x t) =
            p s * x s - p s * μ := by
        have hentry (t : T) :
            (if s = t then p s - p s * p t else -(p s * p t)) * x t =
              (if s = t then p s * x t else 0) - p s * (p t * x t) := by
          split_ifs <;> ring
        simp_rw [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rfl
      simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
      have hsq : (∑ s : T, x s * (p s * μ)) = μ ^ 2 := by
        have hterm (s : T) : x s * (p s * μ) = (p s * x s) * μ := by ring
        simp_rw [hterm, ← Finset.sum_mul]
        exact (sq μ).symm
      rw [hsq]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    -- Step 2: Expand the centered variance sum using `∑ t, p t = 1`.
    have hrhs : ∑ t : T, p t * (x t - μ) ^ 2 = ∑ t : T, p t * x t ^ 2 - μ ^ 2 := by
      have hexp (t : T) :
          p t * (x t - μ) ^ 2 = p t * x t ^ 2 - 2 * μ * (p t * x t) + μ ^ 2 * p t := by
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
      change ∑ t : T, p t * x t ^ 2 - 2 * μ * μ + μ ^ 2 * 1 = ∑ t : T, p t * x t ^ 2 - μ ^ 2
      ring
    rw [hlhs, hrhs]
  rw [hquad]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp_nonneg t) (sq_nonneg _)

/-- Pearson's chi-squared quadratic form $Q_p(x) = \sum_{t \in T} x_t^2 / p_t$ on
`EuclideanSpace ℝ T`. -/
@[expose] def pearsonQuadraticForm {T : Type*} [Fintype T] (p : T → ℝ) (x : EuclideanSpace ℝ T) :
    ℝ :=
  ∑ t : T, (x t) ^ 2 / p t

/-- Unfolding lemma for `Statistics.pearsonQuadraticForm`. -/
lemma pearsonQuadraticForm_def {T : Type*} [Fintype T] (p : T → ℝ) (x : EuclideanSpace ℝ T) :
    pearsonQuadraticForm p x = ∑ t : T, (x t) ^ 2 / p t :=
  rfl

/-- Vanishing of `Statistics.pearsonQuadraticForm` at the origin. -/
@[simp, grind =]
lemma pearsonQuadraticForm_zero {T : Type*} [Fintype T] (p : T → ℝ) :
    pearsonQuadraticForm p 0 = 0 := by
  simp [pearsonQuadraticForm_def]

/-- Nonnegativity of `Statistics.pearsonQuadraticForm` for nonnegative cell probabilities. -/
lemma pearsonQuadraticForm_nonneg {T : Type*} [Fintype T] {p : T → ℝ}
    (hp : ∀ t, 0 ≤ p t) (x : EuclideanSpace ℝ T) :
    0 ≤ pearsonQuadraticForm p x :=
  Finset.sum_nonneg fun t _ ↦ div_nonneg (sq_nonneg _) (hp t)

/-- Continuity of `Statistics.pearsonQuadraticForm` on `EuclideanSpace ℝ T`. -/
@[fun_prop]
theorem continuous_pearsonQuadraticForm {T : Type*} [Fintype T] (p : T → ℝ) :
    Continuous (pearsonQuadraticForm p) := by
  unfold pearsonQuadraticForm
  fun_prop

/-- Number of strictly positive cells $|\{t \in T : 0 < p_t\}|$. -/
@[expose] noncomputable def multinomialSupportCard {T : Type*} [Fintype T] (p : T → ℝ) : ℕ := by
  classical exact #{t : T | 0 < p t}

/-- Unfolding lemma for `Statistics.multinomialSupportCard`. -/
lemma multinomialSupportCard_def {T : Type*} [Fintype T] (p : T → ℝ) :
    multinomialSupportCard p = by classical exact #{t : T | 0 < p t} :=
  rfl

private lemma exists_pos_of_nonneg_of_sum_eq_one {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    ∃ t : T, 0 < p t := by
  by_contra hno
  push Not at hno
  have hzero : ∀ t, p t = 0 := fun t ↦ le_antisymm (hno t) (hp_nonneg t)
  simp [hzero] at hp_sum

/-- Any probability distribution on a finite type has at least one positive cell. -/
theorem one_le_multinomialSupportCard {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    1 ≤ multinomialSupportCard p := by
  classical
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_nonneg_of_sum_eq_one hp_nonneg hp_sum
  rw [multinomialSupportCard_def]
  exact Nat.succ_le_of_lt
    (Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩)

/-- Block-diagonal multinomial covariance matrix across strata `b : B`. -/
@[expose] def blockMultinomialCov {B T : Type*} [DecidableEq B] [DecidableEq T]
    (p : B → T → ℝ) : Matrix (B × T) (B × T) ℝ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then multinomialCov (p x.1) x.2 y.2 else 0

/-- Unfolding lemma for `Statistics.blockMultinomialCov`. -/
lemma blockMultinomialCov_def {B T : Type*} [DecidableEq B] [DecidableEq T]
    (p : B → T → ℝ) :
    blockMultinomialCov p =
      Matrix.of fun x y ↦ if x.1 = y.1 then multinomialCov (p x.1) x.2 y.2 else 0 :=
  rfl

/-- Entrywise evaluation of `Statistics.blockMultinomialCov`. -/
@[simp, grind =]
lemma blockMultinomialCov_apply {B T : Type*} [DecidableEq B] [DecidableEq T]
    (p : B → T → ℝ) (x y : B × T) :
    blockMultinomialCov p x y =
      if x.1 = y.1 then multinomialCov (p x.1) x.2 y.2 else 0 :=
  rfl

/-- Symmetry of `Statistics.blockMultinomialCov`. -/
theorem isSymm_blockMultinomialCov {B T : Type*} [DecidableEq B] [DecidableEq T]
    (p : B → T → ℝ) :
    (blockMultinomialCov p).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, blockMultinomialCov_apply, blockMultinomialCov_apply]
  by_cases h : x.1 = y.1
  · rw [ite_eq_left h.symm, ite_eq_left h]
    have hsym := congrFun (congrFun (isSymm_multinomialCov (p y.1)) x.2) y.2
    simpa only [Matrix.transpose_apply, h] using hsym
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Positive semidefiniteness of `Statistics.blockMultinomialCov` when each stratum lies on the
probability simplex. -/
theorem posSemidef_blockMultinomialCov {B T : Type*} [Finite B] [DecidableEq B] [Fintype T]
    [DecidableEq T] {p : B → T → ℝ}
    (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1) :
    (blockMultinomialCov p).PosSemidef := by
  let _instFB : Fintype B := Fintype.ofFinite B
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_blockMultinomialCov p) fun z ↦ ?_
  have hsum : star z ⬝ᵥ ((blockMultinomialCov p) *ᵥ z) =
      ∑ b : B, star (fun t ↦ z (b, t)) ⬝ᵥ
        ((multinomialCov (p b)) *ᵥ (fun t ↦ z (b, t))) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hrow (s : T) :
        (∑ b' : B, ∑ t : T, blockMultinomialCov p (b, s) (b', t) * z (b', t)) =
          ∑ t : T, multinomialCov (p b) s t * z (b, t) := by
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · simp
      · intro b' _ hbb'
        simp [Ne.symm hbb']
    simp_rw [hrow]
  rw [hsum]
  exact Finset.sum_nonneg fun b _ ↦
    (posSemidef_multinomialCov (hp_nonneg b) (hp_sum b)).dotProduct_mulVec_nonneg _

end MultinomialDefinitions

/-! ### Orthogonal Factorization of Multinomial Covariance -/

section OrthogonalFactorization

private abbrev PosCell {T : Type*} (p : T → ℝ) : Type _ :=
  {t : T // 0 < p t}

private lemma card_posCell_eq {T : Type*} [Fintype T] (p : T → ℝ) :
    Fintype.card (PosCell p) = multinomialSupportCard p := by
  classical
  rw [multinomialSupportCard_def, ← Fintype.card_subtype]

private lemma sum_posCell_eq_sum_dite {T : Type*} [Fintype T] (p : T → ℝ)
    (g : ∀ t : T, 0 < p t → ℝ) :
    (∑ s : PosCell p, g s.1 s.2) = ∑ t : T, if ht : 0 < p t then g t ht else 0 := by
  classical
  have hsub : (∑ s : PosCell p, g s.1 s.2) =
      ∑ t ∈ Finset.univ.filter (fun t : T ↦ 0 < p t),
        if ht : 0 < p t then g t ht else 0 := by
    refine Finset.sum_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, s.2⟩
    · intro s₁ _ s₂ _ h
      exact Subtype.ext h
    · intro t ht
      exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
    · intro s _
      exact (dite_eq_left s.2).symm
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : T ↦ 0 < p t)]
  have hzero : (∑ t ∈ Finset.univ.filter (fun t : T ↦ ¬ (0 < p t)),
      if ht : 0 < p t then g t ht else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    exact dite_eq_right (Finset.mem_filter.mp ht).2
  rw [hzero, add_zero]

private lemma sum_posCell_mul_eq_sum {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (f : T → ℝ) :
    (∑ s : PosCell p, p s.1 * f s.1) = ∑ t : T, p t * f t := by
  rw [sum_posCell_eq_sum_dite p (fun t _ ↦ p t * f t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : 0 < p t
  · rw [dite_eq_left ht]
  · have hpt : p t = 0 := le_antisymm (not_lt.mp ht) (hp_nonneg t)
    rw [dite_eq_right ht, hpt, zero_mul]

private noncomputable def unitSqrtVec {T : Type*} (p : T → ℝ) :
    EuclideanSpace ℝ (PosCell p) :=
  WithLp.toLp 2 fun t ↦ √(p t.1)

private lemma norm_unitSqrtVec {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    ‖unitSqrtVec p‖ = 1 := by
  have hsq : ‖unitSqrtVec p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm (t : PosCell p) : (unitSqrtVec p t) ^ 2 = p t.1 * 1 := by
      simp [unitSqrtVec, Real.sq_sqrt (hp_nonneg t.1)]
    simp_rw [hterm]
    rw [sum_posCell_mul_eq_sum hp_nonneg (fun _ ↦ 1)]
    simpa using hp_sum
  nlinarith [norm_nonneg (unitSqrtVec p)]

private lemma finrank_orth_unitSqrtVec {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    Module.finrank ℝ (Submodule.span ℝ {unitSqrtVec p})ᗮ = multinomialSupportCard p - 1 := by
  classical
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {unitSqrtVec p})
  have hu_ne : unitSqrtVec p ≠ 0 := by
    intro h0
    have hn := norm_unitSqrtVec hp_nonneg hp_sum
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hspan : Module.finrank ℝ (Submodule.span ℝ {unitSqrtVec p}) = 1 :=
    finrank_span_singleton hu_ne
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (PosCell p)) = multinomialSupportCard p := by
    rw [finrank_euclideanSpace, card_posCell_eq]
  omega

private noncomputable def orthSubmoduleBasis {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    OrthonormalBasis (Fin (multinomialSupportCard p - 1)) ℝ
      (Submodule.span ℝ {unitSqrtVec p})ᗮ :=
  (stdOrthonormalBasis ℝ (Submodule.span ℝ {unitSqrtVec p})ᗮ).reindex
    (finCongr (finrank_orth_unitSqrtVec hp_nonneg hp_sum))

private noncomputable def pearsonFactorMatrix {T : Type*} [DecidableEq T] (p : T → ℝ) :
    Matrix T (PosCell p) ℝ :=
  Matrix.of fun t s ↦ √(p s.1) * ((if t = s.1 then 1 else 0) - p t)

private noncomputable def orthFactorMatrix {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    Matrix (Fin (multinomialSupportCard p - 1)) (PosCell p) ℝ :=
  Matrix.of fun j s ↦ ((orthSubmoduleBasis hp_nonneg hp_sum j :
    EuclideanSpace ℝ (PosCell p)) s)

private lemma pearsonFactorMatrix_mul_transpose {T : Type*} [Fintype T] [DecidableEq T]
    {p : T → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    pearsonFactorMatrix p * (pearsonFactorMatrix p)ᵀ = multinomialCov p := by
  ext t₁ t₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pearsonFactorMatrix, Matrix.of_apply,
    multinomialCov_apply]
  have hterm (s : PosCell p) :
      (√(p s.1) * ((if t₁ = s.1 then 1 else 0) - p t₁)) *
        (√(p s.1) * ((if t₂ = s.1 then 1 else 0) - p t₂)) =
        p s.1 * (((if t₁ = s.1 then 1 else 0) - p t₁) *
          ((if t₂ = s.1 then 1 else 0) - p t₂)) := by
    have hsq : √(p s.1) * √(p s.1) = p s.1 := Real.mul_self_sqrt (hp_nonneg s.1)
    calc
      (√(p s.1) * ((if t₁ = s.1 then 1 else 0) - p t₁)) *
          (√(p s.1) * ((if t₂ = s.1 then 1 else 0) - p t₂))
          = (√(p s.1) * √(p s.1)) *
              (((if t₁ = s.1 then 1 else 0) - p t₁) *
                ((if t₂ = s.1 then 1 else 0) - p t₂)) := by ring
      _ = p s.1 * (((if t₁ = s.1 then 1 else 0) - p t₁) *
            ((if t₂ = s.1 then 1 else 0) - p t₂)) := by rw [hsq]
  simp_rw [hterm]
  rw [sum_posCell_mul_eq_sum hp_nonneg
    (fun t ↦ ((if t₁ = t then 1 else 0) - p t₁) * ((if t₂ = t then 1 else 0) - p t₂))]
  have hexp (t : T) :
      p t * (((if t₁ = t then 1 else 0) - p t₁) * ((if t₂ = t then 1 else 0) - p t₂)) =
        (if t₁ = t then (if t₂ = t then p t else 0) else 0) -
          p t₁ * (if t₂ = t then p t else 0) -
          p t₂ * (if t₁ = t then p t else 0) +
          (p t₁ * p t₂) * p t := by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : t₁ = t₂
  · subst h; simp
  · simp [h, Ne.symm h]; ring

private lemma orthFactorMatrix_mul_transpose {T : Type*} [Fintype T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    orthFactorMatrix hp_nonneg hp_sum * (orthFactorMatrix hp_nonneg hp_sum)ᵀ = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orthFactorMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hinner : (∑ s : PosCell p,
      ((orthSubmoduleBasis hp_nonneg hp_sum j₁ : EuclideanSpace ℝ (PosCell p)) s) *
        ((orthSubmoduleBasis hp_nonneg hp_sum j₂ : EuclideanSpace ℝ (PosCell p)) s)) =
      ⟪orthSubmoduleBasis hp_nonneg hp_sum j₁, orthSubmoduleBasis hp_nonneg hp_sum j₂⟫ := by
    rw [Submodule.coe_inner]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  exact orthonormal_iff_ite.mp (orthSubmoduleBasis hp_nonneg hp_sum).orthonormal j₁ j₂

private lemma pearsonQuadraticForm_pearsonFactorMatrix_eq_norm_sq {T : Type*} [Fintype T]
    [DecidableEq T] {p : T → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1)
    (w : EuclideanSpace ℝ (PosCell p)) :
    pearsonQuadraticForm p ((pearsonFactorMatrix p).toEuclideanLin w) =
      ‖(orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w‖ ^ 2 := by
  classical
  let u := unitSqrtVec p
  let b := orthSubmoduleBasis hp_nonneg hp_sum
  have hu_norm : ‖u‖ = 1 := norm_unitSqrtVec hp_nonneg hp_sum
  -- Step 1: Identify each coordinate of `L w` with `√(p t)` times the orthogonal projection of `w`.
  have hlin_L (t : T) :
      ((pearsonFactorMatrix p).toEuclideanLin w) t =
        (if ht : 0 < p t then √(p t) * (w - ⟪u, w⟫ • u) ⟨t, ht⟩ else 0) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, pearsonFactorMatrix,
      Matrix.of_apply]
    have hsplit : (∑ s : PosCell p, √(p s.1) * ((if t = s.1 then 1 else 0) - p t) * w s) =
        (∑ s : PosCell p, if t = s.1 then √(p s.1) * w s else 0) -
          p t * ∑ s : PosCell p, √(p s.1) * w s := by
      have hterm (s : PosCell p) :
          √(p s.1) * ((if t = s.1 then 1 else 0) - p t) * w s =
            (if t = s.1 then √(p s.1) * w s else 0) - p t * (√(p s.1) * w s) := by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hinner_uw : (∑ s : PosCell p, √(p s.1) * w s) = ⟪u, w⟫ := by
      simp only [u, unitSqrtVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        mul_comm]
    rw [hsplit, hinner_uw]
    by_cases ht : 0 < p t
    · rw [dite_eq_left ht]
      let s₀ : PosCell p := ⟨t, ht⟩
      have hsingle : (∑ s : PosCell p, if t = s.1 then √(p s.1) * w s else 0) =
          √(p t) * w s₀ := by
        rw [Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ s₀)]
        · simp [s₀]
        · intro s _ hne
          have hne' : t ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [hne']
      rw [hsingle]
      have hpt : p t = √(p t) * √(p t) := (Real.mul_self_sqrt (hp_nonneg t)).symm
      calc
        √(p t) * w s₀ - p t * ⟪u, w⟫
            = √(p t) * w s₀ - (√(p t) * √(p t)) * ⟪u, w⟫ := by nth_rw 2 [hpt]
        _ = √(p t) * (w s₀ - ⟪u, w⟫ * √(p t)) := by ring
        _ = √(p t) * (w - ⟪u, w⟫ • u) s₀ := rfl
    · rw [dite_eq_right ht]
      have hpt : p t = 0 := le_antisymm (not_lt.mp ht) (hp_nonneg t)
      have hzero : (∑ s : PosCell p, if t = s.1 then √(p s.1) * w s else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : t ≠ s.1 := fun h ↦ ht (h ▸ s.2)
        simp [hne]
      rw [hzero, hpt, zero_mul, sub_zero]
  -- Step 2: Cancel `p t` on positive cells to obtain `Q_p(L w) = ‖w - ⟪u, w⟫ • u‖ ^ 2`.
  have hQ_eq : pearsonQuadraticForm p ((pearsonFactorMatrix p).toEuclideanLin w) =
      ‖w - ⟪u, w⟫ • u‖ ^ 2 := by
    rw [pearsonQuadraticForm_def, EuclideanSpace.real_norm_sq_eq]
    have hterm (t : T) :
        (((pearsonFactorMatrix p).toEuclideanLin w) t) ^ 2 / p t =
          if ht : 0 < p t then ((w - ⟪u, w⟫ • u) ⟨t, ht⟩) ^ 2 else 0 := by
      rw [hlin_L t]
      by_cases ht : 0 < p t
      · rw [dite_eq_left ht, dite_eq_left ht, mul_pow, Real.sq_sqrt (hp_nonneg t),
          mul_div_cancel_left₀ _ ht.ne']
      · rw [dite_eq_right ht, dite_eq_right ht, zero_pow two_ne_zero, zero_div]
    simp_rw [hterm]
    exact (sum_posCell_eq_sum_dite p (fun t ht ↦ ((w - ⟪u, w⟫ • u) ⟨t, ht⟩) ^ 2)).symm
  -- Step 3: Apply Parseval's identity in the orthonormal basis `b` of `(span {u})ᗮ`.
  have hproj_val :
      ((Submodule.span ℝ {u})ᗮ.orthogonalProjectionOnto w : EuclideanSpace ℝ (PosCell p)) =
        w - ⟪u, w⟫ • u := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hu_norm w]
  have hnorm_proj : ‖w - ⟪u, w⟫ • u‖ ^ 2 =
      ∑ j : Fin (multinomialSupportCard p - 1),
        ⟪(b j : EuclideanSpace ℝ (PosCell p)), w⟫ ^ 2 := by
    calc
      ‖w - ⟪u, w⟫ • u‖ ^ 2
          = ‖((Submodule.span ℝ {u})ᗮ.orthogonalProjectionOnto w :
              EuclideanSpace ℝ (PosCell p))‖ ^ 2 := by rw [hproj_val]
      _ = ‖(Submodule.span ℝ {u})ᗮ.orthogonalProjectionOnto w‖ ^ 2 := by
        rw [Submodule.norm_coe]
      _ = ∑ j : Fin (multinomialSupportCard p - 1),
            ⟪b j, (Submodule.span ℝ {u})ᗮ.orthogonalProjectionOnto w⟫ ^ 2 :=
        (b.sum_sq_inner_right ((Submodule.span ℝ {u})ᗮ.orthogonalProjectionOnto w)).symm
      _ = ∑ j : Fin (multinomialSupportCard p - 1),
            ⟪(b j : EuclideanSpace ℝ (PosCell p)), w⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hU_norm : ‖(orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w‖ ^ 2 =
      ∑ j : Fin (multinomialSupportCard p - 1),
        ⟪(b j : EuclideanSpace ℝ (PosCell p)), w⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, orthFactorMatrix, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, b, mul_comm]
  rw [hQ_eq, hnorm_proj, hU_norm]

private lemma map_toEuclideanLin_standardGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (fun w ↦ A.toEuclideanLin w) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one A 0
  simpa only [map_zero, add_zero, Matrix.mul_one] using h

end OrthogonalFactorization

/-! ### Single-Sample Pearson Chi-Squared Law -/

section SingleSampleChiSquared

/-- Pushforward of `multivariateGaussian 0 (multinomialCov p)` under `pearsonQuadraticForm p`
is `chiSquaredMeasure (multinomialSupportCard p - 1)`. -/
theorem map_pearsonQuadraticForm_multivariateGaussian
    {T : Type*} [Fintype T] [DecidableEq T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1) :
    (multivariateGaussian 0 (multinomialCov p)).map (pearsonQuadraticForm p) =
      chiSquaredMeasure ((multinomialSupportCard p - 1 : ℕ) : ℝ) := by
  classical
  let μW : Measure (EuclideanSpace ℝ (PosCell p)) := multivariateGaussian 0 1
  have hL_meas : Measurable (fun w ↦ (pearsonFactorMatrix p).toEuclideanLin w) :=
    (pearsonFactorMatrix p).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hU_meas : Measurable (fun w ↦ (orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w) :=
    (orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hnorm_meas :
      Measurable (fun z : EuclideanSpace ℝ (Fin (multinomialSupportCard p - 1)) ↦ ‖z‖ ^ 2) := by
    fun_prop
  have hL_map : μW.map (fun w ↦ (pearsonFactorMatrix p).toEuclideanLin w) =
      multivariateGaussian 0 (multinomialCov p) := by
    rw [map_toEuclideanLin_standardGaussian, pearsonFactorMatrix_mul_transpose hp_nonneg hp_sum]
  have hU_map : μW.map (fun w ↦ (orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin (multinomialSupportCard p - 1))) 1 := by
    rw [map_toEuclideanLin_standardGaussian, orthFactorMatrix_mul_transpose hp_nonneg hp_sum]
  calc
    (multivariateGaussian 0 (multinomialCov p)).map (pearsonQuadraticForm p)
        = (μW.map (fun w ↦ (pearsonFactorMatrix p).toEuclideanLin w)).map
            (pearsonQuadraticForm p) := by rw [hL_map]
    _ = μW.map (fun w ↦ pearsonQuadraticForm p ((pearsonFactorMatrix p).toEuclideanLin w)) :=
        Measure.map_map (continuous_pearsonQuadraticForm p).measurable hL_meas
    _ = μW.map (fun w ↦ ‖(orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w‖ ^ 2) := by
        refine congrArg (μW.map ·) ?_
        funext w
        exact pearsonQuadraticForm_pearsonFactorMatrix_eq_norm_sq hp_nonneg hp_sum w
    _ = (μW.map (fun w ↦ (orthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w)).map
          (fun z ↦ ‖z‖ ^ 2) :=
        (Measure.map_map hnorm_meas hU_meas).symm
    _ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (multinomialSupportCard p - 1))) 1).map
          (fun z ↦ ‖z‖ ^ 2) := by rw [hU_map]
    _ = chiSquaredMeasure ((multinomialSupportCard p - 1 : ℕ) : ℝ) := by
        rw [TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral]
        simp

/-- **Pearson's multinomial chi-squared theorem**: if `Z` has centered Gaussian law with
multinomial covariance `multinomialCov p`, then `pearsonQuadraticForm p (Z ω)` has law
`chiSquaredMeasure (multinomialSupportCard p - 1)`. -/
theorem hasLaw_pearsonQuadraticForm_multivariateGaussian
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype T] [DecidableEq T] {p : T → ℝ}
    (hp_nonneg : ∀ t, 0 ≤ p t) (hp_sum : ∑ t, p t = 1)
    {Z : Ω → EuclideanSpace ℝ T}
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p)) P) :
    HasLaw (fun ω ↦ pearsonQuadraticForm p (Z ω))
      (chiSquaredMeasure ((multinomialSupportCard p - 1 : ℕ) : ℝ)) P :=
  (HasLaw.mk (continuous_pearsonQuadraticForm p).measurable.aemeasurable
    (map_pearsonQuadraticForm_multivariateGaussian hp_nonneg hp_sum)).fun_comp hZ

end SingleSampleChiSquared

/-! ### Stratified Block-Diagonal Independence and Additivity -/

section StratifiedBlockDiag

private abbrev BlockPosCell {B T : Type*} (p : B → T → ℝ) : Type _ :=
  Σ b : B, PosCell (p b)

private abbrev BlockOrthIdx {B T : Type*} [Fintype T] (p : B → T → ℝ) : Type _ :=
  Σ b : B, Fin (multinomialSupportCard (p b) - 1)

private noncomputable def blockPearsonFactorMatrix {B T : Type*} [DecidableEq B] [DecidableEq T]
    (p : B → T → ℝ) : Matrix (B × T) (BlockPosCell p) ℝ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then pearsonFactorMatrix (p y.1) x.2 y.2 else 0

private noncomputable def blockOrthFactorMatrix {B T : Type*} [DecidableEq B] [Fintype T]
    {p : B → T → ℝ} (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1) :
    Matrix (BlockOrthIdx p) (BlockPosCell p) ℝ :=
  Matrix.of fun x y ↦
    if h : x.1 = y.1 then orthFactorMatrix (hp_nonneg y.1) (hp_sum y.1) (h ▸ x.2) y.2 else 0

private lemma blockPearsonFactorMatrix_mul_transpose
    {B T : Type*} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {p : B → T → ℝ} (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1) :
    blockPearsonFactorMatrix p * (blockPearsonFactorMatrix p)ᵀ = blockMultinomialCov p := by
  classical
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockPearsonFactorMatrix, Matrix.of_apply,
    blockMultinomialCov_apply]
  rw [Fintype.sum_sigma]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ b₁)]
    · simp only [↓reduceIte]
      have hsingle := congrFun (congrFun
        (pearsonFactorMatrix_mul_transpose (hp_nonneg b₁) (hp_sum b₁)) t₁) t₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hsingle
    · intro b _ hne
      simp [Ne.symm hne]
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : b₁ = b
    · have h2 : b₂ ≠ b := fun h ↦ hb (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

private lemma blockOrthFactorMatrix_mul_transpose
    {B T : Type*} [Fintype B] [DecidableEq B] [Fintype T]
    {p : B → T → ℝ} (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1) :
    blockOrthFactorMatrix hp_nonneg hp_sum * (blockOrthFactorMatrix hp_nonneg hp_sum)ᵀ = 1 := by
  classical
  ext ⟨b₁, j₁⟩ ⟨b₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockOrthFactorMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Fintype.sum_sigma]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ b₁)]
    · simp only [↓reduceDIte]
      have hsingle := congrFun (congrFun
        (orthFactorMatrix_mul_transpose (hp_nonneg b₁) (hp_sum b₁)) j₁) j₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hsingle
    · intro b _ hne
      simp [Ne.symm hne]
  · have hne_pair : (⟨b₁, j₁⟩ : BlockOrthIdx p) ≠ ⟨b₂, j₂⟩ := fun h ↦ hb (Sigma.mk.inj h).1
    rw [ite_eq_right hne_pair]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : b₁ = b
    · have h2 : b₂ ≠ b := fun h ↦ hb (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

private lemma block_pearsonQuadraticForm_eq_sum_sq
    {B T : Type*} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {p : B → T → ℝ} (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1)
    (w : EuclideanSpace ℝ (BlockPosCell p)) (b : B) :
    pearsonQuadraticForm (p b)
        (WithLp.toLp 2 fun t ↦ ((blockPearsonFactorMatrix p).toEuclideanLin w) (b, t)) =
      ∑ j : Fin (multinomialSupportCard (p b) - 1),
        (((blockOrthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w) ⟨b, j⟩) ^ 2 := by
  classical
  let w_b : EuclideanSpace ℝ (PosCell (p b)) := WithLp.toLp 2 fun s ↦ w ⟨b, s⟩
  have hL_block :
      (WithLp.toLp 2 fun t ↦ ((blockPearsonFactorMatrix p).toEuclideanLin w) (b, t)) =
        (pearsonFactorMatrix (p b)).toEuclideanLin w_b := by
    ext t
    simp only [WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      blockPearsonFactorMatrix, Matrix.of_apply, w_b]
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · simp
    · intro b' _ hne
      simp [Ne.symm hne]
  have hU_block (j : Fin (multinomialSupportCard (p b) - 1)) :
      ((blockOrthFactorMatrix hp_nonneg hp_sum).toEuclideanLin w) ⟨b, j⟩ =
        ((orthFactorMatrix (hp_nonneg b) (hp_sum b)).toEuclideanLin w_b) j := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockOrthFactorMatrix,
      Matrix.of_apply, w_b, WithLp.ofLp_toLp]
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · simp
    · intro b' _ hne
      simp [Ne.symm hne]
  rw [hL_block, pearsonQuadraticForm_pearsonFactorMatrix_eq_norm_sq (hp_nonneg b) (hp_sum b) w_b,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hU_block j]

private lemma iIndepFun_comp_iff_of_map_eq {Ω₁ Ω₂ E B : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {g₁ : Ω₁ → E} (hg₁ : AEMeasurable g₁ P₁)
    {g₂ : Ω₂ → E} (hg₂ : AEMeasurable g₂ P₂)
    (hmap : P₁.map g₁ = P₂.map g₂)
    {f : B → E → ℝ} (hf : ∀ b, Measurable (f b)) :
    iIndepFun (fun b ω₁ ↦ f b (g₁ ω₁)) P₁ ↔ iIndepFun (fun b ω₂ ↦ f b (g₂ ω₂)) P₂ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul, iIndepFun_iff_measure_inter_preimage_eq_mul]
  refine forall_congr' fun S ↦ forall_congr' fun sets ↦ forall_congr' fun hsets ↦ ?_
  have hA : MeasurableSet (⋂ b ∈ S, f b ⁻¹' sets b) :=
    Finset.measurableSet_biInter S fun b hb ↦ hf b (hsets b hb)
  have hinter₁ : (⋂ b ∈ S, (fun ω₁ ↦ f b (g₁ ω₁)) ⁻¹' sets b) =
      g₁ ⁻¹' (⋂ b ∈ S, f b ⁻¹' sets b) := by
    ext ω₁; simp
  have hinter₂ : (⋂ b ∈ S, (fun ω₂ ↦ f b (g₂ ω₂)) ⁻¹' sets b) =
      g₂ ⁻¹' (⋂ b ∈ S, f b ⁻¹' sets b) := by
    ext ω₂; simp
  rw [hinter₁, hinter₂, ← Measure.map_apply_of_aemeasurable hg₁ hA,
    ← Measure.map_apply_of_aemeasurable hg₂ hA, hmap]
  have hterm (b : B) (hb : b ∈ S) :
      P₁ ((fun ω₁ ↦ f b (g₁ ω₁)) ⁻¹' sets b) = P₂ ((fun ω₂ ↦ f b (g₂ ω₂)) ⁻¹' sets b) := by
    change P₁ (g₁ ⁻¹' (f b ⁻¹' sets b)) = P₂ (g₂ ⁻¹' (f b ⁻¹' sets b))
    rw [← Measure.map_apply_of_aemeasurable hg₁ (hf b (hsets b hb)),
      ← Measure.map_apply_of_aemeasurable hg₂ (hf b (hsets b hb)), hmap]
  rw [Finset.prod_congr rfl hterm]

private lemma pi_pi_map_uncurry_eq {B : Type*} [Fintype B] (K : B → Type*)
    [∀ b, Fintype (K b)] :
    (Measure.pi fun b : B ↦ Measure.pi fun _ : K b ↦ gaussianReal 0 1).map
        (Sigma.uncurry : (∀ b : B, K b → ℝ) → (Σ b : B, K b) → ℝ) =
      Measure.pi fun _ : Σ b : B, K b ↦ gaussianReal 0 1 := by
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  have hpre : (Sigma.uncurry : (∀ b : B, K b → ℝ) → (Σ b : B, K b) → ℝ) ⁻¹'
      (Set.univ.pi t) = Set.univ.pi fun b : B ↦ Set.univ.pi fun j : K b ↦ t ⟨b, j⟩ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Sigma.forall]
    rfl
  rw [Measure.map_apply (by fun_prop) (.univ_pi ht), hpre, Measure.pi_pi]
  have hprod_b (b : B) :
      (Measure.pi fun _ : K b ↦ gaussianReal 0 1) (Set.univ.pi fun j : K b ↦ t ⟨b, j⟩) =
        ∏ j : K b, gaussianReal 0 1 (t ⟨b, j⟩) :=
    Measure.pi_pi (fun _ : K b ↦ gaussianReal 0 1) (fun j : K b ↦ t ⟨b, j⟩)
  simp_rw [hprod_b]
  exact (Fintype.prod_sigma (fun p : Σ b : B, K b ↦ gaussianReal 0 1 (t p))).symm

private def blockSliceCLM (B T : Type*) [Fintype B] [Fintype T] (b : B) :
    EuclideanSpace ℝ (B × T) →L[ℝ] EuclideanSpace ℝ T :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun t ↦ x (b, t)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- **Mutual independence across stratified multinomial blocks**: if `Z` has centered Gaussian law
with block-diagonal multinomial covariance `blockMultinomialCov p`, then the blockwise Pearson
chi-squared statistics `b ↦ pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ Z ω (b, t))` are
mutually independent under `P`. -/
theorem iIndepFun_pearsonQuadraticForm_blockDiag
    {Ω B T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] {p : B → T → ℝ}
    (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1)
    {Z : Ω → EuclideanSpace ℝ (B × T)}
    (hZ : HasLaw Z (multivariateGaussian 0 (blockMultinomialCov p)) P) :
    iIndepFun (fun b ω ↦ pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ Z ω (b, t))) P := by
  classical
  let K : B → Type _ := fun b ↦ Fin (multinomialSupportCard (p b) - 1)
  let μI : Measure (EuclideanSpace ℝ (BlockPosCell p)) := multivariateGaussian 0 1
  let L_blk := blockPearsonFactorMatrix p
  let U_blk := blockOrthFactorMatrix hp_nonneg hp_sum
  let Q : B → EuclideanSpace ℝ (B × T) → ℝ :=
    fun b x ↦ pearsonQuadraticForm (p b) (blockSliceCLM B T b x)
  -- Step 1: Establish measurability and Gaussian pushforward laws for `L_blk` and `U_blk`.
  have hQ_meas (b : B) : Measurable (Q b) :=
    ((continuous_pearsonQuadraticForm (p b)).comp (blockSliceCLM B T b).continuous).measurable
  have hL_meas : Measurable (fun w ↦ L_blk.toEuclideanLin w) :=
    L_blk.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hU_meas : Measurable (fun w ↦ U_blk.toEuclideanLin w) :=
    U_blk.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hL_map : μI.map (fun w ↦ L_blk.toEuclideanLin w) =
      multivariateGaussian 0 (blockMultinomialCov p) := by
    rw [map_toEuclideanLin_standardGaussian,
      blockPearsonFactorMatrix_mul_transpose hp_nonneg hp_sum]
  have hU_map : μI.map (fun w ↦ U_blk.toEuclideanLin w) =
      multivariateGaussian (0 : EuclideanSpace ℝ (BlockOrthIdx p)) 1 := by
    rw [map_toEuclideanLin_standardGaussian, blockOrthFactorMatrix_mul_transpose hp_nonneg hp_sum]
  -- Step 2: Obtain block independence under the product standard Gaussian measure `μ₀`.
  let μ₀ : Measure (∀ b : B, K b → ℝ) :=
    Measure.pi fun b : B ↦ Measure.pi fun _ : K b ↦ gaussianReal 0 1
  let φ : (∀ b : B, K b → ℝ) → EuclideanSpace ℝ (BlockOrthIdx p) :=
    fun y ↦ WithLp.toLp 2 (Sigma.uncurry y)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_map : μ₀.map φ = multivariateGaussian (0 : EuclideanSpace ℝ (BlockOrthIdx p)) 1 := by
    have hzero :
        (fun i : BlockOrthIdx p ↦
          gaussianReal ((0 : EuclideanSpace ℝ (BlockOrthIdx p)) i) 1) =
          fun _ ↦ gaussianReal 0 1 := by
      ext i; simp
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi, hzero, ← pi_pi_map_uncurry_eq K,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let S_J : B → EuclideanSpace ℝ (BlockOrthIdx p) → ℝ :=
    fun b z ↦ ∑ j : K b, (z ⟨b, j⟩) ^ 2
  have hS_J_meas (b : B) : Measurable (S_J b) := by fun_prop
  have hindep_μ₀ : iIndepFun (fun b y ↦ S_J b (φ y)) μ₀ := by
    have hpi : iIndepFun (fun (b : B) (y : ∀ b : B, K b → ℝ) ↦ ∑ j : K b, (y b j) ^ 2) μ₀ :=
      iIndepFun_pi fun b ↦ (by fun_prop : Measurable fun v : K b → ℝ ↦ ∑ j, v j ^ 2).aemeasurable
    change iIndepFun (fun (b : B) (y : ∀ b : B, K b → ℝ) ↦ ∑ j : K b, y b j ^ 2) μ₀
    exact hpi
  -- Step 3: Transport independence from `μ₀` through `U_blk` and `L_blk` to `Z` under `P`.
  have hindep_U : iIndepFun (fun b w ↦ S_J b (U_blk.toEuclideanLin w)) μI :=
    (iIndepFun_comp_iff_of_map_eq hφ_meas.aemeasurable hU_meas.aemeasurable
      (hφ_map.trans hU_map.symm) hS_J_meas).mp hindep_μ₀
  have hbridge : (fun (b : B) (w : EuclideanSpace ℝ (BlockPosCell p)) ↦
      Q b (L_blk.toEuclideanLin w)) =
      fun b w ↦ S_J b (U_blk.toEuclideanLin w) := by
    ext b w
    exact block_pearsonQuadraticForm_eq_sum_sq hp_nonneg hp_sum w b
  have hindep_L : iIndepFun (fun b w ↦ Q b (L_blk.toEuclideanLin w)) μI := by
    rw [hbridge]
    exact hindep_U
  exact (iIndepFun_comp_iff_of_map_eq hL_meas.aemeasurable hZ.aemeasurable
    (hL_map.trans hZ.map_eq.symm) hQ_meas).mp hindep_L

/-- **Marginal chi-squared law per stratum**: under
`Z ~ multivariateGaussian 0 (blockMultinomialCov p)`, each stratum `b : B` has marginal Pearson
statistic `pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ Z ω (b, t))` distributed as
`chiSquaredMeasure (multinomialSupportCard (p b) - 1)`. -/
theorem hasLaw_block_pearsonQuadraticForm_blockDiag
    {Ω B T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] {p : B → T → ℝ}
    (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1)
    {Z : Ω → EuclideanSpace ℝ (B × T)}
    (hZ : HasLaw Z (multivariateGaussian 0 (blockMultinomialCov p)) P) (b : B) :
    HasLaw (fun ω ↦ pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ Z ω (b, t)))
      (chiSquaredMeasure ((multinomialSupportCard (p b) - 1 : ℕ) : ℝ)) P := by
  have hS : (blockMultinomialCov p).PosSemidef :=
    posSemidef_blockMultinomialCov hp_nonneg hp_sum
  have hsub : (blockMultinomialCov p).submatrix (fun t : T ↦ (b, t)) (fun t : T ↦ (b, t)) =
      multinomialCov (p b) := by
    ext s t
    simp
  have hzero : (WithLp.toLp 2 fun _ : T ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ T) := by
    ext t; rfl
  have hmap_slice : (multivariateGaussian 0 (blockMultinomialCov p)).map
      (fun x : EuclideanSpace ℝ (B × T) ↦ blockSliceCLM B T b x) =
      multivariateGaussian 0 (multinomialCov (p b)) := by
    have h := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (B × T)) hS (fun t : T ↦ (b, t))
    simpa [blockSliceCLM, hzero, hsub] using h
  have hZ_b : HasLaw (fun ω ↦ blockSliceCLM B T b (Z ω))
      (multivariateGaussian 0 (multinomialCov (p b))) P :=
    (HasLaw.mk (blockSliceCLM B T b).continuous.measurable.aemeasurable hmap_slice).fun_comp hZ
  exact hasLaw_pearsonQuadraticForm_multivariateGaussian (hp_nonneg b) (hp_sum b) hZ_b

/-- **Stratified Pearson chi-squared additivity**: under
`Z ~ multivariateGaussian 0 (blockMultinomialCov p)`, the sum of blockwise Pearson statistics across
`b : B` has law `chiSquaredMeasure ((∑ b, multinomialSupportCard (p b)) - Fintype.card B)`. -/
theorem hasLaw_sum_pearsonQuadraticForm_blockDiag
    {Ω B T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] {p : B → T → ℝ}
    (hp_nonneg : ∀ b t, 0 ≤ p b t) (hp_sum : ∀ b, ∑ t, p b t = 1)
    {Z : Ω → EuclideanSpace ℝ (B × T)}
    (hZ : HasLaw Z (multivariateGaussian 0 (blockMultinomialCov p)) P) :
    HasLaw
      (fun ω ↦ ∑ b : B, pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ Z ω (b, t)))
      (chiSquaredMeasure
        (((∑ b : B, multinomialSupportCard (p b)) - Fintype.card B : ℕ) : ℝ))
      P := by
  have hindep := iIndepFun_pearsonQuadraticForm_blockDiag hp_nonneg hp_sum hZ
  have hblock (b : B) := hasLaw_block_pearsonQuadraticForm_blockDiag hp_nonneg hp_sum hZ b
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hblock
  have hdeg : (∑ b : B, ((multinomialSupportCard (p b) - 1 : ℕ) : ℝ)) =
      (((∑ b : B, multinomialSupportCard (p b)) - Fintype.card B : ℕ) : ℝ) := by
    have hle : ∀ b ∈ (Finset.univ : Finset B), 1 ≤ multinomialSupportCard (p b) :=
      fun b _ ↦ one_le_multinomialSupportCard (hp_nonneg b) (hp_sum b)
    have hnat_add : (∑ b : B, (multinomialSupportCard (p b) - 1)) + Fintype.card B =
        ∑ b : B, multinomialSupportCard (p b) := by
      calc
        (∑ b : B, (multinomialSupportCard (p b) - 1)) + Fintype.card B
            = (∑ b : B, (multinomialSupportCard (p b) - 1)) + ∑ _b : B, 1 := by
          simp
        _ = ∑ b : B, ((multinomialSupportCard (p b) - 1) + 1) := by
          rw [← Finset.sum_add_distrib]
        _ = ∑ b : B, multinomialSupportCard (p b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact Nat.sub_add_cancel (hle b (Finset.mem_univ b))
    have hnat : (∑ b : B, (multinomialSupportCard (p b) - 1)) =
        (∑ b : B, multinomialSupportCard (p b)) - Fintype.card B :=
      Nat.eq_sub_of_add_eq hnat_add
    exact_mod_cast hnat
  rwa [hdeg] at hsum_law

end StratifiedBlockDiag

/-! ### Active Non-Vacuity Witness on `Fin 2 × Fin 3` -/

section NonVacuityWitness

/-- Active non-vacuity witness on `B = Fin 2` and `T = Fin 3`: stratum `0` has full support
`(1/2, 1/3, 1/6)` (`3` positive cells, `2` degrees of freedom) and stratum `1` has partial support
`(1/4, 3/4, 0)` (`2` positive cells, `1` degree of freedom). Under
`P = multivariateGaussian 0 (blockMultinomialCov p)`, the two blockwise Pearson statistics are
independent with laws `chiSquaredMeasure 2` and `chiSquaredMeasure 1`, and their sum has law
`chiSquaredMeasure 3`. -/
theorem exists_nontrivial_pearsonChiSquared_witness :
    ∃ (p : Fin 2 → Fin 3 → ℝ),
      (∀ b t, 0 ≤ p b t) ∧
      (∀ b, ∑ t, p b t = 1) ∧
      multinomialSupportCard (p 0) = 3 ∧
      multinomialSupportCard (p 1) = 2 ∧
      (blockMultinomialCov p).PosSemidef ∧
      let P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3)) :=
        multivariateGaussian 0 (blockMultinomialCov p)
      IsProbabilityMeasure P ∧
      iIndepFun (fun b (z : EuclideanSpace ℝ (Fin 2 × Fin 3)) ↦
        pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ z (b, t))) P ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦
        pearsonQuadraticForm (p 0) (WithLp.toLp 2 fun t ↦ z (0, t)))
        (chiSquaredMeasure 2) P ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦
        pearsonQuadraticForm (p 1) (WithLp.toLp 2 fun t ↦ z (1, t)))
        (chiSquaredMeasure 1) P ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦
        ∑ b : Fin 2, pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ z (b, t)))
        (chiSquaredMeasure 3) P := by
  classical
  let p : Fin 2 → Fin 3 → ℝ := ![
    ![1 / 2, 1 / 3, 1 / 6],
    ![1 / 4, 3 / 4, 0]
  ]
  have hp_nonneg : ∀ b t, 0 ≤ p b t := by
    intro b t
    fin_cases b <;> fin_cases t <;> norm_num [p]
  have hp_sum : ∀ b, ∑ t, p b t = 1 := by
    intro b
    fin_cases b <;> simp [Fin.sum_univ_three, p] <;> norm_num
  have hsupp0 : multinomialSupportCard (p 0) = 3 := by
    rw [multinomialSupportCard_def]
    have hfilt : (Finset.univ.filter fun t : Fin 3 ↦ 0 < p 0 t) = Finset.univ := by
      ext t
      fin_cases t <;> simp [p]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hsupp1 : multinomialSupportCard (p 1) = 2 := by
    rw [multinomialSupportCard_def]
    have hfilt : (Finset.univ.filter fun t : Fin 3 ↦ 0 < p 1 t) = {0, 1} := by
      ext t
      fin_cases t <;> simp [p]
    rw [hfilt]
    decide
  have hS : (blockMultinomialCov p).PosSemidef :=
    posSemidef_blockMultinomialCov hp_nonneg hp_sum
  let P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3)) :=
    multivariateGaussian 0 (blockMultinomialCov p)
  have hprob : IsProbabilityMeasure P := inferInstance
  have hindep := iIndepFun_pearsonQuadraticForm_blockDiag hp_nonneg hp_sum
    (HasLaw.id (μ := P))
  have hlaw0 : HasLaw (fun z : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦
      pearsonQuadraticForm (p 0) (WithLp.toLp 2 fun t ↦ z (0, t)))
      (chiSquaredMeasure 2) P := by
    have h := hasLaw_block_pearsonQuadraticForm_blockDiag hp_nonneg hp_sum
      (HasLaw.id (μ := P)) 0
    have hdeg0 : ((multinomialSupportCard (p 0) - 1 : ℕ) : ℝ) = 2 := by
      rw [hsupp0]; norm_num
    rwa [hdeg0] at h
  have hlaw1 : HasLaw (fun z : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦
      pearsonQuadraticForm (p 1) (WithLp.toLp 2 fun t ↦ z (1, t)))
      (chiSquaredMeasure 1) P := by
    have h := hasLaw_block_pearsonQuadraticForm_blockDiag hp_nonneg hp_sum
      (HasLaw.id (μ := P)) 1
    have hdeg1 : ((multinomialSupportCard (p 1) - 1 : ℕ) : ℝ) = 1 := by
      rw [hsupp1]; norm_num
    rwa [hdeg1] at h
  have hlaw_sum : HasLaw (fun z : EuclideanSpace ℝ (Fin 2 × Fin 3) ↦
      ∑ b : Fin 2, pearsonQuadraticForm (p b) (WithLp.toLp 2 fun t ↦ z (b, t)))
      (chiSquaredMeasure 3) P := by
    have h := hasLaw_sum_pearsonQuadraticForm_blockDiag hp_nonneg hp_sum
      (HasLaw.id (μ := P))
    have hdeg_sum :
        (((∑ b : Fin 2, multinomialSupportCard (p b)) - Fintype.card (Fin 2) : ℕ) : ℝ) = 3 := by
      rw [Fin.sum_univ_two, hsupp0, hsupp1, Fintype.card_fin]
      norm_num
    rwa [hdeg_sum] at h
  exact ⟨p, hp_nonneg, hp_sum, hsupp0, hsupp1, hS, hprob, hindep, hlaw0, hlaw1, hlaw_sum⟩

end NonVacuityWitness

end Statistics
