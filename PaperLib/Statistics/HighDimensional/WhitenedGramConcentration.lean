/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.InverseGramMoment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.Concentration.MatrixChernoff
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Whitened Gram Matrix Concentration

This module establishes whitening identities for the canonical empirical feature Gram matrix
`ProbabilityTheory.sampleFeatureGramMatrix`, operator-norm and trace bounds for the whitened dual
Gram matrix, and non-asymptotic Matrix Chernoff concentration and invertibility probability bounds
under standard Lean axioms.

## Main definitions

* `PaperLib.Statistics.whitenedDesignMatrix`: normalized `(d × n)` design matrix of whitened
  covariates.
* `PaperLib.Statistics.whitenedDualGram`: `(n × n)` dual Gram matrix of whitened covariates.

## Main results

* `PaperLib.Statistics.sampleFeatureGramMatrix_whitened`: conjugation of the whitened empirical
  Gram matrix by `CFC.sqrt S` recovers the unwhitened empirical Gram matrix.
* `PaperLib.Statistics.integral_vecMulVec_whitened_eq_one`: whitened covariates have identity
  second-moment matrix under boundedness and population covariance `S`.
* `PaperLib.Statistics.whitenedDualGram_trace_le`,
  `PaperLib.Statistics.whitenedDualGram_sq_trace_le`,
  `PaperLib.Statistics.whitenedDualGram_l2_opNorm_le`, and
  `PaperLib.Statistics.whitenedDualGram_quad_bound_of_norm_sub_one_le_half`: dual Gram trace,
  operator-norm, and quadratic-form upper bounds when the whitened Gram matrix is within `1 / 2`
  of the identity.
* `PaperLib.Statistics.probReal_norm_whitenedGram_sub_one_gt_le` and
  `PaperLib.Statistics.probReal_sampleFeatureGramMatrix_whitened_isUnit`: Matrix Chernoff tail and
  invertibility bounds for empirical covariance matrices with bounded whitened covariates.

## References

* D. Hsu, S. M. Kakade, and T. Zhang (2012), *Random design analysis of ridge regression*,
  Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR Workshop and
  Conference Proceedings, vol. 23, pp. 9.1–9.24.
* J. A. Tropp (2012), *User-friendly tail bounds for sums of random matrices*, Found. Comput.
  Math. **12**(4), 389–434, doi:10.1007/s10208-011-9099-z.

## Tags

empirical Gram matrix, whitening, matrix Chernoff, high-dimensional statistics, dual Gram
-/

public section

noncomputable section

namespace PaperLib.Statistics

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Whitening and Covariance Identities -/

private lemma isUnit_cfcSqrt_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

private lemma cfcSqrt_isSymm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S).IsSymm :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm

private lemma continuous_whitened_vecMulVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Matrix.vecMulVec ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)) := by
  have hcoord : ∀ k : Fin d,
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) k) := by
    intro k
    simpa [Matrix.mulVec, dotProduct] using
      continuous_finsetSum Finset.univ fun a _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 _ a)
  exact continuous_matrix fun i j ↦ (hcoord i).mul (hcoord j)

/-- Multiplying the whitened covariate `(S^{1/2})⁻¹ v` on the left by `S^{1/2}` recovers `v`. -/
theorem whitenedCovariate_mulVec_sqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    CFC.sqrt S *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ v.ofLp) = v.ofLp := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hS)), Matrix.one_mulVec]

/-- Multiplying `S^{1/2} v` on the left by `(S^{1/2})⁻¹` recovers `v`. -/
theorem inv_sqrt_mulVec_sqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt S)⁻¹ *ᵥ (CFC.sqrt S *ᵥ v.ofLp) = v.ofLp := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hS)), Matrix.one_mulVec]

/-- Conjugating the whitened empirical Gram matrix by `S^{1/2}` yields the original empirical
Gram matrix. -/
theorem sampleFeatureGramMatrix_whitened {n d : ℕ} {Ω : Type*}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (F : Fin n → Ω → (Fin d → ℝ)) (ω : Ω) :
    ProbabilityTheory.sampleFeatureGramMatrix F ω =
      CFC.sqrt S *
        ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ F i u) ω *
        CFC.sqrt S := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := cfcSqrt_isSymm S
  simp only [ProbabilityTheory.sampleFeatureGramMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : CFC.sqrt S *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ F i ω) = F i ω :=
    whitenedCovariate_mulVec_sqrt hS (WithLp.toLp 2 (F i ω))
  rw [Matrix.mul_vecMulVec, hw, Matrix.vecMulVec_mul]
  have hright : Matrix.vecMul ((CFC.sqrt S)⁻¹ *ᵥ F i ω) (CFC.sqrt S) = F i ω := by
    calc Matrix.vecMul ((CFC.sqrt S)⁻¹ *ᵥ F i ω) (CFC.sqrt S)
        = Matrix.vecMul ((CFC.sqrt S)⁻¹ *ᵥ F i ω) (CFC.sqrt S)ᵀ := by rw [hsymm]
      _ = CFC.sqrt S *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ F i ω) := Matrix.vecMul_transpose _ _
      _ = F i ω := hw
  rw [hright]

/-- Almost everywhere boundedness of the whitened covariate norm implies integrability of every
pairwise coordinate product of the covariate vector. -/
theorem integrable_prod_coord_of_ae_norm_whitened_le {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {ρ : ℝ}
    (hW_bdd : ∀ᵐ x ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ ρ)
    (i j : Fin d) :
    Integrable (fun x ↦ x.ofLp i * x.ofLp j) P := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i * x.ofLp j) :=
    (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
    ((∑ k : Fin d, |CFC.sqrt S i k| * ρ) * (∑ k : Fin d, |CFC.sqrt S j k| * ρ)) ?_
  filter_upwards [hW_bdd] with x hx
  have hcoord : ∀ m : Fin d, |x.ofLp m| ≤ ∑ k : Fin d, |CFC.sqrt S m k| * ρ := by
    intro m
    have hm : x.ofLp m = ∑ k : Fin d, CFC.sqrt S m k * ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) k := by
      conv_lhs => rw [← whitenedCovariate_mulVec_sqrt hS x]
      rfl
    rw [hm]
    calc |∑ k : Fin d, CFC.sqrt S m k * ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) k|
        ≤ ∑ k : Fin d, |CFC.sqrt S m k * ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin d, |CFC.sqrt S m k| * |((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) k| :=
          Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : Fin d, |CFC.sqrt S m k| * ρ := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact le_trans
            (PiLp.norm_apply_le (WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)) k) hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (le_trans (abs_nonneg _) (hcoord i))

/-- Under population covariance `S` and bounded whitened covariates, the whitened rank-one outer
product has expectation equal to the identity matrix. -/
theorem integral_vecMulVec_whitened_eq_one {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hS_eq : ∀ i j : Fin d, ∫ x, x.ofLp i * x.ofLp j ∂P = S i j)
    {ρ : ℝ} (hW_bdd : ∀ᵐ x ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ ρ) :
    ∫ x, Matrix.vecMulVec ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) ∂P = 1 := by
  let T : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt S)⁻¹
  let φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ Matrix.vecMulVec (T *ᵥ x.ofLp) (T *ᵥ x.ofLp)
  have hφ_int : Integrable φ P := by
    refine MeasureTheory.Integrable.of_bound
      (continuous_whitened_vecMulVec S).aestronglyMeasurable (ρ ^ 2) ?_
    filter_upwards [hW_bdd] with x hx
    calc ‖φ x‖ ≤ ∑ k : Fin d, (T *ᵥ x.ofLp) k ^ 2 :=
          Matrix.l2_opNorm_vecMulVec_self_le _
      _ = ‖WithLp.toLp 2 (T *ᵥ x.ofLp)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs]
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hT_symm : Tᵀ = T := by
    dsimp [T]
    rw [Matrix.transpose_nonsing_inv, cfcSqrt_isSymm S]
  have hTST : T * S * T = 1 := by
    have hdet : IsUnit (CFC.sqrt S).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hS)
    have hsq : S = CFC.sqrt S * CFC.sqrt S :=
      (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg).symm
    calc T * S * T = T * (CFC.sqrt S * CFC.sqrt S) * T := by conv_lhs => rw [hsq]
      _ = (T * CFC.sqrt S) * (CFC.sqrt S * T) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet]
      _ = 1 := one_mul 1
  ext i j
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun A ↦ by
        change |A i j| ≤ 1 * ‖A‖
        rw [one_mul]
        exact Matrix.norm_apply_le_l2_opNorm A i j
  have hcomm : (∫ x, φ x ∂P) i j = ∫ x, (φ x) i j ∂P := by
    change L (∫ x, φ x ∂P) = ∫ x, L (φ x) ∂P
    exact (ContinuousLinearMap.integral_comp_comm L hφ_int).symm
  rw [hcomm]
  have hint_ij : ∫ x, (φ x) i j ∂P = ∑ a : Fin d, ∑ b : Fin d, T i a * T j b * S a b := by
    have hexpr : ∀ x : EuclideanSpace ℝ (Fin d),
        (φ x) i j = ∑ a : Fin d, ∑ b : Fin d, (T i a * T j b) * (x.ofLp a * x.ofLp b) := by
      intro x
      simp only [φ, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    simp_rw [hexpr]
    rw [MeasureTheory.integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [MeasureTheory.integral_const_mul, hS_eq a b]
      · intro b _
        exact (integrable_prod_coord_of_ae_norm_whitened_le hS hW_bdd a b).const_mul _
    · intro a _
      refine MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦ ?_
      exact (integrable_prod_coord_of_ae_norm_whitened_le hS hW_bdd a b).const_mul _
  rw [hint_ij, ← hTST]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hTa : T j a = T a j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a j) hT_symm
  rw [hTa]
  ring

/-- When the whitened empirical Gram matrix is within `1 / 2` in operator norm of the identity,
the whitened Gram matrix is positive definite with inverse norm at most `2`, and the original
empirical Gram matrix is invertible. -/
theorem isUnit_of_norm_whitened_sub_one_le_half {n d : ℕ} {Ω : Type*} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (F : Fin n → Ω → (Fin d → ℝ)) (ω : Ω)
    (hnorm : ‖ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ F i u) ω - 1‖ ≤ (1 / 2 : ℝ)) :
    (ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ F i u) ω).PosDef ∧
      ‖(ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ F i u) ω)⁻¹‖ ≤ 2 ∧
      IsUnit (ProbabilityTheory.sampleFeatureGramMatrix F ω) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let W := ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ F i u) ω
  have hW := Matrix.PosDef.of_norm_sub_le_half (A := (1 : Matrix (Fin d) (Fin d) ℝ)) (B := W)
    (lam := (1 : ℝ)) zero_lt_one Matrix.isSymm_one
    (ProbabilityTheory.sampleFeatureGramMatrix_isSymm _ _)
    (by simp) (by simpa using hnorm)
  have hW_pos : W.PosDef := hW.1
  have hW_inv : ‖W⁻¹‖ ≤ 2 := by simpa using hW.2.1
  have hS_sqrt_unit : IsUnit (CFC.sqrt S) := isUnit_cfcSqrt_of_posDef hS
  have hGx_unit : IsUnit (ProbabilityTheory.sampleFeatureGramMatrix F ω) := by
    rw [sampleFeatureGramMatrix_whitened hS F ω]
    exact (hS_sqrt_unit.mul hW_pos.isUnit).mul hS_sqrt_unit
  exact ⟨hW_pos, hW_inv, hGx_unit⟩

/-! ### Whitened Design Matrix and Dual Gram Matrix -/

/-- Normalized `(d × n)` design matrix whose `i`-th column is `(1 / n) w_i`. -/
def whitenedDesignMatrix {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun j i ↦ (n : ℝ)⁻¹ * (w i).ofLp j

/-- Entrywise formula for `whitenedDesignMatrix`. -/
@[simp, grind =]
theorem whitenedDesignMatrix_apply {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) (i : Fin n) :
    whitenedDesignMatrix w j i = (n : ℝ)⁻¹ * (w i).ofLp j := by
  simp [whitenedDesignMatrix]

/-- Dual `(n × n)` Gram matrix `(whitenedDesignMatrix w)ᵀ * whitenedDesignMatrix w`. -/
def whitenedDualGram {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  (whitenedDesignMatrix w)ᵀ * whitenedDesignMatrix w

/-- The whitened dual Gram matrix is positive semidefinite. -/
theorem whitenedDualGram_posSemidef {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    (whitenedDualGram w).PosSemidef := by
  unfold whitenedDualGram
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `whitenedDesignMatrix w * (whitenedDesignMatrix w)ᵀ` equals
`(n : ℝ)⁻¹ • ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) ()`. -/
theorem whitenedDesignMatrix_mul_transpose {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    whitenedDesignMatrix w * (whitenedDesignMatrix w)ᵀ =
      (n : ℝ)⁻¹ •
        ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) () := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, whitenedDesignMatrix_apply,
    Matrix.smul_apply, ProbabilityTheory.sampleFeatureGramMatrix_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Action of `whitenedDesignMatrix w` on a sample vector `u : Fin n → ℝ`. -/
theorem whitenedDesignMatrix_mulVec {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n → ℝ) :
    whitenedDesignMatrix w *ᵥ u = (n : ℝ)⁻¹ • ∑ i : Fin n, u i • (w i).ofLp := by
  ext j
  simp only [Matrix.mulVec, dotProduct, whitenedDesignMatrix_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Squared Euclidean norm of `whitenedDesignMatrix w *ᵥ u` as the quadratic form of
`whitenedDualGram w`. -/
theorem norm_toLp_whitenedDesignMatrix_mulVec_sq {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 (whitenedDesignMatrix w *ᵥ u)‖ ^ 2 = u ⬝ᵥ (whitenedDualGram w *ᵥ u) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold whitenedDualGram
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- If `‖A - 1‖ ≤ 1 / 2` in operator norm, then `‖A‖ ≤ 3 / 2`. -/
theorem l2_opNorm_le_three_halves_of_norm_sub_one_le_half {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hnorm : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖A‖ ≤ (3 / 2 : ℝ) := by
  calc ‖A‖ = ‖(A - 1) + 1‖ := by simp
    _ ≤ ‖A - 1‖ + ‖(1 : Matrix d d ℝ)‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) + 1 := add_le_add hnorm Matrix.l2_opNorm_one_le
    _ = (3 / 2 : ℝ) := by norm_num

/-- Trace upper bound for the whitened dual Gram matrix when
`‖ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ 1 / 2`. -/
theorem whitenedDualGram_trace_le {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {w : Fin n → EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ (1 / 2 : ℝ)) :
    (whitenedDualGram w).trace ≤ (3 / 2 : ℝ) * (d : ℝ) / (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let G := ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) ()
  have htr : (whitenedDualGram w).trace = (n : ℝ)⁻¹ * G.trace := by
    unfold whitenedDualGram
    rw [Matrix.trace_mul_comm, whitenedDesignMatrix_mul_transpose, Matrix.trace_smul, smul_eq_mul]
  have hG : ‖G‖ ≤ (3 / 2 : ℝ) := l2_opNorm_le_three_halves_of_norm_sub_one_le_half hnorm
  have htrG : G.trace ≤ (d : ℝ) * (3 / 2 : ℝ) := by
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm G
    rw [Real.norm_eq_abs, Fintype.card_fin] at h1
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hG hd_pos.le))
  rw [htr]
  calc (n : ℝ)⁻¹ * G.trace
      ≤ (n : ℝ)⁻¹ * ((d : ℝ) * (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left htrG (inv_nonneg.mpr hn_pos.le)
    _ = (3 / 2 : ℝ) * (d : ℝ) / (n : ℝ) := by ring

/-- Trace upper bound for the squared whitened dual Gram matrix when
`‖ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ 1 / 2`. -/
theorem whitenedDualGram_sq_trace_le {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {w : Fin n → EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ (1 / 2 : ℝ)) :
    ((whitenedDualGram w) ^ 2).trace ≤ (9 / 4 : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let X := whitenedDesignMatrix w
  let G := ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) ()
  have hXX : X * Xᵀ = (n : ℝ)⁻¹ • G := whitenedDesignMatrix_mul_transpose w
  have hsq : ((whitenedDualGram w) ^ 2).trace =
      ((n : ℝ)⁻¹ ^ 2) * (G * G).trace := by
    rw [pow_two]
    unfold whitenedDualGram
    change ((Xᵀ * X) * (Xᵀ * X)).trace = ((n : ℝ)⁻¹ ^ 2) * (G * G).trace
    calc ((Xᵀ * X) * (Xᵀ * X)).trace
        = (Xᵀ * (X * Xᵀ * X)).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * Xᵀ * X) * Xᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((X * Xᵀ) * (X * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (((n : ℝ)⁻¹ • G) * ((n : ℝ)⁻¹ • G)).trace := by rw [hXX]
      _ = (((n : ℝ)⁻¹ ^ 2) • (G * G)).trace := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_two]
      _ = ((n : ℝ)⁻¹ ^ 2) * (G * G).trace := by
          rw [Matrix.trace_smul, smul_eq_mul]
  have hG : ‖G‖ ≤ (3 / 2 : ℝ) := l2_opNorm_le_three_halves_of_norm_sub_one_le_half hnorm
  have hGG : ‖G * G‖ ≤ (9 / 4 : ℝ) := by
    calc ‖G * G‖ ≤ ‖G‖ * ‖G‖ := norm_mul_le G G
      _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) := mul_le_mul hG hG (norm_nonneg _) (by norm_num)
      _ = (9 / 4 : ℝ) := by norm_num
  have htrGG : (G * G).trace ≤ (d : ℝ) * (9 / 4 : ℝ) := by
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (G * G)
    rw [Real.norm_eq_abs, Fintype.card_fin] at h1
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hGG hd_pos.le))
  rw [hsq]
  calc ((n : ℝ)⁻¹ ^ 2) * (G * G).trace
      ≤ ((n : ℝ)⁻¹ ^ 2) * ((d : ℝ) * (9 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left htrGG (pow_nonneg (inv_nonneg.mpr hn_pos.le) 2)
    _ = (9 / 4 : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2) := by ring

/-- Operator norm bound for `whitenedDualGram w` when
`‖ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ 1 / 2`. -/
theorem whitenedDualGram_l2_opNorm_le {n d : ℕ} (hn : 1 ≤ n)
    {w : Fin n → EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖whitenedDualGram w‖ ≤ (3 / 2 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let X := whitenedDesignMatrix w
  let G := ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) ()
  have h1 : ‖whitenedDualGram w‖ = ‖X‖ * ‖X‖ := by
    unfold whitenedDualGram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.l2_opNorm_conjTranspose_mul_self X
  have h2 : ‖X * Xᵀ‖ = ‖X‖ * ‖X‖ := by
    have hXtt : (Xᵀ).conjTranspose * Xᵀ = X * Xᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    calc ‖X * Xᵀ‖ = ‖(Xᵀ).conjTranspose * Xᵀ‖ := by rw [hXtt]
      _ = ‖Xᵀ‖ * ‖Xᵀ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Xᵀ
      _ = ‖X.conjTranspose‖ * ‖X.conjTranspose‖ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ‖X‖ * ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]
  have hG : ‖G‖ ≤ (3 / 2 : ℝ) := l2_opNorm_le_three_halves_of_norm_sub_one_le_half hnorm
  have hX_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  calc ‖whitenedDualGram w‖ = ‖X‖ * ‖X‖ := h1
    _ = ‖X * Xᵀ‖ := h2.symm
    _ = ‖(n : ℝ)⁻¹ • G‖ := by rw [whitenedDesignMatrix_mul_transpose]
    _ = (n : ℝ)⁻¹ * ‖G‖ := by rw [norm_smul, Real.norm_of_nonneg hX_nonneg]
    _ ≤ (n : ℝ)⁻¹ * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hG hX_nonneg
    _ = (3 / 2 : ℝ) / (n : ℝ) := by ring

/-- Quadratic-form trace/Frobenius/operator-norm bound for the whitened dual Gram matrix when
`‖ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ 1 / 2`. -/
theorem whitenedDualGram_quad_bound_of_norm_sub_one_le_half {n d : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) {w : Fin n → EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i (_ : Unit) ↦ (w i).ofLp) () - 1‖ ≤ (1 / 2 : ℝ))
    {σ t : ℝ} (ht : 0 ≤ t) :
    σ ^ 2 * ((whitenedDualGram w).trace +
      2 * √(((whitenedDualGram w) ^ 2).trace * t) +
      2 * ‖whitenedDualGram w‖ * t) ≤
      (3 / 2 : ℝ) * σ ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htr : (whitenedDualGram w).trace ≤ (3 / 2 : ℝ) * (d : ℝ) / (n : ℝ) :=
    whitenedDualGram_trace_le hd hn hnorm
  have htr2 : ((whitenedDualGram w) ^ 2).trace ≤ (9 / 4 : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2) :=
    whitenedDualGram_sq_trace_le hd hn hnorm
  have hnormK : ‖whitenedDualGram w‖ ≤ (3 / 2 : ℝ) / (n : ℝ) :=
    whitenedDualGram_l2_opNorm_le hn hnorm
  have hsqrt : 2 * √(((whitenedDualGram w) ^ 2).trace * t) ≤
      (3 / 2 : ℝ) * (2 * √((d : ℝ) * t)) / (n : ℝ) := by
    have hmul_le : ((whitenedDualGram w) ^ 2).trace * t ≤
        ((3 / 2 : ℝ) / (n : ℝ)) ^ 2 * ((d : ℝ) * t) := by
      have h1 : ((whitenedDualGram w) ^ 2).trace * t ≤
          ((9 / 4 : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2)) * t :=
        mul_le_mul_of_nonneg_right htr2 ht
      have heq : ((9 / 4 : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2)) * t =
          ((3 / 2 : ℝ) / (n : ℝ)) ^ 2 * ((d : ℝ) * t) := by
        field_simp [hn_pos.ne']; ring
      exact h1.trans_eq heq
    have hle_sq := (Real.sqrt_le_sqrt hmul_le).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    calc 2 * √(((whitenedDualGram w) ^ 2).trace * t)
        ≤ 2 * (((3 / 2 : ℝ) / (n : ℝ)) * √((d : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hle_sq (by norm_num)
      _ = (3 / 2 : ℝ) * (2 * √((d : ℝ) * t)) / (n : ℝ) := by ring
  have hnorm_t : 2 * ‖whitenedDualGram w‖ * t ≤ (3 / 2 : ℝ) * (2 * t) / (n : ℝ) := by
    calc 2 * ‖whitenedDualGram w‖ * t
        = 2 * (‖whitenedDualGram w‖ * t) := by ring
      _ ≤ 2 * (((3 / 2 : ℝ) / (n : ℝ)) * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnormK ht) (by norm_num)
      _ = (3 / 2 : ℝ) * (2 * t) / (n : ℝ) := by ring
  have hinner_le : (whitenedDualGram w).trace +
      2 * √(((whitenedDualGram w) ^ 2).trace * t) +
      2 * ‖whitenedDualGram w‖ * t ≤
      (3 / 2 : ℝ) * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) := by
    have heq_rhs : (3 / 2 : ℝ) * (d : ℝ) / (n : ℝ) +
        (3 / 2 : ℝ) * (2 * √((d : ℝ) * t)) / (n : ℝ) +
        (3 / 2 : ℝ) * (2 * t) / (n : ℝ) =
        (3 / 2 : ℝ) * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) := by
      ring
    linarith [htr, hsqrt, hnorm_t, heq_rhs]
  exact (mul_le_mul_of_nonneg_left hinner_le (sq_nonneg σ)).trans_eq (by ring)

/-! ### Matrix Chernoff Concentration and Invertibility -/

/-- Measurability of the event that the whitened empirical Gram matrix deviates from the identity
by more than `r` in operator norm. -/
@[measurability]
theorem measurableSet_sampleFeatureGramMatrix_sub_one_gt {d n : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    MeasurableSet
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        r < ‖ProbabilityTheory.sampleFeatureGramMatrix
          (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖} := by
  have hcont_gram : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1) := by
    refine continuous_matrix fun j k ↦ ?_
    simp only [Matrix.sub_apply, ProbabilityTheory.sampleFeatureGramMatrix_apply]
    refine (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)).sub
      continuous_const
    have hcoord : ∀ m : Fin d, Continuous
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp) m) := by
      intro m
      simpa [Matrix.mulVec, dotProduct] using
        continuous_finsetSum Finset.univ fun a _ ↦
          continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp (continuous_apply i))
    exact (hcoord j).mul (hcoord k)
  exact measurableSet_lt measurable_const hcont_gram.measurable.norm

/-- Measurability of the whitened dual Gram matrix as a function of the covariates. -/
@[fun_prop]
theorem measurable_whitenedDualGram {d n : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      whitenedDualGram (fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp)) := by
  have hcont_w : ∀ (i : Fin n) (k : Fin d),
      Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp) k := fun i k ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun l _ ↦
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).comp
        (continuous_apply i))
  have hcont : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      whitenedDualGram (fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [whitenedDualGram, Matrix.mul_apply, Matrix.transpose_apply,
      whitenedDesignMatrix_apply]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_const.mul (hcont_w i k)).mul (continuous_const.mul (hcont_w j k))
  exact hcont.measurable

/-- Measurability of the good event where the whitened empirical Gram matrix stays within
operator-norm distance `1 / 2` of the identity. -/
@[measurability]
theorem measurableSet_whitenedGram_sub_one_le_half {d n : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) :
    MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) |
      ‖ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖ ≤ (1 / 2 : ℝ)} := by
  have hcont_w : ∀ (i : Fin n) (k : Fin d),
      Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp) k := fun i k ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun l _ ↦
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).comp
        (continuous_apply i))
  have hcont_mat : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1 := by
    refine continuous_matrix fun j k ↦ ?_
    simp only [Matrix.sub_apply, ProbabilityTheory.sampleFeatureGramMatrix_apply]
    refine (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)).sub
      continuous_const
    exact (hcont_w i j).mul (hcont_w i k)
  exact isClosed_le (continuous_norm.comp hcont_mat) continuous_const |>.measurableSet

/-- Measurability of the event that the empirical feature Gram matrix is invertible. -/
@[measurability]
theorem measurableSet_isUnit_sampleFeatureGramMatrix {d n : ℕ} :
    MeasurableSet
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x)} := by
  have hcont_det : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x).det) := by
    simp_rw [Matrix.det_apply']
    refine continuous_finsetSum Finset.univ fun σ _ ↦ continuous_const.mul ?_
    have hcoord : ∀ (i : Fin n) (m : Fin d),
        Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (x i).ofLp m) :=
      fun i m ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).comp (continuous_apply i)
    refine continuous_finsetProd Finset.univ fun k _ ↦ ?_
    simp only [ProbabilityTheory.sampleFeatureGramMatrix_apply]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    exact (hcoord i (σ k)).mul (hcoord i k)
  have hset : {x : Fin n → EuclideanSpace ℝ (Fin d) |
      IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x)} =
      (fun x ↦ (ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (u i).ofLp) x).det) ⁻¹' {y : ℝ | y ≠ 0} := by
    ext x
    simp [Matrix.isUnit_iff_isUnit_det]
  rw [hset]
  exact (measurableSet_singleton (0 : ℝ)).compl.preimage hcont_det.measurable

/-- Matrix Chernoff deviation bound for the whitened empirical Gram matrix around the identity. -/
theorem probReal_norm_whitenedGram_sub_one_gt_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hS_eq : ∀ i j : Fin d, ∫ x, x.ofLp i * x.ofLp j ∂P = S i j)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hW_bdd : ∀ᵐ x ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ ρ)
    {t : ℝ} (ht : 0 < t) (hn_cond : 40 * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        (1 / 2 : ℝ) < ‖ProbabilityTheory.sampleFeatureGramMatrix
          (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖} ≤
      (1 / 2 : ℝ) * Real.exp (-t) := by
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let f : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ Matrix.vecMulVec ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)
  let X : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ :=
    fun i x ↦ f (x i)
  have hf_meas : Measurable f := (continuous_whitened_vecMulVec S).measurable
  have hX_ind : iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i ↦
    (hf_meas.comp (measurable_pi_apply i)).aemeasurable
  have hX_psd : ∀ i, ∀ᵐ x ∂μ, (X i x).PosSemidef := fun i ↦
    Filter.Eventually.of_forall fun x ↦ Matrix.vecMulVec_self_posSemidef _
  have hX_bdd : ∀ i, ∀ᵐ x ∂μ, ‖X i x‖ ≤ ρ ^ 2 := by
    intro i
    have hqmp :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
    filter_upwards [hqmp.ae hW_bdd] with x hx
    calc ‖X i x‖ ≤ ∑ k : Fin d, ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp) k ^ 2 :=
          Matrix.l2_opNorm_vecMulVec_self_le _
      _ = ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs]
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hX_mean : ∀ i, ∫ x, X i x ∂μ = 1 := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
    have hint : ∫ x, f (Function.eval i x) ∂μ = ∫ y, f y ∂P := by
      rw [← hmp.map_eq, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hf_meas.aestronglyMeasurable]
    simpa [X, f] using hint.trans (integral_vecMulVec_whitened_eq_one hS hS_eq hW_bdd)
  have hcher := Matrix.matrix_chernoff_norm_avg_sub_one_gt (M := n) hn (X := X) hX_ind hX_meas
    hX_psd (K := ρ ^ 2) (sq_pos_of_pos hρ_pos) hX_bdd hX_mean (δ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hset : {x : Fin n → EuclideanSpace ℝ (Fin d) |
      (1 / 2 : ℝ) < ‖ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖} =
      {x | (1 / 2 : ℝ) < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i x - 1‖} := by
    ext x
    simp [X, f, ProbabilityTheory.sampleFeatureGramMatrix_def]
  rw [hset]
  refine hcher.trans ?_
  rw [Fintype.card_fin]
  have hrate : (3 / 28 : ℝ) ≤ Matrix.chernoffUpperRate (1 / 2) := by
    rw [Matrix.chernoffUpperRate_eq_bennettRate]
    have hB := ProbabilityTheory.bernstein_rate_le_bennettRate (u := (1 / 2 : ℝ)) (by norm_num)
    linarith
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hexp_arg : 4 * (d : ℝ) + t ≤ (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2 := by
    have h1 : 4 * ((d : ℝ) + t) ≤ (n : ℝ) * (3 / 28 : ℝ) / ρ ^ 2 := by
      rw [le_div_iff₀ hρ2]
      calc 4 * ((d : ℝ) + t) * ρ ^ 2
          ≤ (30 / 7 : ℝ) * ((d : ℝ) + t) * ρ ^ 2 := by nlinarith
        _ = (40 * ρ ^ 2 * ((d : ℝ) + t)) * (3 / 28 : ℝ) := by ring
        _ ≤ (n : ℝ) * (3 / 28 : ℝ) := mul_le_mul_of_nonneg_right hn_cond (by norm_num)
    have h2 :
        (n : ℝ) * (3 / 28 : ℝ) / ρ ^ 2 ≤ (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n)) hρ2.le
    linarith
  have hexp_le : Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2) ≤
      Real.exp (-4 * (d : ℝ)) * Real.exp (-t) := by
    have hneg : (-(n : ℝ)) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2 ≤ -4 * (d : ℝ) + (-t) := by
      have hdiv : (-(n : ℝ)) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2 =
          -((n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2) := by ring
      linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_add (-4 * (d : ℝ)) (-t))
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_exp : (d : ℝ) * Real.exp (-4 * (d : ℝ)) ≤ Real.exp (-3) := by
    have hadd : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    calc (d : ℝ) * Real.exp (-4 * (d : ℝ))
        ≤ Real.exp (d : ℝ) * Real.exp (-4 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
      _ = Real.exp (-3 * (d : ℝ)) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
  have hexp3 : 4 ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
    have hval : (∑ i ∈ Finset.range 5, (3 : ℝ) ^ i / i.factorial) = 131 / 8 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hval] at hsum
    linarith
  have hcoeff : 2 * (d : ℝ) * Real.exp (-4 * (d : ℝ)) ≤ (1 / 2 : ℝ) := by
    have hexp_neg3 : Real.exp (-3) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      exact ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hexp3).trans_eq (by norm_num)
    nlinarith
  calc 2 * (d : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / ρ ^ 2)
      ≤ 2 * (d : ℝ) * (Real.exp (-4 * (d : ℝ)) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 * (d : ℝ) * Real.exp (-4 * (d : ℝ))) * Real.exp (-t) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le

/-- High-probability invertibility of the empirical feature Gram matrix under bounded whitened
covariates. -/
theorem probReal_sampleFeatureGramMatrix_whitened_isUnit {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hS_eq : ∀ i j : Fin d, ∫ x, x.ofLp i * x.ofLp j ∂P = S i j)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hW_bdd : ∀ᵐ x ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ ρ)
    {t : ℝ} (ht : 0 < t) (hn_cond : 40 * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ)) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x)} := by
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x)}
  let B : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | (1 / 2 : ℝ) < ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖}
  have hsub : Eᶜ ⊆ B := by
    intro x hx
    change ¬ IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x) at hx
    change (1 / 2 : ℝ) < _
    by_contra! hle
    exact hx (by
      have hunit := isUnit_of_norm_whitened_sub_one_le_half (Ω := Fin n → EuclideanSpace ℝ (Fin d))
        hd hS (fun i u ↦ (u i).ofLp) x (by simpa only using hle)
      exact hunit.2.2)
  have hcompl : μ.real Eᶜ = 1 - μ.real E := by
    rw [MeasureTheory.measureReal_compl measurableSet_isUnit_sampleFeatureGramMatrix,
      MeasureTheory.probReal_univ]
  have hB_le : μ.real B ≤ (1 / 2 : ℝ) * Real.exp (-t) :=
    probReal_norm_whitenedGram_sub_one_gt_le hd hn P S hS hS_eq hρ_pos hW_bdd ht hn_cond
  have hEc_le : μ.real Eᶜ ≤ (1 / 2 : ℝ) * Real.exp (-t) :=
    (MeasureTheory.measureReal_mono hsub).trans hB_le
  have hhalf_le : (1 / 2 : ℝ) * Real.exp (-t) ≤ Real.exp (-t) := by
    linarith [Real.exp_pos (-t)]
  linarith

/-! ### Boundary Cases and Non-Vacuity Examples -/

/-- The whitened dual Gram matrix vanishes identically on zero covariates. -/
theorem whitenedDualGram_eq_zero_of_zero {n d : ℕ} :
    whitenedDualGram (fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  ext i j
  simp [whitenedDualGram, Matrix.mul_apply]

-- Non-vacuity witness for `probReal_sampleFeatureGramMatrix_whitened_isUnit` in dimension
-- `d = 2` with non-identity `S = diagonal ![4, 9]`, non-Dirac uniform 4-point distribution
-- supported on `(±2, ±3)`, `ρ = 2`, `t = 1`, and `n = 480`.
example :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧ S ≠ 1 ∧ (∀ z : EuclideanSpace ℝ (Fin 2), P ≠ Measure.dirac z) ∧
      (∀ i j : Fin 2, ∫ x, x.ofLp i * x.ofLp j ∂P = S i j) ∧
      (∀ᵐ x ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ (2 : ℝ)) ∧
      (40 * (2 : ℝ) ^ 2 * ((2 : ℝ) + 1) ≤ (480 : ℝ)) ∧
      1 - Real.exp (-1) ≤
        (Measure.pi fun _ : Fin 480 ↦ P).real
          {x : Fin 480 → EuclideanSpace ℝ (Fin 2) |
            IsUnit (ProbabilityTheory.sampleFeatureGramMatrix
              (fun i u ↦ (u i).ofLp) x)} := by
  let v : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    WithLp.toLp 2 ![if b.1 then (2 : ℝ) else -2, if b.2 then (3 : ℝ) else -3]
  have hv_meas : Measurable v := Measurable.of_discrete
  let μ₀ : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]⟩
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map v
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hv_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_ne : S ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [S] at h00
  have hP_nonDirac : ∀ z : EuclideanSpace ℝ (Fin 2), P ≠ Measure.dirac z := by
    intro z hP_eq
    let s : Set (EuclideanSpace ℝ (Fin 2)) := {v (true, true)}
    let t : Set (EuclideanSpace ℝ (Fin 2)) := {v (false, true)}
    have hst : s ≠ t := fun h ↦ by
      have hin : v (true, true) ∈ t := h ▸ rfl
      simp only [t, Set.mem_singleton_iff] at hin
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hin
      norm_num [v] at h0
    have hs_pos : P s ≠ 0 := by
      have hs_m : MeasurableSet s := measurableSet_singleton _
      rw [Measure.map_apply hv_meas hs_m]
      have hsub : {(true, true)} ⊆ v ⁻¹' s := fun p hp ↦ by
        rw [Set.mem_singleton_iff] at hp
        simp [s, hp]
      have hpos : (0 : ℝ≥0∞) < μ₀ {(true, true)} := by
        simp [μ₀]
      exact (hpos.trans_le (measure_mono hsub)).ne'
    have ht_pos : P t ≠ 0 := by
      have ht_m : MeasurableSet t := measurableSet_singleton _
      rw [Measure.map_apply hv_meas ht_m]
      have hsub : {(false, true)} ⊆ v ⁻¹' t := fun p hp ↦ by
        rw [Set.mem_singleton_iff] at hp
        simp [t, hp]
      have hpos : (0 : ℝ≥0∞) < μ₀ {(false, true)} := by
        simp [μ₀]
      exact (hpos.trans_le (measure_mono hsub)).ne'
    have hdisj : Disjoint s t := by
      rw [Set.disjoint_singleton]
      intro heq
      apply hst
      simp [s, t, heq]
    have hs_dir : (Measure.dirac z) s ≠ 0 := hP_eq ▸ hs_pos
    have ht_dir : (Measure.dirac z) t ≠ 0 := hP_eq ▸ ht_pos
    have hzs : z ∈ s := by
      by_contra h
      exact hs_dir (by simp [s, h])
    have hzt : z ∈ t := by
      by_contra h
      exact ht_dir (by simp [t, h])
    exact hdisj.ne_of_mem hzs hzt rfl
  have hS_sqrt : CFC.sqrt S = Matrix.diagonal ![2, 3] := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    have hM_nonneg : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M :=
      Matrix.nonneg_iff_posSemidef.mpr
        (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num)
    have hM_sq : M ^ 2 = S := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, S, pow_two, Matrix.mul_apply] <;> norm_num
    rw [← hM_sq]
    exact CFC.sqrt_sq M hM_nonneg
  have hS_inv : (CFC.sqrt S)⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 3] := by
    rw [hS_sqrt]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hμ₀_pt : ∀ p : Bool × Bool, μ₀.real {p} = 1 / 4 := fun p ↦ by
    simp [μ₀, measureReal_def]
  have hS_eq : ∀ i j : Fin 2, ∫ x, x.ofLp i * x.ofLp j ∂P = S i j := by
    intro i j
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i * x.ofLp j :=
      ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).measurable
    rw [integral_map hv_meas.aemeasurable hm.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp_rw [hμ₀_pt, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
    fin_cases i <;> fin_cases j <;> simp [v, S] <;> norm_num
  have hW_bdd : ∀ᵐ x ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ (2 : ℝ) := by
    have hm_set : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) |
        ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ (2 : ℝ)} := by
      refine isClosed_le (continuous_norm.comp ?_) continuous_const |>.measurableSet
      refine (PiLp.continuous_toLp 2 _).comp ?_
      refine continuous_pi fun k ↦ ?_
      simpa [Matrix.mulVec, dotProduct] using
        continuous_finsetSum (Finset.univ : Finset (Fin 2)) fun a _ ↦
          continuous_const.mul (PiLp.continuous_apply 2 _ a)
    rw [ae_map_iff hv_meas.aemeasurable hm_set]
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      hS_inv]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec_diagonal, v]
    cases p.1 <;> cases p.2 <;> norm_num
  have hcond : 40 * (2 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 1) ≤ ((480 : ℕ) : ℝ) := by norm_num
  have hprob := probReal_sampleFeatureGramMatrix_whitened_isUnit (d := 2) (n := 480)
    (by omega) (by omega) P S hS hS_eq (by norm_num) hW_bdd zero_lt_one hcond
  exact ⟨P, hP, S, hS, hS_ne, hP_nonDirac, hS_eq, hW_bdd, hcond, hprob⟩

end PaperLib.Statistics

end

end
