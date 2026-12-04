module

public import PaperLib.Optimization.Robust.AdaptiveRobust.Defs
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.GaussianTail.SzarekWerner

/-!
# Probabilistic Guarantees, Almost-Sure Counterparts, and Asymptotic Regularization

Probabilistic chance-constraint counterparts, sub-Gaussian Hoeffding tail guarantees, almost-sure
support counterparts, and high-confidence asymptotic regularization for affinely adjustable robust
linear optimization over finite decision and perturbation index types `n` and `p`:

1. **Exact Gaussian chance-constraint counterpart and ellipsoidal equivalence**: quadratic-form
   identification of `‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q.ofLp)‖`, exact standard-Gaussian quantile
   characterization of `1 - ε ≤ (multivariateGaussian μ S).real {u | a ⬝ᵥ x(u) ≤ b + d ⬝ᵥ u}`,
   equivalence with `IsAffineConstraintFeasible (ellipsoidUncertaintySet μ S z_{1-ε})` for
   `S.PosDef` and `ε ∈ (0, 1 / 2]`, emptiness of the quantile ellipsoid for `ε ∈ (1 / 2, 1)`, and
   an explicit `Fin 2` counterexample at `ε = 3 / 4`.
2. **Hoeffding sub-Gaussian tail bounds**: sub-Gaussian moment-generating bound with parameter
   `‖WithLp.toLp 2 v‖ ^ 2` for inner products against independent mean-zero `[-1, 1]`-valued
   coordinates, exponential tail guarantees `1 - exp (-ρ ^ 2 / 2)` and `1 - ε` for ball-box and
   Euclidean-ball counterparts, and `1 - exp (-Γ ^ 2 / (2 * card p))` and `1 - ε` guarantees for
   unit-box symmetric budget counterparts.
3. **Almost-sure satisfaction under bounded and semi-bounded supports**: almost-everywhere and
   probability-one constraint satisfaction under `IsAffineConstraintFeasible` on an almost-sure
   support set `S`, as well as under primal-dual certificates for bounded boxes, upper-bounded
   boxes, and lower-bounded boxes.
4. **Norm-bound regularization, Chernoff quantile comparison, and asymptotic static collapse**:
   norm-bound reformulation of the `ℓ_2`-ball counterpart, positivity and strict Chernoff upper
   bound `0 < z_{1-ε} < √(2 * log (1 / ε))` on `(0, 1 / 2)`, positivity, comparison, continuity,
   strict decrease, and zero endpoint limits of `gaussianAdaptivityBound` and
   `distFreeAdaptivityBound` on `(1 / 2, 1)`, asymptotic sensitivity matching `Vᵀ *ᵥ a = d` as
   `ρ(ε) → +∞`, spanning-normal characterization of `V = 0`, and static collapse `z ≥ 0 ∧ V = 0`
   under asymptotically regularized robust non-negativity.

## Main declarations

- **Gaussian chance constraints and ellipsoidal equivalence**:
  `PaperLib.Optimization.norm_cfc_sqrt_mulVec_eq_sqrt_inner`,
  `PaperLib.Optimization.measureReal_affineConstraint_multivariateGaussian_ge_iff`,
  `PaperLib.Optimization.measureReal_affineConstraint_multivariateGaussian_iff_ellipsoid`,
  `PaperLib.Optimization.ellipsoidUncertaintySet_quantile_eq_empty_of_gt_half`,
  `PaperLib.Optimization.fin2_gaussian_ellipsoid_counterexample_gt_half`.
- **Hoeffding sub-Gaussian tail guarantees**:
  `PaperLib.Optimization.hasSubgaussianMGF_dotProduct_of_mem_Icc_neg_one_one`,
  `PaperLib.Optimization.measureReal_affineConstraint_ge_of_ballBox_dual`,
  `PaperLib.Optimization.measureReal_affineConstraint_ge_of_l2Ball_rc`,
  `PaperLib.Optimization.measureReal_affineConstraint_ge_one_sub_of_ballBox_dual`,
  `PaperLib.Optimization.measureReal_affineConstraint_ge_one_sub_of_l2Ball_rc`,
  `PaperLib.Optimization.measureReal_affineConstraint_ge_of_unitSymmetricBudget_dual`,
  `PaperLib.Optimization.measureReal_affineConstraint_ge_one_sub_of_unitSymmetricBudget_dual`.
- **Almost-sure support satisfaction**:
  `PaperLib.Optimization.ae_affineConstraint_of_isAffineConstraintFeasible`,
  `PaperLib.Optimization.measureReal_affineConstraint_eq_one_of_isAffineConstraintFeasible`,
  `PaperLib.Optimization.ae_affineConstraint_of_box_dual`,
  `PaperLib.Optimization.measureReal_affineConstraint_eq_one_of_box_dual`,
  `PaperLib.Optimization.ae_affineConstraint_of_upperBox_dual`,
  `PaperLib.Optimization.measureReal_affineConstraint_eq_one_of_upperBox_dual`,
  `PaperLib.Optimization.ae_affineConstraint_of_lowerBox_dual`,
  `PaperLib.Optimization.measureReal_affineConstraint_eq_one_of_lowerBox_dual`.
- **Norm-bound regularization, quantile comparison, and asymptotic static collapse**:
  `PaperLib.Optimization.l2Ball_rc_iff_norm_le_div`,
  `PaperLib.Optimization.quantile_gaussianReal_pos_of_lt_half`,
  `PaperLib.Optimization.quantile_gaussianReal_lt_sqrt_two_log_inv`,
  `PaperLib.Optimization.gaussianAdaptivityBound`,
  `PaperLib.Optimization.gaussianAdaptivityBound_def`,
  `PaperLib.Optimization.distFreeAdaptivityBound`,
  `PaperLib.Optimization.distFreeAdaptivityBound_def`,
  `PaperLib.Optimization.gaussianAdaptivityBound_pos`,
  `PaperLib.Optimization.distFreeAdaptivityBound_pos`,
  `PaperLib.Optimization.distFreeAdaptivityBound_lt_gaussianAdaptivityBound`,
  `PaperLib.Optimization.continuousOn_gaussianAdaptivityBound`,
  `PaperLib.Optimization.continuousOn_distFreeAdaptivityBound`,
  `PaperLib.Optimization.strictAntiOn_gaussianAdaptivityBound`,
  `PaperLib.Optimization.strictAntiOn_distFreeAdaptivityBound`,
  `PaperLib.Optimization.tendsto_gaussianAdaptivityBound_nhdsLT_one`,
  `PaperLib.Optimization.tendsto_distFreeAdaptivityBound_nhdsLT_one`,
  `PaperLib.Optimization.tendsto_quantile_one_sub_nhdsGT_zero`,
  `PaperLib.Optimization.tendsto_sqrt_two_log_inv_nhdsGT_zero`,
  `PaperLib.Optimization.mulVec_transpose_eq_of_forall_radius`,
  `PaperLib.Optimization.matrix_eq_zero_iff_forall_eq_zero_of_span_eq_top`,
  `PaperLib.Optimization.nonneg_and_matrix_eq_zero_of_forall_l2Ball_nonneg`.
-/

public section

open Filter Set
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Private Euclidean-ball and ellipsoid helpers -/

section PrivateHelpers

private lemma forall_mem_l2BallUncertaintySet_dotProduct_le_iff {p : Type*} [Fintype p]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : p → ℝ) (C : ℝ) :
    (∀ ξ ∈ l2BallUncertaintySet ρ, w ⬝ᵥ ξ ≤ C) ↔ ρ * ‖WithLp.toLp 2 w‖ ≤ C := by
  let wE : EuclideanSpace ℝ p := WithLp.toLp 2 w
  have hw_dot : ∀ ξ : p → ℝ, w ⬝ᵥ ξ = ⟪wE, WithLp.toLp 2 ξ⟫ := fun ξ ↦ by
    simp [wE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  constructor
  · intro h
    by_cases hw0 : ‖wE‖ = 0
    · have h0 : (0 : p → ℝ) ∈ l2BallUncertaintySet ρ := by simp [hρ]
      have hC := h 0 h0
      simp only [dotProduct_zero] at hC
      change ρ * ‖wE‖ ≤ C
      rw [hw0, mul_zero]
      exact hC
    · have hw_pos : 0 < ‖wE‖ := lt_of_le_of_ne (norm_nonneg wE) (Ne.symm hw0)
      let ξ : p → ℝ := (ρ / ‖wE‖) • w
      have hξ_lp : (WithLp.toLp 2 ξ : EuclideanSpace ℝ p) = (ρ / ‖wE‖) • wE := rfl
      have hξ_mem : ξ ∈ l2BallUncertaintySet ρ := by
        rw [mem_l2BallUncertaintySet_iff]
        change ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ p)‖ ≤ ρ
        rw [hξ_lp, norm_smul, Real.norm_of_nonneg (div_nonneg hρ hw_pos.le),
          div_mul_cancel₀ ρ hw_pos.ne']
      have hval := h ξ hξ_mem
      rw [hw_dot ξ, hξ_lp, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ ρ hw_pos.ne'] at hval
      exact hval
  · intro hC ξ hξ
    rw [mem_l2BallUncertaintySet_iff] at hξ
    rw [hw_dot ξ]
    calc ⟪wE, WithLp.toLp 2 ξ⟫
        ≤ ‖wE‖ * ‖WithLp.toLp 2 ξ‖ := real_inner_le_norm wE (WithLp.toLp 2 ξ)
      _ ≤ ‖wE‖ * ρ := mul_le_mul_of_nonneg_left hξ (norm_nonneg wE)
      _ = ρ * ‖wE‖ := mul_comm _ _
      _ ≤ C := hC

private lemma isAffineConstraintFeasible_ellipsoidUncertaintySet_iff_le {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p] (μ : p → ℝ) {S : Matrix p p ℝ} (hS : S.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : n → ℝ) (b : ℝ) (d : p → ℝ) (z : n → ℝ) (V : Matrix n p ℝ) :
    IsAffineConstraintFeasible (ellipsoidUncertaintySet μ S ρ) a b d z V ↔
      a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ μ + ρ * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (Vᵀ *ᵥ a - d))‖ ≤ b := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := (CFC.sqrt_nonneg S).isSelfAdjoint
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  have hquant :
      (∀ u ∈ ellipsoidUncertaintySet μ S ρ, a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ u ≤ b) ↔
        ∀ ξ ∈ l2BallUncertaintySet ρ,
          (CFC.sqrt S *ᵥ (Vᵀ *ᵥ a - d)) ⬝ᵥ ξ ≤ b - a ⬝ᵥ z - (Vᵀ *ᵥ a - d) ⬝ᵥ μ := by
    constructor
    · intro h ξ hξ
      have hu : μ + CFC.sqrt S *ᵥ ξ ∈ ellipsoidUncertaintySet μ S ρ :=
        (mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS).mpr ⟨ξ, hξ, rfl⟩
      have hle := h _ hu
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm] at hle
      linarith
    · intro h u hu
      obtain ⟨ξ, hξ, rfl⟩ := (mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS).mp hu
      have hle := h ξ hξ
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
      linarith
  rw [hquant, forall_mem_l2BallUncertaintySet_dotProduct_le_iff hρ]
  constructor <;> intro h <;> linarith

end PrivateHelpers

/-! ### Gaussian chance-constraint counterpart and ellipsoidal equivalence -/

section GaussianChanceConstraint

/-- For any positive-semidefinite matrix `S : Matrix p p ℝ` and `q : EuclideanSpace ℝ p`, the
Euclidean norm of `CFC.sqrt S *ᵥ q.ofLp` equals the square root of the quadratic form
`⟪q, S.toEuclideanLin q⟫`. -/
theorem norm_cfc_sqrt_mulVec_eq_sqrt_inner {p : Type*} [Fintype p] [DecidableEq p]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) (q : EuclideanSpace ℝ p) :
    ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q.ofLp)‖ = Real.sqrt ⟪q, S.toEuclideanLin q⟫ := by
  let y : EuclideanSpace ℝ p := WithLp.toLp 2 (CFC.sqrt S *ᵥ q.ofLp)
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsq : ‖y‖ ^ 2 = ⟪q, S.toEuclideanLin q⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, Matrix.mulVec_mulVec,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, dotProduct_comm]
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
    _ = Real.sqrt ⟪q, S.toEuclideanLin q⟫ := by rw [hsq]

/-- Exact Gaussian chance-constraint counterpart: for a positive-semidefinite covariance matrix `S`
and violation tolerance `ε ∈ (0, 1)`, the multivariate Gaussian law `multivariateGaussian μ S`
satisfies `a ⬝ᵥ affineDecisionRule z V u ≤ b + d ⬝ᵥ u` with probability at least `1 - ε` if and only
if the second-order cone quantile inequality holds at `(gaussianReal 0 1).quantile (1 - ε)`. -/
theorem measureReal_affineConstraint_multivariateGaussian_ge_iff {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] (μ : EuclideanSpace ℝ p) {S : Matrix p p ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (a : n → ℝ) (b : ℝ) (d : p → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ S).real
        {u : EuclideanSpace ℝ p | a ⬝ᵥ affineDecisionRule z V u.ofLp ≤ b + d ⬝ᵥ u.ofLp} ↔
      a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ μ.ofLp +
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) *
          ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (Vᵀ *ᵥ a - d))‖ ≤ b := by
  let q : EuclideanSpace ℝ p := WithLp.toLp 2 (Vᵀ *ᵥ a - d)
  have hset :
      {u : EuclideanSpace ℝ p | a ⬝ᵥ affineDecisionRule z V u.ofLp ≤ b + d ⬝ᵥ u.ofLp} =
        (fun u : EuclideanSpace ℝ p ↦ ⟪q, u⟫) ⁻¹' Set.Iic (b - a ⬝ᵥ z) := by
    ext u
    change a ⬝ᵥ affineDecisionRule z V u.ofLp ≤ b + d ⬝ᵥ u.ofLp ↔ ⟪q, u⟫ ≤ b - a ⬝ᵥ z
    rw [← sub_le_iff_le_add, dotProduct_affineDecisionRule_sub]
    have hinner : ⟪q, u⟫ = (Vᵀ *ᵥ a - d) ⬝ᵥ u.ofLp := by
      simp [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    constructor <;> intro h <;> linarith
  have hmeas_proj : Measurable (fun u : EuclideanSpace ℝ p ↦ ⟪q, u⟫) := by fun_prop
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [hset, ← MeasureTheory.map_measureReal_apply hmeas_proj measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real,
    ← MeasureTheory.Measure.quantile_le_iff _ h1ε.1 h1ε.2,
    EuclideanSpace.quantile_map_inner_multivariateGaussian μ q hS h1ε,
    ← norm_cfc_sqrt_mulVec_eq_sqrt_inner hS q]
  have hinner_μ : ⟪q, μ⟫ = (Vᵀ *ᵥ a - d) ⬝ᵥ μ.ofLp := by
    simp [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner_μ]
  change (Vᵀ *ᵥ a - d) ⬝ᵥ μ.ofLp +
        ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (Vᵀ *ᵥ a - d))‖ *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) ≤ b - a ⬝ᵥ z ↔ _
  constructor <;> intro h <;> linarith

/-- For positive-definite covariance `S` and violation tolerance `ε ∈ (0, 1 / 2]`, the Gaussian
chance constraint at confidence `1 - ε` is equivalent to affine robust constraint feasibility over
`ellipsoidUncertaintySet μ.ofLp S ((gaussianReal 0 1).quantile (1 - ε))`. -/
theorem measureReal_affineConstraint_multivariateGaussian_iff_ellipsoid {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] (μ : EuclideanSpace ℝ p) {S : Matrix p p ℝ} (hS : S.PosDef)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) (a : n → ℝ) (b : ℝ) (d : p → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ S).real
        {u : EuclideanSpace ℝ p | a ⬝ᵥ affineDecisionRule z V u.ofLp ≤ b + d ⬝ᵥ u.ofLp} ↔
      IsAffineConstraintFeasible
        (ellipsoidUncertaintySet μ.ofLp S ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε)))
        a b d z V := by
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hq_nonneg : 0 ≤ (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) := by
    rcases eq_or_lt_of_le hε.2 with rfl | hlt
    · norm_num [ProbabilityTheory.quantile_gaussianReal_zero_one_half]
    · rw [ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub hε01]
      exact neg_nonneg.mpr (ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero ⟨hε.1, hlt⟩).le
  rw [measureReal_affineConstraint_multivariateGaussian_ge_iff μ hS.posSemidef hε01,
    isAffineConstraintFeasible_ellipsoidUncertaintySet_iff_le μ.ofLp hS hq_nonneg]

/-- When `ε ∈ (1 / 2, 1)`, the standard Gaussian `(1 - ε)`-quantile is strictly negative, so the
corresponding ellipsoidal uncertainty set is empty. -/
theorem ellipsoidUncertaintySet_quantile_eq_empty_of_gt_half {p : Type*} [Fintype p]
    [DecidableEq p] (μ : p → ℝ) (S : Matrix p p ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (1 / 2) 1) :
    ellipsoidUncertaintySet μ S ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε)) = ∅ := by
  refine ellipsoidUncertaintySet_eq_empty_of_neg ?_
  exact ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero
    ⟨by linarith [hε.2], by linarith [hε.1]⟩

/-- Explicit `Fin 2` counterexample at `ε = 3 / 4 > 1 / 2`: the quantile ellipsoid is empty so
`z = ![3, 3]`, `V = 0` is vacuously robustly feasible for `a = ![1, 0]`, `b = 1`, `d = 0`, whereas
the Gaussian satisfaction probability is strictly below `1 - 3 / 4`. -/
theorem fin2_gaussian_ellipsoid_counterexample_gt_half :
    IsAffineConstraintFeasible
        (ellipsoidUncertaintySet (0 : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - 3 / 4)))
        ![1, 0] 1 0 ![3, 3] (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {u : EuclideanSpace ℝ (Fin 2) |
          ![(1 : ℝ), 0] ⬝ᵥ affineDecisionRule ![3, 3] (0 : Matrix (Fin 2) (Fin 2) ℝ) u.ofLp ≤
            1 + (0 : Fin 2 → ℝ) ⬝ᵥ u.ofLp} <
        1 - 3 / 4 := by
  refine ⟨?_, not_le.mp fun hge ↦ ?_⟩
  · rw [ellipsoidUncertaintySet_quantile_eq_empty_of_gt_half _ _ ⟨by norm_num, by norm_num⟩]
    exact isAffineConstraintFeasible_empty _ _ _ _ _
  · rw [measureReal_affineConstraint_multivariateGaussian_ge_iff _ Matrix.PosSemidef.one
      ⟨by norm_num, by norm_num⟩] at hge
    simp only [Matrix.transpose_zero, Matrix.zero_mulVec, sub_zero, zero_dotProduct, add_zero,
      Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero, mul_zero] at hge
    have hdot : ![(1 : ℝ), 0] ⬝ᵥ ![(3 : ℝ), 3] = 3 := by
      simp [Matrix.dotProduct_of_isEmpty]
    linarith

end GaussianChanceConstraint

/-! ### Hoeffding sub-Gaussian tail bounds -/

section HoeffdingSubGaussian

variable {Ω n p : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ℙ] [Fintype p] {u : p → Ω → ℝ}

/-- Hoeffding sub-Gaussian moment-generating bound for inner products: if `u : p → Ω → ℝ` has
mutually independent, almost-everywhere measurable, mean-zero coordinates almost surely supported in
`[-1, 1]`, then `ω ↦ v ⬝ᵥ (fun k ↦ u k ω)` has sub-Gaussian MGF parameter
`‖WithLp.toLp 2 v‖ ^ 2`. -/
theorem hasSubgaussianMGF_dotProduct_of_mem_Icc_neg_one_one
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    (v : p → ℝ) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ v ⬝ᵥ fun k ↦ u k ω)
      ⟨‖WithLp.toLp 2 v‖ ^ 2, sq_nonneg _⟩ ℙ := by
  have h1 : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    ext
    simp
    norm_num
  have hcoord : ∀ k : p,
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ v k * u k ω) ⟨v k ^ 2, sq_nonneg (v k)⟩ ℙ := by
    intro k
    have hk := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmeas k) (hbdd k) (hmean k)
    rw [h1] at hk
    have hmul_eq : (⟨v k ^ 2, sq_nonneg (v k)⟩ : ℝ≥0) * 1 = ⟨v k ^ 2, sq_nonneg (v k)⟩ :=
      Subtype.ext (mul_one _)
    exact hmul_eq ▸ hk.const_mul (v k)
  have hindep_mul : ProbabilityTheory.iIndepFun (fun k ω ↦ v k * u k ω) ℙ :=
    hindep.comp (fun k x ↦ v k * x) fun k ↦ by fun_prop
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep_mul
    (s := Finset.univ) fun k _ ↦ hcoord k
  have hparam : (∑ k : p, (⟨v k ^ 2, sq_nonneg (v k)⟩ : ℝ≥0)) =
      ⟨‖WithLp.toLp 2 v‖ ^ 2, sq_nonneg _⟩ := by
    apply Subtype.ext
    change (∑ k : p, (⟨v k ^ 2, sq_nonneg (v k)⟩ : ℝ≥0)).1 = ‖WithLp.toLp 2 v‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoe : ∀ s : Finset p,
        (∑ k ∈ s, (⟨v k ^ 2, sq_nonneg (v k)⟩ : ℝ≥0)).1 = ∑ k ∈ s, ‖v k‖ ^ 2 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change v a ^ 2 + (∑ k ∈ s, (⟨v k ^ 2, sq_nonneg (v k)⟩ : ℝ≥0)).1 = _
        rw [ih, Real.norm_eq_abs, sq_abs]
    exact hcoe Finset.univ
  exact hparam ▸ hsum

private lemma exp_neg_sq_sqrt_two_log_inv_div_two {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Real.exp (-(Real.sqrt (2 * Real.log (1 / ε))) ^ 2 / 2) = ε := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  rw [Real.sq_sqrt (by positivity), one_div, Real.log_inv]
  have hring : -(2 * -Real.log ε) / 2 = Real.log ε := by ring
  rw [hring, Real.exp_log hε.1]

variable [Fintype n]

/-- Distribution-free sub-Gaussian probability guarantee for the ball-box dual counterpart: if
`a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b` with `0 ≤ ρ`, then
`a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ (fun k ↦ u k ω)` holds with probability at
least `1 - exp (-ρ ^ 2 / 2)`. -/
theorem measureReal_affineConstraint_ge_of_ballBox_dual
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    {y : p → ℝ}
    (hrc : a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b) :
    1 - Real.exp (-ρ ^ 2 / 2) ≤
      ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} := by
  let E : Set Ω := {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω}
  let w : p → ℝ := Vᵀ *ᵥ a - d
  let v : p → ℝ := w - y
  have hE_eq : E = (fun ω ↦ a ⬝ᵥ z + ∑ k : p, w k * u k ω) ⁻¹' Set.Iic b := by
    ext ω
    change a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ (fun k ↦ u k ω) ↔
      a ⬝ᵥ z + ∑ k : p, w k * u k ω ≤ b
    rw [← sub_le_iff_le_add, dotProduct_affineDecisionRule_sub]
    rfl
  have hE_null : MeasureTheory.NullMeasurableSet E ℙ := by
    rw [hE_eq]
    have hf : AEMeasurable (fun ω ↦ a ⬝ᵥ z + ∑ k : p, w k * u k ω) ℙ :=
      aemeasurable_const.add (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        (hmeas k).const_mul (w k))
    exact hf.nullMeasurable measurableSet_Iic
  have hcompl : ℙ.real Eᶜ = 1 - ℙ.real E := MeasureTheory.probReal_compl_eq_one_sub₀ hE_null
  suffices htail : ℙ.real Eᶜ ≤ Real.exp (-ρ ^ 2 / 2) by linarith
  let N : Set Ω := {ω | ¬ ∀ k : p, u k ω ∈ Set.Icc (-1 : ℝ) 1}
  have hN_zero : ℙ.real N = 0 := by
    have hae : ∀ᵐ ω ∂ℙ, ∀ k : p, u k ω ∈ Set.Icc (-1 : ℝ) 1 := MeasureTheory.ae_all_iff.mpr hbdd
    exact (MeasureTheory.measureReal_eq_zero_iff).mpr (MeasureTheory.ae_iff.mp hae)
  have hpt : ∀ ω ∈ Eᶜ, ω ∉ N → ρ * ‖WithLp.toLp 2 v‖ < v ⬝ᵥ fun k ↦ u k ω := by
    intro ω hωE hωN
    have hgt : b + d ⬝ᵥ (fun k ↦ u k ω) < a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) :=
      lt_of_not_ge hωE
    have hbox : ∀ k : p, u k ω ∈ Set.Icc (-1 : ℝ) 1 := Decidable.of_not_not hωN
    have hy_le : y ⬝ᵥ (fun k ↦ u k ω) ≤ ‖WithLp.toLp 1 y‖ := by
      rw [dotProduct, PiLp.norm_eq_of_L1]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have huk : |u k ω| ≤ 1 := abs_le.mpr (hbox k)
      calc y k * u k ω ≤ |y k * u k ω| := le_abs_self _
        _ = |y k| * |u k ω| := abs_mul (y k) (u k ω)
        _ ≤ |y k| * 1 := mul_le_mul_of_nonneg_left huk (abs_nonneg _)
        _ = ‖y k‖ := by rw [mul_one, Real.norm_eq_abs]
    have hw_split : w ⬝ᵥ (fun k ↦ u k ω) = v ⬝ᵥ (fun k ↦ u k ω) + y ⬝ᵥ (fun k ↦ u k ω) := by
      have hv_eq : v + y = w := sub_add_cancel w y
      rw [← hv_eq, add_dotProduct]
    have hgt' : b < a ⬝ᵥ z + w ⬝ᵥ (fun k ↦ u k ω) := by
      have hsub := dotProduct_affineDecisionRule_sub a z d V (fun k ↦ u k ω)
      linarith
    linarith
  by_cases hv0 : ‖WithLp.toLp 2 v‖ = 0
  · have hv_eq : v = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hv0)
    have hsub : Eᶜ ⊆ N := by
      intro ω hωE
      by_contra hωN
      have hlt := hpt ω hωE hωN
      rw [hv0, mul_zero, hv_eq, zero_dotProduct] at hlt
      exact lt_irrefl 0 hlt
    rw [MeasureTheory.measureReal_mono_null hsub hN_zero]
    exact (Real.exp_pos _).le
  · have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
      lt_of_le_of_ne (norm_nonneg (WithLp.toLp 2 v)) (Ne.symm hv0)
    have hsub : Eᶜ ⊆ {ω | ρ * ‖WithLp.toLp 2 v‖ ≤ v ⬝ᵥ fun k ↦ u k ω} ∪ N := by
      intro ω hωE
      by_cases hωN : ω ∈ N
      · exact Or.inr hωN
      · exact Or.inl (hpt ω hωE hωN).le
    have hsg := hasSubgaussianMGF_dotProduct_of_mem_Icc_neg_one_one hindep hmeas hbdd hmean v
    have hchern := hsg.measure_ge_le (mul_nonneg hρ hv_pos.le)
    have hexp_eq :
        Real.exp (-(ρ * ‖WithLp.toLp 2 v‖) ^ 2 /
            (2 * ((⟨‖WithLp.toLp 2 v‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ))) =
          Real.exp (-ρ ^ 2 / 2) := by
      congr 1
      change -(ρ * ‖WithLp.toLp 2 v‖) ^ 2 / (2 * ‖WithLp.toLp 2 v‖ ^ 2) = -ρ ^ 2 / 2
      field_simp [hv_pos.ne']
    calc ℙ.real Eᶜ
        ≤ ℙ.real ({ω | ρ * ‖WithLp.toLp 2 v‖ ≤ v ⬝ᵥ fun k ↦ u k ω} ∪ N) :=
            MeasureTheory.measureReal_mono hsub
      _ ≤ ℙ.real {ω | ρ * ‖WithLp.toLp 2 v‖ ≤ v ⬝ᵥ fun k ↦ u k ω} + ℙ.real N :=
            MeasureTheory.measureReal_union_le _ _
      _ = ℙ.real {ω | ρ * ‖WithLp.toLp 2 v‖ ≤ v ⬝ᵥ fun k ↦ u k ω} := by rw [hN_zero, add_zero]
      _ ≤ Real.exp (-ρ ^ 2 / 2) := hexp_eq ▸ hchern

/-- Sub-Gaussian probability guarantee for the pure Euclidean-ball counterpart: if
`a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b` with `0 ≤ ρ`, then the uncertain linear constraint
holds with probability at least `1 - exp (-ρ ^ 2 / 2)`. -/
theorem measureReal_affineConstraint_ge_of_l2Ball_rc
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (hrc : a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b) :
    1 - Real.exp (-ρ ^ 2 / 2) ≤
      ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} :=
  measureReal_affineConstraint_ge_of_ballBox_dual hindep hmeas hbdd hmean hρ (y := 0)
    (by simpa using hrc)

/-- Calibrated `(1 - ε)` ball-box sub-Gaussian guarantee at radius `ρ = √(2 * log (1 / ε))` for
`ε ∈ (0, 1)`. -/
theorem measureReal_affineConstraint_ge_one_sub_of_ballBox_dual
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ}
    {V : Matrix n p ℝ} {y : p → ℝ}
    (hrc : a ⬝ᵥ z + Real.sqrt (2 * Real.log (1 / ε)) * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ +
      ‖WithLp.toLp 1 y‖ ≤ b) :
    1 - ε ≤
      ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} := by
  have hbound := measureReal_affineConstraint_ge_of_ballBox_dual hindep hmeas hbdd hmean
    (Real.sqrt_nonneg _) hrc
  rwa [exp_neg_sq_sqrt_two_log_inv_div_two hε] at hbound

/-- Calibrated `(1 - ε)` Euclidean-ball sub-Gaussian guarantee at radius `ρ = √(2 * log (1 / ε))`
for `ε ∈ (0, 1)`. -/
theorem measureReal_affineConstraint_ge_one_sub_of_l2Ball_rc
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ}
    {V : Matrix n p ℝ}
    (hrc : a ⬝ᵥ z + Real.sqrt (2 * Real.log (1 / ε)) * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b) :
    1 - ε ≤
      ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} :=
  measureReal_affineConstraint_ge_one_sub_of_ballBox_dual hindep hmeas hbdd hmean hε (y := 0)
    (by simpa using hrc)

variable [Nonempty p] in
/-- Sub-Gaussian probability guarantee for the unit-box symmetric budget dual counterpart on a
nonempty perturbation index type `p`: if
`a ⬝ᵥ z + Γ * ‖WithLp.toLp ⊤ (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b` with `0 ≤ Γ`, then the
uncertain linear constraint holds with probability at least
`1 - exp (-Γ ^ 2 / (2 * Fintype.card p))`. -/
theorem measureReal_affineConstraint_ge_of_unitSymmetricBudget_dual
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    {y : p → ℝ}
    (hrc : a ⬝ᵥ z + Γ * ‖WithLp.toLp ⊤ (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b) :
    1 - Real.exp (-Γ ^ 2 / (2 * (Fintype.card p : ℝ))) ≤
      ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} := by
  have hp_pos : (0 : ℝ) < Fintype.card p := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card p) := Real.sqrt_pos.mpr hp_pos
  let v : p → ℝ := Vᵀ *ᵥ a - d - y
  have hl2_le : ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card p) * ‖WithLp.toLp ⊤ v‖ := by
    rw [PiLp.norm_toLp]
    calc ‖WithLp.toLp 2 v‖
        = Real.sqrt (∑ k : p, ‖v k‖ ^ 2) := PiLp.norm_eq_of_L2 _
      _ ≤ Real.sqrt (∑ _k : p, ‖v‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2)
      _ = Real.sqrt (Fintype.card p : ℝ) * ‖v‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq (norm_nonneg v)]
  have hρ_nonneg : 0 ≤ Γ / Real.sqrt (Fintype.card p) := div_nonneg hΓ hsqrt_pos.le
  have hrc_bb :
      a ⬝ᵥ z + (Γ / Real.sqrt (Fintype.card p)) * ‖WithLp.toLp 2 v‖ + ‖WithLp.toLp 1 y‖ ≤ b := by
    have hmul :
        (Γ / Real.sqrt (Fintype.card p)) * ‖WithLp.toLp 2 v‖ ≤ Γ * ‖WithLp.toLp ⊤ v‖ := by
      calc (Γ / Real.sqrt (Fintype.card p)) * ‖WithLp.toLp 2 v‖
          ≤ (Γ / Real.sqrt (Fintype.card p)) *
              (Real.sqrt (Fintype.card p) * ‖WithLp.toLp ⊤ v‖) :=
            mul_le_mul_of_nonneg_left hl2_le hρ_nonneg
        _ = Γ * ‖WithLp.toLp ⊤ v‖ := by
            rw [← mul_assoc, div_mul_cancel₀ Γ hsqrt_pos.ne']
    linarith
  have hbound := measureReal_affineConstraint_ge_of_ballBox_dual hindep hmeas hbdd hmean
    hρ_nonneg hrc_bb
  have hexp : -(Γ / Real.sqrt (Fintype.card p)) ^ 2 / 2 =
      -Γ ^ 2 / (2 * (Fintype.card p : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hp_pos.le]
    ring
  rwa [hexp] at hbound

variable [Nonempty p] in
/-- Calibrated `(1 - ε)` unit-box symmetric budget sub-Gaussian guarantee at budget
`Γ = √(2 * log (1 / ε)) * √(Fintype.card p)` for `ε ∈ (0, 1)`. -/
theorem measureReal_affineConstraint_ge_one_sub_of_unitSymmetricBudget_dual
    (hindep : ProbabilityTheory.iIndepFun u ℙ) (hmeas : ∀ k, AEMeasurable (u k) ℙ)
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (-1 : ℝ) 1) (hmean : ∀ k, ∫ ω, u k ω ∂ℙ = 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ}
    {V : Matrix n p ℝ} {y : p → ℝ}
    (hrc : a ⬝ᵥ z +
      (Real.sqrt (2 * Real.log (1 / ε)) * Real.sqrt (Fintype.card p)) *
        ‖WithLp.toLp ⊤ (Vᵀ *ᵥ a - d - y)‖ +
      ‖WithLp.toLp 1 y‖ ≤ b) :
    1 - ε ≤
      ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} := by
  have hp_pos : (0 : ℝ) < Fintype.card p := Nat.cast_pos.mpr Fintype.card_pos
  have hΓ : 0 ≤ Real.sqrt (2 * Real.log (1 / ε)) * Real.sqrt (Fintype.card p) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbound := measureReal_affineConstraint_ge_of_unitSymmetricBudget_dual
    hindep hmeas hbdd hmean hΓ hrc
  have hexp :
      -(Real.sqrt (2 * Real.log (1 / ε)) * Real.sqrt (Fintype.card p)) ^ 2 /
          (2 * (Fintype.card p : ℝ)) =
        -(Real.sqrt (2 * Real.log (1 / ε))) ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
    field_simp [hp_pos.ne']
  rwa [hexp, exp_neg_sq_sqrt_two_log_inv_div_two hε] at hbound

end HoeffdingSubGaussian

/-! ### Almost-sure satisfaction under bounded and semi-bounded supports -/

section AlmostSureSupport

variable {Ω n p : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
  [Fintype n] [Fintype p] {u : p → Ω → ℝ}

private lemma measureReal_eq_one_of_ae [MeasureTheory.IsProbabilityMeasure ℙ] {s : Set Ω}
    (hs : ∀ᵐ ω ∂ℙ, ω ∈ s) : ℙ.real s = 1 := by
  have hEq : s =ᵐ[ℙ] Set.univ := hs.mono fun _ hω ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hω⟩
  rw [MeasureTheory.measureReal_congr hEq, MeasureTheory.probReal_univ]

/-- If `(fun k ↦ u k ω) ∈ S` almost everywhere under `ℙ` and `(z, V)` is affinely robustly feasible
for `(a, b, d)` over `S`, then
`a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ (fun k ↦ u k ω)` holds almost everywhere
under `ℙ`. -/
theorem ae_affineConstraint_of_isAffineConstraintFeasible {S : Set (p → ℝ)}
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (hsupp : ∀ᵐ ω ∂ℙ, (fun k ↦ u k ω) ∈ S)
    (hfeas : IsAffineConstraintFeasible S a b d z V) :
    ∀ᵐ ω ∂ℙ, a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω :=
  hsupp.mono fun _ hω ↦ isAffineConstraintFeasible_iff.mp hfeas _ hω

variable [MeasureTheory.IsProbabilityMeasure ℙ] in
/-- Probability-one constraint satisfaction when `u` takes values almost surely in a set `S` on
which `(z, V)` is affinely robustly feasible. -/
theorem measureReal_affineConstraint_eq_one_of_isAffineConstraintFeasible {S : Set (p → ℝ)}
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (hsupp : ∀ᵐ ω ∂ℙ, (fun k ↦ u k ω) ∈ S)
    (hfeas : IsAffineConstraintFeasible S a b d z V) :
    ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} = 1 :=
  measureReal_eq_one_of_ae (ae_affineConstraint_of_isAffineConstraintFeasible hsupp hfeas)

/-- Almost-everywhere constraint satisfaction under coordinatewise box support `[L, U]` certified by
non-negative dual multipliers `(α, β)` with `β - α = Vᵀ *ᵥ a - d` and
`a ⬝ᵥ z + U ⬝ᵥ β - L ⬝ᵥ α ≤ b`. -/
theorem ae_affineConstraint_of_box_dual {L U : p → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (L k) (U k))
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {α β : p → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hdu : β - α = Vᵀ *ᵥ a - d)
    (hrc : a ⬝ᵥ z + U ⬝ᵥ β - L ⬝ᵥ α ≤ b) :
    ∀ᵐ ω ∂ℙ, a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω := by
  refine ae_affineConstraint_of_isAffineConstraintFeasible (S := boxUncertaintySet L U)
    (MeasureTheory.ae_all_iff.mpr hbdd)
    (isAffineConstraintFeasible_iff_dotProduct_le.mpr fun v hv ↦ ?_)
  rw [mem_boxUncertaintySet_iff] at hv
  rw [← hdu]
  have hle : (β - α) ⬝ᵥ v ≤ U ⬝ᵥ β - L ⬝ᵥ α := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : 0 ≤ β k * (U k - v k) := mul_nonneg (hβ k) (sub_nonneg.mpr (hv k).2)
    have h2 : 0 ≤ α k * (v k - L k) := mul_nonneg (hα k) (sub_nonneg.mpr (hv k).1)
    linarith
  linarith

variable [MeasureTheory.IsProbabilityMeasure ℙ] in
/-- Probability-one constraint satisfaction under coordinatewise box support `[L, U]` and a box dual
certificate `(α, β)`. -/
theorem measureReal_affineConstraint_eq_one_of_box_dual {L U : p → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ∈ Set.Icc (L k) (U k))
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {α β : p → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hdu : β - α = Vᵀ *ᵥ a - d)
    (hrc : a ⬝ᵥ z + U ⬝ᵥ β - L ⬝ᵥ α ≤ b) :
    ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} = 1 :=
  measureReal_eq_one_of_ae (ae_affineConstraint_of_box_dual hbdd hα hβ hdu hrc)

/-- Almost-everywhere constraint satisfaction under semi-bounded upper-box support `u k ω ≤ U k`
certified by `0 ≤ β`, `β = Vᵀ *ᵥ a - d`, and `a ⬝ᵥ z + U ⬝ᵥ β ≤ b`. -/
theorem ae_affineConstraint_of_upperBox_dual {U : p → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ≤ U k)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {β : p → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hdu : β = Vᵀ *ᵥ a - d) (hrc : a ⬝ᵥ z + U ⬝ᵥ β ≤ b) :
    ∀ᵐ ω ∂ℙ, a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω := by
  refine ae_affineConstraint_of_isAffineConstraintFeasible (S := upperBoxUncertaintySet U)
    (MeasureTheory.ae_all_iff.mpr hbdd)
    (isAffineConstraintFeasible_iff_dotProduct_le.mpr fun v hv ↦ ?_)
  rw [mem_upperBoxUncertaintySet_iff] at hv
  rw [← hdu]
  have hle : β ⬝ᵥ v ≤ U ⬝ᵥ β := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : 0 ≤ β k * (U k - v k) := mul_nonneg (hβ k) (sub_nonneg.mpr (hv k))
    linarith
  linarith

variable [MeasureTheory.IsProbabilityMeasure ℙ] in
/-- Probability-one constraint satisfaction under semi-bounded upper-box support `u k ω ≤ U k` and
an upper-box dual certificate `β`. -/
theorem measureReal_affineConstraint_eq_one_of_upperBox_dual {U : p → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, u k ω ≤ U k)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {β : p → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hdu : β = Vᵀ *ᵥ a - d) (hrc : a ⬝ᵥ z + U ⬝ᵥ β ≤ b) :
    ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} = 1 :=
  measureReal_eq_one_of_ae (ae_affineConstraint_of_upperBox_dual hbdd hβ hdu hrc)

/-- Almost-everywhere constraint satisfaction under semi-bounded lower-box support `L k ≤ u k ω`
certified by `0 ≤ α`, `-α = Vᵀ *ᵥ a - d`, and `a ⬝ᵥ z - L ⬝ᵥ α ≤ b`. -/
theorem ae_affineConstraint_of_lowerBox_dual {L : p → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, L k ≤ u k ω)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {α : p → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hdu : -α = Vᵀ *ᵥ a - d) (hrc : a ⬝ᵥ z - L ⬝ᵥ α ≤ b) :
    ∀ᵐ ω ∂ℙ, a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω := by
  refine ae_affineConstraint_of_isAffineConstraintFeasible (S := lowerBoxUncertaintySet L)
    (MeasureTheory.ae_all_iff.mpr hbdd)
    (isAffineConstraintFeasible_iff_dotProduct_le.mpr fun v hv ↦ ?_)
  rw [mem_lowerBoxUncertaintySet_iff] at hv
  rw [← hdu]
  have hle : (-α) ⬝ᵥ v ≤ -(L ⬝ᵥ α) := by
    rw [neg_dotProduct, neg_le_neg_iff]
    simp only [dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : 0 ≤ α k * (v k - L k) := mul_nonneg (hα k) (sub_nonneg.mpr (hv k))
    linarith
  linarith

variable [MeasureTheory.IsProbabilityMeasure ℙ] in
/-- Probability-one constraint satisfaction under semi-bounded lower-box support `L k ≤ u k ω` and
a lower-box dual certificate `α`. -/
theorem measureReal_affineConstraint_eq_one_of_lowerBox_dual {L : p → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂ℙ, L k ≤ u k ω)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {α : p → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hdu : -α = Vᵀ *ᵥ a - d) (hrc : a ⬝ᵥ z - L ⬝ᵥ α ≤ b) :
    ℙ.real {ω | a ⬝ᵥ affineDecisionRule z V (fun k ↦ u k ω) ≤ b + d ⬝ᵥ fun k ↦ u k ω} = 1 :=
  measureReal_eq_one_of_ae (ae_affineConstraint_of_lowerBox_dual hbdd hα hdu hrc)

end AlmostSureSupport

/-! ### Norm-bound regularization, Chernoff quantile comparison, and asymptotic limits -/

section RegularizationAndLimits

/-- Norm-bound regularization reformulation: for `0 < ρ`, the Euclidean-ball counterpart
`a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b` is equivalent to
`‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ (b - a ⬝ᵥ z) / ρ`. -/
theorem l2Ball_rc_iff_norm_le_div {n p : Type*} [Fintype n] [Fintype p] {ρ : ℝ} (hρ : 0 < ρ)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b ↔
      ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ (b - a ⬝ᵥ z) / ρ := by
  rw [le_div_iff₀' hρ]
  constructor <;> intro h <;> linarith

/-- For `ε ∈ (0, 1 / 2)`, the standard Gaussian `(1 - ε)`-quantile is strictly positive. -/
theorem quantile_gaussianReal_pos_of_lt_half {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    0 < (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) := by
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  rw [ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub hε01]
  exact neg_pos.mpr (ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero hε)

/-- Strict Chernoff upper bound on the standard Gaussian quantile: for every `ε ∈ (0, 1 / 2)`,
`(gaussianReal 0 1).quantile (1 - ε) < √(2 * log (1 / ε))`. -/
theorem quantile_gaussianReal_lt_sqrt_two_log_inv {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) < Real.sqrt (2 * Real.log (1 / ε)) := by
  set t : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε)
  have ht_pos : 0 < t := quantile_gaussianReal_pos_of_lt_half hε
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hQ : ProbabilityTheory.gaussianQ t = ε := by
    have h := ProbabilityTheory.gaussianQ_quantile_gaussianReal h1ε
    dsimp only [t]
    linarith
  have hchern := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two ht_pos.le
  rw [hQ] at hchern
  have hexp_pos : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  have hlt_exp : ε < Real.exp (-t ^ 2 / 2) := by linarith
  have hlog : Real.log ε < -t ^ 2 / 2 := by
    have h := Real.log_lt_log hε.1 hlt_exp
    rwa [Real.log_exp] at h
  have hsq : t ^ 2 < 2 * Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    linarith
  exact Real.lt_sqrt_of_sq_lt hsq

/-- Normalized maximum feasible adaptivity bound `1 / (gaussianReal 0 1).quantile g` under a
standard Gaussian chance constraint at confidence level `g ∈ (1 / 2, 1)`. -/
noncomputable def gaussianAdaptivityBound (g : ℝ) : ℝ :=
  1 / (ProbabilityTheory.gaussianReal 0 1).quantile g

lemma gaussianAdaptivityBound_def (g : ℝ) :
    gaussianAdaptivityBound g = 1 / (ProbabilityTheory.gaussianReal 0 1).quantile g := by rfl

/-- Normalized maximum feasible adaptivity bound `1 / √(2 * log (1 / (1 - g)))` under the
distribution-free sub-Gaussian Hoeffding guarantee at confidence level `g ∈ (1 / 2, 1)`. -/
noncomputable def distFreeAdaptivityBound (g : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.log (1 / (1 - g)))

lemma distFreeAdaptivityBound_def (g : ℝ) :
    distFreeAdaptivityBound g = 1 / Real.sqrt (2 * Real.log (1 / (1 - g))) := by rfl

/-- For `g ∈ (1 / 2, 1)`, `gaussianAdaptivityBound g` is strictly positive. -/
theorem gaussianAdaptivityBound_pos {g : ℝ} (hg : g ∈ Set.Ioo (1 / 2) 1) :
    0 < gaussianAdaptivityBound g := by
  rw [gaussianAdaptivityBound_def]
  have hq : 0 < (ProbabilityTheory.gaussianReal 0 1).quantile g := by
    simpa using quantile_gaussianReal_pos_of_lt_half (ε := 1 - g)
      ⟨by linarith [hg.2], by linarith [hg.1]⟩
  exact div_pos zero_lt_one hq

/-- For `g ∈ (1 / 2, 1)`, `distFreeAdaptivityBound g` is strictly positive. -/
theorem distFreeAdaptivityBound_pos {g : ℝ} (hg : g ∈ Set.Ioo (1 / 2) 1) :
    0 < distFreeAdaptivityBound g := by
  rw [distFreeAdaptivityBound_def]
  have h1g : 0 < 1 - g := by linarith [hg.2]
  have hdiv : 1 < 1 / (1 - g) := (one_lt_div h1g).mpr (by linarith [hg.1])
  have hlog : 0 < Real.log (1 / (1 - g)) := Real.log_pos hdiv
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))

/-- Strict ordering of normalized adaptivity bounds on `(1 / 2, 1)`: the distribution-free
Hoeffding bound is strictly more conservative than the exact Gaussian bound. -/
theorem distFreeAdaptivityBound_lt_gaussianAdaptivityBound {g : ℝ} (hg : g ∈ Set.Ioo (1 / 2) 1) :
    distFreeAdaptivityBound g < gaussianAdaptivityBound g := by
  rw [distFreeAdaptivityBound_def, gaussianAdaptivityBound_def]
  have hε : 1 - g ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hg.2], by linarith [hg.1]⟩
  have hq_pos : 0 < (ProbabilityTheory.gaussianReal 0 1).quantile g := by
    simpa using quantile_gaussianReal_pos_of_lt_half hε
  have hlt : (ProbabilityTheory.gaussianReal 0 1).quantile g <
      Real.sqrt (2 * Real.log (1 / (1 - g))) := by
    simpa using quantile_gaussianReal_lt_sqrt_two_log_inv hε
  exact one_div_lt_one_div_of_lt hq_pos hlt

/-- Continuity of `gaussianAdaptivityBound` on `(1 / 2, 1)`. -/
theorem continuousOn_gaussianAdaptivityBound :
    ContinuousOn gaussianAdaptivityBound (Set.Ioo (1 / 2) 1) := by
  have hq_cont : ContinuousOn (fun g ↦ (ProbabilityTheory.gaussianReal 0 1).quantile g)
      (Set.Ioo (1 / 2) 1) := by
    have hinner : ContinuousOn (fun g : ℝ ↦ Real.sqrt 2 * Real.erfInv (2 * g - 1))
        (Set.Ioo (1 / 2) 1) :=
      continuousOn_const.mul (Real.continuousOn_erfInv.comp
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
        fun g hg ↦ ⟨by linarith [hg.1], by linarith [hg.2]⟩)
    refine hinner.congr fun g hg ↦ ?_
    exact TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by linarith [hg.1], hg.2⟩
  refine continuousOn_const.div hq_cont fun g hg ↦ ?_
  have hpos : 0 < (ProbabilityTheory.gaussianReal 0 1).quantile g := by
    simpa using quantile_gaussianReal_pos_of_lt_half (ε := 1 - g)
      ⟨by linarith [hg.2], by linarith [hg.1]⟩
  exact hpos.ne'

/-- Continuity of `distFreeAdaptivityBound` on `(1 / 2, 1)`. -/
theorem continuousOn_distFreeAdaptivityBound :
    ContinuousOn distFreeAdaptivityBound (Set.Ioo (1 / 2) 1) := by
  have h1 : ContinuousOn (fun g : ℝ ↦ 1 / (1 - g)) (Set.Ioo (1 / 2) 1) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun g hg ↦ sub_ne_zero.mpr hg.2.ne'
  have hlog : ContinuousOn (fun g : ℝ ↦ Real.log (1 / (1 - g))) (Set.Ioo (1 / 2) 1) :=
    Real.continuousOn_log.comp h1 fun g hg ↦
      (div_pos zero_lt_one (sub_pos.mpr hg.2)).ne'
  have hsqrt : ContinuousOn (fun g : ℝ ↦ Real.sqrt (2 * Real.log (1 / (1 - g))))
      (Set.Ioo (1 / 2) 1) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hlog)
  refine continuousOn_const.div hsqrt fun g hg ↦ ?_
  have hdiv : 1 < 1 / (1 - g) := (one_lt_div (sub_pos.mpr hg.2)).mpr (by linarith [hg.1])
  exact (Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos hdiv))).ne'

/-- `gaussianAdaptivityBound` is strictly decreasing on `(1 / 2, 1)`. -/
theorem strictAntiOn_gaussianAdaptivityBound :
    StrictAntiOn gaussianAdaptivityBound (Set.Ioo (1 / 2) 1) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [gaussianAdaptivityBound_def, gaussianAdaptivityBound_def]
  have hg₁01 : g₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hg₁.1], hg₁.2⟩
  have hg₂01 : g₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hg₂.1], hg₂.2⟩
  have hq₁_pos : 0 < (ProbabilityTheory.gaussianReal 0 1).quantile g₁ := by
    simpa using quantile_gaussianReal_pos_of_lt_half (ε := 1 - g₁)
      ⟨by linarith [hg₁.2], by linarith [hg₁.1]⟩
  have hq_lt : (ProbabilityTheory.gaussianReal 0 1).quantile g₁ <
      (ProbabilityTheory.gaussianReal 0 1).quantile g₂ := by
    by_contra hge
    have hle := ProbabilityTheory.antitone_gaussianQ (not_lt.mp hge)
    rw [ProbabilityTheory.gaussianQ_quantile_gaussianReal hg₁01,
      ProbabilityTheory.gaussianQ_quantile_gaussianReal hg₂01] at hle
    linarith
  exact one_div_lt_one_div_of_lt hq₁_pos hq_lt

/-- `distFreeAdaptivityBound` is strictly decreasing on `(1 / 2, 1)`. -/
theorem strictAntiOn_distFreeAdaptivityBound :
    StrictAntiOn distFreeAdaptivityBound (Set.Ioo (1 / 2) 1) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [distFreeAdaptivityBound_def, distFreeAdaptivityBound_def]
  have h1g₂ : 0 < 1 - g₂ := sub_pos.mpr hg₂.2
  have hdiv_lt : 1 / (1 - g₁) < 1 / (1 - g₂) :=
    one_div_lt_one_div_of_lt h1g₂ (by linarith)
  have hdiv₁_gt : 1 < 1 / (1 - g₁) := (one_lt_div (sub_pos.mpr hg₁.2)).mpr (by linarith [hg₁.1])
  have hlog₁_pos : 0 < Real.log (1 / (1 - g₁)) := Real.log_pos hdiv₁_gt
  have hlog_lt : Real.log (1 / (1 - g₁)) < Real.log (1 / (1 - g₂)) :=
    Real.log_lt_log (zero_lt_one.trans hdiv₁_gt) hdiv_lt
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (1 / (1 - g₁))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.log (1 / (1 - g₁))) <
      Real.sqrt (2 * Real.log (1 / (1 - g₂))) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt

/-- As the confidence level `g` approaches `1` from below, `gaussianAdaptivityBound g → 0`. -/
theorem tendsto_gaussianAdaptivityBound_nhdsLT_one :
    Filter.Tendsto gaussianAdaptivityBound (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have htop := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1
  rw [ite_eq_right one_ne_zero] at htop
  have hatTop : Filter.Tendsto (fun g ↦ (ProbabilityTheory.gaussianReal 0 1).quantile g)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp htop
  rw [funext gaussianAdaptivityBound_def]
  exact tendsto_const_nhds.div_atTop hatTop

/-- As the confidence level `g` approaches `1` from below, `distFreeAdaptivityBound g → 0`. -/
theorem tendsto_distFreeAdaptivityBound_nhdsLT_one :
    Filter.Tendsto distFreeAdaptivityBound (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hmem : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
    Ioo_mem_nhdsLT (by norm_num)
  refine squeeze_zero' ?_ ?_ tendsto_gaussianAdaptivityBound_nhdsLT_one
  · filter_upwards [hmem] with g hg using (distFreeAdaptivityBound_pos hg).le
  · filter_upwards [hmem] with g hg using (distFreeAdaptivityBound_lt_gaussianAdaptivityBound hg).le

/-- As the violation tolerance `ε` approaches `0` from above, the standard Gaussian
`(1 - ε)`-quantile diverges to `+∞`. -/
theorem tendsto_quantile_one_sub_nhdsGT_zero :
    Filter.Tendsto (fun ε : ℝ ↦ (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have htop := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1
  rw [ite_eq_right one_ne_zero] at htop
  have hatTop : Filter.Tendsto (fun g ↦ (ProbabilityTheory.gaussianReal 0 1).quantile g)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp htop
  have hsub : Filter.Tendsto (fun ε : ℝ ↦ 1 - ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Filter.Tendsto (fun ε : ℝ ↦ 1 - ε) (nhds 0) (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Set.mem_Iio.mpr (by linarith)
  exact hatTop.comp hsub

/-- As the violation tolerance `ε` approaches `0` from above, the sub-Gaussian Hoeffding radius
`√(2 * log (1 / ε))` diverges to `+∞`. -/
theorem tendsto_sqrt_two_log_inv_nhdsGT_zero :
    Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * Real.log (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ tendsto_quantile_one_sub_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact (quantile_gaussianReal_lt_sqrt_two_log_inv hε).le

/-- Asymptotic sensitivity shrinkage: if `ρ(ε) → +∞` as `ε → 0⁺` and `(z, V)` eventually satisfies
`0 < ρ(ε)` and `a ⬝ᵥ z + ρ(ε) * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b` for `ε > 0` near `0`, then
`a ⬝ᵥ z ≤ b` and `Vᵀ *ᵥ a = d`. -/
theorem mulVec_transpose_eq_of_forall_radius {n p : Type*} [Fintype n] [Fintype p]
    {ρ : ℝ → ℝ} (hρ_lim : Filter.Tendsto ρ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (hfeas : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < ρ ε ∧ a ⬝ᵥ z + ρ ε * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b) :
    a ⬝ᵥ z ≤ b ∧ Vᵀ *ᵥ a = d := by
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε₀, hρ₀, hle₀⟩ := hfeas.exists
  have hnom : a ⬝ᵥ z ≤ b := by
    have hnn : 0 ≤ ρ ε₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ :=
      mul_nonneg hρ₀.le (norm_nonneg _)
    linarith
  have hdiv_lim : Filter.Tendsto (fun ε ↦ (b - a ⬝ᵥ z) / ρ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop hρ_lim
  have hle_zero : ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ 0 := by
    refine ge_of_tendsto hdiv_lim ?_
    filter_upwards [hfeas] with ε ⟨hρε, hrc⟩
    exact (l2Ball_rc_iff_norm_le_div hρε).mp hrc
  have hzero_lp : WithLp.toLp 2 (Vᵀ *ᵥ a - d) = 0 :=
    norm_eq_zero.mp (le_antisymm hle_zero (norm_nonneg _))
  exact ⟨hnom, sub_eq_zero.mp (congrArg WithLp.ofLp hzero_lp)⟩

/-- If the constraint normals `{a i | i : ι}` span `n → ℝ` and `Vᵀ *ᵥ a i = d i` for all `i`, then
`V = 0` holds if and only if `d i = 0` for all `i`. -/
theorem matrix_eq_zero_iff_forall_eq_zero_of_span_eq_top {ι n p : Type*} [Fintype n]
    {a : ι → n → ℝ} (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    {d : ι → p → ℝ} {V : Matrix n p ℝ} (hV : ∀ i, Vᵀ *ᵥ a i = d i) :
    V = 0 ↔ ∀ i, d i = 0 := by
  constructor
  · rintro rfl i
    simpa using (hV i).symm
  · intro hd
    have hker : Submodule.span ℝ (Set.range a) ≤ LinearMap.ker (Matrix.mulVecLin Vᵀ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hV i, hd i]
    rw [hspan] at hker
    classical
    ext j k
    have hj : Matrix.mulVecLin Vᵀ (Pi.single j 1) = 0 :=
      LinearMap.mem_ker.mp (hker Submodule.mem_top)
    have hjk := congrFun hj k
    simpa [Matrix.mulVecLin_apply] using hjk

/-- Static collapse under asymptotically regularized non-negativity: if `ρ(ε) → +∞` as `ε → 0⁺`
and `IsAffineNonnegFeasible (l2BallUncertaintySet (ρ ε)) z V` holds eventually as `ε → 0⁺`, then
`0 ≤ z j` for every `j : n` and `V = 0`. -/
theorem nonneg_and_matrix_eq_zero_of_forall_l2Ball_nonneg {n p : Type*} [Fintype p]
    {ρ : ℝ → ℝ} (hρ_lim : Filter.Tendsto ρ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    {z : n → ℝ} {V : Matrix n p ℝ}
    (hfeas : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      IsAffineNonnegFeasible (l2BallUncertaintySet (ρ ε)) z V) :
    (∀ j : n, 0 ≤ z j) ∧ V = 0 := by
  have hρ_pos : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 < ρ ε :=
    hρ_lim.eventually (Filter.eventually_gt_atTop 0)
  have hrow : ∀ j : n, 0 ≤ z j ∧ ∀ k : p, V j k = 0 := by
    intro j
    let a₁ : Fin 1 → ℝ := fun _ ↦ -1
    let z₁ : Fin 1 → ℝ := fun _ ↦ z j
    let V₁ : Matrix (Fin 1) p ℝ := Matrix.of fun _ k ↦ V j k
    have h₁ : a₁ ⬝ᵥ z₁ ≤ 0 ∧ V₁ᵀ *ᵥ a₁ = 0 := by
      refine mulVec_transpose_eq_of_forall_radius hρ_lim (d := 0) ?_
      filter_upwards [hρ_pos, hfeas] with ε hρε hnn
      have hpt : ∀ u ∈ l2BallUncertaintySet (ρ ε), (V₁ᵀ *ᵥ a₁ - 0) ⬝ᵥ u ≤ 0 - a₁ ⬝ᵥ z₁ := by
        intro u hu
        have huj : 0 ≤ z j + (V *ᵥ u) j := isAffineNonnegFeasible_iff.mp hnn u hu j
        have hdot_u : (V₁ᵀ *ᵥ a₁ - 0) ⬝ᵥ u = -(V *ᵥ u) j := by
          simp [V₁, a₁, Matrix.mulVec, dotProduct]
        have hdot_z : a₁ ⬝ᵥ z₁ = -z j := by simp [a₁, z₁, dotProduct]
        linarith
      have hcs := (forall_mem_l2BallUncertaintySet_dotProduct_le_iff hρε.le _ _).mp hpt
      exact ⟨hρε, by linarith⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · have hz₁ := h₁.1
      simp only [a₁, z₁, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        neg_mul, one_mul, neg_nonpos] at hz₁
      exact hz₁
    · have hk := congrFun h₁.2 k
      simpa [V₁, a₁, Matrix.mulVec, dotProduct] using hk
  exact ⟨fun j ↦ (hrow j).1, Matrix.ext fun j k ↦ (hrow j).2 k⟩

end RegularizationAndLimits

end PaperLib.Optimization
