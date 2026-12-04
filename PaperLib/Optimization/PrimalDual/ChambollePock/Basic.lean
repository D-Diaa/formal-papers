/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Chambolle–Pock Preconditioning Metric, Lyapunov Energy, Saddle KKT Operator, and Steps

Core operator-theoretic and variational foundations for the Chambolle–Pock first-order
primal–dual splitting algorithm on real Hilbert spaces `H₁` and `H₂` coupled by a bounded linear
operator `L : H₁ →L[ℝ] H₂`:
1. the symmetric block preconditioning metric operator `chambollePockMetric` and coupled
   Lyapunov energy `chambollePockEnergy` (half-metric inner-product identity, quadratic
   coercivity, nonnegativity under `τ * σ * ‖L‖ ^ 2 ≤ 1`, and positive-definiteness under
   `τ * σ * ‖L‖ ^ 2 < 1`);
2. the saddle-point KKT monotone operator `chambollePockKKTOp` (maximal monotonicity, Lagrangian
   saddle-point equivalence, and primal optimality), together with the uncoupled (`L = id`)
   saddle predicate `IsPrimalDualSaddle`, Hilbert weak duality, zero-duality-gap primal and dual
   optimality, and necessity of negation in the dual objective;
3. the primal-first and dual-first Chambolle–Pock step maps and iterate sequences — both at unit
   extrapolation `θ = 1` on `WithLp 2 (H₁ × H₂)` (`chambollePockPrimalStep`,
   `chambollePockDualStep`, `chambollePockStep`, `chambollePockIter`,
   `chambollePockDualFirstStep`, `chambollePockDualFirstIter`) and for general extrapolation
   `θ : ℝ` on `H₁ × H₂` (`chambollePockThetaStep`, `chambollePockThetaIter`,
   `chambollePockThetaDualFirstStep`, `chambollePockThetaDualFirstIter`), with exact agreement
   identities at `θ = 1`.

## Main declarations

* Preconditioning metric and Lyapunov energy: `Optimization.chambollePockMetric`,
  `Optimization.isSymmetric_chambollePockMetric`,
  `Optimization.isMetricOperator_chambollePockMetric`, `Optimization.chambollePockEnergy`,
  `Optimization.chambollePockEnergy_eq_half_inner_metric`,
  `Optimization.mul_le_chambollePockEnergy`, `Optimization.chambollePockEnergy_le_mul`,
  `Optimization.chambollePockEnergy_nonneg`, `Optimization.chambollePockEnergy_eq_zero_iff`.
* Saddle KKT operator and uncoupled saddle duality: `Optimization.chambollePockKKTOp`,
  `Optimization.mem_zeroSet_chambollePockKKTOp_iff`,
  `Optimization.isMaximalMonotone_chambollePockKKTOp`,
  `Optimization.isSaddlePoint_of_mem_zeroSet_chambollePockKKTOp`,
  `Optimization.mem_zeroSet_chambollePockKKTOp_of_isSaddlePoint`,
  `Optimization.isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp`,
  `Optimization.IsPrimalDualSaddle`, `Optimization.mem_zeroSet_chambollePockKKTOp_id_iff`,
  `Optimization.neg_add_fenchelConjugate_innerₗ_le_add`,
  `Optimization.isPrimalDualSaddle_iff_mem_subdifferential`,
  `Optimization.isPrimalDualSaddle_iff_duality_gap_zero`,
  `Optimization.IsPrimalDualSaddle.isMinOn_primal`,
  `Optimization.IsPrimalDualSaddle.isMinOn_dual`,
  `Optimization.IsPrimalDualSaddle.zero_mem_subdifferential_add`,
  `Optimization.exists_saddle_primal_add_ne_dual_add`.
* Primal-first and dual-first step maps and iterations:
  `Optimization.chambollePockPrimalStep`, `Optimization.chambollePockDualStep`,
  `Optimization.chambollePockStep`, `Optimization.chambollePockIter`,
  `Optimization.chambollePockDualFirstStep`, `Optimization.chambollePockDualFirstIter`,
  `Optimization.chambollePockThetaStep`, `Optimization.chambollePockThetaIter`,
  `Optimization.chambollePockStep_eq_toLp_thetaStep`,
  `Optimization.chambollePockIter_eq_toLp_thetaIter`,
  `Optimization.chambollePockThetaDualFirstStep`,
  `Optimization.chambollePockThetaDualFirstIter`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

namespace Optimization

private lemma zero_triple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.IsProper (0 : H → EReal) ∧ Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : H → EReal) := by
  refine ⟨TauCeti.isProper_coe (fun _ : H ↦ (0 : ℝ)), ?_, continuous_const.lowerSemicontinuous⟩
  rw [show (0 : H → EReal) = TauCeti.erealIndicator univ from TauCeti.erealIndicator_univ.symm]
  exact TauCeti.convex_epigraph_erealIndicator_iff.2 convex_univ

/-! ### 1. Preconditioning Metric Operator and Coupled Lyapunov Energy -/

section MetricOperator

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The Chambolle–Pock preconditioning metric operator on `H₁ × H₂` given by
`(x, y) ↦ (τ⁻¹ x - L† y, -L x + σ⁻¹ y)`. -/
def chambollePockMetric (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  let p₁ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ :=
    (ContinuousLinearMap.fst ℝ H₁ H₂).comp e.toContinuousLinearMap
  let p₂ : WithLp 2 (H₁ × H₂) →L[ℝ] H₂ :=
    (ContinuousLinearMap.snd ℝ H₁ H₂).comp e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp
    (((1 / τ) • p₁ - L.adjoint.comp p₂).prod (-L.comp p₁ + (1 / σ) • p₂))

/-- Definitional formula for `Optimization.chambollePockMetric`. -/
theorem chambollePockMetric_def (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    chambollePockMetric L τ σ z =
      WithLp.toLp 2 ((1 / τ) • z.ofLp.1 - L.adjoint z.ofLp.2,
        -L z.ofLp.1 + (1 / σ) • z.ofLp.2) := rfl

/-- Evaluation formula for `Optimization.chambollePockMetric`. -/
@[simp, grind =]
theorem chambollePockMetric_apply (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    chambollePockMetric L τ σ z =
      WithLp.toLp 2 ((1 / τ) • z.ofLp.1 - L.adjoint z.ofLp.2,
        -L z.ofLp.1 + (1 / σ) • z.ofLp.2) := rfl

/-- The Chambolle–Pock metric operator is symmetric on `WithLp 2 (H₁ × H₂)` for all `τ, σ : ℝ`. -/
theorem isSymmetric_chambollePockMetric (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) :
    (chambollePockMetric L τ σ).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪chambollePockMetric L τ σ x, y⟫_ℝ = ⟪x, chambollePockMetric L τ σ y⟫_ℝ
  simp only [chambollePockMetric_apply, WithLp.prod_inner_apply, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

private lemma inner_chambollePockMetric_eq (L : H₁ →L[ℝ] H₂) (τ σ : ℝ)
    (z : WithLp 2 (H₁ × H₂)) :
    ⟪z, chambollePockMetric L τ σ z⟫_ℝ =
      (1 / τ) * ‖z.ofLp.1‖ ^ 2 - 2 * ⟪L z.ofLp.1, z.ofLp.2⟫_ℝ + (1 / σ) * ‖z.ofLp.2‖ ^ 2 := by
  simp only [chambollePockMetric_apply, WithLp.prod_inner_apply, inner_sub_right, inner_add_right,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm z.ofLp.2 (L z.ofLp.1)]
  ring

/-- Under `0 < τ`, `0 < σ`, and `τ * σ * ‖L‖ ^ 2 < 1`, `chambollePockMetric L τ σ` is a metric
operator with spectral bounds
`((1 - √(τ * σ) * ‖L‖) * min (1 / τ) (1 / σ), (1 + √(τ * σ) * ‖L‖) * max (1 / τ) (1 / σ))`. -/
theorem isMetricOperator_chambollePockMetric (L : H₁ →L[ℝ] H₂) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖L‖ ^ 2 < 1) :
    MonotoneOperator.IsMetricOperator (chambollePockMetric L τ σ)
      ((1 - Real.sqrt (τ * σ) * ‖L‖) * min (1 / τ) (1 / σ))
      ((1 + Real.sqrt (τ * σ) * ‖L‖) * max (1 / τ) (1 / σ)) := by
  set r : ℝ := Real.sqrt (τ * σ) * ‖L‖
  have hr_nn : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L)
  have hr_lt_one : r < 1 := by
    have hr_sq : r ^ 2 = τ * σ * ‖L‖ ^ 2 := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (mul_pos hτ hσ).le]
    nlinarith [hr_nn, show r ^ 2 < 1 ^ 2 by simpa [hr_sq] using hstep]
  have hpos_lower : 0 < (1 - r) * min (1 / τ) (1 / σ) :=
    mul_pos (sub_pos.mpr hr_lt_one) (lt_min (one_div_pos.mpr hτ) (one_div_pos.mpr hσ))
  have hcross (z : WithLp 2 (H₁ × H₂)) :
      2 * |⟪L z.ofLp.1, z.ofLp.2⟫_ℝ| ≤
        r * ((1 / τ) * ‖z.ofLp.1‖ ^ 2 + (1 / σ) * ‖z.ofLp.2‖ ^ 2) := by
    set u : ℝ := ‖z.ofLp.1‖ / Real.sqrt τ; set v : ℝ := ‖z.ofLp.2‖ / Real.sqrt σ
    have hsqrtτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    have hsqrtσ : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
    have hcs : |⟪L z.ofLp.1, z.ofLp.2⟫_ℝ| ≤ ‖L‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖ :=
      (abs_real_inner_le_norm (L z.ofLp.1) z.ofLp.2).trans
        (mul_le_mul_of_nonneg_right (L.le_opNorm z.ofLp.1) (norm_nonneg _))
    have huv : ‖L‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖ = r * (u * v) := by
      dsimp only [r, u, v]; rw [Real.sqrt_mul hτ.le]; field_simp [hsqrtτ.ne', hsqrtσ.ne']
    have hu_sq : u ^ 2 = (1 / τ) * ‖z.ofLp.1‖ ^ 2 := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt hτ.le]; ring
    have hv_sq : v ^ 2 = (1 / σ) * ‖z.ofLp.2‖ ^ 2 := by
      dsimp only [v]; rw [div_pow, Real.sq_sqrt hσ.le]; ring
    have h2uv : 2 * (u * v) ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    calc 2 * |⟪L z.ofLp.1, z.ofLp.2⟫_ℝ|
        ≤ r * (2 * (u * v)) := by linarith [hcs, huv]
      _ ≤ r * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left h2uv hr_nn
      _ = r * ((1 / τ) * ‖z.ofLp.1‖ ^ 2 + (1 / σ) * ‖z.ofLp.2‖ ^ 2) := by rw [hu_sq, hv_sq]
  refine ⟨isSymmetric_chambollePockMetric L τ σ, hpos_lower, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hquad_ge : min (1 / τ) (1 / σ) * ‖z‖ ^ 2 ≤
        (1 / τ) * ‖z.ofLp.1‖ ^ 2 + (1 / σ) * ‖z.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [inner_chambollePockMetric_eq]
    linarith [le_abs_self ⟪L z.ofLp.1, z.ofLp.2⟫_ℝ, hcross z,
      mul_le_mul_of_nonneg_left hquad_ge (sub_nonneg.mpr hr_lt_one.le)]
  · have hquad_le : (1 / τ) * ‖z.ofLp.1‖ ^ 2 + (1 / σ) * ‖z.ofLp.2‖ ^ 2 ≤
        max (1 / τ) (1 / σ) * ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [inner_chambollePockMetric_eq]
    linarith [neg_le_abs ⟪L z.ofLp.1, z.ofLp.2⟫_ℝ, hcross z,
      mul_le_mul_of_nonneg_left hquad_le (show 0 ≤ 1 + r by linarith [hr_nn])]

end MetricOperator

section LyapunovEnergy

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Chambolle–Pock Lyapunov energy** at `(x, y)` relative to `(xStar, yStar)` coupled by
`L : H₁ →L[ℝ] H₂` with step sizes `τ, σ : ℝ≥0`:
`‖x - xStar‖ ^ 2 / (2 * τ) + ‖y - yStar‖ ^ 2 / (2 * σ) - ⟪L (x - xStar), y - yStar⟫`. -/
def chambollePockEnergy (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0)
    (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) : ℝ :=
  ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) -
    ⟪L (x - xStar), y - yStar⟫_ℝ

/-- Defining formula of `Optimization.chambollePockEnergy`. -/
theorem chambollePockEnergy_def (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0)
    (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    chambollePockEnergy L τ σ x y xStar yStar =
      ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) -
        ⟪L (x - xStar), y - yStar⟫_ℝ := rfl

/-- Uncoupled (`L = ContinuousLinearMap.id ℝ H₁`) formula of `Optimization.chambollePockEnergy`. -/
theorem chambollePockEnergy_id_apply (τ σ : ℝ≥0) (x y xStar yStar : H₁) :
    chambollePockEnergy (ContinuousLinearMap.id ℝ H₁) τ σ x y xStar yStar =
      ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) -
        ⟪x - xStar, y - yStar⟫_ℝ := rfl

/-- Exact identification of `chambollePockEnergy` with half the quadratic form of
`chambollePockMetric`. -/
theorem chambollePockEnergy_eq_half_inner_metric [CompleteSpace H₁] [CompleteSpace H₂]
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    chambollePockEnergy L τ σ x y xStar yStar =
      (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (x - xStar, y - yStar),
        chambollePockMetric L (τ : ℝ) (σ : ℝ) (WithLp.toLp 2 (x - xStar, y - yStar))⟫_ℝ := by
  rw [inner_chambollePockMetric_eq, chambollePockEnergy_def, WithLp.ofLp_toLp]; ring

/-- Diagonal vanishing of `Optimization.chambollePockEnergy`. -/
@[simp, grind =]
theorem chambollePockEnergy_self (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (xStar : H₁) (yStar : H₂) :
    chambollePockEnergy L τ σ xStar yStar xStar yStar = 0 := by
  simp [chambollePockEnergy_def]

/-- Symmetry of `chambollePockEnergy` under swapping `(x, y)` and `(xStar, yStar)`. -/
theorem chambollePockEnergy_symm (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0)
    (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    chambollePockEnergy L τ σ x y xStar yStar =
      chambollePockEnergy L τ σ xStar yStar x y := by
  simp only [chambollePockEnergy_def, norm_sub_rev x xStar, norm_sub_rev y yStar]
  rw [← neg_sub xStar x, map_neg, ← neg_sub yStar y, inner_neg_neg]

/-- Continuity of `p ↦ chambollePockEnergy L τ σ p.1 p.2 xStar yStar` on `H₁ × H₂`. -/
theorem continuous_chambollePockEnergy (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (xStar : H₁) (yStar : H₂) :
    Continuous (fun p : H₁ × H₂ ↦ chambollePockEnergy L τ σ p.1 p.2 xStar yStar) := by
  have h1 : Continuous (fun p : H₁ × H₂ ↦ ‖p.1 - xStar‖ ^ 2 / (2 * (τ : ℝ))) :=
    (((continuous_fst.sub continuous_const).norm).pow 2).div_const _
  have h2 : Continuous (fun p : H₁ × H₂ ↦ ‖p.2 - yStar‖ ^ 2 / (2 * (σ : ℝ))) :=
    (((continuous_snd.sub continuous_const).norm).pow 2).div_const _
  have h3 : Continuous (fun p : H₁ × H₂ ↦ ⟪L (p.1 - xStar), p.2 - yStar⟫_ℝ) :=
    (L.continuous.comp (continuous_fst.sub continuous_const)).inner
      (continuous_snd.sub continuous_const)
  exact (h1.add h2).sub h3

/-- Coercive lower bound on `chambollePockEnergy`:
`(1 - √(τ * σ) * ‖L‖) * (‖x - xStar‖ ^ 2 / (2 * τ) + ‖y - yStar‖ ^ 2 / (2 * σ)) ≤
  chambollePockEnergy L τ σ x y xStar yStar`. -/
theorem mul_le_chambollePockEnergy (L : H₁ →L[ℝ] H₂) {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    (1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖) *
        (‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ))) ≤
      chambollePockEnergy L τ σ x y xStar yStar := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hcs : ⟪L (x - xStar), y - yStar⟫_ℝ ≤ ‖L‖ * ‖x - xStar‖ * ‖y - yStar‖ :=
    (real_inner_le_norm (L (x - xStar)) (y - yStar)).trans
      (mul_le_mul_of_nonneg_right (L.le_opNorm (x - xStar)) (norm_nonneg _))
  set a := ‖x - xStar‖ / Real.sqrt (τ : ℝ); set b := ‖y - yStar‖ / Real.sqrt (σ : ℝ)
  have hs : 0 < Real.sqrt ((τ : ℝ) * (σ : ℝ)) := Real.sqrt_pos.2 (mul_pos hτ' hσ')
  have hmul := mul_le_mul_of_nonneg_left
    (show 2 * (a * b) ≤ a ^ 2 + b ^ 2 by nlinarith [sq_nonneg (a - b)])
    (mul_nonneg hs.le (norm_nonneg L))
  have hlhs : Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ * (2 * (a * b)) =
      2 * (‖L‖ * ‖x - xStar‖ * ‖y - yStar‖) := by
    simp only [a, b, div_mul_div_comm, ← Real.sqrt_mul hτ'.le]
    have hsne : Real.sqrt ((τ : ℝ) * (σ : ℝ)) ≠ 0 := hs.ne'; field_simp
  have hrhs : Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ * (a ^ 2 + b ^ 2) =
      2 * (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ *
        (‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)))) := by
    simp only [a, b, div_pow, Real.sq_sqrt hτ'.le, Real.sq_sqrt hσ'.le]; ring
  rw [hlhs, hrhs] at hmul; rw [chambollePockEnergy_def]; linarith

/-- Upper quadratic bound on `chambollePockEnergy` for `0 < τ` and `0 < σ`. -/
theorem chambollePockEnergy_le_mul (L : H₁ →L[ℝ] H₂) {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    chambollePockEnergy L τ σ x y xStar yStar ≤
      (1 + Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖) *
        (‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ))) := by
  have hlow := mul_le_chambollePockEnergy L hτ hσ x (-y) xStar (-yStar)
  rw [chambollePockEnergy_def] at hlow ⊢
  rw [show -y - -yStar = -(y - yStar) by abel, norm_neg, inner_neg_right] at hlow; linarith

private lemma sqrt_mul_opNorm_le_one {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 ≤ 1) : Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ ≤ 1 := by
  have hsq : (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg τ.coe_nonneg σ.coe_nonneg)]; exact hstep
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L)), ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hsq

private lemma sqrt_mul_opNorm_lt_one {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1) : Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ < 1 := by
  have hsq : (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖) ^ 2 < 1 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg τ.coe_nonneg σ.coe_nonneg)]; exact hstep
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L)), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Nonnegativity of `chambollePockEnergy` whenever `0 < τ`, `0 < σ`, and `τ * σ * ‖L‖ ^ 2 ≤ 1`. -/
theorem chambollePockEnergy_nonneg {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 ≤ 1)
    (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    0 ≤ chambollePockEnergy L τ σ x y xStar yStar :=
  (mul_nonneg (sub_nonneg.2 (sqrt_mul_opNorm_le_one hstep)) (by positivity)).trans
    (mul_le_chambollePockEnergy L hτ hσ x y xStar yStar)

private lemma eq_zero_of_norm_sq_div_le_zero {E : Type*} [NormedAddCommGroup E]
    {v : E} {μ : ℝ} (hμ : 0 < μ) (hle : ‖v‖ ^ 2 / (2 * μ) ≤ 0) : v = 0 := by
  rw [div_le_iff₀ (by positivity), zero_mul] at hle
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))

/-- Positive-definiteness of `chambollePockEnergy` whenever `0 < τ`, `0 < σ`, and
`τ * σ * ‖L‖ ^ 2 < 1`: `chambollePockEnergy L τ σ x y xStar yStar = 0 ↔ x = xStar ∧ y = yStar`. -/
theorem chambollePockEnergy_eq_zero_iff {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1)
    {x : H₁} {y : H₂} {xStar : H₁} {yStar : H₂} :
    chambollePockEnergy L τ σ x y xStar yStar = 0 ↔ x = xStar ∧ y = yStar := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, chambollePockEnergy_self]⟩
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hsum : ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) ≤ 0 :=
    nonpos_of_mul_nonpos_right (h0 ▸ mul_le_chambollePockEnergy L hτ hσ x y xStar yStar)
      (sub_pos.2 (sqrt_mul_opNorm_lt_one hstep))
  have hx_nn : 0 ≤ ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  have hy_nn : 0 ≤ ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) := by positivity
  exact ⟨sub_eq_zero.1 (eq_zero_of_norm_sq_div_le_zero hτ' (by linarith)),
    sub_eq_zero.1 (eq_zero_of_norm_sq_div_le_zero hσ' (by linarith))⟩

end LyapunovEnergy

/-! ### 2. Saddle-Point KKT Operator, Uncoupled Saddle Predicate, and Zero-Gap Duality -/

section SaddleOperator

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The primal–dual saddle KKT monotone operator
`𝒯(x, y) := (∂F(x) + L† y) × (∂G*(y) - L x)` on `WithLp 2 (H₁ × H₂)`. -/
def chambollePockKKTOp (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (z : WithLp 2 (H₁ × H₂)) : Set (WithLp 2 (H₁ × H₂)) :=
  {z' | z'.ofLp.1 - L.adjoint z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₁) F z.ofLp.1 ∧
    z'.ofLp.2 + L z.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H₂) GStar z.ofLp.2}

/-- Definitional unfolding of `Optimization.chambollePockKKTOp`. -/
theorem chambollePockKKTOp_def (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (z : WithLp 2 (H₁ × H₂)) :
    chambollePockKKTOp F GStar L z =
      {z' | z'.ofLp.1 - L.adjoint z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₁) F z.ofLp.1 ∧
        z'.ofLp.2 + L z.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H₂) GStar z.ofLp.2} := rfl

/-- Membership characterization for `Optimization.chambollePockKKTOp`. -/
@[simp, grind =]
theorem mem_chambollePockKKTOp_iff {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {z z' : WithLp 2 (H₁ × H₂)} :
    z' ∈ chambollePockKKTOp F GStar L z ↔
      z'.ofLp.1 - L.adjoint z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₁) F z.ofLp.1 ∧
        z'.ofLp.2 + L z.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H₂) GStar z.ofLp.2 :=
  Iff.rfl

/-- Characterization of `zeroSet (chambollePockKKTOp F GStar L)` as the KKT saddle inclusions
`-L† y* ∈ ∂F(x*)` and `L x* ∈ ∂G*(y*)`. -/
theorem mem_zeroSet_chambollePockKKTOp_iff {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {z : WithLp 2 (H₁ × H₂)} :
    z ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) ↔
      -L.adjoint z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₁) F z.ofLp.1 ∧
        L z.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H₂) GStar z.ofLp.2 := by
  simp only [MonotoneOperator.mem_zeroSet_iff, mem_chambollePockKKTOp_iff, WithLp.ofLp_zero,
    Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]

private def prodPairOp {E₁ E₂ : Type*} (A₁ : E₁ → Set E₁) (A₂ : E₂ → Set E₂)
    (z : WithLp 2 (E₁ × E₂)) : Set (WithLp 2 (E₁ × E₂)) :=
  {w | w.ofLp.1 ∈ A₁ z.ofLp.1 ∧ w.ofLp.2 ∈ A₂ z.ofLp.2}

private lemma isMaximalMonotone_prodPairOp {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (h₁ : IsMaximalMonotone A₁) (h₂ : IsMaximalMonotone A₂) :
    IsMaximalMonotone (prodPairOp A₁ A₂) := by
  rw [isMaximalMonotone_iff_surjective_id_add]
  refine ⟨fun x y u v hu hv ↦ ?_, fun y ↦ ?_⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    exact add_nonneg (h₁.isSetMonotone hu.1 hv.1) (h₂.isSetMonotone hu.2 hv.2)
  · obtain ⟨x₁, hx₁⟩ := h₁.surjective_id_add y.ofLp.1
    obtain ⟨x₂, hx₂⟩ := h₂.surjective_id_add y.ofLp.2
    exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

/-- **Maximal monotonicity of `chambollePockKKTOp`**: for proper, epigraph-convex, lower
semicontinuous potentials `F` and `GStar`, `chambollePockKKTOp F GStar L` is maximally monotone on
`WithLp 2 (H₁ × H₂)`. -/
theorem isMaximalMonotone_chambollePockKKTOp {F : H₁ → EReal} {GStar : H₂ → EReal}
    (L : H₁ →L[ℝ] H₂) (hF : IsProperPotential F)
    (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hGStar : IsProperPotential GStar)
    (hGStar_conv : Convex ℝ {q : H₂ × ℝ | GStar q.1 ≤ q.2})
    (hGStar_lsc : LowerSemicontinuous GStar) :
    IsMaximalMonotone (chambollePockKKTOp F GStar L) := by
  let D := prodPairOp (TauCeti.subdifferential (innerₗ H₁) F)
    (TauCeti.subdifferential (innerₗ H₂) GStar)
  have hD : IsMaximalMonotone D := isMaximalMonotone_prodPairOp
    (isMaximalMonotone_subdifferential hF hF_conv hF_lsc)
    (isMaximalMonotone_subdifferential hGStar hGStar_conv hGStar_lsc)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  let p₁ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ :=
    (ContinuousLinearMap.fst ℝ H₁ H₂).comp e.toContinuousLinearMap
  let p₂ : WithLp 2 (H₁ × H₂) →L[ℝ] H₂ :=
    (ContinuousLinearMap.snd ℝ H₁ H₂).comp e.toContinuousLinearMap
  let S : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
    e.symm.toContinuousLinearMap.comp ((L.adjoint.comp p₂).prod (-L.comp p₁))
  have hS_apply (z : WithLp 2 (H₁ × H₂)) :
      S z = WithLp.toLp 2 (L.adjoint z.ofLp.2, -L z.ofLp.1) := rfl
  have hS : ∀ z : WithLp 2 (H₁ × H₂), 0 ≤ ⟪z, S z⟫_ℝ := fun z ↦ by
    have h0 : ⟪z, S z⟫_ℝ = 0 := by
      simp only [hS_apply, WithLp.prod_inner_apply, inner_neg_right,
        ContinuousLinearMap.adjoint_inner_right]
      linarith [real_inner_comm (L z.ofLp.1) z.ofLp.2]
    exact h0.ge
  have heq : chambollePockKKTOp F GStar L = opAdd D (ofFun S) := by
    funext z; ext z'
    simp only [mem_chambollePockKKTOp_iff, mem_opAdd_iff, mem_ofFun_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨z' - S z, ⟨by simpa [WithLp.ofLp_sub, hS_apply] using h1,
        by simpa [WithLp.ofLp_sub, hS_apply, sub_neg_eq_add] using h2⟩,
      S z, rfl, sub_add_cancel z' (S z)⟩, ?_⟩
    rintro ⟨w, ⟨hw1, hw2⟩, _, rfl, rfl⟩
    exact ⟨by simpa [WithLp.ofLp_add, hS_apply] using hw1,
      by simpa [WithLp.ofLp_add, hS_apply] using hw2⟩
  rw [heq]; exact hD.add_continuousLinearMap hS

/-- Every zero `(x*, y*) ∈ zeroSet (chambollePockKKTOp F GStar L)` has finite values
`F x*, GStar y*` and satisfies the primal–dual Lagrangian saddle-point inequalities. -/
theorem isSaddlePoint_of_mem_zeroSet_chambollePockKKTOp {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {zStar : WithLp 2 (H₁ × H₂)}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L)) :
    F zStar.ofLp.1 ≠ ⊤ ∧ F zStar.ofLp.1 ≠ ⊥ ∧
      GStar zStar.ofLp.2 ≠ ⊤ ∧ GStar zStar.ofLp.2 ≠ ⊥ ∧
      (∀ y : H₂, F zStar.ofLp.1 + (⟪L zStar.ofLp.1, y⟫_ℝ : EReal) - GStar y ≤
        F zStar.ofLp.1 + (⟪L zStar.ofLp.1, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2) ∧
      (∀ x : H₁, F zStar.ofLp.1 + (⟪L zStar.ofLp.1, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2 ≤
        F x + (⟪L x, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2) := by
  obtain ⟨hF_sub, hG_sub⟩ := mem_zeroSet_chambollePockKKTOp_iff.mp hzStar
  set xStar := zStar.ofLp.1; set yStar := zStar.ofLp.2
  have hFx_top := TauCeti.ne_top_of_mem_subdifferential _ hF_sub
  have hFx_bot := TauCeti.ne_bot_of_mem_subdifferential _ hF_sub
  have hGy_top := TauCeti.ne_top_of_mem_subdifferential _ hG_sub
  have hGy_bot := TauCeti.ne_bot_of_mem_subdifferential _ hG_sub
  have ha : F xStar = ((F xStar).toReal : EReal) := (EReal.coe_toReal hFx_top hFx_bot).symm
  have hb : GStar yStar = ((GStar yStar).toReal : EReal) := (EReal.coe_toReal hGy_top hGy_bot).symm
  refine ⟨hFx_top, hFx_bot, hGy_top, hGy_bot, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hy_bot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hG_sub y
    rcases eq_or_ne (GStar y) ⊤ with hy_top | hy_top
    · rw [ha, hb, hy_top, ← EReal.coe_add, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
    · have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hG_sub hy_top
      rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right] at hineq
      rw [ha, hb, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  · have hx_bot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hF_sub x
    rcases eq_or_ne (F x) ⊤ with hx_top | hx_top
    · rw [hx_top, EReal.top_add_coe, hb, EReal.top_sub_coe]; exact le_top
    · have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hF_sub hx_top
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, inner_sub_left] at hineq
      rw [ha, hb, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith

/-- Converse saddle-point characterization: if `F x*` and `GStar y*` are finite and both
Lagrangian saddle-point inequalities hold at `(x*, y*)`, then `(x*, y*)` lies in
`zeroSet (chambollePockKKTOp F GStar L)`. -/
theorem mem_zeroSet_chambollePockKKTOp_of_isSaddlePoint {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {zStar : WithLp 2 (H₁ × H₂)}
    (hFx_top : F zStar.ofLp.1 ≠ ⊤) (hFx_bot : F zStar.ofLp.1 ≠ ⊥)
    (hGy_top : GStar zStar.ofLp.2 ≠ ⊤) (hGy_bot : GStar zStar.ofLp.2 ≠ ⊥)
    (hDual : ∀ y : H₂, F zStar.ofLp.1 + (⟪L zStar.ofLp.1, y⟫_ℝ : EReal) - GStar y ≤
      F zStar.ofLp.1 + (⟪L zStar.ofLp.1, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2)
    (hPrimal : ∀ x : H₁,
      F zStar.ofLp.1 + (⟪L zStar.ofLp.1, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2 ≤
        F x + (⟪L x, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2) :
    zStar ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) := by
  set xStar := zStar.ofLp.1; set yStar := zStar.ofLp.2
  have ha : F xStar = ((F xStar).toReal : EReal) := (EReal.coe_toReal hFx_top hFx_bot).symm
  have hb : GStar yStar = ((GStar yStar).toReal : EReal) := (EReal.coe_toReal hGy_top hGy_bot).symm
  rw [mem_zeroSet_chambollePockKKTOp_iff]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hFx_bot, hFx_top, fun x ↦ ?_⟩
    have hpx := hPrimal x; rw [ha, hb, ← EReal.coe_add, ← EReal.coe_sub] at hpx
    induction hfx : F x with
    | bot =>
      rw [hfx, EReal.bot_add, EReal.bot_sub, le_bot_iff] at hpx
      exact False.elim (EReal.coe_ne_bot _ hpx)
    | top => exact le_top
    | coe r =>
      rw [hfx, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hpx
      rw [ha, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_neg_right,
        ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left]; linarith
  · rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hGy_bot, hGy_top, fun y ↦ ?_⟩
    have hdy := hDual y; rw [ha, hb, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub] at hdy
    induction hgy : GStar y with
    | bot =>
      rw [hgy, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        top_le_iff] at hdy
      exact False.elim (EReal.coe_ne_top _ hdy)
    | top => exact le_top
    | coe s =>
      rw [hgy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hdy
      rw [hb, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm,
        inner_sub_right]; linarith

/-- **Primal optimality from saddle KKT zeros**: if `G` is proper, epigraph-convex, and lower
semicontinuous and `(x*, y*) ∈ zeroSet (chambollePockKKTOp F G* L)`, then `x*` globally minimizes
`x ↦ F x + G (L x)` on `H₁`. -/
theorem isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp {F : H₁ → EReal} {G : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} (hG : IsProperPotential G)
    (hG_conv : Convex ℝ {q : H₂ × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {zStar : WithLp 2 (H₁ × H₂)}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (chambollePockKKTOp F (TauCeti.fenchelConjugate (innerₗ H₂) G) L)) :
    IsMinOn (fun x ↦ F x + G (L x)) Set.univ zStar.ofLp.1 := by
  obtain ⟨hF_sub, hGStar_sub⟩ := mem_zeroSet_chambollePockKKTOp_iff.mp hzStar
  set xStar := zStar.ofLp.1; set yStar := zStar.ofLp.2
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hG_conv hG_lsc hG.ne_bot
  have hG_sub : yStar ∈ TauCeti.subdifferential (innerₗ H₂) G (L xStar) :=
    (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₂)
      (by simpa only [flip_innerₗ] using congrFun hbiconj (L xStar))).mp
      (by simpa only [flip_innerₗ] using hGStar_sub)
  rw [isMinOn_univ_iff]; intro x
  have hFx_bot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hF_sub x
  have hGx_bot := hG.ne_bot (L x)
  have hFxs_top := TauCeti.ne_top_of_mem_subdifferential _ hF_sub
  have hFxs_bot := TauCeti.ne_bot_of_mem_subdifferential _ hF_sub
  have hGxs_top := TauCeti.ne_top_of_mem_subdifferential _ hG_sub
  have hGxs_bot := TauCeti.ne_bot_of_mem_subdifferential _ hG_sub
  rcases eq_or_ne (F x) ⊤ with hFx_top | hFx_top
  · rw [hFx_top, EReal.top_add_of_ne_bot hGx_bot]; exact le_top
  rcases eq_or_ne (G (L x)) ⊤ with hGx_top | hGx_top
  · rw [hGx_top, EReal.add_top_of_ne_bot hFx_bot]; exact le_top
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hF_sub hFx_top
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hG_sub hGx_top
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at h1
  rw [innerₗ_apply_apply, ← map_sub L x xStar] at h2
  rw [← EReal.coe_toReal hFxs_top hFxs_bot, ← EReal.coe_toReal hGxs_top hGxs_bot,
    ← EReal.coe_toReal hFx_top hFx_bot, ← EReal.coe_toReal hGx_top hGx_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

end SaddleOperator

section UncoupledSaddleDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair `(y, σ) : H × H` is a *primal–dual saddle point* for `φ, ψ : H → EReal` with respect to
the inner-product pairing if `-σ ∈ ∂φ(y)` and `y ∈ ∂ψ*(σ)`. -/
def IsPrimalDualSaddle (φ ψ : H → EReal) (y σ : H) : Prop :=
  -σ ∈ TauCeti.subdifferential (innerₗ H) φ y ∧
    y ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) ψ) σ

/-- Defining equivalence of `Optimization.IsPrimalDualSaddle`. -/
theorem isPrimalDualSaddle_def (φ ψ : H → EReal) (y σ : H) :
    IsPrimalDualSaddle φ ψ y σ ↔
      -σ ∈ TauCeti.subdifferential (innerₗ H) φ y ∧
        y ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) ψ) σ :=
  Iff.rfl

/-- `simp`-normal unfolding of `Optimization.IsPrimalDualSaddle`. -/
@[simp, grind =]
theorem isPrimalDualSaddle_iff {φ ψ : H → EReal} {y σ : H} :
    IsPrimalDualSaddle φ ψ y σ ↔
      -σ ∈ TauCeti.subdifferential (innerₗ H) φ y ∧
        y ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) ψ) σ :=
  Iff.rfl

/-- Identification of `IsPrimalDualSaddle φ ψ y σ` with membership of `(y, σ)` in
`zeroSet (chambollePockKKTOp φ ψ* (ContinuousLinearMap.id ℝ H))`. -/
theorem mem_zeroSet_chambollePockKKTOp_id_iff [CompleteSpace H] {φ ψ : H → EReal} {y σ : H} :
    WithLp.toLp 2 (y, σ) ∈ MonotoneOperator.zeroSet
        (chambollePockKKTOp φ (TauCeti.fenchelConjugate (innerₗ H) ψ)
          (ContinuousLinearMap.id ℝ H)) ↔
      IsPrimalDualSaddle φ ψ y σ := by
  simp [ContinuousLinearMap.adjoint_id]

/-- **Hilbert-space weak duality** for `φ + ψ`: whenever `φ` and `ψ` never take `⊥`, every
`y, σ : H` satisfy `-(φ*(-σ) + ψ*(σ)) ≤ φ y + ψ y`. -/
theorem neg_add_fenchelConjugate_innerₗ_le_add {φ ψ : H → EReal}
    (hφ : ∀ z, φ z ≠ ⊥) (hψ : ∀ z, ψ z ≠ ⊥) (y σ : H) :
    -(TauCeti.fenchelConjugate (innerₗ H) φ (-σ) + TauCeti.fenchelConjugate (innerₗ H) ψ σ) ≤
      φ y + ψ y := by
  rcases eq_or_ne (φ y) ⊤ with hφy | hφy
  · rw [hφy, EReal.top_add_of_ne_bot (hψ y)]; exact le_top
  rcases eq_or_ne (ψ y) ⊤ with hψy | hψy
  · rw [hψy, EReal.add_top_of_ne_bot (hφ y)]; exact le_top
  have hr₁ := (EReal.coe_toReal hφy (hφ y)).symm
  have hr₂ := (EReal.coe_toReal hψy (hψ y)).symm
  have h₁ := TauCeti.sub_le_fenchelConjugate (innerₗ H) φ y (-σ)
  have h₂ := TauCeti.sub_le_fenchelConjugate (innerₗ H) ψ y σ
  rw [innerₗ_apply_apply, inner_neg_right, hr₁, ← EReal.coe_sub] at h₁
  rw [innerₗ_apply_apply, hr₂, ← EReal.coe_sub] at h₂
  have hsum := add_le_add h₁ h₂
  rw [← EReal.coe_add, show (-⟪y, σ⟫_ℝ - (φ y).toReal) + (⟪y, σ⟫_ℝ - (ψ y).toReal) =
    -((φ y).toReal + (ψ y).toReal) by ring, EReal.coe_neg] at hsum
  have hneg := EReal.neg_le_neg_iff.2 hsum
  rwa [neg_neg, EReal.coe_add, ← hr₁, ← hr₂] at hneg

/-- Equivalent subdifferential form of `IsPrimalDualSaddle` under Fenchel–Moreau biconjugation:
for proper lower semicontinuous convex `ψ`, `IsPrimalDualSaddle φ ψ y σ ↔ -σ ∈ ∂φ(y) ∧ σ ∈ ∂ψ(y)`.
-/
theorem isPrimalDualSaddle_iff_mem_subdifferential [CompleteSpace H] {φ ψ : H → EReal}
    (hψ : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) {y σ : H} :
    IsPrimalDualSaddle φ ψ y σ ↔
      -σ ∈ TauCeti.subdifferential (innerₗ H) φ y ∧ σ ∈ TauCeti.subdifferential (innerₗ H) ψ y := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H).flip
      (TauCeti.fenchelConjugate (innerₗ H) ψ) y = ψ y := by
    rw [flip_innerₗ]
    exact congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hψ_conv hψ_lsc hψ.ne_bot) y
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H) (f := ψ) (y := σ) hbiconj
  rw [flip_innerₗ] at hrec; rw [isPrimalDualSaddle_iff, hrec]

/-- **Zero-duality-gap characterization of primal–dual saddle points:** on a Hilbert space `H`, for
proper `φ` and proper lower semicontinuous convex `ψ`, `IsPrimalDualSaddle φ ψ y σ` holds iff
`φ y`, `ψ y`, `φ*(-σ)`, and `ψ*(σ)` are all `≠ ⊤` and `φ y + ψ y = -(φ*(-σ) + ψ*(σ))`. -/
theorem isPrimalDualSaddle_iff_duality_gap_zero [CompleteSpace H] {φ ψ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hψ : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ) {y σ : H} :
    IsPrimalDualSaddle φ ψ y σ ↔
      φ y ≠ ⊤ ∧ ψ y ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ H) φ (-σ) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ H) ψ σ ≠ ⊤ ∧
        φ y + ψ y =
          -(TauCeti.fenchelConjugate (innerₗ H) φ (-σ) +
            TauCeti.fenchelConjugate (innerₗ H) ψ σ) := by
  rw [isPrimalDualSaddle_iff_mem_subdifferential hψ hψ_conv hψ_lsc]
  have hkt := TauCeti.kuhn_tucker_fenchel_iff (innerₗ H) (innerₗ H) LinearMap.id LinearMap.id
    (fun _ _ ↦ rfl) hφ.ne_bot hψ.ne_bot y (-σ)
  simp only [LinearMap.id_apply, neg_neg] at hkt; rw [← hkt]
  refine ⟨fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩,
    fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩⟩ <;>
  · rw [hgap, ← EReal.coe_toReal h3 (TauCeti.fenchelConjugate_ne_bot (innerₗ H) h1 (-σ)),
      ← EReal.coe_toReal h4 (TauCeti.fenchelConjugate_ne_bot (innerₗ H) h2 σ)]; norm_cast; ring

/-- Any primal–dual saddle point `(y, σ)` globally minimizes `z ↦ φ z + ψ z`. -/
theorem IsPrimalDualSaddle.isMinOn_primal [CompleteSpace H] {φ ψ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hψ : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    {y σ : H} (hsad : IsPrimalDualSaddle φ ψ y σ) :
    IsMinOn (fun z ↦ φ z + ψ z) univ y := by
  obtain ⟨_, _, _, _, hgap⟩ := (isPrimalDualSaddle_iff_duality_gap_zero hφ hψ hψ_conv hψ_lsc).1 hsad
  exact isMinOn_univ_iff.2 fun z ↦
    hgap ▸ neg_add_fenchelConjugate_innerₗ_le_add hφ.ne_bot hψ.ne_bot z σ

/-- Any primal–dual saddle point `(y, σ)` globally minimizes `ξ ↦ φ*(-ξ) + ψ*(ξ)`. -/
theorem IsPrimalDualSaddle.isMinOn_dual [CompleteSpace H] {φ ψ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hψ : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    {y σ : H} (hsad : IsPrimalDualSaddle φ ψ y σ) :
    IsMinOn (fun ξ ↦ TauCeti.fenchelConjugate (innerₗ H) φ (-ξ) +
      TauCeti.fenchelConjugate (innerₗ H) ψ ξ) univ σ := by
  obtain ⟨_, _, _, _, hgap⟩ := (isPrimalDualSaddle_iff_duality_gap_zero hφ hψ hψ_conv hψ_lsc).1 hsad
  exact isMinOn_univ_iff.2 fun ξ ↦ EReal.neg_le_neg_iff.1
    (hgap ▸ neg_add_fenchelConjugate_innerₗ_le_add hφ.ne_bot hψ.ne_bot y ξ)

/-- At any primal–dual saddle point `(y, σ)`, `0 ∈ ∂(φ + ψ)(y)`. -/
theorem IsPrimalDualSaddle.zero_mem_subdifferential_add [CompleteSpace H] {φ ψ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hψ : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    {y σ : H} (hsad : IsPrimalDualSaddle φ ψ y σ) :
    (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ φ z + ψ z) y := by
  obtain ⟨hφy, hψy, _, _, _⟩ :=
    (isPrimalDualSaddle_iff_duality_gap_zero hφ hψ hψ_conv hψ_lsc).1 hsad
  exact (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
    (TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot z, hψ.ne_bot z⟩,
      y, EReal.add_ne_top hφy hψy⟩) y).2 (hsad.isMinOn_primal hφ hψ hψ_conv hψ_lsc)

/-- **Necessity of negation in the duality-gap identity:** on `ℝ`, with `φ y = 1` and `ψ y = 0`,
`(0, 0)` is a primal–dual saddle point of two proper lower semicontinuous convex functionals with
`φ 0 + ψ 0 = 1`, whereas `φ*(-0) + ψ*(0) = -1 ≠ 1`. -/
theorem exists_saddle_primal_add_ne_dual_add :
    ∃ (φ ψ : ℝ → EReal) (y σ : ℝ),
      TauCeti.IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      TauCeti.IsProper ψ ∧ Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ ∧
      IsPrimalDualSaddle φ ψ y σ ∧ φ y + ψ y = 1 ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) φ (-σ) + TauCeti.fenchelConjugate (innerₗ ℝ) ψ σ = -1 ∧
      φ y + ψ y ≠
        TauCeti.fenchelConjugate (innerₗ ℝ) φ (-σ) + TauCeti.fenchelConjugate (innerₗ ℝ) ψ σ := by
  let φ : ℝ → EReal := fun _ ↦ (1 : EReal); let ψ : ℝ → EReal := 0
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_coe (fun _ : ℝ ↦ (1 : ℝ))
  have ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := zero_triple (H := ℝ)
  have hφ_conv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦ by
    simp only [φ, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_one,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    nlinarith
  have hsub_φ : (-(0 : ℝ)) ∈ TauCeti.subdifferential (innerₗ ℝ) φ 0 := by
    rw [neg_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ ℝ) hφ_prop 0]
    exact fun _ ↦ le_rfl
  have hsub_ψ : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) ψ 0 := by
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ ℝ) hψ_prop 0]; exact fun _ ↦ le_rfl
  have hconj_φ : TauCeti.fenchelConjugate (innerₗ ℝ) φ 0 = -1 := by
    simpa [φ] using TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hsub_φ
  have hconj_ψ : TauCeti.fenchelConjugate (innerₗ ℝ) ψ 0 = 0 := by
    simpa [ψ] using TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hsub_ψ
  refine ⟨φ, ψ, 0, 0, hφ_prop, hφ_conv, continuous_const.lowerSemicontinuous, hψ_prop, hψ_conv,
    hψ_lsc, (isPrimalDualSaddle_iff_mem_subdifferential hψ_prop hψ_conv hψ_lsc).2 ⟨hsub_φ, hsub_ψ⟩,
    by simp [φ, ψ], by simp [hconj_φ, hconj_ψ], ?_⟩
  rw [neg_zero, hconj_φ, hconj_ψ, add_zero]
  simp only [φ, ψ, Pi.zero_apply, add_zero, ne_eq]; intro h
  have h1 : (1 : ℝ) = -1 := by
    simpa only [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_eq_coe_iff] using h
  norm_num at h1

end UncoupledSaddleDuality

/-! ### 3. Chambolle–Pock Iterations, Resolvent Equivalence, Fejér Descent, and Convergence -/

section AlgorithmDefs

section DualStepOnly
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Dual step `y_{k+1} = prox_{σ G*}(y_k + σ L (2 x_{k+1} - x_k))` of Chambolle–Pock Algorithm 1. -/
def chambollePockDualStep (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (σ : ℝ)
    (xNew xOld : H₁) (y : H₂) : H₂ :=
  VariationalAnalysis.proximalOp GStar (Real.toNNReal σ) (y + σ • L ((2 : ℝ) • xNew - xOld))

/-- Definitional formula for `Optimization.chambollePockDualStep`. -/
theorem chambollePockDualStep_def (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (σ : ℝ)
    (xNew xOld : H₁) (y : H₂) :
    chambollePockDualStep GStar L σ xNew xOld y =
      VariationalAnalysis.proximalOp GStar (Real.toNNReal σ)
        (y + σ • L ((2 : ℝ) • xNew - xOld)) := rfl

/-- Evaluation of `Optimization.chambollePockDualStep`. -/
@[simp, grind =]
theorem chambollePockDualStep_apply (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (σ : ℝ)
    (xNew xOld : H₁) (y : H₂) :
    chambollePockDualStep GStar L σ xNew xOld y =
      VariationalAnalysis.proximalOp GStar (Real.toNNReal σ)
        (y + σ • L ((2 : ℝ) • xNew - xOld)) := rfl

end DualStepOnly

section HilbertSteps
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Primal step `x_{k+1} = prox_{τ F}(x_k - τ L† y_k)` of Chambolle–Pock Algorithm 1. -/
def chambollePockPrimalStep (F : H₁ → EReal) (L : H₁ →L[ℝ] H₂) (τ : ℝ) (z : H₁ × H₂) : H₁ :=
  VariationalAnalysis.proximalOp F (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2)

/-- Definitional formula for `Optimization.chambollePockPrimalStep`. -/
theorem chambollePockPrimalStep_def (F : H₁ → EReal) (L : H₁ →L[ℝ] H₂) (τ : ℝ) (z : H₁ × H₂) :
    chambollePockPrimalStep F L τ z =
      VariationalAnalysis.proximalOp F (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2) := rfl

/-- Evaluation of `Optimization.chambollePockPrimalStep`. -/
@[simp, grind =]
theorem chambollePockPrimalStep_apply (F : H₁ → EReal) (L : H₁ →L[ℝ] H₂) (τ : ℝ) (z : H₁ × H₂) :
    chambollePockPrimalStep F L τ z =
      VariationalAnalysis.proximalOp F (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2) := rfl

/-- Single primal-first step `(x_k, y_k) ↦ (x_{k+1}, y_{k+1})` of Chambolle–Pock Algorithm 1 with
unit extrapolation `θ = 1` on `WithLp 2 (H₁ × H₂)`. -/
def chambollePockStep (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  let xNew := chambollePockPrimalStep F L τ z.ofLp
  WithLp.toLp 2 (xNew, chambollePockDualStep GStar L σ xNew z.ofLp.1 z.ofLp.2)

/-- Definitional formula for `Optimization.chambollePockStep`. -/
theorem chambollePockStep_def (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    chambollePockStep F GStar L τ σ z =
      let xNew := chambollePockPrimalStep F L τ z.ofLp
      WithLp.toLp 2 (xNew, chambollePockDualStep GStar L σ xNew z.ofLp.1 z.ofLp.2) := rfl

/-- Evaluation of `Optimization.chambollePockStep`. -/
@[simp, grind =]
theorem chambollePockStep_apply (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    chambollePockStep F GStar L τ σ z =
      let xNew := chambollePockPrimalStep F L τ z.ofLp
      WithLp.toLp 2 (xNew, chambollePockDualStep GStar L σ xNew z.ofLp.1 z.ofLp.2) := rfl

/-- Primal-first Chambolle–Pock Algorithm 1 iterate sequence (`θ = 1`) from `z₀`. -/
def chambollePockIter (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) : WithLp 2 (H₁ × H₂) :=
  (chambollePockStep F GStar L τ σ)^[k] z₀

/-- Definitional unfolding of `Optimization.chambollePockIter`. -/
theorem chambollePockIter_def (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) :
    chambollePockIter F GStar L τ σ z₀ k = (chambollePockStep F GStar L τ σ)^[k] z₀ := rfl

/-- Initial iterate of `Optimization.chambollePockIter`. -/
@[simp, grind =]
theorem chambollePockIter_zero (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) :
    chambollePockIter F GStar L τ σ z₀ 0 = z₀ := rfl

/-- Successor recurrence of `Optimization.chambollePockIter`. -/
@[simp, grind =]
theorem chambollePockIter_succ (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) :
    chambollePockIter F GStar L τ σ z₀ (k + 1) =
      chambollePockStep F GStar L τ σ (chambollePockIter F GStar L τ σ z₀ k) :=
  Function.iterate_succ_apply' (chambollePockStep F GStar L τ σ) k z₀

/-- Single dual-first Chambolle–Pock step (`θ = 1`) on state `(x_k, x̄_k, y_k)`:
`y_{k+1} = prox_{σ G*}(y_k + σ L x̄_k)`, `x_{k+1} = prox_{τ F}(x_k - τ L† y_{k+1})`,
`x̄_{k+1} = 2 x_{k+1} - x_k`. -/
def chambollePockDualFirstStep (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) (s : H₁ × H₁ × H₂) : H₁ × H₁ × H₂ :=
  let yNew := VariationalAnalysis.proximalOp GStar (Real.toNNReal σ) (s.2.2 + σ • L s.2.1)
  let xNew := VariationalAnalysis.proximalOp F (Real.toNNReal τ) (s.1 - τ • L.adjoint yNew)
  (xNew, (2 : ℝ) • xNew - s.1, yNew)

/-- Definitional formula for `Optimization.chambollePockDualFirstStep`. -/
theorem chambollePockDualFirstStep_def (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (s : H₁ × H₁ × H₂) :
    chambollePockDualFirstStep F GStar L τ σ s =
      let yNew := VariationalAnalysis.proximalOp GStar (Real.toNNReal σ) (s.2.2 + σ • L s.2.1)
      let xNew := VariationalAnalysis.proximalOp F (Real.toNNReal τ) (s.1 - τ • L.adjoint yNew)
      (xNew, (2 : ℝ) • xNew - s.1, yNew) := rfl

/-- Evaluation of `Optimization.chambollePockDualFirstStep`. -/
@[simp, grind =]
theorem chambollePockDualFirstStep_apply (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (s : H₁ × H₁ × H₂) :
    chambollePockDualFirstStep F GStar L τ σ s =
      let yNew := VariationalAnalysis.proximalOp GStar (Real.toNNReal σ) (s.2.2 + σ • L s.2.1)
      let xNew := VariationalAnalysis.proximalOp F (Real.toNNReal τ) (s.1 - τ • L.adjoint yNew)
      (xNew, (2 : ℝ) • xNew - s.1, yNew) := rfl

/-- Dual-first Chambolle–Pock Algorithm 1 iterate sequence (`θ = 1`) starting at `(x₀, x₀, y₀)`. -/
def chambollePockDualFirstIter (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) : H₁ × H₁ × H₂ :=
  (chambollePockDualFirstStep F GStar L τ σ)^[k] (x₀, x₀, y₀)

/-- Definitional unfolding of `Optimization.chambollePockDualFirstIter`. -/
theorem chambollePockDualFirstIter_def (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    chambollePockDualFirstIter F GStar L τ σ x₀ y₀ k =
      (chambollePockDualFirstStep F GStar L τ σ)^[k] (x₀, x₀, y₀) := rfl

/-- Initial iterate of `Optimization.chambollePockDualFirstIter`. -/
@[simp, grind =]
theorem chambollePockDualFirstIter_zero (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (x₀ : H₁) (y₀ : H₂) :
    chambollePockDualFirstIter F GStar L τ σ x₀ y₀ 0 = (x₀, x₀, y₀) := rfl

/-- Successor recurrence of `Optimization.chambollePockDualFirstIter`. -/
@[simp, grind =]
theorem chambollePockDualFirstIter_succ (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    chambollePockDualFirstIter F GStar L τ σ x₀ y₀ (k + 1) =
      chambollePockDualFirstStep F GStar L τ σ
        (chambollePockDualFirstIter F GStar L τ σ x₀ y₀ k) :=
  Function.iterate_succ_apply' (chambollePockDualFirstStep F GStar L τ σ) k (x₀, x₀, y₀)

/-- Single `θ`-extrapolated Chambolle–Pock primal–dual step with primal step `τ : ℝ≥0`, dual step
`σ : ℝ≥0`, and extrapolation parameter `θ : ℝ`:
`x⁺ = prox_{τ F}(x - τ L† y)`, `x̄⁺ = x⁺ + θ (x⁺ - x)`, `y⁺ = prox_{σ G*}(y + σ L x̄⁺)`. -/
def chambollePockThetaStep (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (p : H₁ × H₂) : H₁ × H₂ :=
  let xNext := TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2)
  (xNext, TauCeti.proximalMap GStar σ (p.2 + (σ : ℝ) • L (xNext + θ • (xNext - p.1))))

/-- Defining formula of `Optimization.chambollePockThetaStep`. -/
theorem chambollePockThetaStep_def (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (p : H₁ × H₂) :
    chambollePockThetaStep F GStar L τ σ θ p =
      (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2),
        TauCeti.proximalMap GStar σ
          (p.2 + (σ : ℝ) • L (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2) +
            θ • (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2) - p.1)))) := rfl

/-- Primal coordinate of `Optimization.chambollePockThetaStep`. -/
@[simp, grind =]
theorem chambollePockThetaStep_fst (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (p : H₁ × H₂) :
    (chambollePockThetaStep F GStar L τ σ θ p).1 =
      TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2) := rfl

/-- Dual coordinate of `Optimization.chambollePockThetaStep`. -/
@[simp, grind =]
theorem chambollePockThetaStep_snd (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (p : H₁ × H₂) :
    (chambollePockThetaStep F GStar L τ σ θ p).2 =
      TauCeti.proximalMap GStar σ
        (p.2 + (σ : ℝ) • L (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2) +
          θ • (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2) - p.1))) := rfl

/-- Uncoupled (`L = ContinuousLinearMap.id ℝ H₁`) formula of `chambollePockThetaStep`. -/
theorem chambollePockThetaStep_id_apply (F GStar : H₁ → EReal) (τ σ : ℝ≥0) (θ : ℝ) (p : H₁ × H₁) :
    chambollePockThetaStep F GStar (ContinuousLinearMap.id ℝ H₁) τ σ θ p =
      (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • p.2),
        TauCeti.proximalMap GStar σ
          (p.2 + (σ : ℝ) • (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • p.2) +
            θ • (TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • p.2) - p.1)))) := by
  simp only [chambollePockThetaStep_def, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

/-- `θ`-extrapolated Chambolle–Pock iterate sequence starting at `(x₀, y₀) : H₁ × H₂`. -/
def chambollePockThetaIter (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (x₀ : H₁) (y₀ : H₂) : ℕ → H₁ × H₂
  | 0 => (x₀, y₀)
  | n + 1 => chambollePockThetaStep F GStar L τ σ θ (chambollePockThetaIter F GStar L τ σ θ x₀ y₀ n)

/-- Recursive defining formula of `Optimization.chambollePockThetaIter`. -/
theorem chambollePockThetaIter_def (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (x₀ : H₁) (y₀ : H₂) (n : ℕ) :
    chambollePockThetaIter F GStar L τ σ θ x₀ y₀ n =
      Nat.casesOn n (x₀, y₀) (fun m ↦ chambollePockThetaStep F GStar L τ σ θ
        (chambollePockThetaIter F GStar L τ σ θ x₀ y₀ m)) := by cases n <;> rfl

/-- Initial iterate of `Optimization.chambollePockThetaIter`. -/
@[simp, grind =]
theorem chambollePockThetaIter_zero (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (x₀ : H₁) (y₀ : H₂) :
    chambollePockThetaIter F GStar L τ σ θ x₀ y₀ 0 = (x₀, y₀) := rfl

/-- Successor recurrence of `Optimization.chambollePockThetaIter`. -/
@[simp, grind =]
theorem chambollePockThetaIter_succ (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (x₀ : H₁) (y₀ : H₂) (n : ℕ) :
    chambollePockThetaIter F GStar L τ σ θ x₀ y₀ (n + 1) =
      chambollePockThetaStep F GStar L τ σ θ (chambollePockThetaIter F GStar L τ σ θ x₀ y₀ n) := rfl

/-- Identification of `chambollePockThetaIter` with `Function.iterate`. -/
theorem chambollePockThetaIter_eq_iterate (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (x₀ : H₁) (y₀ : H₂) (n : ℕ) :
    chambollePockThetaIter F GStar L τ σ θ x₀ y₀ n =
      (chambollePockThetaStep F GStar L τ σ θ)^[n] (x₀, y₀) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [chambollePockThetaIter_succ, Function.iterate_succ_apply', ih]

/-- At unit extrapolation `θ = 1`, `chambollePockStep` coincides with `chambollePockThetaStep` on
`WithLp 2 (H₁ × H₂)`. -/
theorem chambollePockStep_eq_toLp_thetaStep (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (p : H₁ × H₂) :
    chambollePockStep F GStar L (τ : ℝ) (σ : ℝ) (WithLp.toLp 2 p) =
      WithLp.toLp 2 (chambollePockThetaStep F GStar L τ σ 1 p) := by
  have hproxF (u : H₁) : VariationalAnalysis.proximalOp F (Real.toNNReal (τ : ℝ)) u =
      TauCeti.proximalMap F τ u := by
    rw [Real.toNNReal_coe, VariationalAnalysis.proximalOp_def, TauCeti.proximalMap_def]
  have hproxG (v : H₂) : VariationalAnalysis.proximalOp GStar (Real.toNNReal (σ : ℝ)) v =
      TauCeti.proximalMap GStar σ v := by
    rw [Real.toNNReal_coe, VariationalAnalysis.proximalOp_def, TauCeti.proximalMap_def]
  apply WithLp.ofLp_injective
  simp only [chambollePockStep_apply, chambollePockPrimalStep_apply, chambollePockDualStep_apply,
    chambollePockThetaStep_def, WithLp.ofLp_toLp, hproxF, hproxG]
  refine Prod.ext rfl ?_
  exact congrArg (TauCeti.proximalMap GStar σ)
    (congrArg (p.2 + ·) (congrArg ((σ : ℝ) • ·) (congrArg L (by module))))

/-- At unit extrapolation `θ = 1`, `chambollePockIter` coincides at every step with
`chambollePockThetaIter` wrapped in `WithLp.toLp 2`. -/
theorem chambollePockIter_eq_toLp_thetaIter (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    chambollePockIter F GStar L (τ : ℝ) (σ : ℝ) (WithLp.toLp 2 (x₀, y₀)) k =
      WithLp.toLp 2 (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chambollePockIter_succ, ih, chambollePockStep_eq_toLp_thetaStep,
      chambollePockThetaIter_succ]

/-- Single dual-first `θ`-extrapolated Chambolle–Pock step on `(x, x̃, y) : H₁ × H₁ × H₂`:
`y⁺ = prox_{σ G*}(y + σ L x̃)`, `x⁺ = prox_{τ F}(x - τ L† y⁺)`, `x̃⁺ = x⁺ + θ (x⁺ - x)`. -/
def chambollePockThetaDualFirstStep (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (q : H₁ × H₁ × H₂) : H₁ × H₁ × H₂ :=
  let yNext := TauCeti.proximalMap GStar σ (q.2.2 + (σ : ℝ) • L q.2.1)
  let xNext := TauCeti.proximalMap F τ (q.1 - (τ : ℝ) • L.adjoint yNext)
  (xNext, xNext + θ • (xNext - q.1), yNext)

/-- Defining formula of `Optimization.chambollePockThetaDualFirstStep`. -/
theorem chambollePockThetaDualFirstStep_def (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (q : H₁ × H₁ × H₂) :
    chambollePockThetaDualFirstStep F GStar L τ σ θ q =
      let yNext := TauCeti.proximalMap GStar σ (q.2.2 + (σ : ℝ) • L q.2.1)
      let xNext := TauCeti.proximalMap F τ (q.1 - (τ : ℝ) • L.adjoint yNext)
      (xNext, xNext + θ • (xNext - q.1), yNext) := rfl

/-- Dual coordinate of `Optimization.chambollePockThetaDualFirstStep`. -/
@[simp, grind =]
theorem chambollePockThetaDualFirstStep_snd_snd (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (q : H₁ × H₁ × H₂) :
    (chambollePockThetaDualFirstStep F GStar L τ σ θ q).2.2 =
      TauCeti.proximalMap GStar σ (q.2.2 + (σ : ℝ) • L q.2.1) := rfl

/-- Primal coordinate of `Optimization.chambollePockThetaDualFirstStep`. -/
theorem chambollePockThetaDualFirstStep_fst (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (q : H₁ × H₁ × H₂) :
    (chambollePockThetaDualFirstStep F GStar L τ σ θ q).1 =
      TauCeti.proximalMap F τ
        (q.1 - (τ : ℝ) • L.adjoint (chambollePockThetaDualFirstStep F GStar L τ σ θ q).2.2) := rfl

/-- Extrapolated primal coordinate of `Optimization.chambollePockThetaDualFirstStep`. -/
theorem chambollePockThetaDualFirstStep_snd_fst (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (q : H₁ × H₁ × H₂) :
    (chambollePockThetaDualFirstStep F GStar L τ σ θ q).2.1 =
      (chambollePockThetaDualFirstStep F GStar L τ σ θ q).1 +
        θ • ((chambollePockThetaDualFirstStep F GStar L τ σ θ q).1 - q.1) := rfl

/-- Dual-first `θ`-extrapolated Chambolle–Pock sequence from arbitrary `(x₀, xBar₀, y₀)`. -/
def chambollePockThetaDualFirstIter (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (θ : ℝ) (x₀ xBar₀ : H₁) (y₀ : H₂) : ℕ → H₁ × H₁ × H₂
  | 0 => (x₀, xBar₀, y₀)
  | n + 1 => chambollePockThetaDualFirstStep F GStar L τ σ θ
      (chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ n)

/-- Recursive defining formula of `Optimization.chambollePockThetaDualFirstIter`. -/
theorem chambollePockThetaDualFirstIter_def (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (x₀ xBar₀ : H₁) (y₀ : H₂) (n : ℕ) :
    chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ n =
      Nat.casesOn n (x₀, xBar₀, y₀) (fun m ↦ chambollePockThetaDualFirstStep F GStar L τ σ θ
        (chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ m)) := by cases n <;> rfl

/-- Initial value of `Optimization.chambollePockThetaDualFirstIter`. -/
@[simp, grind =]
theorem chambollePockThetaDualFirstIter_zero (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (x₀ xBar₀ : H₁) (y₀ : H₂) :
    chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ 0 = (x₀, xBar₀, y₀) := rfl

/-- Successor recurrence of `Optimization.chambollePockThetaDualFirstIter`. -/
@[simp, grind =]
theorem chambollePockThetaDualFirstIter_succ (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (x₀ xBar₀ : H₁) (y₀ : H₂) (n : ℕ) :
    chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ (n + 1) =
      chambollePockThetaDualFirstStep F GStar L τ σ θ
        (chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ n) := rfl

/-- Identification of `chambollePockThetaDualFirstIter` with `Function.iterate`. -/
theorem chambollePockThetaDualFirstIter_eq_iterate (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (x₀ xBar₀ : H₁) (y₀ : H₂) (n : ℕ) :
    chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ n =
      (chambollePockThetaDualFirstStep F GStar L τ σ θ)^[n] (x₀, xBar₀, y₀) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [chambollePockThetaDualFirstIter_succ, Function.iterate_succ_apply', ih]

end HilbertSteps
end AlgorithmDefs

end Optimization

end
