/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PlanarEuler.OsgoodDiskFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.PDE.GreenFunction.Disk

/-!
# Smooth Regularization of Disk Biot–Savart Flows and Liouville Measure Preservation

Develops the Dirichlet Biot–Savart kernel and its smooth $\varepsilon$-regularization on arbitrary
planar disks `Metric.ball c R ⊂ ℂ` (`0 < R`), together with Liouville measure preservation under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Regularized Biot–Savart kernel and operator on `Metric.ball c R`**: `ballBiotSavartKernel`,
   `ballBiotSavart`, `diskBiotSavartKernelReg`, and `diskBiotSavartReg`, with $C^\infty$ spatial
   smoothness, $O(\varepsilon^{-1})$ kernel bounds, $O(\varepsilon^{-2})$ gradient bounds, exact
   classical divergence-freeness (`IsClassicalDivergenceFreeOn`), exact boundary tangency on
   `Metric.sphere c R`, differentiation under the integral sign for bounded
   `AEStronglyMeasurable` vorticities, and uniform $O(M \varepsilon)$ convergence on
   `Metric.closedBall c R`.
2. **Liouville theorem for $C^1$ divergence-free Osgood flows**: global Borel measurability
   (`measurable_osgoodBallFlow`), spatial Fréchet differentiability via `linearPropagator`
   (`hasFDerivAt_osgoodBallFlow`), and `MeasurePreserving` on `volume.restrict (Metric.ball c R)`
   (`measurePreserving_osgoodBallFlow_of_isClassicalDivergenceFreeOn`).
3. **Uniform limits of measure-preserving homeomorphisms and Biot–Savart Liouville theorem**:
   `measurePreserving_of_tendstoUniformlyOn_homeomorph` and
   `measurePreserving_osgoodBallFlow_ballBiotSavart` via Bernstein time-mollification and smooth
   $\varepsilon$-regularization.

## Main declarations

* `PaperLib.Analysis.PlanarEuler.ballBiotSavartKernel`,
  `PaperLib.Analysis.PlanarEuler.ballBiotSavart`,
  `PaperLib.Analysis.PlanarEuler.diskBiotSavartKernelReg`,
  `PaperLib.Analysis.PlanarEuler.diskBiotSavartReg`: unregularized and $\varepsilon$-regularized
  Dirichlet Biot–Savart kernels and velocity operators on `Metric.ball c R`.
* `PaperLib.Analysis.PlanarEuler.contDiff_diskBiotSavartKernelReg`,
  `PaperLib.Analysis.PlanarEuler.norm_diskBiotSavartKernelReg_le`,
  `PaperLib.Analysis.PlanarEuler.norm_fderiv_diskBiotSavartKernelReg_le`,
  `PaperLib.Analysis.PlanarEuler.isClassicalDivergenceFreeOn_diskBiotSavartKernelReg`,
  `PaperLib.Analysis.PlanarEuler.inner_diskBiotSavartKernelReg_boundary`,
  `PaperLib.Analysis.PlanarEuler.norm_diskBiotSavartKernelReg_sub_le`: regularized kernel
  regularity, incompressibility, boundary tangency, and pointwise convergence.
* `PaperLib.Analysis.PlanarEuler.hasFDerivAt_diskBiotSavartReg`,
  `PaperLib.Analysis.PlanarEuler.contDiff_diskBiotSavartReg`,
  `PaperLib.Analysis.PlanarEuler.norm_fderiv_diskBiotSavartReg_le`,
  `PaperLib.Analysis.PlanarEuler.isClassicalDivergenceFreeOn_diskBiotSavartReg`,
  `PaperLib.Analysis.PlanarEuler.inner_diskBiotSavartReg_boundary`,
  `PaperLib.Analysis.PlanarEuler.norm_diskBiotSavartReg_sub_le`: regularized operator properties
  for bounded `AEStronglyMeasurable` vorticities.
* `PaperLib.Analysis.PlanarEuler.measurable_osgoodBallFlow`,
  `PaperLib.Analysis.PlanarEuler.hasFDerivAt_osgoodBallFlow`,
  `PaperLib.Analysis.PlanarEuler.measurePreserving_osgoodBallFlow_of_isClassicalDivergenceFreeOn`,
  `PaperLib.Analysis.PlanarEuler.measurePreserving_of_tendstoUniformlyOn_homeomorph`,
  `PaperLib.Analysis.PlanarEuler.measurePreserving_osgoodBallFlow_ballBiotSavart`: Liouville
  measure preservation for $C^1$ divergence-free and unregularized Biot–Savart Osgood flows.

## References

* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer, 1994, `doi:10.1007/978-1-4612-4284-0`.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press, 2001, `doi:10.1017/cbo9780511613203`.
* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, USSR Comput. Math.
  Math. Phys. **3** (1963), no. 6, 1407–1456, `doi:10.1016/0041-5553(63)90247-7`.
* R. J. DiPerna and P. L. Lions, *Ordinary differential equations, transport theory and Sobolev
  spaces*, Invent. Math. **98** (1989), no. 3, 511–547, `doi:10.1007/bf01393835`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open PlanarEuler TauCeti TauCeti.PDE
open scoped ENNReal Real Topology

namespace PaperLib.Analysis.PlanarEuler

/-! ### 1. Smooth $\varepsilon$-regularized Biot–Savart kernel and operator on `Metric.ball c R` -/

private lemma trace_complex_linearMap (A : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ A = (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI A, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma det_complex_linearMap (A : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det A = (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI A, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma pointwiseDiv_complex (u : ℂ → ℂ) (x : ℂ) :
    pointwiseDiv u x = (fderiv ℝ u x 1).re + (fderiv ℝ u x Complex.I).im := by
  rw [pointwiseDiv_apply, trace_complex_linearMap]; rfl

private lemma volume_ball_eq_pi_mul_sq (c : ℂ) {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [InnerProductSpace.volume_ball]
  simp only [Complex.finrank_real_complex, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.sq_sqrt Real.pi_pos.le,
    mul_one, div_one, ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_pow hR.le, mul_comm]

private lemma volume_ball_ne_top (c : ℂ) {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball c R) ≠ ⊤ := by
  rw [volume_ball_eq_pi_mul_sq c hR]; exact ENNReal.ofReal_lt_top.ne

/-- Unregularized Dirichlet Biot–Savart kernel on the disk `Metric.ball c R ⊂ ℂ`. -/
@[expose] def ballBiotSavartKernel (c : ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  -((Complex.I / (2 * Real.pi : ℂ)) *
    ((starRingEnd ℂ (x - y))⁻¹ -
      (y - c) / ((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ))))

/-- Unregularized Dirichlet Biot–Savart velocity operator on `Metric.ball c R`. -/
@[expose] def ballBiotSavart (c : ℂ) (R : ℝ) (ω : ℂ → ℝ) (x : ℂ) : ℂ :=
  ∫ y in Metric.ball c R, (ω y : ℂ) * ballBiotSavartKernel c R x y

/-- Smooth $\varepsilon$-regularized Biot–Savart kernel on the disk `Metric.ball c R ⊂ ℂ`. -/
@[expose] def diskBiotSavartKernelReg (c : ℂ) (R ε : ℝ) (x y : ℂ) : ℂ :=
  -((Complex.I / (2 * Real.pi : ℂ)) *
    ((x - y) / ((‖x - y‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) -
      (((‖y - c‖ ^ 2 / R ^ 2 : ℝ) • (x - c)) - (y - c)) /
        ((‖((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)) / (R : ℂ)‖ ^ 2 +
          ε ^ 2 : ℝ) : ℂ)))

/-- Smooth $\varepsilon$-regularized Biot–Savart velocity operator on `Metric.ball c R`. -/
@[expose] def diskBiotSavartReg (c : ℂ) (R ε : ℝ) (ω : ℂ → ℝ) (x : ℂ) : ℂ :=
  ∫ y in Metric.ball c R, (ω y : ℂ) * diskBiotSavartKernelReg c R ε x y

/-- Defining equation for `PaperLib.Analysis.PlanarEuler.ballBiotSavartKernel`. -/
theorem ballBiotSavartKernel_def (c : ℂ) (R : ℝ) (x y : ℂ) :
    ballBiotSavartKernel c R x y = -((Complex.I / (2 * Real.pi : ℂ)) *
      ((starRingEnd ℂ (x - y))⁻¹ -
        (y - c) / ((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)))) := rfl

/-- Defining equation for `PaperLib.Analysis.PlanarEuler.ballBiotSavart`. -/
theorem ballBiotSavart_def (c : ℂ) (R : ℝ) (ω : ℂ → ℝ) (x : ℂ) :
    ballBiotSavart c R ω x =
      ∫ y in Metric.ball c R, (ω y : ℂ) * ballBiotSavartKernel c R x y := rfl

@[simp, grind =] theorem ballBiotSavart_zero (c : ℂ) (R : ℝ) (x : ℂ) :
    ballBiotSavart c R 0 x = 0 := by simp [ballBiotSavart_def]

/-- Defining equation for `PaperLib.Analysis.PlanarEuler.diskBiotSavartKernelReg`. -/
theorem diskBiotSavartKernelReg_def (c : ℂ) (R ε : ℝ) (x y : ℂ) :
    diskBiotSavartKernelReg c R ε x y = -((Complex.I / (2 * Real.pi : ℂ)) *
      ((x - y) / ((‖x - y‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) -
        (((‖y - c‖ ^ 2 / R ^ 2 : ℝ) • (x - c)) - (y - c)) /
          ((‖((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)) / (R : ℂ)‖ ^ 2 +
            ε ^ 2 : ℝ) : ℂ))) := rfl

/-- Defining equation for `PaperLib.Analysis.PlanarEuler.diskBiotSavartReg`. -/
theorem diskBiotSavartReg_def (c : ℂ) (R ε : ℝ) (ω : ℂ → ℝ) (x : ℂ) :
    diskBiotSavartReg c R ε ω x =
      ∫ y in Metric.ball c R, (ω y : ℂ) * diskBiotSavartKernelReg c R ε x y := rfl

@[simp, grind =] theorem diskBiotSavartReg_zero (c : ℂ) (R ε : ℝ) (x : ℂ) :
    diskBiotSavartReg c R ε 0 x = 0 := by simp [diskBiotSavartReg_def]

private def cPre : ℂ := -(Complex.I / (2 * Real.pi : ℂ))

private def kelvinW (c : ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)) / (R : ℂ)

private def regVec (ε : ℝ) (z : ℂ) : ℂ := ((‖z‖ ^ 2 + ε ^ 2)⁻¹ : ℝ) • z

private def mulConjCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private lemma norm_cPre : ‖cPre‖ = (2 * Real.pi)⁻¹ := by
  rw [cPre, norm_neg, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_div]

private lemma mulConjCLM_apply (c v : ℂ) : mulConjCLM c v = c * starRingEnd ℂ v := by
  simp [mulConjCLM]

private lemma norm_sq_add_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity

private lemma norm_regVec_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖regVec ε z‖ ≤ (2 * ε)⁻¹ := by
  rw [regVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_sq_add_pos hε z)),
    inv_mul_eq_div, div_le_iff₀ (norm_sq_add_pos hε z), inv_mul_eq_div,
    le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]; nlinarith [sq_nonneg (‖z‖ - ε)]

private lemma contDiff_regVec {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (regVec ε) :=
  (((contDiff_id.norm_sq ℝ).add contDiff_const).inv
    fun z ↦ (norm_sq_add_pos hε z).ne').smul contDiff_id

private lemma hasFDerivAt_regVec {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (regVec ε) (((-(2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2) : ℝ) • innerSL ℝ z).smulRight z +
      ((‖z‖ ^ 2 + ε ^ 2)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
  have hden : ‖z‖ ^ 2 + ε ^ 2 ≠ 0 := (norm_sq_add_pos hε z).ne'
  refine (((hasDerivAt_inv hden).comp_hasFDerivAt z
    (((hasFDerivAt_id z).norm_sq).add_const (ε ^ 2))).smul (hasFDerivAt_id z)).congr_fderiv ?_
  ext v; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [add_comm]; congr 1; congr 1; field_simp [hden]

private lemma norm_fderiv_regVec_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (regVec ε) z‖ ≤ 3 / ε ^ 2 := by
  have hden := norm_sq_add_pos hε z; have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [(hasFDerivAt_regVec hε z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  have h1 : ‖((-(2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2) * inner ℝ z v) : ℝ) • z‖ ≤ (2 / ε ^ 2) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2)]
    have hcs : 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 * |inner ℝ z v| * ‖z‖ ≤
        (2 * ‖z‖ ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2) * ‖v‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v)
        (by positivity)) (norm_nonneg z)).trans_eq (by ring)
    exact hcs.trans (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (sq_pos_of_pos hden) hε2).mpr
      (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ε])) (norm_nonneg v))
  have h2 : ‖((‖z‖ ^ 2 + ε ^ 2)⁻¹ : ℝ) • v‖ ≤ (1 / ε ^ 2) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε2 (by linarith [sq_nonneg ‖z‖])) (norm_nonneg v)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma kelvinW_eq_mul_tauCeti (c : ℂ) {R : ℝ} (hR : R ≠ 0) (x y : ℂ) :
    kelvinW c R x y =
      (R : ℂ) * (((y - c) / (R : ℂ)) * starRingEnd ℂ ((x - c) / (R : ℂ)) - 1) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  simp only [kelvinW, map_div₀, Complex.conj_ofReal]
  field_simp [hRc]
  push_cast; ring

private lemma norm_kelvinW_eq_tauCeti (c : ℂ) {R : ℝ} (hR : R ≠ 0) (x y : ℂ) :
    ‖kelvinW c R x y‖ =
      |R| * ‖(1 : ℂ) - starRingEnd ℂ ((y - c) / (R : ℂ)) * ((x - c) / (R : ℂ))‖ := by
  rw [kelvinW_eq_mul_tauCeti c hR, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  rw [← Complex.norm_conj (((y - c) / (R : ℂ)) * starRingEnd ℂ ((x - c) / (R : ℂ)) - 1)]
  simp only [map_sub, map_mul, map_one, Complex.conj_conj]
  rw [← norm_neg ((starRingEnd ℂ ((y - c) / (R : ℂ)) * ((x - c) / (R : ℂ)) - 1))]
  congr 1; ring

private lemma norm_sq_kelvinW (c : ℂ) {R : ℝ} (hR : R ≠ 0) (x y : ℂ) :
    ‖kelvinW c R x y‖ ^ 2 =
      ‖x - y‖ ^ 2 + (R ^ 2 - ‖x - c‖ ^ 2) * (R ^ 2 - ‖y - c‖ ^ 2) / R ^ 2 := by
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ((x - c) / (R : ℂ)) ((y - c) / (R : ℂ))
  have hdiff : ‖(x - c) / (R : ℂ) - (y - c) / (R : ℂ)‖ = ‖x - y‖ / |R| := by
    rw [show (x - c) / (R : ℂ) - (y - c) / (R : ℂ) = (x - y) / (R : ℂ) by ring,
      norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hnx : ‖(x - c) / (R : ℂ)‖ = ‖x - c‖ / |R| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hny : ‖(y - c) / (R : ℂ)‖ = ‖y - c‖ / |R| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_kelvinW_eq_tauCeti c hR, mul_pow, sq_abs]
  rw [hdiff, hnx, hny] at h
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have habs2 : |R| ^ 2 = R ^ 2 := sq_abs R
  have hmult : R ^ 2 *
      (‖(1 : ℂ) - starRingEnd ℂ ((y - c) / (R : ℂ)) * ((x - c) / (R : ℂ))‖ ^ 2 -
        (‖x - y‖ / |R|) ^ 2) =
      R ^ 2 * ((1 - (‖x - c‖ / |R|) ^ 2) * (1 - (‖y - c‖ / |R|) ^ 2)) := by rw [h]
  rw [div_pow, div_pow, div_pow, habs2] at hmult
  field_simp [hR2] at hmult ⊢; linarith

private lemma norm_sub_le_norm_kelvinW {c : ℂ} {R : ℝ} (hR : R ≠ 0) {x y : ℂ}
    (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.closedBall c R) :
    ‖x - y‖ ≤ ‖kelvinW c R x y‖ := by
  have hx' : 0 ≤ R ^ 2 - ‖x - c‖ ^ 2 := sub_nonneg.mpr <| by
    simpa [sq_abs] using (sq_le_sq₀ (norm_nonneg _) (abs_nonneg R)).mpr
      ((by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - c‖ ≤ R).trans
        (le_abs_self R))
  have hy' : 0 ≤ R ^ 2 - ‖y - c‖ ^ 2 := sub_nonneg.mpr <| by
    simpa [sq_abs] using (sq_le_sq₀ (norm_nonneg _) (abs_nonneg R)).mpr
      ((by simpa [Metric.mem_closedBall, dist_eq_norm] using hy : ‖y - c‖ ≤ R).trans
        (le_abs_self R))
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_kelvinW c hR]
  have hdiv : 0 ≤ (R ^ 2 - ‖x - c‖ ^ 2) * (R ^ 2 - ‖y - c‖ ^ 2) / R ^ 2 := by positivity
  linarith

private lemma norm_kelvinW_pos {c : ℂ} {R : ℝ} (hR : 0 < R) {x y : ℂ}
    (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.ball c R) :
    0 < ‖kelvinW c R x y‖ := by
  rw [norm_kelvinW_eq_tauCeti c hR.ne']
  refine mul_pos (abs_pos.mpr hR.ne') ?_
  refine TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ?_ ?_
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
    simpa [Metric.mem_ball, dist_eq_norm] using hy

private lemma diskBiotSavartKernelReg_eq_comp (c : ℂ) {R : ℝ} (hR : R ≠ 0) (ε : ℝ) (x y : ℂ) :
    diskBiotSavartKernelReg c R ε x y =
      cPre * (regVec ε (x - y) -
        ((y - c) / (R : ℂ)) * starRingEnd ℂ (regVec ε (kelvinW c R x y))) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hnum : (((‖y - c‖ ^ 2 / R ^ 2 : ℝ) • (x - c)) - (y - c)) =
      ((y - c) / (R : ℂ)) * starRingEnd ℂ (kelvinW c R x y) := by
    simp only [kelvinW, map_div₀, map_sub, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_conj, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    field_simp [hRc]
  rw [diskBiotSavartKernelReg_def, hnum]
  simp only [cPre, kelvinW, regVec, Complex.real_smul, map_mul, map_inv₀, Complex.conj_ofReal,
    Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- For every `R ≠ 0`, `ε > 0`, and `y : ℂ`, `x ↦ diskBiotSavartKernelReg c R ε x y` is smooth
(`ContDiff ℝ ⊤`) on `ℂ`. -/
theorem contDiff_diskBiotSavartKernelReg (c : ℂ) {R ε : ℝ} (hR : R ≠ 0) (hε : 0 < ε) (y : ℂ) :
    ContDiff ℝ ⊤ (fun x ↦ diskBiotSavartKernelReg c R ε x y) := by
  rw [show (fun x ↦ diskBiotSavartKernelReg c R ε x y) = fun x ↦
      cPre * (regVec ε (x - y) -
        ((y - c) / (R : ℂ)) * starRingEnd ℂ (regVec ε (kelvinW c R x y))) from
    funext fun x ↦ diskBiotSavartKernelReg_eq_comp c hR ε x y]
  have hconj : ContDiff ℝ ⊤ (fun z : ℂ ↦ starRingEnd ℂ z) := Complex.conjCLE.contDiff
  have hkw : ContDiff ℝ ⊤ (fun x ↦ kelvinW c R x y) := by
    rw [show (fun x ↦ kelvinW c R x y) = fun x ↦
        (((y - c) / (R : ℂ)) * starRingEnd ℂ (x - c)) - (R : ℂ) from funext fun x ↦ by
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
      simp only [kelvinW]; field_simp [hRc]; push_cast; ring]
    exact (contDiff_const.mul (hconj.comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  exact contDiff_const.mul (((contDiff_regVec hε).comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_const.mul (hconj.comp ((contDiff_regVec hε).comp hkw))))

/-- Uniform `O(ε⁻¹)` bound on `diskBiotSavartKernelReg c R ε x y` for `x : ℂ` and
`y ∈ Metric.closedBall c R`. -/
theorem norm_diskBiotSavartKernelReg_le {c : ℂ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (x : ℂ)
    {y : ℂ} (hy : y ∈ Metric.closedBall c R) :
    ‖diskBiotSavartKernelReg c R ε x y‖ ≤ (2 * Real.pi * ε)⁻¹ := by
  rw [diskBiotSavartKernelReg_eq_comp c hR.ne' ε x y, norm_mul, norm_cPre]
  have hy_div : ‖(y - c) / (R : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have h2 : ‖((y - c) / (R : ℂ)) * starRingEnd ℂ (regVec ε (kelvinW c R x y))‖ ≤ (2 * ε)⁻¹ := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy_div).trans (norm_regVec_le hε _)
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_regVec_le hε _) h2))
    (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, hε.ne']; ring)

private lemma fderiv_diskBiotSavartKernelReg_eq {c : ℂ} {R ε : ℝ} (hR : R ≠ 0) (hε : 0 < ε)
    (x y : ℂ) :
    fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z y) x =
      (ContinuousLinearMap.mulLeftRight ℝ ℂ cPre 1).comp
        (fderiv ℝ (regVec ε) (x - y) - (mulConjCLM ((y - c) / (R : ℂ))).comp
          ((fderiv ℝ (regVec ε) (kelvinW c R x y)).comp (mulConjCLM ((y - c) / (R : ℂ))))) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  let Lc : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ cPre 1
  let Ay : ℂ →L[ℝ] ℂ := mulConjCLM ((y - c) / (R : ℂ))
  let w : ℂ → ℂ := fun z ↦ kelvinW c R z y
  rw [show (fun z ↦ diskBiotSavartKernelReg c R ε z y) =
      fun z ↦ Lc (regVec ε (z - y) - Ay (regVec ε (w z))) from funext fun z ↦ by
    rw [diskBiotSavartKernelReg_eq_comp c hR]
    simp only [Lc, Ay, w, ContinuousLinearMap.mulLeftRight_apply, mul_one, mulConjCLM_apply]]
  have hDw : HasFDerivAt w Ay x := by
    rw [show w = fun z : ℂ ↦ Ay (z - c) - (R : ℂ) from funext fun z ↦ by
      simp only [w, kelvinW, Ay, mulConjCLM_apply]; field_simp [hRc]; push_cast; ring]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (Ay.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).sub_const (R : ℂ)
  have hD1 : HasFDerivAt (fun z ↦ regVec ε (z - y)) (fderiv ℝ (regVec ε) (x - y)) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      ((contDiff_regVec hε).differentiable (by simp) (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
  have hD2 : HasFDerivAt (fun z ↦ Ay (regVec ε (w z)))
      (Ay.comp ((fderiv ℝ (regVec ε) (w x)).comp Ay)) x :=
    Ay.hasFDerivAt.comp x
      (((contDiff_regVec hε).differentiable (by simp) (w x)).hasFDerivAt.comp x hDw)
  exact (Lc.hasFDerivAt.comp x (hD1.sub hD2)).fderiv

/-- Uniform `O(ε⁻²)` bound on the spatial Fréchet derivative of `diskBiotSavartKernelReg c R ε` for
`x : ℂ` and `y ∈ Metric.closedBall c R`. -/
theorem norm_fderiv_diskBiotSavartKernelReg_le {c : ℂ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (x : ℂ) {y : ℂ} (hy : y ∈ Metric.closedBall c R) :
    ‖fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z y) x‖ ≤ 3 / (Real.pi * ε ^ 2) := by
  rw [fderiv_diskBiotSavartKernelReg_eq hR.ne' hε x y]
  let Lc : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ cPre 1
  let Ay : ℂ →L[ℝ] ℂ := mulConjCLM ((y - c) / (R : ℂ))
  have hLc : ‖Lc‖ ≤ (2 * Real.pi)⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    by simp only [Lc, ContinuousLinearMap.mulLeftRight_apply, mul_one, norm_mul, norm_cPre]; rfl
  have hAy : ‖Ay‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [show Ay v = ((y - c) / (R : ℂ)) * starRingEnd ℂ v from mulConjCLM_apply _ _,
      norm_mul, Complex.norm_conj, one_mul]
    refine mul_le_of_le_one_left (norm_nonneg v) ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have ht2 : ‖Ay.comp ((fderiv ℝ (regVec ε) (kelvinW c R x y)).comp Ay)‖ ≤ 3 / ε ^ 2 :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans <|
      (mul_le_mul hAy (mul_le_mul (norm_fderiv_regVec_le hε _) hAy (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans_eq (by ring)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hLc
    ((norm_sub_le _ _).trans (add_le_add (norm_fderiv_regVec_le hε _) ht2))
    (norm_nonneg _) (by positivity))).trans_eq (by field_simp [Real.pi_ne_zero, hε.ne']; ring)

private lemma inner_fderiv_regVec_symm {ε : ℝ} (hε : 0 < ε) (z u v : ℂ) :
    inner ℝ (fderiv ℝ (regVec ε) z u) v = inner ℝ u (fderiv ℝ (regVec ε) z v) := by
  rw [(hasFDerivAt_regVec hε z).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; rw [real_inner_comm u z]; ring

private lemma inner_mulConjCLM_symm (c u v : ℂ) :
    inner ℝ (mulConjCLM c u) v = inner ℝ u (mulConjCLM c v) := by
  simp only [mulConjCLM_apply, Complex.inner, map_mul, Complex.conj_conj]
  rw [← Complex.conj_re (v * (starRingEnd ℂ c * u))]
  congr 1; simp only [map_mul, Complex.conj_conj]; ring

/-- Exact classical divergence-freeness of `x ↦ diskBiotSavartKernelReg c R ε x y` on all of `ℂ`
for every `R ≠ 0`, `ε > 0`, and `y : ℂ`. -/
theorem isClassicalDivergenceFreeOn_diskBiotSavartKernelReg (c : ℂ) {R ε : ℝ}
    (hR : R ≠ 0) (hε : 0 < ε) (y : ℂ) :
    IsClassicalDivergenceFreeOn Set.univ (fun x ↦ diskBiotSavartKernelReg c R ε x y) := by
  refine ⟨((contDiff_diskBiotSavartKernelReg c hR hε y).differentiable
    (by simp)).differentiableOn, fun x _ ↦ ?_⟩
  rw [pointwiseDiv_complex, fderiv_diskBiotSavartKernelReg_eq hR hε x y]
  let Ay : ℂ →L[ℝ] ℂ := mulConjCLM ((y - c) / (R : ℂ))
  let S : ℂ →L[ℝ] ℂ :=
    fderiv ℝ (regVec ε) (x - y) - Ay.comp ((fderiv ℝ (regVec ε) (kelvinW c R x y)).comp Ay)
  have hreim : (S 1).im = (S Complex.I).re := by
    have hsymm : inner ℝ (S 1) Complex.I = inner ℝ (1 : ℂ) (S Complex.I) := by
      simp only [S, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right,
        inner_fderiv_regVec_symm hε]
      rw [inner_mulConjCLM_symm, inner_fderiv_regVec_symm hε, inner_mulConjCLM_symm]
    simpa [Complex.inner] using hsymm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one]
  change (cPre * S 1).re + (cPre * S Complex.I).im = 0
  rw [show cPre = Complex.mk 0 (-(2 * Real.pi)⁻¹) by
    apply Complex.ext <;> simp [cPre, div_eq_mul_inv], Complex.mul_re, Complex.mul_im, hreim]; ring

private lemma diskBiotSavartKernelReg_boundary_eq {c : ℂ} {R : ℝ} (hR : R ≠ 0) (ε : ℝ)
    {x : ℂ} (hx : ‖x - c‖ = R) (y : ℂ) :
    diskBiotSavartKernelReg c R ε x y =
      ((-((1 - ‖y - c‖ ^ 2 / R ^ 2) / (2 * Real.pi * (‖x - y‖ ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        (Complex.I * (x - c)) := by
  have hden : ‖((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)) / (R : ℂ)‖ ^ 2 =
      ‖x - y‖ ^ 2 := by
    change ‖kelvinW c R x y‖ ^ 2 = ‖x - y‖ ^ 2
    rw [norm_sq_kelvinW c hR, hx, sub_self, zero_mul, zero_div, add_zero]
  rw [diskBiotSavartKernelReg_def, hden, ← sub_div,
    show (x - y) - (((‖y - c‖ ^ 2 / R ^ 2 : ℝ) • (x - c)) - (y - c)) =
      (((1 - ‖y - c‖ ^ 2 / R ^ 2 : ℝ) : ℂ)) * (x - c) by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring]
  push_cast; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact boundary tangency of `diskBiotSavartKernelReg c R ε` on `Metric.sphere c R` for every
`R ≠ 0`, `ε : ℝ`, and `y : ℂ`. -/
theorem inner_diskBiotSavartKernelReg_boundary {c : ℂ} {R : ℝ} (hR : R ≠ 0) (ε : ℝ)
    {x : ℂ} (hx : ‖x - c‖ = R) (y : ℂ) :
    inner ℝ (diskBiotSavartKernelReg c R ε x y) (x - c) = 0 := by
  rw [diskBiotSavartKernelReg_boundary_eq hR ε hx y]
  change inner ℝ ((-((1 - ‖y - c‖ ^ 2 / R ^ 2) / (2 * Real.pi * (‖x - y‖ ^ 2 + ε ^ 2)))) •
      (Complex.I * (x - c))) (x - c) = 0
  rw [real_inner_smul_left, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, zero_mul, one_mul, zero_sub]; ring

private lemma norm_regVec_sub_inv_conj {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0) :
    ‖regVec ε z - (starRingEnd ℂ z)⁻¹‖ = ε ^ 2 / (‖z‖ * (‖z‖ ^ 2 + ε ^ 2)) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : (starRingEnd ℂ z)⁻¹ = z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, div_mul_cancel_left₀ hz]
  rw [regVec, Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul, hinv,
    div_sub_div _ _ (Complex.ofReal_ne_zero.mpr (norm_sq_add_pos hε z).ne')
      (Complex.ofReal_ne_zero.mpr (pow_pos hzp 2).ne'),
    show z * ((‖z‖ ^ 2 : ℝ) : ℂ) - ((‖z‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) * z = -((ε ^ 2 : ℝ) : ℂ) * z by
      push_cast; ring,
    norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε),
    Real.norm_of_nonneg (norm_sq_add_pos hε z).le, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
  field_simp [hzp.ne', (norm_sq_add_pos hε z).ne']

/-- Pointwise approximation error between `diskBiotSavartKernelReg c R ε` and
`ballBiotSavartKernel c R` on `Metric.closedBall c R × Metric.ball c R`. -/
theorem norm_diskBiotSavartKernelReg_sub_le {c : ℂ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {x y : ℂ} (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.ball c R) (hxy : x ≠ y) :
    ‖diskBiotSavartKernelReg c R ε x y - ballBiotSavartKernel c R x y‖ ≤
      ε ^ 2 / (Real.pi * ‖x - y‖ * (‖x - y‖ ^ 2 + ε ^ 2)) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hw_pos : 0 < ‖kelvinW c R x y‖ := norm_kelvinW_pos hR hx hy
  have hle_w : ‖x - y‖ ≤ ‖kelvinW c R x y‖ :=
    norm_sub_le_norm_kelvinW hR.ne' hx (Metric.ball_subset_closedBall hy)
  have hdiff : diskBiotSavartKernelReg c R ε x y - ballBiotSavartKernel c R x y =
      cPre * ((regVec ε (x - y) - (starRingEnd ℂ (x - y))⁻¹) -
        ((y - c) / (R : ℂ)) *
          starRingEnd ℂ (regVec ε (kelvinW c R x y) - (starRingEnd ℂ (kelvinW c R x y))⁻¹)) := by
    rw [diskBiotSavartKernelReg_eq_comp c hR.ne', ballBiotSavartKernel_def]
    simp only [cPre, kelvinW, map_sub, map_inv₀, Complex.conj_conj, div_eq_mul_inv]
    field_simp [hRc]; ring
  rw [hdiff, norm_mul, norm_cPre]
  have h1 := norm_regVec_sub_inv_conj hε (sub_ne_zero.mpr hxy)
  have hy_div : ‖(y - c) / (R : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hy).le
  have h2 : ‖((y - c) / (R : ℂ)) *
      starRingEnd ℂ (regVec ε (kelvinW c R x y) - (starRingEnd ℂ (kelvinW c R x y))⁻¹)‖ ≤
      ε ^ 2 / (‖x - y‖ * (‖x - y‖ ^ 2 + ε ^ 2)) := by
    rw [norm_mul, Complex.norm_conj, norm_regVec_sub_inv_conj hε (norm_pos_iff.mp hw_pos)]
    exact (mul_le_of_le_one_left (by positivity) hy_div).trans (by gcongr)
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1.le h2))
    (by positivity)).trans_eq (by
      field_simp [Real.pi_ne_zero, hxy_pos.ne', (norm_sq_add_pos hε (x - y)).ne']; ring)

private lemma continuous_kelvinW (c : ℂ) (R : ℝ) :
    Continuous (fun p : ℂ × ℂ ↦ kelvinW c R p.1 p.2) :=
  (((continuous_snd.sub continuous_const).mul
    (Complex.continuous_conj.comp (continuous_fst.sub continuous_const))).sub
    continuous_const).div_const _

private lemma continuous_uncurry_diskBiotSavartKernelReg (c : ℂ) {R ε : ℝ} (hR : R ≠ 0)
    (hε : 0 < ε) :
    Continuous (fun p : ℂ × ℂ ↦ diskBiotSavartKernelReg c R ε p.1 p.2) := by
  rw [show (fun p : ℂ × ℂ ↦ diskBiotSavartKernelReg c R ε p.1 p.2) = fun p ↦
      cPre * (regVec ε (p.1 - p.2) -
        ((p.2 - c) / (R : ℂ)) * starRingEnd ℂ (regVec ε (kelvinW c R p.1 p.2)))
    from funext fun p ↦ diskBiotSavartKernelReg_eq_comp c hR ε p.1 p.2]
  have hrv := (contDiff_regVec hε).continuous
  exact continuous_const.mul ((hrv.comp (continuous_fst.sub continuous_snd)).sub
    (((continuous_snd.sub continuous_const).div_const _).mul
      (Complex.continuous_conj.comp (hrv.comp (continuous_kelvinW c R)))))

private lemma continuous_uncurry_fderiv_diskBiotSavartKernelReg (c : ℂ) {R ε : ℝ}
    (hR : R ≠ 0) (hε : 0 < ε) :
    Continuous (fun p : ℂ × ℂ ↦ fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z p.2) p.1) := by
  rw [show (fun p : ℂ × ℂ ↦ fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z p.2) p.1) =
      fun p ↦ (ContinuousLinearMap.mulLeftRight ℝ ℂ cPre 1).comp
        (fderiv ℝ (regVec ε) (p.1 - p.2) - (mulConjCLM ((p.2 - c) / (R : ℂ))).comp
          ((fderiv ℝ (regVec ε) (kelvinW c R p.1 p.2)).comp
            (mulConjCLM ((p.2 - c) / (R : ℂ))))) from
    funext fun p ↦ fderiv_diskBiotSavartKernelReg_eq hR hε p.1 p.2]
  have hDf := (contDiff_regVec hε).continuous_fderiv (by simp)
  have hAy : Continuous (fun y : ℂ ↦ mulConjCLM ((y - c) / (R : ℂ))) :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous.comp <|
      (((ContinuousLinearMap.mulLeftRight ℝ ℂ).flip 1).continuous.comp
        ((continuous_id.sub continuous_const).div_const _))
  have hc : Continuous (fun q : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) ↦ q.1.comp q.2) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := ℂ) (F := ℂ) (G := ℂ)).continuous
  exact hc.comp (continuous_const.prodMk ((hDf.comp (continuous_fst.sub continuous_snd)).sub
    (hc.comp ((hAy.comp continuous_snd).prodMk
      (hc.comp ((hDf.comp (continuous_kelvinW c R)).prodMk (hAy.comp continuous_snd)))))))

private lemma ae_norm_vorticity_smul_fderiv_le {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) :
    ∀ᵐ y ∂volume.restrict (Metric.ball c R), ∀ z : ℂ,
      ‖(ω y : ℝ) • fderiv ℝ (fun u ↦ diskBiotSavartKernelReg c R ε u y) z‖ ≤
        M * (3 / (Real.pi * ε ^ 2)) := by
  filter_upwards [ae_restrict_mem measurableSet_ball, hωb] with y hy hωy z
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hωy
    (norm_fderiv_diskBiotSavartKernelReg_le hR hε z (Metric.ball_subset_closedBall hy))
    (norm_nonneg _) hM

private lemma integrableOn_vorticity_mul_kernelReg {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) (x : ℂ) :
    IntegrableOn (fun y ↦ (ω y : ℂ) * diskBiotSavartKernelReg c R ε x y)
      (Metric.ball c R) volume :=
  (integrableOn_const (volume_ball_ne_top c hR) (C := M * (2 * Real.pi * ε)⁻¹)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hωm).mul
      (((continuous_uncurry_diskBiotSavartKernelReg c hR.ne' hε).comp
        (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable))
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball, hωb] with y hy hωy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hωy
        (norm_diskBiotSavartKernelReg_le hR hε x (Metric.ball_subset_closedBall hy))
        (norm_nonneg _) hM)

private lemma integrableOn_vorticity_smul_fderiv_kernelReg {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) (x : ℂ) :
    IntegrableOn (fun y ↦ (ω y : ℝ) • fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z y) x)
      (Metric.ball c R) volume :=
  (integrableOn_const (volume_ball_ne_top c hR) (C := M * (3 / (Real.pi * ε ^ 2)))).mono'
    (hωm.smul (((continuous_uncurry_fderiv_diskBiotSavartKernelReg c hR.ne' hε).comp
      (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable))
    (by filter_upwards [ae_norm_vorticity_smul_fderiv_le hR hε hM hωb] with y hy; exact hy x)

/-- Fréchet derivative of `diskBiotSavartReg c R ε ω` via differentiation under the integral
sign for bounded `AEStronglyMeasurable` vorticity `ω`. -/
theorem hasFDerivAt_diskBiotSavartReg {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) (x : ℂ) :
    HasFDerivAt (diskBiotSavartReg c R ε ω)
      (∫ y in Metric.ball c R,
        (ω y : ℝ) • fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z y) x) x := by
  rw [show diskBiotSavartReg c R ε ω =
      fun z ↦ ∫ y in Metric.ball c R, (ω y : ℂ) * diskBiotSavartKernelReg c R ε z y from
    funext fun z ↦ diskBiotSavartReg_def c R ε ω z]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y ↦ (ω y : ℝ) • fderiv ℝ (fun u ↦ diskBiotSavartKernelReg c R ε u y) z)
    Filter.univ_mem
    (Eventually.of_forall fun z ↦
      (integrableOn_vorticity_mul_kernelReg hR hε hM hωm hωb z).aestronglyMeasurable)
    (integrableOn_vorticity_mul_kernelReg hR hε hM hωm hωb x)
    (integrableOn_vorticity_smul_fderiv_kernelReg hR hε hM hωm hωb x).aestronglyMeasurable
    (by filter_upwards [ae_norm_vorticity_smul_fderiv_le hR hε hM hωb] with y hy z _; exact hy z)
    (integrableOn_const (volume_ball_ne_top c hR) (C := M * (3 / (Real.pi * ε ^ 2))))
    (Eventually.of_forall fun y z _ ↦ by
      rw [show (fun u ↦ (ω y : ℂ) * diskBiotSavartKernelReg c R ε u y) =
          (ω y : ℝ) • (fun u ↦ diskBiotSavartKernelReg c R ε u y) from
        funext fun u ↦ by simp [Complex.real_smul]]
      exact (((contDiff_diskBiotSavartKernelReg c hR.ne' hε y).differentiable
        (by simp) z).hasFDerivAt).const_smul (ω y : ℝ))

/-- `C^1` regularity of `diskBiotSavartReg c R ε ω` on `ℂ` for bounded `AEStronglyMeasurable`
vorticity `ω`. -/
theorem contDiff_diskBiotSavartReg {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) :
    ContDiff ℝ 1 (diskBiotSavartReg c R ε ω) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_diskBiotSavartReg hR hε hM hωm hωb x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (diskBiotSavartReg c R ε ω) =
      fun x ↦ ∫ y in Metric.ball c R,
        (ω y : ℝ) • fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z y) x from
    funext fun x ↦ (hasFDerivAt_diskBiotSavartReg hR hε hM hωm hωb x).fderiv]
  refine continuous_of_dominated (bound := fun _ ↦ M * (3 / (Real.pi * ε ^ 2)))
    (fun x ↦ (integrableOn_vorticity_smul_fderiv_kernelReg hR hε hM hωm hωb x).aestronglyMeasurable)
    (fun x ↦ by
      filter_upwards [ae_norm_vorticity_smul_fderiv_le hR hε hM hωb] with y hy; exact hy x)
    (integrableOn_const (volume_ball_ne_top c hR))
    (Eventually.of_forall fun y ↦ (continuous_const (y := ω y)).smul
      ((continuous_uncurry_fderiv_diskBiotSavartKernelReg c hR.ne' hε).comp
        (continuous_id.prodMk (continuous_const (y := y)))))

/-- Uniform `O(R² * M / ε²)` operator-norm bound on `fderiv ℝ (diskBiotSavartReg c R ε ω) x`. -/
theorem norm_fderiv_diskBiotSavartReg_le {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) (x : ℂ) :
    ‖fderiv ℝ (diskBiotSavartReg c R ε ω) x‖ ≤ 3 * R ^ 2 * M / ε ^ 2 := by
  rw [(hasFDerivAt_diskBiotSavartReg hR hε hM hωm hωb x).fderiv]
  have hle := norm_integral_le_of_norm_le
    (f := fun y ↦ (ω y : ℝ) • fderiv ℝ (fun z ↦ diskBiotSavartKernelReg c R ε z y) x)
    (integrableOn_const (volume_ball_ne_top c hR) (C := M * (3 / (Real.pi * ε ^ 2))))
    (by filter_upwards [ae_norm_vorticity_smul_fderiv_le hR hε hM hωb] with y hy; exact hy x)
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_eq_pi_mul_sq c hR,
    ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle.trans (le_of_eq (by field_simp [Real.pi_ne_zero, hε.ne']))

/-- Exact classical divergence-freeness of `diskBiotSavartReg c R ε ω` on `ℂ`. -/
theorem isClassicalDivergenceFreeOn_diskBiotSavartReg {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M) :
    IsClassicalDivergenceFreeOn Set.univ (diskBiotSavartReg c R ε ω) := by
  refine ⟨fun x _ ↦
      (hasFDerivAt_diskBiotSavartReg hR hε hM hωm hωb x).differentiableAt.differentiableWithinAt,
    fun x _ ↦ ?_⟩
  let trCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ := (Complex.reCLM.comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ))) +
    (Complex.imCLM.comp (ContinuousLinearMap.apply ℝ ℂ Complex.I))
  have htr : ∀ A : ℂ →L[ℝ] ℂ, trCLM A = (A 1).re + (A Complex.I).im := fun _ ↦ rfl
  rw [pointwiseDiv_complex, (hasFDerivAt_diskBiotSavartReg hR hε hM hωm hωb x).fderiv, ← htr,
    ← trCLM.integral_comp_comm
      (integrableOn_vorticity_smul_fderiv_kernelReg hR hε hM hωm hωb x)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  rw [map_smul, smul_eq_mul, htr, ← pointwiseDiv_complex,
    (isClassicalDivergenceFreeOn_diskBiotSavartKernelReg c hR.ne' hε y).pointwiseDiv_eq_zero
      (mem_univ x), mul_zero]

/-- Exact boundary tangency of `diskBiotSavartReg c R ε ω` on `Metric.sphere c R` for bounded
`AEStronglyMeasurable` vorticity `ω`. -/
theorem inner_diskBiotSavartReg_boundary {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M)
    {x : ℂ} (hx : ‖x - c‖ = R) :
    inner ℝ (diskBiotSavartReg c R ε ω x) (x - c) = 0 := by
  rw [diskBiotSavartReg_def, real_inner_comm]
  change (innerSL ℝ (x - c))
    (∫ y in Metric.ball c R, (ω y : ℂ) * diskBiotSavartKernelReg c R ε x y) = 0
  rw [← (innerSL ℝ (x - c)).integral_comp_comm
    (integrableOn_vorticity_mul_kernelReg hR hε hM hωm hωb x)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  change inner ℝ (x - c) ((ω y : ℝ) • diskBiotSavartKernelReg c R ε x y) = 0
  rw [real_inner_smul_right, real_inner_comm,
    inner_diskBiotSavartKernelReg_boundary hR.ne' ε hx y, mul_zero]

private lemma lintegral_ball_zero_radial_eq (R : ℝ) {f : ℝ → ℝ} (hf_m : Measurable f) :
    ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (f ‖z‖) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal r * ENNReal.ofReal (f r) := by
  have hae : Metric.ball (0 : ℂ) R =ᵐ[volume] {z : ℂ | ‖z‖ ∈ Set.Ioo (0 : ℝ) R} := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (t := {0}) (fun z ⟨h1, h2⟩ ↦ by
        by_contra hz; exact h2 ⟨norm_pos_iff.mpr hz, by simpa [Metric.mem_ball] using h1⟩)
      (by simp), measure_mono_null (t := ∅)
      (fun _ ⟨h1, h2⟩ ↦ h2 (by simpa [Metric.mem_ball] using h1.2)) (by simp)⟩
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (f r)
  have hg_m : Measurable g := ENNReal.measurable_ofReal.comp hf_m
  rw [setLIntegral_congr hae]; change ∫⁻ z in {z : ℂ | ‖z‖ ∈ Set.Ioo (0 : ℝ) R}, g ‖z‖ = _
  rw [← lintegral_indicator (show MeasurableSet {z : ℂ | ‖z‖ ∈ Set.Ioo (0 : ℝ) R} from
        continuous_norm.measurable measurableSet_Ioo), ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      {z : ℂ | ‖z‖ ∈ Set.Ioo (0 : ℝ) R}.indicator (fun z ↦ g ‖z‖) (Complex.polarCoord.symm p) =
      ∫⁻ p in polarCoord.target, (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun p ↦ ENNReal.ofReal p.1 * g p.1) p :=
    setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ by
      have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      by_cases hm : p.1 ∈ Set.Ioo (0 : ℝ) R
      · rw [Set.indicator_of_mem (show Complex.polarCoord.symm p ∈ _ by
              change ‖Complex.polarCoord.symm p‖ ∈ Set.Ioo (0 : ℝ) R; rwa [hn]),
          Set.indicator_of_mem (⟨hm, hp.2⟩ : p ∈ Set.Ioo (0 : ℝ) R ×ˢ _), hn, smul_eq_mul]
      · rw [Set.indicator_of_notMem (show Complex.polarCoord.symm p ∉ _ by
              change ‖Complex.polarCoord.symm p‖ ∉ Set.Ioo (0 : ℝ) R; rwa [hn]),
          Set.indicator_of_notMem (fun h : p ∈ Set.Ioo (0 : ℝ) R ×ˢ _ ↦ hm h.1), smul_zero]
  rw [hcongr, lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_left.mpr (show Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target
      from Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl),
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g p.1)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hg_m.comp measurable_fst)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul]
  rw [lintegral_mul_const _ (show Measurable (fun r : ℝ ↦ ENNReal.ofReal r * g r) from
        ENNReal.measurable_ofReal.mul hg_m), mul_comm]

private lemma lintegral_radial_arctan {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (ε ^ 2 / (‖z‖ * (‖z‖ ^ 2 + ε ^ 2))) =
      ENNReal.ofReal (2 * Real.pi * ε * Real.arctan (R / ε)) := by
  have hf_m : Measurable (fun r : ℝ ↦ ε ^ 2 / (r * (r ^ 2 + ε ^ 2))) :=
    measurable_const.div (measurable_id.mul ((measurable_id.pow_const 2).add measurable_const))
  rw [lintegral_ball_zero_radial_eq R hf_m]
  have hc : ContinuousOn (fun r : ℝ ↦ ε ^ 2 / (r ^ 2 + ε ^ 2)) (Set.uIcc 0 R) :=
    continuousOn_const.div ((continuousOn_id.pow 2).add continuousOn_const) fun _ _ ↦ by positivity
  have hftc : ∫ r in (0 : ℝ)..R, ε ^ 2 / (r ^ 2 + ε ^ 2) = ε * Real.arctan (R / ε) := by
    simpa [Real.arctan_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ ε * Real.arctan (r / ε)) (f' := fun r : ℝ ↦ ε ^ 2 / (r ^ 2 + ε ^ 2))
      (fun r _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ ε * Real.arctan (x / ε))
            (ε * ((1 + (r / ε) ^ 2)⁻¹ * (1 / ε))) r := by
          simpa [Function.comp_def] using
            ((Real.hasDerivAt_arctan (r / ε)).comp r ((hasDerivAt_id r).div_const ε)).const_mul ε
        exact hd.congr_deriv (by
          have h1 : (0 : ℝ) < 1 + (r / ε) ^ 2 := by positivity
          field_simp [hε.ne', h1.ne', (by positivity : r ^ 2 + ε ^ 2 ≠ 0)]; ring))
      hc.intervalIntegrable
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    setLIntegral_congr_fun measurableSet_Ioc (g := fun r ↦ ENNReal.ofReal (ε ^ 2 / (r ^ 2 + ε ^ 2)))
      fun r hr ↦ by
        rw [← ENNReal.ofReal_mul hr.1.le]; congr 1
        field_simp [hr.1.ne', (by positivity : r ^ 2 + ε ^ 2 ≠ 0)],
    ← ofReal_integral_eq_lintegral_ofReal hc.intervalIntegrable.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ by positivity),
    ← intervalIntegral.integral_of_le hR.le, hftc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma integrableOn_inv_norm_sub_ball (c : ℂ) (R : ℝ) (x : ℂ) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖⁻¹) (Metric.ball c R) volume := by
  have hsub : Metric.ball c R ⊆ Metric.ball x (‖x - c‖ + R) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - x‖ = ‖(y - c) - (x - c)‖ := by ring_nf
      _ ≤ ‖y - c‖ + ‖x - c‖ := norm_sub_le _ _
      _ < R + ‖x - c‖ := by linarith
      _ = ‖x - c‖ + R := add_comm _ _
  have h0 : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball (0 : ℂ) (‖x - c‖ + R)) volume := by
    refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
    change ∫⁻ z in Metric.ball (0 : ℂ) (‖x - c‖ + R), ENNReal.ofReal ((fun r : ℝ ↦ r⁻¹) ‖z‖) < ⊤
    rw [lintegral_ball_zero_radial_eq (‖x - c‖ + R) measurable_inv]
    have hl : ∫⁻ r in Set.Ioo (0 : ℝ) (‖x - c‖ + R), ENNReal.ofReal r * ENNReal.ofReal r⁻¹ =
        ENNReal.ofReal (‖x - c‖ + R) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞)) fun r hr ↦ by
        rw [← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one],
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
    rw [hl]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
  have hpre : (fun y : ℂ ↦ x - y) ⁻¹' Metric.ball (0 : ℂ) (‖x - c‖ + R) =
      Metric.ball x (‖x - c‖ + R) := by
    ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h1 := (hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft x)
    (f := fun z : ℂ ↦ ‖z‖⁻¹) (s := Metric.ball (0 : ℂ) (‖x - c‖ + R))).mpr h0
  rw [hpre] at h1; exact h1.mono_set hsub

private lemma integrableOn_ballBiotSavartKernel {c : ℂ} {R : ℝ} (hR : 0 < R) (x : ℂ)
    (hx : x ∈ Metric.closedBall c R) :
    IntegrableOn (fun y ↦ ballBiotSavartKernel c R x y) (Metric.ball c R) volume := by
  have hm : Measurable (fun y ↦ ballBiotSavartKernel c R x y) := by
    unfold ballBiotSavartKernel
    exact (measurable_const.mul
      (((Complex.continuous_conj.comp (continuous_const.sub continuous_id)).measurable.inv).sub
        ((measurable_id.sub measurable_const).div
          (((measurable_id.sub measurable_const).mul measurable_const).sub measurable_const)))).neg
  have hae_ne : ∀ᵐ y ∂volume.restrict (Metric.ball c R), y ≠ x := by
    rw [ae_iff]; exact measure_mono_null (t := {x}) (fun y hy ↦ by simpa using hy) (by simp)
  refine ((integrableOn_inv_norm_sub_ball c R x).const_mul Real.pi⁻¹).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with y hy hxy
  have hy_cb := Metric.ball_subset_closedBall hy
  have hkw : ‖kelvinW c R x y‖ = ‖(y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)‖ / R := by
    rw [kelvinW, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h1 : ‖(starRingEnd ℂ (x - y))⁻¹‖ = ‖x - y‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
  have h2 : ‖(y - c) / ((y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ))‖ ≤ ‖x - y‖⁻¹ := by
    have hpos := norm_kelvinW_pos hR hx hy
    rw [norm_div, show ‖(y - c) * starRingEnd ℂ (x - c) - ((R ^ 2 : ℝ) : ℂ)‖ = R * ‖kelvinW c R x y‖
      by rw [hkw]; field_simp [hR.ne']]
    have hdiv : ‖y - c‖ / R ≤ 1 := (div_le_one hR).mpr
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cb)
    rw [div_mul_eq_div_div, div_le_iff₀ hpos, inv_mul_eq_div]
    calc ‖y - c‖ / R ≤ 1 := hdiv
      _ = ‖x - y‖ / ‖x - y‖ := (div_self (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)).ne').symm
      _ ≤ ‖kelvinW c R x y‖ / ‖x - y‖ :=
          div_le_div_of_nonneg_right (norm_sub_le_norm_kelvinW hR.ne' hx hy_cb) (norm_nonneg _)
  rw [ballBiotSavartKernel_def, norm_neg, norm_mul,
    show ‖Complex.I / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
      rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, one_div]]
  have htri := (norm_sub_le _ _).trans (add_le_add h1.le h2)
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)

/-- Uniform `O(M * ε)` convergence of `diskBiotSavartReg c R ε ω` to `ballBiotSavart c R ω` on
`Metric.closedBall c R` for every bounded `AEStronglyMeasurable` vorticity `ω` and every
`ε > 0`. -/
theorem norm_diskBiotSavartReg_sub_le {c : ℂ} {R ε M : ℝ} {ω : ℂ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hM : 0 ≤ M)
    (hωm : AEStronglyMeasurable ω (volume.restrict (Metric.ball c R)))
    (hωb : ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω y| ≤ M)
    {x : ℂ} (hx : x ∈ Metric.closedBall c R) :
    ‖diskBiotSavartReg c R ε ω x - ballBiotSavart c R ω x‖ ≤ Real.pi * M * ε := by
  have hsub : Metric.ball c R ⊆ Metric.ball x (2 * R) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have htri : ‖y - x‖ ≤ ‖y - c‖ + ‖x - c‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (y - c) (x - c)
    linarith
  let h : ℂ → ℝ := fun z ↦ ε ^ 2 / (‖z‖ * (‖z‖ ^ 2 + ε ^ 2))
  have hh_m : Measurable h := measurable_const.div (continuous_norm.measurable.mul
    ((continuous_norm.measurable.pow_const 2).add measurable_const))
  have hball : IntegrableOn (fun y : ℂ ↦ h (x - y)) (Metric.ball x (2 * R)) volume ∧
      ∫ y in Metric.ball x (2 * R), h (x - y) = 2 * Real.pi * ε * Real.arctan (2 * R / ε) := by
    have h0 : IntegrableOn h (Metric.ball (0 : ℂ) (2 * R)) volume := ⟨hh_m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity),
        lintegral_radial_arctan hε (by positivity)]; exact ENNReal.ofReal_lt_top⟩
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
    have hpre : (fun y : ℂ ↦ x - y) ⁻¹' Metric.ball (0 : ℂ) (2 * R) = Metric.ball x (2 * R) := by
      ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have h1 := (hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft x) (f := h)
      (s := Metric.ball (0 : ℂ) (2 * R))).mpr h0
    have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft x) h
      (Metric.ball (0 : ℂ) (2 * R))
    rw [hpre] at h1 h2; refine ⟨h1, h2.trans ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
        hh_m.aestronglyMeasurable, lintegral_radial_arctan hε (by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (by positivity)))]
  have hint_reg := integrableOn_vorticity_mul_kernelReg hR hε hM hωm hωb x
  have hint_bs : IntegrableOn (fun y ↦ (ω y : ℂ) * ballBiotSavartKernel c R x y)
      (Metric.ball c R) volume :=
    ((integrableOn_ballBiotSavartKernel hR x hx).norm.const_mul M).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hωm).mul
        (integrableOn_ballBiotSavartKernel hR x hx).aestronglyMeasurable) (by
      filter_upwards [hωb] with y hωy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hωy (norm_nonneg _))
  have hae_ne : ∀ᵐ y ∂volume.restrict (Metric.ball c R), y ≠ x := by
    rw [ae_iff]; exact measure_mono_null (t := {x}) (fun y hy ↦ by simpa using hy) (by simp)
  have harc : Real.arctan (2 * R / ε) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  calc ‖diskBiotSavartReg c R ε ω x - ballBiotSavart c R ω x‖
      ≤ ∫ y in Metric.ball c R, ‖(ω y : ℂ) * diskBiotSavartKernelReg c R ε x y -
            (ω y : ℂ) * ballBiotSavartKernel c R x y‖ := by
        rw [diskBiotSavartReg_def, ballBiotSavart_def, ← integral_sub hint_reg hint_bs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ y in Metric.ball c R, (M / Real.pi) * h (x - y) := by
        refine integral_mono_ae (hint_reg.sub hint_bs).norm
          ((hball.1.mono_set hsub).const_mul (M / Real.pi)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, hωb, hae_ne] with y hy hωy hne
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hωy (norm_diskBiotSavartKernelReg_sub_le hR hε hx hy hne.symm)
          (norm_nonneg _) hM).trans_eq (by simp only [h]; field_simp [Real.pi_ne_zero])
    _ = (M / Real.pi) * ∫ y in Metric.ball c R, h (x - y) := integral_const_mul _ _
    _ ≤ (M / Real.pi) * (2 * Real.pi * ε * Real.arctan (2 * R / ε)) := by
        rw [← hball.2]; exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hball.1 (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset)
          (by positivity)
    _ ≤ (M / Real.pi) * (2 * Real.pi * ε * (Real.pi / 2)) := by gcongr
    _ = Real.pi * M * ε := by field_simp [Real.pi_ne_zero]

/-! ### 2. Liouville's theorem for $C^1$ divergence-free flows on `Metric.ball c R` -/

/-- Global Borel measurability of `osgoodBallFlow` on a proper real inner product space. -/
theorem measurable_osgoodBallFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {c : E} {R : ℝ} (hR : 0 < R)
    {v : ℝ → E → E} (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall c R))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R, ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : E, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0) (s t : ℝ) :
    Measurable (osgoodBallFlow hR hv_cont hv_lip hv_tan s t) := by
  classical
  rw [show osgoodBallFlow hR hv_cont hv_lip hv_tan s t =
      (closedBall c R).piecewise (osgoodBallFlow hR hv_cont hv_lip hv_tan s t) id from by
    ext x; by_cases hx : x ∈ closedBall c R
    · simp [Set.piecewise, hx]
    · simp only [Set.piecewise, hx, ↓reduceIte, id_eq]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hx]
  exact (((continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp
    ((continuous_const (y := (s, t))).prodMk continuous_id).continuousOn
    fun _ hx ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx⟩).measurable_piecewise
    continuous_id.continuousOn isClosed_closedBall.measurableSet)

private lemma le_logLipModulus {r : ℝ} (hr : 0 ≤ r) : r ≤ logLipModulus r := by
  rcases hr.eq_or_lt with rfl | hpos; · simp
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [logLipModulus_of_pos_le_one hpos hr1]; nlinarith [Real.log_nonpos hpos.le hr1]
  · rw [logLipModulus_of_one_lt hr1]; linarith

private lemma norm_le_gronwall_directed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {s t δ K ε : ℝ} (hf : ∀ τ ∈ uIcc s t, HasDerivAt f (f' τ) τ)
    (hs : ‖f s‖ ≤ δ) (hb : ∀ τ ∈ uIcc s t, ‖f' τ‖ ≤ K * ‖f τ‖ + ε) :
    ‖f t‖ ≤ gronwallBound δ K ε |t - s| := by
  let sgn : ℝ := if s ≤ t then 1 else -1
  have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let p : ℝ → ℝ := fun u ↦ s + sgn * u
  have hp_mem : ∀ u ∈ Icc 0 |t - s|, p u ∈ uIcc s t := fun u hu ↦ by
    dsimp [p, sgn]; split_ifs with h
    · rw [uIcc_of_le h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [uIcc_of_ge (not_le.mp h).le]; rw [abs_of_neg (sub_neg.mpr (not_le.mp h)), neg_sub] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hp_end : p |t - s| = t := by
    dsimp [p, sgn]; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have hd : ∀ u ∈ Icc 0 |t - s|, HasDerivAt (f ∘ p) (sgn • f' (p u)) u := fun u hu ↦
    (hf (p u) (hp_mem u hu)).scomp u
      (by simpa only [p, mul_one, id_eq] using ((hasDerivAt_id u).const_mul sgn).const_add s)
  simpa [p, hp_end] using norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simpa [p] using hs)
    (fun u hu ↦ by
      rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
      exact hb (p u) (hp_mem u (Ico_subset_Icc_self hu)))
    |t - s| ⟨abs_nonneg _, le_rfl⟩

private lemma gronwallBound_zero_le {K ε T : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε T ≤ ε * T * Real.exp (K * T) := by
  rcases hK.eq_or_lt with rfl | hKpos; · simp [gronwallBound]
  rw [gronwallBound_of_K_ne_0 hKpos.ne']; simp only [zero_mul, zero_add]
  have h1 : 1 - K * T ≤ Real.exp (-(K * T)) := by linarith [Real.add_one_le_exp (-(K * T))]
  have h2 : (1 - K * T) * Real.exp (K * T) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  exact (mul_le_mul_of_nonneg_left (by linarith : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T))
    (div_nonneg hε hKpos.le)).trans_eq (by field_simp [hKpos.ne'])

/-- Spatial Fréchet differentiability of `osgoodBallFlow` on `Metric.ball c R` for $C^1$ vector
fields on `Metric.closedBall c R`, with derivative given by the variational linear propagator
`linearPropagator`. -/
theorem hasFDerivAt_osgoodBallFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {c : E} {R : ℝ} (hR : 0 < R) {v : ℝ → E → E}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall c R))
    (hv_diff : ∀ t : ℝ, ∀ y ∈ closedBall c R, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2)
      (univ ×ˢ closedBall c R))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R, ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : E, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0)
    (s t : ℝ) {x : E} (hx : x ∈ ball c R) :
    HasFDerivAt (osgoodBallFlow hR hv_cont hv_lip hv_tan s t)
      (linearPropagator (fun τ ↦ fderiv ℝ (v τ)
        (osgoodBallFlow hR hv_cont hv_lip hv_tan s τ x)) t s) x := by
  let Φ := osgoodBallFlow hR hv_cont hv_lip hv_tan
  have hx_cb : x ∈ closedBall c R := Metric.ball_subset_closedBall hx
  have hx_norm : ‖x - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  let A : ℝ → (E →L[ℝ] E) := fun τ ↦ fderiv ℝ (v τ) (Φ s τ x)
  have hA_cont : Continuous A := hv_fderiv_cont.comp_continuous (continuous_id.prodMk <|
    (continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp_continuous
      (((continuous_const (y := s)).prodMk continuous_id).prodMk continuous_const)
      fun _ ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx_cb⟩)
    fun τ ↦ ⟨mem_univ _, osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ hx_cb⟩
  let J : ℝ → (E →L[ℝ] E) := fun τ ↦ linearPropagator A τ s
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let a : ℝ := min s t; let b : ℝ := max s t; let T : ℝ := |t - s|
  have hba : b - a = T := max_sub_min_eq_abs s t
  have hK : IsCompact (Icc a b ×ˢ closedBall c R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hv_fderiv_cont.mono (prod_subset_prod_left (subset_univ _)))
  let L : ℝ := max L₀ 0; have hL : 0 ≤ L := le_max_right _ _
  have hDf_le : ∀ τ ∈ Icc a b, ∀ y ∈ closedBall c R, ‖fderiv ℝ (v τ) y‖ ≤ L :=
    fun τ hτ y hy ↦ (hL₀ (τ, y) ⟨hτ, hy⟩).trans (le_max_left _ _)
  let η : ℝ := ε / ((T + 1) * Real.exp (2 * L * T)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨σ, hσ, hσ_spec⟩ := (Metric.uniformContinuousOn_iff.mp <|
    hK.uniformContinuousOn_of_continuous
      (hv_fderiv_cont.mono (prod_subset_prod_left (subset_univ _)))) η hη
  let δ : ℝ := min ((R - ‖x - c‖) / 2) ((σ / 2) / Real.exp (L * T))
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr hx_norm) two_pos)
    (div_pos (half_pos hσ) (Real.exp_pos _))
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) hδ] with h hh
  have hh_le : ‖h‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  have hxh : x + h ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖x + h - c‖ ≤ ‖x - c‖ + ‖h‖ := by
      simpa only [add_sub_right_comm] using norm_add_le (x - c) h
    linarith [hh_le.trans (min_le_left _ _), hx_norm]
  have hdiff_bound : ∀ τ ∈ Icc a b, ‖Φ s τ (x + h) - Φ s τ x‖ ≤ ‖h‖ * Real.exp (L * T) :=
    fun τ hτ ↦ by
      have hu_sub : uIcc s τ ⊆ Icc a b := uIcc_subset_Icc ⟨min_le_left _ _, le_max_left _ _⟩ hτ
      have hgr := norm_le_gronwall_directed (f := fun r ↦ Φ s r (x + h) - Φ s r x)
        (f' := fun r ↦ v r (Φ s r (x + h)) - v r (Φ s r x)) (s := s) (t := τ) (δ := ‖h‖)
        (K := L) (ε := 0)
        (fun r _ ↦ (osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s r hxh).sub
          (osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s r hx_cb))
        (by simp [Φ, osgoodBallFlow_self]) (fun r hr ↦ by
          rw [add_zero]
          exact (convex_closedBall c R).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun y hy ↦ (hv_diff r y hy).hasFDerivAt.hasFDerivWithinAt)
            (fun y hy ↦ hDf_le r (hu_sub hr) y hy)
            (osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s r hx_cb)
            (osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s r hxh))
      rw [gronwallBound_ε0] at hgr
      have hτs : |τ - s| ≤ T := abs_sub_le_iff.mpr
        ⟨by linarith [hτ.2, min_le_left s t, hba], by linarith [hτ.1, le_max_left s t, hba]⟩
      exact hgr.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτs hL)) (norm_nonneg h))
  have hhσ : ‖h‖ * Real.exp (L * T) ≤ σ / 2 := by
    have := mul_le_mul_of_nonneg_right (hh_le.trans (min_le_right _ _)) (Real.exp_pos (L * T)).le
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this
  have hrem_gr := norm_le_gronwall_directed (f := fun r ↦ Φ s r (x + h) - Φ s r x - J r h)
    (f' := fun r ↦ v r (Φ s r (x + h)) - v r (Φ s r x) - A r (J r h)) (s := s) (t := t)
    (δ := 0) (K := L) (ε := η * (‖h‖ * Real.exp (L * T)))
    (fun r _ ↦ ((osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s r hxh).sub
      (osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s r hx_cb)).sub
      (hasDerivAt_linearPropagator_apply hA_cont s h r))
    (by simp [Φ, J, osgoodBallFlow_self, linearPropagator_self hA_cont])
    (fun r hr ↦ by
      have hr_ab : r ∈ Icc a b := hr; let y₀ : E := Φ s r x; let y₁ : E := Φ s r (x + h)
      have hy₀ := osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s r hx_cb
      have hy₁ := osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s r hxh
      have hconv : Convex ℝ (closedBall c R ∩ closedBall y₀ (σ / 2)) :=
        (convex_closedBall c R).inter (convex_closedBall y₀ (σ / 2))
      have hmvt : ‖(v r y₁ - A r y₁) - (v r y₀ - A r y₀)‖ ≤ η * ‖y₁ - y₀‖ :=
        hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y ↦ v r y - A r y)
          (fun y (hy : y ∈ closedBall c R ∩ closedBall y₀ (σ / 2)) ↦
            ((hv_diff r y hy.1).hasFDerivAt.sub (A r).hasFDerivAt).hasFDerivWithinAt)
          (fun y (hy : y ∈ closedBall c R ∩ closedBall y₀ (σ / 2)) ↦ by
            have hd := hσ_spec (r, y) ⟨hr_ab, hy.1⟩ (r, y₀) ⟨hr_ab, hy₀⟩ (by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              linarith [mem_closedBall.mp hy.2])
            simpa only [dist_eq_norm, A, y₀] using hd.le)
          ⟨hy₀, mem_closedBall_self (half_pos hσ).le⟩
          ⟨hy₁, by rw [mem_closedBall, dist_eq_norm]; exact (hdiff_bound r hr_ab).trans hhσ⟩
      rw [show v r (Φ s r (x + h)) - v r (Φ s r x) - A r (J r h) =
          A r (y₁ - y₀ - J r h) + ((v r y₁ - A r y₁) - (v r y₀ - A r y₀)) by
        rw [map_sub, map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDf_le r hr_ab y₀ hy₀) (norm_nonneg _)))
        (hmvt.trans (mul_le_mul_of_nonneg_left (hdiff_bound r hr_ab) hη.le))))
  calc ‖Φ s t (x + h) - Φ s t x - J t h‖
      ≤ (η * (‖h‖ * Real.exp (L * T))) * T * Real.exp (L * T) :=
        hrem_gr.trans (gronwallBound_zero_le hL (by positivity))
    _ ≤ (η * (‖h‖ * Real.exp (L * T))) * (T + 1) * Real.exp (L * T) := by gcongr; linarith
    _ = ε * ‖h‖ := by
        have hpos : (T + 1) * Real.exp (2 * L * T) ≠ 0 := by positivity
        have hexp : Real.exp (L * T) * Real.exp (L * T) = Real.exp (2 * L * T) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = η * ((T + 1) * (Real.exp (L * T) * Real.exp (L * T))) * ‖h‖ := by ring
          _ = (ε / ((T + 1) * Real.exp (2 * L * T))) * ((T + 1) * Real.exp (2 * L * T)) * ‖h‖ := by
              rw [hexp]
          _ = ε * ‖h‖ := by rw [div_mul_cancel₀ _ hpos]

private lemma det_linearPropagator_eq_one {A : ℝ → (ℂ →L[ℝ] ℂ)} (hA : Continuous A)
    (htr : ∀ τ : ℝ, LinearMap.trace ℝ ℂ (A τ : ℂ →ₗ[ℝ] ℂ) = 0) (s t : ℝ) :
    LinearMap.det ((linearPropagator A t s : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := by
  let J : ℝ → (ℂ →L[ℝ] ℂ) := fun τ ↦ linearPropagator A τ s
  let d : ℝ → ℝ := fun τ ↦ LinearMap.det ((J τ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hd_eq : ∀ τ, d τ = (J τ 1).re * (J τ Complex.I).im - (J τ 1).im * (J τ Complex.I).re :=
    fun τ ↦ det_complex_linearMap (J τ : ℂ →ₗ[ℝ] ℂ)
  have hd_has (τ : ℝ) : HasDerivAt d
      (((A τ (J τ 1)).re * (J τ Complex.I).im + (J τ 1).re * (A τ (J τ Complex.I)).im) -
        ((A τ (J τ 1)).im * (J τ Complex.I).re + (J τ 1).im * (A τ (J τ Complex.I)).re)) τ := by
    have h1 := hasDerivAt_linearPropagator_apply hA s (1 : ℂ) τ
    have hI := hasDerivAt_linearPropagator_apply hA s Complex.I τ
    rw [show d = fun r ↦ (J r 1).re * (J r Complex.I).im - (J r 1).im * (J r Complex.I).re from
      funext hd_eq]
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ h1).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hI)).sub
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ h1).mul
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hI))
  have hd_zero : ∀ τ, deriv d τ = 0 := fun τ ↦ by
    have hdecomp (u : ℂ) : A τ u = u.re • A τ 1 + u.im • A τ Complex.I := by
      conv_lhs => rw [← Complex.re_add_im u]
      rw [map_add, show ((u.re : ℝ) : ℂ) = u.re • (1 : ℂ) by simp,
        show ((u.im : ℝ) : ℂ) * Complex.I = u.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul]
    have htr0 : (A τ 1).re + (A τ Complex.I).im = 0 := by
      have h := htr τ; rwa [trace_complex_linearMap] at h
    rw [(hd_has τ).deriv, hdecomp (J τ 1), hdecomp (J τ Complex.I)]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination d τ * htr0 + (by rw [hd_eq τ]; ring :
      ((J τ 1).re * (A τ 1).re + (J τ 1).im * (A τ Complex.I).re) * (J τ Complex.I).im +
        (J τ 1).re * ((J τ Complex.I).re * (A τ 1).im + (J τ Complex.I).im * (A τ Complex.I).im) -
        (((J τ 1).re * (A τ 1).im + (J τ 1).im * (A τ Complex.I).im) * (J τ Complex.I).re +
          (J τ 1).im *
            ((J τ Complex.I).re * (A τ 1).re + (J τ Complex.I).im * (A τ Complex.I).re)) -
        d τ * ((A τ 1).re + (A τ Complex.I).im) = 0)
  exact (is_const_of_deriv_eq_zero (fun τ ↦ (hd_has τ).differentiableAt) hd_zero t s).trans
    (by rw [hd_eq s]; simp [J, linearPropagator_self hA])

/-- **Liouville's theorem for $C^1$ divergence-free flows on `Metric.ball c R`.** -/
theorem measurePreserving_osgoodBallFlow_of_isClassicalDivergenceFreeOn
    {c : ℂ} {R : ℝ} (hR : 0 < R) {v : ℝ → ℂ → ℂ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall c R))
    (hv_diff : ∀ t : ℝ, ∀ y ∈ closedBall c R, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2)
      (univ ×ˢ closedBall c R))
    (hv_div : ∀ t : ℝ, IsClassicalDivergenceFreeOn (ball c R) (v t))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0)
    (s t : ℝ) :
    MeasurePreserving (osgoodBallFlow hR hv_cont hv_lip hv_tan s t)
      (volume.restrict (ball c R)) (volume.restrict (ball c R)) := by
  let Φ := osgoodBallFlow hR hv_cont hv_lip hv_tan
  refine ⟨measurable_osgoodBallFlow hR hv_cont hv_lip hv_tan s t, ?_⟩
  let J : ℂ → (ℂ →L[ℝ] ℂ) := fun x ↦ linearPropagator (fun τ ↦ fderiv ℝ (v τ) (Φ s τ x)) t s
  have hJ_det : ∀ x ∈ ball c R, |(J x).det| = 1 := fun x hx ↦ by
    have hx_cb := Metric.ball_subset_closedBall hx
    have hA_cont : Continuous (fun τ ↦ fderiv ℝ (v τ) (Φ s τ x)) :=
      hv_fderiv_cont.comp_continuous (continuous_id.prodMk <|
        (continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp_continuous
          (((continuous_const (y := s)).prodMk continuous_id).prodMk continuous_const)
          fun _ ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx_cb⟩)
        fun τ ↦ ⟨mem_univ _, osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ hx_cb⟩
    have htr : ∀ τ, LinearMap.trace ℝ ℂ (fderiv ℝ (v τ) (Φ s τ x) : ℂ →ₗ[ℝ] ℂ) = 0 := fun τ ↦
      (hv_div τ).pointwiseDiv_eq_zero (osgoodBallFlow_mem_ball hR hv_cont hv_lip hv_tan s τ hx)
    rw [ContinuousLinearMap.det, det_linearPropagator_eq_one hA_cont htr s t, abs_one]
  have hinj : InjOn (Φ s t) (ball c R) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h1 := congr_arg (Φ t s) heq; dsimp only [Φ] at h1
    rwa [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan s t s (Metric.ball_subset_closedBall hx₁),
      osgoodBallFlow_comp hR hv_cont hv_lip hv_tan s t s (Metric.ball_subset_closedBall hx₂),
      osgoodBallFlow_self, osgoodBallFlow_self] at h1
  have himg : Φ s t '' ball c R = ball c R := by
    ext y; refine ⟨?_, fun hy ↦ ⟨Φ t s y, osgoodBallFlow_mem_ball hR hv_cont hv_lip hv_tan t s hy,
      by dsimp only [Φ]; rw [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan t s t
        (Metric.ball_subset_closedBall hy), osgoodBallFlow_self]⟩⟩
    rintro ⟨x, hx, rfl⟩; exact osgoodBallFlow_mem_ball hR hv_cont hv_lip hv_tan s t hx
  have hcov := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℂ))
    measurableSet_ball.nullMeasurableSet
    (fun x hx ↦ (hasFDerivAt_osgoodBallFlow hR hv_cont hv_diff hv_fderiv_cont hv_lip hv_tan s t
      hx).hasFDerivWithinAt) hinj
  have hdens : (volume.restrict (ball c R)).withDensity (fun x ↦ ENNReal.ofReal |(J x).det|) =
      volume.restrict (ball c R) := by
    rw [withDensity_congr_ae (f := fun x ↦ ENNReal.ofReal |(J x).det|) (g := 1) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [hJ_det x hx, ENNReal.ofReal_one]; rfl), withDensity_one]
  dsimp only [J, Φ] at hdens himg; rwa [hdens, himg] at hcov

/-! ### 3. Uniform limits of measure-preserving homeomorphisms and Biot–Savart Liouville theorem -/

private lemma restrict_set_of_subset {U s : Set ℂ} (hUm : MeasurableSet U) (hs : s ⊆ U) :
    (volume.restrict U) s = volume s := by rw [Measure.restrict_apply' hUm, inter_eq_left.mpr hs]

private lemma image_image_eq_of_inv {f g : ℂ → ℂ} {C : Set ℂ} (h : ∀ x ∈ C, g (f x) = x) :
    g '' (f '' C) = C := by
  ext y; refine ⟨?_, fun hy ↦ ⟨f y, ⟨y, hy, rfl⟩, h y hy⟩⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [h x hx]

private lemma volume_le_volume_image_of_tendstoUniformlyOn {U K : Set ℂ} (hU : IsOpen U)
    (hUK : U ⊆ K) {Φ_n : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ}
    (hΦ_cont : ContinuousOn Φ K) (hΦ_maps : MapsTo Φ U U)
    (hΦn_mp : ∀ n, MeasurePreserving (Φ_n n) (volume.restrict U) (volume.restrict U))
    (hconv : TendstoUniformlyOn Φ_n Φ atTop K)
    {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ U) : volume C ≤ volume (Φ '' C) := by
  have hFC := hC.image_of_continuousOn (hΦ_cont.mono (hCD.trans hUK))
  rw [(Φ '' C).measure_eq_iInf_isOpen]
  refine le_iInf fun V ↦ le_iInf fun hVsub ↦ le_iInf fun hVopen ↦ ?_
  let V' : Set ℂ := V ∩ U
  have hV'open : IsOpen V' := hVopen.inter hU
  obtain ⟨δ, hδ, hthick⟩ := hFC.exists_thickening_subset_open hV'open
    (subset_inter hVsub (image_subset_iff.mpr fun _ hx ↦ hΦ_maps (hCD hx)))
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ).exists
  have hCsub : C ⊆ Φ_n N ⁻¹' V' ∩ U := fun x hx ↦ ⟨hthick (by
    rw [Metric.mem_thickening_iff]
    exact ⟨Φ x, ⟨x, hx, rfl⟩, by
      simpa only [dist_comm] using hN x (hUK (hCD hx))⟩), hCD hx⟩
  calc volume C = (volume.restrict U) C := (restrict_set_of_subset hU.measurableSet hCD).symm
    _ ≤ (volume.restrict U) (Φ_n N ⁻¹' V') := by
        rw [restrict_set_of_subset hU.measurableSet hCD,
          Measure.restrict_apply ((hΦn_mp N).measurable hV'open.measurableSet)]
        exact measure_mono hCsub
    _ = (volume.restrict U) V' :=
        (hΦn_mp N).measure_preimage hV'open.measurableSet.nullMeasurableSet
    _ = volume V' := restrict_set_of_subset hU.measurableSet inter_subset_right
    _ ≤ volume V := measure_mono inter_subset_left

/-- Uniform limit of measure-preserving homeomorphisms on `K ⊇ U` preserves `volume.restrict U`
for any open set `U ⊆ ℂ`. -/
theorem measurePreserving_of_tendstoUniformlyOn_homeomorph {U K : Set ℂ} (hU : IsOpen U)
    (hUK : U ⊆ K) {Φ_n Ψ_n : ℕ → ℂ → ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ_meas : Measurable Φ)
    (hΦ_cont : ContinuousOn Φ K) (hΨ_cont : ContinuousOn Ψ K)
    (hΦ_maps : MapsTo Φ U U) (hΨ_maps : MapsTo Ψ U U)
    (hleft : LeftInvOn Ψ Φ U) (hright : RightInvOn Ψ Φ U)
    (hΦn_mp : ∀ n, MeasurePreserving (Φ_n n) (volume.restrict U) (volume.restrict U))
    (hΨn_mp : ∀ n, MeasurePreserving (Ψ_n n) (volume.restrict U) (volume.restrict U))
    (hconv_fwd : TendstoUniformlyOn Φ_n Φ atTop K)
    (hconv_bwd : TendstoUniformlyOn Ψ_n Ψ atTop K) :
    MeasurePreserving Φ (volume.restrict U) (volume.restrict U) := by
  have hcomp_eq : ∀ C : Set ℂ, IsCompact C → C ⊆ U → volume (Φ '' C) = volume C := by
    intro C hC hCD
    refine le_antisymm ?_
      (volume_le_volume_image_of_tendstoUniformlyOn hU hUK hΦ_cont hΦ_maps hΦn_mp hconv_fwd hC hCD)
    have hFC := hC.image_of_continuousOn (hΦ_cont.mono (hCD.trans hUK))
    simpa only [image_image_eq_of_inv (fun x hx ↦ hleft (hCD hx))] using
      volume_le_volume_image_of_tendstoUniformlyOn hU hUK hΨ_cont hΨ_maps hΨn_mp hconv_bwd hFC
        (image_subset_iff.mpr fun _ hx ↦ hΦ_maps (hCD hx))
  refine ⟨hΦ_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hΦ_meas hs, Measure.restrict_apply (hΦ_meas hs), Measure.restrict_apply hs]
  refine le_antisymm ?_ ?_
  · rw [((hΦ_meas hs).inter hU.measurableSet).measure_eq_iSup_isCompact]
    refine iSup_le fun C ↦ iSup_le fun hCsub ↦ iSup_le fun hC ↦ ?_
    rw [← hcomp_eq C hC (hCsub.trans inter_subset_right)]
    exact measure_mono (image_subset_iff.mpr fun _ hx ↦ ⟨(hCsub hx).1, hΦ_maps (hCsub hx).2⟩)
  · rw [(hs.inter hU.measurableSet).measure_eq_iSup_isCompact]
    refine iSup_le fun C ↦ iSup_le fun hCsub ↦ iSup_le fun hC ↦ ?_
    have hCD := hCsub.trans inter_subset_right
    have hΨC := hC.image_of_continuousOn (hΨ_cont.mono (hCD.trans hUK))
    rw [← image_image_eq_of_inv (fun x hx ↦ hright (hCD hx)), hcomp_eq (Ψ '' C) hΨC
      (image_subset_iff.mpr fun _ hx ↦ hΨ_maps (hCD hx))]
    exact measure_mono (image_subset_iff.mpr fun y hy ↦ ⟨by
      change Φ (Ψ y) ∈ s; rw [hright (hCD hy)]; exact (hCsub hy).1, hΨ_maps (hCD hy)⟩)

private def clampUnit (a b τ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((τ - a) / (b - a))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampUnit (a b : ℝ) : Continuous (clampUnit a b) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).div_const _))) _

private lemma bernNode_mem_Icc {a b : ℝ} (hab : a < b) (u : unitInterval) :
    a + (u : ℝ) * (b - a) ∈ Icc a b := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩

private lemma affine_clampUnit {a b τ : ℝ} (hab : a < b) (hτ : τ ∈ Icc a b) :
    a + (clampUnit a b τ : ℝ) * (b - a) = τ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq0 : 0 ≤ (τ - a) / (b - a) := div_nonneg (sub_nonneg.mpr hτ.1) hba.le
  have hq1 : (τ - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [hτ.2])
  change a + max 0 (min 1 ((τ - a) / (b - a))) * (b - a) = τ
  rw [min_eq_right hq1, max_eq_right hq0, div_mul_cancel₀ _ hba.ne']; ring

private lemma norm_sum_bernstein_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : unitInterval} {f : Fin (n + 1) → E} {C : ℝ} (hC : ∀ k, ‖f k‖ ≤ C) :
    ‖∑ k : Fin (n + 1), bernstein n k u • f k‖ ≤ C :=
  calc ‖∑ k : Fin (n + 1), bernstein n k u • f k‖
      ≤ ∑ k : Fin (n + 1), ‖bernstein n k u • f k‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (n + 1), bernstein n k u * C := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_left (hC k) bernstein_nonneg
    _ = C := by rw [← Finset.sum_mul, bernstein.probability, one_mul]

private def bernRegVel (c : ℂ) (R : ℝ) (ω : ℝ → ℂ → ℝ) (a b : ℝ) (n : ℕ) (τ : ℝ) (x : ℂ) :
    ℂ :=
  ∑ k : Fin (n + 1), bernstein n k (clampUnit a b τ) •
    diskBiotSavartReg c R (((n + 1 : ℕ) : ℝ)⁻¹) (ω (a + (bernstein.z k : ℝ) * (b - a))) x

private lemma tendstoUniformlyOn_bernRegVel {c : ℂ} {R : ℝ} (hR : 0 < R)
    {ω : ℝ → ℂ → ℝ} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hωm : ∀ t, AEStronglyMeasurable (ω t) (volume.restrict (Metric.ball c R)))
    (hMb : ∀ t ∈ Icc a b, ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω t y| ≤ M)
    (hv_cont : ContinuousOn (uncurry fun t x ↦ ballBiotSavart c R (ω t) x)
      (univ ×ˢ closedBall c R)) :
    TendstoUniformlyOn (fun n (p : ℝ × ℂ) ↦ bernRegVel c R ω a b n p.1 p.2)
      (uncurry fun τ x ↦ ballBiotSavart c R (ω τ) x) atTop (Icc a b ×ˢ closedBall c R) := by
  have : CompactSpace (closedBall c R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : C(unitInterval, C(closedBall c R, ℂ)) := ContinuousMap.curry
    ⟨fun p : unitInterval × closedBall c R ↦
        ballBiotSavart c R (ω (a + (p.1 : ℝ) * (b - a))) p.2.1,
      hv_cont.comp_continuous ((continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p ↦ ⟨mem_univ _, p.2.2⟩⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (bernsteinApproximation_uniform f)) (η / 2)
    (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * Real.pi * M / η)
  refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn p hp ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]; dsimp only [uncurry]
  let ε : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hε : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  let u : unitInterval := clampUnit a b p.1; let px : closedBall c R := ⟨p.2, hp.2⟩
  have hB_eq : (bernsteinApproximation n f u) px = ∑ k : Fin (n + 1),
      bernstein n k u • ballBiotSavart c R (ω (a + (bernstein.z k : ℝ) * (b - a))) p.2 := by
    simp only [bernsteinApproximation.apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, f, ContinuousMap.curry_apply]; rfl
  have hf_eq : (f u) px = ballBiotSavart c R (ω p.1) p.2 := by
    change ballBiotSavart c R (ω (a + (u : ℝ) * (b - a))) p.2 = _; rw [affine_clampUnit hab hp.1]
  have h1 : ‖bernRegVel c R ω a b n p.1 p.2 - (bernsteinApproximation n f u) px‖ ≤
      Real.pi * M * ε := by
    rw [hB_eq]; dsimp only [bernRegVel, u]; rw [← Finset.sum_sub_distrib]; simp_rw [← smul_sub]
    exact norm_sum_bernstein_smul_le fun k ↦ norm_diskBiotSavartReg_sub_le hR hε hM (hωm _)
      (hMb _ (bernNode_mem_Icc hab (bernstein.z k))) hp.2
  have h2 : ‖(bernsteinApproximation n f u) px - (f u) px‖ < η / 2 :=
    ((ContinuousMap.norm_coe_le_norm (bernsteinApproximation n f u - f u) px).trans
      (ContinuousMap.norm_coe_le_norm (bernsteinApproximation n f - f) u)).trans_lt
      (by simpa [dist_eq_norm] using hN₁ n ((le_max_left N₁ N₂).trans hn))
  have hreg : Real.pi * M * ε < η / 2 := by
    have hlt := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hN₂
      (Nat.cast_le (α := ℝ).mpr ((le_max_right N₁ N₂).trans (hn.trans (Nat.le_succ n)))))
    dsimp only [ε]; rw [mul_inv_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]; linarith
  rw [← hf_eq]
  linarith [norm_sub_le_norm_sub_add_norm_sub (bernRegVel c R ω a b n p.1 p.2)
    ((bernsteinApproximation n f u) px) ((f u) px)]

/-- **Liouville's theorem for the global Osgood flow of any bounded time-dependent Biot–Savart
velocity field on `Metric.ball c R`.** -/
theorem measurePreserving_osgoodBallFlow_ballBiotSavart {c : ℂ} {R : ℝ} (hR : 0 < R)
    {ω : ℝ → ℂ → ℝ}
    (hωm : ∀ t, AEStronglyMeasurable (ω t) (volume.restrict (Metric.ball c R)))
    (hωb : ∀ a b : ℝ, ∃ M ≥ 0, ∀ t ∈ Icc a b,
      ∀ᵐ y ∂volume.restrict (Metric.ball c R), |ω t y| ≤ M)
    (hv_cont : ContinuousOn (uncurry fun t x ↦ ballBiotSavart c R (ω t) x)
      (univ ×ˢ closedBall c R))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
        ‖ballBiotSavart c R (ω t) x - ballBiotSavart c R (ω t) y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - c‖ = R →
      inner ℝ (ballBiotSavart c R (ω t) y) (y - c) = 0)
    (s t : ℝ) :
    MeasurePreserving (osgoodBallFlow hR hv_cont hv_lip hv_tan s t)
      (volume.restrict (Metric.ball c R)) (volume.restrict (Metric.ball c R)) := by
  let Φ := osgoodBallFlow hR hv_cont hv_lip hv_tan
  by_cases hst : s = t
  · subst hst
    rw [show osgoodBallFlow hR hv_cont hv_lip hv_tan s s = id from
      funext fun x ↦ osgoodBallFlow_self hR hv_cont hv_lip hv_tan s x]
    exact MeasurePreserving.id _
  let a : ℝ := min s t; let b : ℝ := max s t
  have hab : a < b := lt_of_le_of_ne min_le_max fun heq ↦
    hst (le_antisymm (by linarith [min_le_right s t, le_max_left s t])
      (by linarith [min_le_left s t, le_max_right s t]))
  obtain ⟨M, hM, hMb⟩ := hωb a b; obtain ⟨L, hL, hL_ab⟩ := hv_lip a b
  let εn : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hεn : ∀ n, 0 < εn n := fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  let vn : ℕ → ℝ → ℂ → ℂ := bernRegVel c R ω a b
  have hvn_fderiv : ∀ n τ x, HasFDerivAt (vn n τ)
      (∑ k : Fin (n + 1), bernstein n k (clampUnit a b τ) •
        fderiv ℝ (diskBiotSavartReg c R (εn n) (ω (a + (bernstein.z k : ℝ) * (b - a)))) x) x :=
    fun n τ x ↦ HasFDerivAt.fun_sum fun k _ ↦ ((hasFDerivAt_diskBiotSavartReg hR (hεn n) hM (hωm _)
      (hMb _ (bernNode_mem_Icc hab (bernstein.z k))) x).differentiableAt.hasFDerivAt).fun_const_smul
      _
  have hvn_cont : ∀ n, ContinuousOn (uncurry (vn n)) (univ ×ˢ closedBall c R) := fun n ↦
    (continuous_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun k _ ↦
      (((bernstein n k).continuous.comp (continuous_clampUnit a b)).comp continuous_fst).smul
        (((contDiff_diskBiotSavartReg hR (hεn n) hM (hωm _)
          (hMb _ (bernNode_mem_Icc hab (bernstein.z k)))).continuous).comp
          continuous_snd)).continuousOn
  have hvn_fderiv_cont : ∀ n, ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (vn n p.1) p.2)
      (univ ×ˢ closedBall c R) := fun n ↦ by
    rw [show (fun p : ℝ × ℂ ↦ fderiv ℝ (vn n p.1) p.2) = fun p ↦
        ∑ k : Fin (n + 1), bernstein n k (clampUnit a b p.1) •
          fderiv ℝ (diskBiotSavartReg c R (εn n) (ω (a + (bernstein.z k : ℝ) * (b - a)))) p.2 from
      funext fun p ↦ (hvn_fderiv n p.1 p.2).fderiv]
    exact (continuous_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun k _ ↦
      (((bernstein n k).continuous.comp (continuous_clampUnit a b)).comp continuous_fst).smul
        (((contDiff_diskBiotSavartReg hR (hεn n) hM (hωm _)
          (hMb _ (bernNode_mem_Icc hab (bernstein.z k)))).continuous_fderiv one_ne_zero).comp
          continuous_snd)).continuousOn
  have hvn_div : ∀ n τ, IsClassicalDivergenceFreeOn (ball c R) (vn n τ) := fun n τ ↦ by
    refine ⟨fun x _ ↦ (hvn_fderiv n τ x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
    rw [pointwiseDiv_complex, (hvn_fderiv n τ x).fderiv]
    simp only [sum_apply, smul_apply, Complex.re_sum, Complex.im_sum, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 := (isClassicalDivergenceFreeOn_diskBiotSavartReg hR (hεn n) hM (hωm _)
      (hMb _ (bernNode_mem_Icc hab (bernstein.z k)))).pointwiseDiv_eq_zero (mem_univ x)
    rw [pointwiseDiv_complex] at h0; rw [h0, mul_zero]
  have hvn_lip : ∀ (n : ℕ) (a' b' : ℝ), ∃ L' ≥ 0, ∀ τ ∈ Icc a' b',
      ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
        ‖vn n τ x - vn n τ y‖ ≤ L' * logLipModulus ‖x - y‖ := fun n _ _ ↦
    ⟨3 * R ^ 2 * M / (εn n) ^ 2, by positivity, fun τ _ x hx y hy ↦
      ((convex_closedBall c R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hvn_fderiv n τ z).hasFDerivWithinAt) (fun z _ ↦
          norm_sum_bernstein_smul_le fun k ↦ norm_fderiv_diskBiotSavartReg_le hR (hεn n) hM (hωm _)
            (hMb _ (bernNode_mem_Icc hab (bernstein.z k))) z) hy hx).trans
        (mul_le_mul_of_nonneg_left (le_logLipModulus (norm_nonneg _)) (by positivity))⟩
  have hvn_tan : ∀ n τ, ∀ y : ℂ, ‖y - c‖ = R → inner ℝ (vn n τ y) (y - c) = 0 := fun n τ y hy ↦ by
    simp only [vn, bernRegVel, sum_inner, real_inner_smul_left]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_diskBiotSavartReg_boundary hR (hεn n) hM (hωm _)
        (hMb _ (bernNode_mem_Icc hab (bernstein.z k))) hy, mul_zero]
  let Φn : ℕ → ℝ → ℝ → ℂ → ℂ := fun n ↦
    osgoodBallFlow hR (hvn_cont n) (hvn_lip n) (hvn_tan n)
  have hconv_flow := tendstoUniformlyOn_osgoodBallFlow (c := c) (R := R) hab.le hL hL_ab
    (fun s' _ x _ ↦ osgoodBallFlow_self hR hv_cont hv_lip hv_tan s' x)
    (fun s' _ t' _ x hx ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s' t' hx)
    (fun s' _ x hx t' _ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s' t' hx)
    (fun n s' _ x _ ↦ osgoodBallFlow_self hR (hvn_cont n) (hvn_lip n) (hvn_tan n) s' x)
    (fun n s' _ t' _ x hx ↦
      osgoodBallFlow_mem_closedBall hR (hvn_cont n) (hvn_lip n) (hvn_tan n) s' t' hx)
    (fun n s' _ x hx t' _ ↦
      osgoodBallFlow_hasDerivAt hR (hvn_cont n) (hvn_lip n) (hvn_tan n) s' t' hx)
    (tendstoUniformlyOn_bernRegVel hR hab hM hωm hMb hv_cont)
  have hconv_slice (s' t' : ℝ) (hs' : s' ∈ Icc a b) (ht' : t' ∈ Icc a b) :
      TendstoUniformlyOn (fun n x ↦ Φn n s' t' x) (Φ s' t') atTop (closedBall c R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv_flow ⊢; intro η hη
    filter_upwards [hconv_flow η hη] with n hn x hx; exact hn ((s', t'), x) ⟨⟨hs', ht'⟩, hx⟩
  exact measurePreserving_of_tendstoUniformlyOn_homeomorph isOpen_ball Metric.ball_subset_closedBall
    (Φ := Φ s t) (Ψ := Φ t s) (measurable_osgoodBallFlow hR hv_cont hv_lip hv_tan s t)
    ((continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp
      ((continuous_const (y := (s, t))).prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx⟩)
    ((continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp
      ((continuous_const (y := (t, s))).prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx⟩)
    (fun _ hx ↦ osgoodBallFlow_mem_ball hR hv_cont hv_lip hv_tan s t hx)
    (fun _ hx ↦ osgoodBallFlow_mem_ball hR hv_cont hv_lip hv_tan t s hx)
    (fun x hx ↦ by dsimp only [Φ]; rw [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan s t s
      (Metric.ball_subset_closedBall hx), osgoodBallFlow_self])
    (fun x hx ↦ by dsimp only [Φ]; rw [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan t s t
      (Metric.ball_subset_closedBall hx), osgoodBallFlow_self])
    (fun n ↦ measurePreserving_osgoodBallFlow_of_isClassicalDivergenceFreeOn hR (hvn_cont n)
      (fun τ x _ ↦ (hvn_fderiv n τ x).differentiableAt) (hvn_fderiv_cont n) (hvn_div n)
      (hvn_lip n) (hvn_tan n) s t)
    (fun n ↦ measurePreserving_osgoodBallFlow_of_isClassicalDivergenceFreeOn hR (hvn_cont n)
      (fun τ x _ ↦ (hvn_fderiv n τ x).differentiableAt) (hvn_fderiv_cont n) (hvn_div n)
      (hvn_lip n) (hvn_tan n) t s)
    (hconv_slice s t ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩)
    (hconv_slice t s ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩)

/-! ### 4. Non-vacuity witness on the canonical unit disk -/

/-- Non-vacuity witness on `Metric.ball (0 : ℂ) 1`: for constant unit vorticity `ω ≡ 1` and
`ε = 1`, `diskBiotSavartReg 0 1 1 ω` is classically divergence-free on `ℂ`, tangent to
`Metric.sphere (0 : ℂ) 1`, and strictly nonzero at `1`. -/
private lemma diskBiotSavartReg_one_witness :
    IsClassicalDivergenceFreeOn Set.univ (diskBiotSavartReg 0 1 1 (fun _ ↦ 1)) ∧
      (∀ x : ℂ, ‖x - 0‖ = 1 →
        inner ℝ (diskBiotSavartReg 0 1 1 (fun _ ↦ 1) x) (x - 0) = 0) ∧
      diskBiotSavartReg 0 1 1 (fun _ ↦ 1) 1 ≠ 0 := by
  have hωb : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : ℂ) 1), |(1 : ℝ)| ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  refine ⟨isClassicalDivergenceFreeOn_diskBiotSavartReg zero_lt_one zero_lt_one zero_le_one
      aestronglyMeasurable_const hωb,
    fun _ hx ↦ inner_diskBiotSavartReg_boundary zero_lt_one zero_lt_one zero_le_one
      aestronglyMeasurable_const hωb hx, ?_⟩
  have hint := integrableOn_vorticity_mul_kernelReg (c := 0) (R := 1) (ε := 1) (M := 1)
    (ω := fun _ ↦ 1) zero_lt_one zero_lt_one zero_le_one aestronglyMeasurable_const hωb 1
  have hpt (y : ℂ) : (((1 : ℝ) : ℂ) * diskBiotSavartKernelReg 0 1 1 1 y).im =
      -((1 - ‖y‖ ^ 2) / (2 * Real.pi * (‖1 - y‖ ^ 2 + 1 ^ 2))) := by
    rw [Complex.ofReal_one, one_mul,
      diskBiotSavartKernelReg_boundary_eq one_ne_zero 1 (by simp : ‖(1 : ℂ) - 0‖ = 1) y,
      sub_zero, one_pow, div_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; simp
  have him : -(diskBiotSavartReg 0 1 1 (fun _ ↦ 1) 1).im =
      ∫ y in Metric.ball (0 : ℂ) 1, (1 - ‖y‖ ^ 2) / (2 * Real.pi * (‖1 - y‖ ^ 2 + 1 ^ 2)) := by
    rw [diskBiotSavartReg_def]
    change -(Complex.imCLM (∫ y in Metric.ball (0 : ℂ) 1,
      ((1 : ℝ) : ℂ) * diskBiotSavartKernelReg 0 1 1 1 y)) = _
    rw [← Complex.imCLM.integral_comp_comm hint, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
      simp only [Complex.imCLM_apply, hpt y, neg_neg]
  have hneg : 0 < -(diskBiotSavartReg 0 1 1 (fun _ ↦ 1) 1).im := by
    rw [him, setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hy'.le)) (by positivity))
      (hint.im.neg.congr_fun (fun y _ ↦ by
        simp only [Pi.neg_apply, RCLike.im_to_complex, hpt y, neg_neg]) measurableSet_ball)]
    refine lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩)
      (measure_mono fun y hy ↦ ?_)
    have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact ⟨(div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hy' two_ne_zero))
      (by positivity)).ne', hy⟩
  intro hzero; rw [hzero, Complex.zero_im, neg_zero] at hneg; exact lt_irrefl 0 hneg

end PaperLib.Analysis.PlanarEuler
end
end
