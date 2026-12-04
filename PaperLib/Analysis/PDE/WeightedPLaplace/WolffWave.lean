/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.PDE.WeightedPLaplace.WolffODE
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Wolff $p$-Harmonic Plane Waves and Enclosure Asymptotics

Theory for unscaled and scaled Wolff $p$-harmonic plane waves built from global
solutions of the nonlinear Wolff ODE (`PaperLib.Analysis.PDE.WeightedPLaplace.WolffODE`) and a pair
of orthogonal unit directions `ρ, ρ_perp`.

## Main declarations

* `PaperLib.PDE.wolffPlaneWave`, `PaperLib.PDE.wolffPlaneWave_def`,
  `PaperLib.PDE.wolffPlaneWave_zero`, `PaperLib.PDE.wolffPlaneWaveGrad`,
  `PaperLib.PDE.wolffPlaneWaveGrad_def`, `PaperLib.PDE.wolffPlaneWaveGrad_zero`,
  `PaperLib.PDE.hasFDerivAt_wolffPlaneWave`, `PaperLib.PDE.hasGradientAt_wolffPlaneWave`,
  `PaperLib.PDE.gradient_wolffPlaneWave`, `PaperLib.PDE.contDiff_wolffPlaneWave`,
  `PaperLib.PDE.norm_wolffPlaneWaveGrad_sq`, `PaperLib.PDE.norm_wolffPlaneWaveGrad`,
  `PaperLib.PDE.wolffPlaneWaveGrad_ne_zero`,
  `PaperLib.PDE.fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_eq_zero`,
  `PaperLib.PDE.fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_wolffSolution_eq_zero`,
  `PaperLib.PDE.fderivDivergence_gradient_wolffPlaneWave_eq_zero`,
  `PaperLib.PDE.contDiff_pLaplaceVec_gradient_wolffPlaneWave`.
* `PaperLib.PDE.scaledWolffWave`, `PaperLib.PDE.scaledWolffWave_def`,
  `PaperLib.PDE.scaledWolffWave_zero`, `PaperLib.PDE.scaledWolffWaveGrad`,
  `PaperLib.PDE.scaledWolffWaveGrad_def`, `PaperLib.PDE.scaledWolffWaveGrad_zero`,
  `PaperLib.PDE.scaledWolffWave_eq_mul_wolffPlaneWave`,
  `PaperLib.PDE.scaledWolffWaveGrad_eq_smul_wolffPlaneWaveGrad`,
  `PaperLib.PDE.scaledWolffWave_shift`, `PaperLib.PDE.scaledWolffWaveGrad_shift`,
  `PaperLib.PDE.hasFDerivAt_scaledWolffWave`, `PaperLib.PDE.hasGradientAt_scaledWolffWave`,
  `PaperLib.PDE.gradient_scaledWolffWave`, `PaperLib.PDE.contDiff_scaledWolffWave`,
  `PaperLib.PDE.norm_scaledWolffWaveGrad_sq`, `PaperLib.PDE.norm_scaledWolffWaveGrad`,
  `PaperLib.PDE.norm_gradient_scaledWolffWave`, `PaperLib.PDE.scaledWolffWaveGrad_ne_zero`,
  `PaperLib.PDE.fderivDivergence_pLaplaceVec_gradient_scaledWolffWave_eq_zero`,
  `PaperLib.PDE.fderivDivergence_pLaplaceVec_gradient_scaledWolffWave_wolffSolution_eq_zero`,
  `PaperLib.PDE.contDiff_pLaplaceVec_gradient_scaledWolffWave`.
* `PaperLib.PDE.abs_scaledWolffWave_le`, `PaperLib.PDE.norm_gradient_scaledWolffWave_bounds`,
  `PaperLib.PDE.tendsto_scaledWolffWave_zero_of_lt`,
  `PaperLib.PDE.tendsto_norm_gradient_scaledWolffWave_zero_of_lt`,
  `PaperLib.PDE.tendsto_norm_gradient_scaledWolffWave_atTop_of_gt`,
  `PaperLib.PDE.tendsto_norm_gradient_scaledWolffWave_wolffSolution_zero`,
  `PaperLib.PDE.tendsto_norm_gradient_scaledWolffWave_wolffSolution_atTop`.
* `PaperLib.PDE.wolffPlaneWave_witness_three_fin2`.
-/

public section

open Filter InnerProductSpace MeasureTheory TauCeti TauCeti.PDE
open scoped ContDiff InnerProductSpace Topology

namespace PaperLib.PDE

noncomputable section

private lemma sq_add_sq_pos_of_ne_zero {a b : ℝ} (hab : (a, b) ≠ (0, 0)) :
    0 < a ^ 2 + b ^ 2 := by
  rcases ne_or_eq a 0 with ha | ha
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg a)
      (sq_pos_of_ne_zero fun hb ↦ hab (Prod.ext ha hb))

/-! ### 1. Unscaled Wolff Plane Waves: Definitions, Calculus, and Gradient Norm -/

section UnscaledWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unscaled Wolff plane wave `h(x) = exp (-⟪ρ, x⟫) * w ⟪ρ_perp, x⟫` on a real inner product
space `E`. -/
def wolffPlaneWave (ρ ρ_perp : E) (w : ℝ → ℝ) (x : E) : ℝ :=
  Real.exp (-⟪ρ, x⟫_ℝ) * w ⟪ρ_perp, x⟫_ℝ

/-- Explicit defining formula for `PaperLib.PDE.wolffPlaneWave`. -/
theorem wolffPlaneWave_def (ρ ρ_perp : E) (w : ℝ → ℝ) (x : E) :
    wolffPlaneWave ρ ρ_perp w x = Real.exp (-⟪ρ, x⟫_ℝ) * w ⟪ρ_perp, x⟫_ℝ := by
  rfl

/-- Evaluation of `PaperLib.PDE.wolffPlaneWave` at the origin `0`. -/
@[simp]
theorem wolffPlaneWave_zero (ρ ρ_perp : E) (w : ℝ → ℝ) :
    wolffPlaneWave ρ ρ_perp w 0 = w 0 := by
  simp [wolffPlaneWave_def]

/-- Explicit gradient vector field
`exp (-⟪ρ, x⟫) • (-w ⟪ρ_perp, x⟫ • ρ + w' ⟪ρ_perp, x⟫ • ρ_perp)` associated with an unscaled
Wolff plane wave. -/
def wolffPlaneWaveGrad (ρ ρ_perp : E) (w w' : ℝ → ℝ) (x : E) : E :=
  Real.exp (-⟪ρ, x⟫_ℝ) • (-w ⟪ρ_perp, x⟫_ℝ • ρ + w' ⟪ρ_perp, x⟫_ℝ • ρ_perp)

/-- Explicit defining formula for `PaperLib.PDE.wolffPlaneWaveGrad`. -/
theorem wolffPlaneWaveGrad_def (ρ ρ_perp : E) (w w' : ℝ → ℝ) (x : E) :
    wolffPlaneWaveGrad ρ ρ_perp w w' x =
      Real.exp (-⟪ρ, x⟫_ℝ) • (-w ⟪ρ_perp, x⟫_ℝ • ρ + w' ⟪ρ_perp, x⟫_ℝ • ρ_perp) := by
  rfl

/-- Evaluation of `PaperLib.PDE.wolffPlaneWaveGrad` at the origin `0`. -/
@[simp]
theorem wolffPlaneWaveGrad_zero (ρ ρ_perp : E) (w w' : ℝ → ℝ) :
    wolffPlaneWaveGrad ρ ρ_perp w w' 0 = -w 0 • ρ + w' 0 • ρ_perp := by
  simp [wolffPlaneWaveGrad_def]

/-- Fréchet derivative of `PaperLib.PDE.wolffPlaneWave ρ ρ_perp w` at `x`, expressed via the inner
product with `PaperLib.PDE.wolffPlaneWaveGrad`. -/
theorem hasFDerivAt_wolffPlaneWave {ρ ρ_perp : E} {w : ℝ → ℝ} {w' : ℝ → ℝ} {x : E}
    (hw : HasDerivAt w (w' ⟪ρ_perp, x⟫_ℝ) ⟪ρ_perp, x⟫_ℝ) :
    HasFDerivAt (wolffPlaneWave ρ ρ_perp w)
      (innerSL ℝ (wolffPlaneWaveGrad ρ ρ_perp w w' x)) x := by
  have h1 : HasFDerivAt (fun y : E ↦ -⟪ρ, y⟫_ℝ) (-(innerSL ℝ ρ)) x :=
    (innerSL ℝ ρ).hasFDerivAt.neg
  have hexp : HasFDerivAt (fun y : E ↦ Real.exp (-⟪ρ, y⟫_ℝ))
      (Real.exp (-⟪ρ, x⟫_ℝ) • (-(innerSL ℝ ρ))) x :=
    h1.exp
  have h2 : HasFDerivAt (fun y : E ↦ w ⟪ρ_perp, y⟫_ℝ)
      (w' ⟪ρ_perp, x⟫_ℝ • innerSL ℝ ρ_perp) x :=
    hw.comp_hasFDerivAt x (innerSL ℝ ρ_perp).hasFDerivAt
  have hprod : HasFDerivAt (wolffPlaneWave ρ ρ_perp w)
      (Real.exp (-⟪ρ, x⟫_ℝ) • (w' ⟪ρ_perp, x⟫_ℝ • innerSL ℝ ρ_perp) +
        w ⟪ρ_perp, x⟫_ℝ • (Real.exp (-⟪ρ, x⟫_ℝ) • (-(innerSL ℝ ρ)))) x :=
    hexp.fun_mul h2
  convert hprod using 1
  ext v
  simp only [wolffPlaneWaveGrad_def, innerSL_apply_apply, add_apply, smul_apply, neg_apply,
    inner_smul_left, inner_add_left, RCLike.conj_to_real, smul_eq_mul]
  ring

/-- `C^n`-regularity of `PaperLib.PDE.wolffPlaneWave ρ ρ_perp w` whenever `w` is `C^n`. -/
theorem contDiff_wolffPlaneWave {n : WithTop ℕ∞} {ρ ρ_perp : E} {w : ℝ → ℝ}
    (hw : ContDiff ℝ n w) : ContDiff ℝ n (wolffPlaneWave ρ ρ_perp w) := by
  exact (Real.contDiff_exp.comp (innerSL ℝ ρ).contDiff.neg).mul
    (hw.comp (innerSL ℝ ρ_perp).contDiff)

/-- Squared Euclidean norm of `PaperLib.PDE.wolffPlaneWaveGrad` for orthogonal unit vectors
`ρ, ρ_perp`. -/
theorem norm_wolffPlaneWaveGrad_sq {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (w w' : ℝ → ℝ) (x : E) :
    ‖wolffPlaneWaveGrad ρ ρ_perp w w' x‖ ^ 2 =
      Real.exp (-2 * ⟪ρ, x⟫_ℝ) * (w ⟪ρ_perp, x⟫_ℝ ^ 2 + w' ⟪ρ_perp, x⟫_ℝ ^ 2) := by
  rw [wolffPlaneWaveGrad_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have hexp : Real.exp (-⟪ρ, x⟫_ℝ) ^ 2 = Real.exp (-2 * ⟪ρ, x⟫_ℝ) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hvec : ‖-w ⟪ρ_perp, x⟫_ℝ • ρ + w' ⟪ρ_perp, x⟫_ℝ • ρ_perp‖ ^ 2 =
      w ⟪ρ_perp, x⟫_ℝ ^ 2 + w' ⟪ρ_perp, x⟫_ℝ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hρ, hρp, mul_one, mul_one, sq_abs, sq_abs, neg_sq, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth]
    ring
  rw [hexp, hvec]

/-- Exact Euclidean norm of `PaperLib.PDE.wolffPlaneWaveGrad` for orthogonal unit vectors
`ρ, ρ_perp`. -/
theorem norm_wolffPlaneWaveGrad {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (w w' : ℝ → ℝ) (x : E) :
    ‖wolffPlaneWaveGrad ρ ρ_perp w w' x‖ =
      Real.exp (-⟪ρ, x⟫_ℝ) * Real.sqrt (w ⟪ρ_perp, x⟫_ℝ ^ 2 + w' ⟪ρ_perp, x⟫_ℝ ^ 2) := by
  have hsq := norm_wolffPlaneWaveGrad_sq hρ hρp horth w w' x
  have hnn : 0 ≤ Real.exp (-⟪ρ, x⟫_ℝ) * Real.sqrt (w ⟪ρ_perp, x⟫_ℝ ^ 2 + w' ⟪ρ_perp, x⟫_ℝ ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  apply sq_eq_sq₀ (norm_nonneg _) hnn |>.mp
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Non-vanishing of `PaperLib.PDE.wolffPlaneWaveGrad` for orthogonal unit vectors whenever
`(w ⟪ρ_perp, x⟫, w' ⟪ρ_perp, x⟫) ≠ (0, 0)`. -/
theorem wolffPlaneWaveGrad_ne_zero {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) {w w' : ℝ → ℝ} {x : E}
    (hne : (w ⟪ρ_perp, x⟫_ℝ, w' ⟪ρ_perp, x⟫_ℝ) ≠ (0, 0)) :
    wolffPlaneWaveGrad ρ ρ_perp w w' x ≠ 0 := by
  rw [← norm_pos_iff, norm_wolffPlaneWaveGrad hρ hρp horth]
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hne))

section CompleteSpace

variable [CompleteSpace E]

/-- Gradient derivative of `PaperLib.PDE.wolffPlaneWave ρ ρ_perp w` on a real Hilbert space `E`. -/
theorem hasGradientAt_wolffPlaneWave {ρ ρ_perp : E} {w w' : ℝ → ℝ} {x : E}
    (hw : HasDerivAt w (w' ⟪ρ_perp, x⟫_ℝ) ⟪ρ_perp, x⟫_ℝ) :
    HasGradientAt (wolffPlaneWave ρ ρ_perp w) (wolffPlaneWaveGrad ρ ρ_perp w w' x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_wolffPlaneWave hw

/-- Pointwise evaluation `gradient (wolffPlaneWave ρ ρ_perp w) x =
wolffPlaneWaveGrad ρ ρ_perp w (deriv w) x` whenever `w` is differentiable at `⟪ρ_perp, x⟫`. -/
theorem gradient_wolffPlaneWave {ρ ρ_perp : E} {w : ℝ → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w ⟪ρ_perp, x⟫_ℝ) :
    gradient (wolffPlaneWave ρ ρ_perp w) x = wolffPlaneWaveGrad ρ ρ_perp w (deriv w) x :=
  (hasGradientAt_wolffPlaneWave hw.hasDerivAt).gradient

end CompleteSpace

end UnscaledWave

/-! ### 2. Classical $p$-Harmonicity of Unscaled Wolff Plane Waves -/

section UnscaledPHarmonic

variable {d : ℕ}

private lemma fderivDivergence_smul_const_add {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    {A' B' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x ρ ρ_perp : EuclideanSpace ℝ (Fin d)}
    (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) :
    fderivDivergence (fun y ↦ A y • ρ + B y • ρ_perp) x = A' ρ + B' ρ_perp := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (A y • ρ + B y • ρ_perp) j) x (EuclideanSpace.single j 1) =
        ρ j * A' (EuclideanSpace.single j 1) + ρ_perp j * B' (EuclideanSpace.single j 1) := by
    intro j
    have hfun : (fun y ↦ (A y • ρ + B y • ρ_perp) j) = fun y ↦ A y * ρ j + B y * ρ_perp j := by
      ext y
      simp
    rw [hfun, ((hA.mul_const (ρ j)).fun_add (hB.mul_const (ρ_perp j))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hsum : ∀ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)),
      ∑ j : Fin d, v j * L (EuclideanSpace.single j 1) = L v := by
    intro L v
    have hv : ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      ext k
      simp [Pi.single_apply]
    calc
      ∑ j : Fin d, v j * L (EuclideanSpace.single j 1)
        = ∑ j : Fin d, L (v j • EuclideanSpace.single j 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul]
      _ = L (∑ j : Fin d, v j • EuclideanSpace.single j 1) := (map_sum L _ _).symm
      _ = L v := by rw [hv]
  rw [hsum A' ρ, hsum B' ρ_perp]

private lemma pLaplaceVec_gradient_wolffPlaneWave_eq {p : ℝ} {ρ ρ_perp : EuclideanSpace ℝ (Fin d)}
    (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {w : ℝ → ℝ} (hw : ∀ s, DifferentiableAt ℝ w s) (y : EuclideanSpace ℝ (Fin d)) :
    pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y) =
      (-Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
          (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
          w ⟪ρ_perp, y⟫_ℝ) • ρ +
      (Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
          (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
          deriv w ⟪ρ_perp, y⟫_ℝ) • ρ_perp := by
  rw [gradient_wolffPlaneWave (hw _), pLaplaceVec_def, norm_wolffPlaneWaveGrad hρ hρp horth,
    wolffPlaneWaveGrad_def]
  set E_exp : ℝ := Real.exp (-⟪ρ, y⟫_ℝ)
  set Q : ℝ := w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have hQ_nn : 0 ≤ Q := by positivity
  have hrpow_mul : (E_exp * Real.sqrt Q) ^ (p - 2) =
      E_exp ^ (p - 2) * Q ^ ((p - 2) / 2) := by
    rw [Real.mul_rpow hE_pos.le (Real.sqrt_nonneg Q), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hQ_nn, one_div_mul_eq_div]
  have hexp_pow : E_exp ^ (p - 2) * E_exp = Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hrpow_mul, smul_smul, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1
    linear_combination -Q ^ ((p - 2) / 2) * w ⟪ρ_perp, y⟫_ℝ * hexp_pow
  · congr 1
    linear_combination Q ^ ((p - 2) / 2) * deriv w ⟪ρ_perp, y⟫_ℝ * hexp_pow

private lemma differentiableAt_pLaplaceVec_gradient_wolffPlaneWave_coord
    {p : ℝ} {ρ ρ_perp : EuclideanSpace ℝ (Fin d)} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) {w : ℝ → ℝ} (hw : IsWolffSolution p w)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    DifferentiableAt ℝ
      (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y) j) x := by
  have hdiff : ∀ s, DifferentiableAt ℝ w s :=
    fun s ↦ ((isWolffSolution_iff p w).mp hw s).1.differentiableAt
  have hfun : (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y) j) =
      fun y ↦
        (-Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
            (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
            w ⟪ρ_perp, y⟫_ℝ) * ρ j +
        (Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
            (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
            deriv w ⟪ρ_perp, y⟫_ℝ) * ρ_perp j := by
    ext y
    rw [pLaplaceVec_gradient_wolffPlaneWave_eq hρ hρp horth hdiff y]
    simp
  rw [hfun]
  have hws := (isWolffSolution_iff p w).mp hw ⟪ρ_perp, x⟫_ℝ
  have hQ_pos : 0 < w ⟪ρ_perp, x⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, x⟫_ℝ ^ 2 :=
    sq_add_sq_pos_of_ne_zero hws.2.2
  have hExp : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ)) x :=
    ((innerSL ℝ ρ).differentiableAt.const_mul (-(p - 1))).exp
  have hW : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w ⟪ρ_perp, y⟫_ℝ) x := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (hws.1.comp_hasFDerivAt x (innerSL ℝ ρ_perp).hasFDerivAt).differentiableAt
  have hDW : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ deriv w ⟪ρ_perp, y⟫_ℝ) x := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (hws.2.1.comp_hasFDerivAt x (innerSL ℝ ρ_perp).hasFDerivAt).differentiableAt
  have hQpow : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2)) x :=
    ((hW.pow 2).fun_add (hDW.pow 2)).rpow_const (Or.inl hQ_pos.ne')
  exact (((hExp.neg.fun_mul hQpow).fun_mul hW).mul_const (ρ j)).fun_add
    (((hExp.fun_mul hQpow).fun_mul hDW).mul_const (ρ_perp j))

/-- **Classical $p$-harmonicity of unscaled Wolff plane waves.** For `1 < p`, orthogonal unit
vectors `ρ, ρ_perp : EuclideanSpace ℝ (Fin d)`, and any global Wolff ODE solution `w`, the
$p$-Laplace flux `y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y)` is everywhere
divergence-free. -/
theorem fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_eq_zero {p : ℝ} (hp : 1 < p)
    {ρ ρ_perp : EuclideanSpace ℝ (Fin d)} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) {w : ℝ → ℝ} (hw : IsWolffSolution p w)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y)) x = 0 := by
  have hdiff : ∀ s, DifferentiableAt ℝ w s :=
    fun s ↦ ((isWolffSolution_iff p w).mp hw s).1.differentiableAt
  have hfun : (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y)) =
      fun y ↦
        ((-Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ)) *
          ((w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
            w ⟪ρ_perp, y⟫_ℝ)) • ρ +
        (Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
          ((w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
            deriv w ⟪ρ_perp, y⟫_ℝ)) • ρ_perp := by
    ext y
    rw [pLaplaceVec_gradient_wolffPlaneWave_eq hρ hρp horth hdiff y]
    simp only [mul_assoc]
  rw [hfun]
  set s : ℝ := ⟪ρ_perp, x⟫_ℝ
  set a : ℝ := w s
  set b : ℝ := deriv w s
  set w'' : ℝ := -wolffPotential p a b * a
  set Q : ℝ := a ^ 2 + b ^ 2
  set E : ℝ := Real.exp (-(p - 1) * ⟪ρ, x⟫_ℝ)
  have hws := (isWolffSolution_iff p w).mp hw s
  have hQ_pos : 0 < Q := sq_add_sq_pos_of_ne_zero hws.2.2
  have hden_pos : 0 < (p - 1) * b ^ 2 + a ^ 2 := wolffPotential_denom_pos hp hws.2.2
  have hE_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ))
      (E • ((-(p - 1)) • innerSL ℝ ρ)) x :=
    ((innerSL ℝ ρ).hasFDerivAt.const_mul (-(p - 1))).exp
  have hQ_deriv : HasDerivAt (fun t ↦ w t ^ 2 + deriv w t ^ 2) (2 * a * b + 2 * b * w'') s := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using
      (hws.1.fun_pow 2).fun_add (hws.2.1.fun_pow 2)
  have hQpow_deriv : HasDerivAt (fun t ↦ (w t ^ 2 + deriv w t ^ 2) ^ ((p - 2) / 2))
      ((p - 2) / 2 * Q ^ ((p - 2) / 2 - 1) * (2 * a * b + 2 * b * w'')) s :=
    (hQ_deriv.rpow_const (p := (p - 2) / 2) (Or.inl hQ_pos.ne')).congr_deriv (by ring)
  set α' : ℝ := ((p - 2) / 2 * Q ^ ((p - 2) / 2 - 1) * (2 * a * b + 2 * b * w'')) * a +
    Q ^ ((p - 2) / 2) * b
  set β' : ℝ := ((p - 2) / 2 * Q ^ ((p - 2) / 2 - 1) * (2 * a * b + 2 * b * w'')) * b +
    Q ^ ((p - 2) / 2) * w''
  have hα_fderiv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) * w ⟪ρ_perp, y⟫_ℝ)
      (α' • innerSL ℝ ρ_perp) x := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (hQpow_deriv.fun_mul hws.1).comp_hasFDerivAt x (innerSL ℝ ρ_perp).hasFDerivAt
  have hβ_fderiv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
          deriv w ⟪ρ_perp, y⟫_ℝ)
      (β' • innerSL ℝ ρ_perp) x := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (hQpow_deriv.fun_mul hws.2.1).comp_hasFDerivAt x (innerSL ℝ ρ_perp).hasFDerivAt
  rw [fderivDivergence_smul_const_add (hE_fderiv.fun_neg.fun_mul hα_fderiv)
    (hE_fderiv.fun_mul hβ_fderiv)]
  have hρρ : ⟪ρ, ρ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hρ, one_pow]
  have hρpρp : ⟪ρ_perp, ρ_perp⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hρp, one_pow]
  have horth' : ⟪ρ_perp, ρ⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply,
    hρρ, hρpρp, horth, horth', smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
  have hQpow : Q ^ ((p - 2) / 2) = Q ^ ((p - 2) / 2 - 1) * Q := by
    rw [← Real.rpow_add_one hQ_pos.ne' ((p - 2) / 2 - 1)]
    congr 1
    ring
  have hode :
      ((p - 1) * b ^ 2 + a ^ 2) * w'' + ((2 * p - 3) * b ^ 2 + (p - 1) * a ^ 2) * a = 0 := by
    dsimp only [w'']
    rw [wolffPotential_def]
    field_simp [hden_pos.ne']
    ring
  dsimp only [β']
  rw [hQpow]
  have hQ_def : Q = a ^ 2 + b ^ 2 := rfl
  calc
    Q ^ ((p - 2) / 2 - 1) * Q * a * -(E * -(p - 1)) +
        E * ((p - 2) / 2 * Q ^ ((p - 2) / 2 - 1) * (2 * a * b + 2 * b * w'') * b +
          Q ^ ((p - 2) / 2 - 1) * Q * w'')
      = E * Q ^ ((p - 2) / 2 - 1) *
          (((p - 1) * b ^ 2 + a ^ 2) * w'' + ((2 * p - 3) * b ^ 2 + (p - 1) * a ^ 2) * a) := by
          rw [hQ_def]
          ring
    _ = 0 := by rw [hode, mul_zero]

/-- Explicit unscaled Wolff plane waves generated by `PaperLib.PDE.wolffSolution p a₀ b₀` are
classically $p$-harmonic on `EuclideanSpace ℝ (Fin d)` for all `1 < p` and `(a₀, b₀) ≠ (0, 0)`. -/
theorem fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_wolffSolution_eq_zero
    {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0))
    {ρ ρ_perp : EuclideanSpace ℝ (Fin d)} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence
      (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp (wolffSolution p a₀ b₀)) y))
      x = 0 :=
  fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_eq_zero hp hρ hρp horth
    (isWolffSolution_wolffSolution hp hab) x

/-- At `p = 2`, every unscaled Wolff plane wave associated with a `p = 2` Wolff solution is
classically harmonic (`div (∇ h) = 0`). -/
theorem fderivDivergence_gradient_wolffPlaneWave_eq_zero
    {ρ ρ_perp : EuclideanSpace ℝ (Fin d)} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) {w : ℝ → ℝ} (hw : IsWolffSolution 2 w)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (gradient (wolffPlaneWave ρ ρ_perp w)) x = 0 := by
  simpa only [pLaplaceVec_two] using
    fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_eq_zero (by norm_num) hρ hρp horth hw x

/-- Smoothness (`C^∞`) of the unscaled Wolff $p$-Laplace flux
`y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y)` when `w` is `C^∞` and phase
non-degenerate. -/
theorem contDiff_pLaplaceVec_gradient_wolffPlaneWave {p : ℝ}
    {ρ ρ_perp : EuclideanSpace ℝ (Fin d)} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hne : ∀ s, (w s, deriv w s) ≠ (0, 0)) :
    ContDiff ℝ ∞ (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y)) := by
  have hdiff : ∀ s, DifferentiableAt ℝ w s := fun s ↦ hw.differentiable (by simp) s
  have hfun : (fun y ↦ pLaplaceVec p (gradient (wolffPlaneWave ρ ρ_perp w) y)) =
      fun y ↦
        (-Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
            (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
            w ⟪ρ_perp, y⟫_ℝ) • ρ +
        (Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ) *
            (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2) *
            deriv w ⟪ρ_perp, y⟫_ℝ) • ρ_perp :=
    funext fun y ↦ pLaplaceVec_gradient_wolffPlaneWave_eq hρ hρp horth hdiff y
  rw [hfun]
  have hExp : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(p - 1) * ⟪ρ, y⟫_ℝ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (innerSL ℝ ρ).contDiff)
  have hW : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ w ⟪ρ_perp, y⟫_ℝ) :=
    hw.comp (innerSL ℝ ρ_perp).contDiff
  have hDW : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ deriv w ⟪ρ_perp, y⟫_ℝ) :=
    (contDiff_infty_iff_deriv.mp hw).2.comp (innerSL ℝ ρ_perp).contDiff
  have hQpow : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦
      (w ⟪ρ_perp, y⟫_ℝ ^ 2 + deriv w ⟪ρ_perp, y⟫_ℝ ^ 2) ^ ((p - 2) / 2)) :=
    ((hW.pow 2).add (hDW.pow 2)).rpow_const_of_ne fun y ↦
      (sq_add_sq_pos_of_ne_zero (hne ⟪ρ_perp, y⟫_ℝ)).ne'
  exact (((hExp.neg.mul hQpow).mul hW).smul contDiff_const).add
    (((hExp.mul hQpow).mul hDW).smul contDiff_const)

end UnscaledPHarmonic

/-! ### 3. Scaled Wolff Plane Waves for the Enclosure Method -/

section ScaledWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaled Wolff plane wave `f(x, t, τ) = exp (τ * (⟪ρ, x⟫ - t)) * w (τ * ⟪ρ_perp, x⟫)` used in
the nonlinear enclosure method. -/
def scaledWolffWave (t τ : ℝ) (ρ ρ_perp : E) (w : ℝ → ℝ) (x : E) : ℝ :=
  Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) * w (τ * ⟪ρ_perp, x⟫_ℝ)

/-- Explicit defining formula for `PaperLib.PDE.scaledWolffWave`. -/
theorem scaledWolffWave_def (t τ : ℝ) (ρ ρ_perp : E) (w : ℝ → ℝ) (x : E) :
    scaledWolffWave t τ ρ ρ_perp w x = Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) * w (τ * ⟪ρ_perp, x⟫_ℝ) := by
  rfl

/-- Evaluation of `PaperLib.PDE.scaledWolffWave` at the origin `0`. -/
@[simp]
theorem scaledWolffWave_zero (t τ : ℝ) (ρ ρ_perp : E) (w : ℝ → ℝ) :
    scaledWolffWave t τ ρ ρ_perp w 0 = Real.exp (-(τ * t)) * w 0 := by
  simp [scaledWolffWave_def]

/-- Explicit gradient vector field
`(τ * exp (τ * (⟪ρ, x⟫ - t))) • (w (τ * ⟪ρ_perp, x⟫) • ρ + w' (τ * ⟪ρ_perp, x⟫) • ρ_perp)`
associated with a scaled Wolff plane wave. -/
def scaledWolffWaveGrad (t τ : ℝ) (ρ ρ_perp : E) (w w' : ℝ → ℝ) (x : E) : E :=
  (τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) •
    (w (τ * ⟪ρ_perp, x⟫_ℝ) • ρ + w' (τ * ⟪ρ_perp, x⟫_ℝ) • ρ_perp)

/-- Explicit defining formula for `PaperLib.PDE.scaledWolffWaveGrad`. -/
theorem scaledWolffWaveGrad_def (t τ : ℝ) (ρ ρ_perp : E) (w w' : ℝ → ℝ) (x : E) :
    scaledWolffWaveGrad t τ ρ ρ_perp w w' x =
      (τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) •
        (w (τ * ⟪ρ_perp, x⟫_ℝ) • ρ + w' (τ * ⟪ρ_perp, x⟫_ℝ) • ρ_perp) := by
  rfl

/-- Evaluation of `PaperLib.PDE.scaledWolffWaveGrad` at the origin `0`. -/
@[simp]
theorem scaledWolffWaveGrad_zero (t τ : ℝ) (ρ ρ_perp : E) (w w' : ℝ → ℝ) :
    scaledWolffWaveGrad t τ ρ ρ_perp w w' 0 =
      (τ * Real.exp (-(τ * t))) • (w 0 • ρ + w' 0 • ρ_perp) := by
  simp [scaledWolffWaveGrad_def]

/-- Reduction of `PaperLib.PDE.scaledWolffWave` to a scalar-rescaled unscaled Wolff plane wave
associated with the reversed direction `-ρ`. -/
theorem scaledWolffWave_eq_mul_wolffPlaneWave (t τ : ℝ) (ρ ρ_perp : E) (w : ℝ → ℝ) (x : E) :
    scaledWolffWave t τ ρ ρ_perp w x =
      Real.exp (-τ * t) * wolffPlaneWave (-ρ) ρ_perp w (τ • x) := by
  rw [scaledWolffWave_def, wolffPlaneWave_def, inner_neg_left, inner_smul_right,
    inner_smul_right, neg_neg, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Relation between `PaperLib.PDE.scaledWolffWaveGrad` and the dilated unscaled gradient
`PaperLib.PDE.wolffPlaneWaveGrad (-ρ) ρ_perp`. -/
theorem scaledWolffWaveGrad_eq_smul_wolffPlaneWaveGrad (t τ : ℝ) (ρ ρ_perp : E)
    (w w' : ℝ → ℝ) (x : E) :
    scaledWolffWaveGrad t τ ρ ρ_perp w w' x =
      (τ * Real.exp (-τ * t)) • wolffPlaneWaveGrad (-ρ) ρ_perp w w' (τ • x) := by
  rw [scaledWolffWaveGrad_def, wolffPlaneWaveGrad_def, inner_neg_left, inner_smul_right,
    inner_smul_right, neg_neg, smul_neg, neg_smul, neg_neg, smul_smul]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Threshold shift identity `scaledWolffWave t τ = exp (τ * (t₀ - t)) * scaledWolffWave t₀ τ`. -/
theorem scaledWolffWave_shift (t t₀ τ : ℝ) (ρ ρ_perp : E) (w : ℝ → ℝ) (x : E) :
    scaledWolffWave t τ ρ ρ_perp w x =
      Real.exp (τ * (t₀ - t)) * scaledWolffWave t₀ τ ρ ρ_perp w x := by
  rw [scaledWolffWave_def, scaledWolffWave_def, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Threshold shift identity for `PaperLib.PDE.scaledWolffWaveGrad`. -/
theorem scaledWolffWaveGrad_shift (t t₀ τ : ℝ) (ρ ρ_perp : E) (w w' : ℝ → ℝ) (x : E) :
    scaledWolffWaveGrad t τ ρ ρ_perp w w' x =
      Real.exp (τ * (t₀ - t)) • scaledWolffWaveGrad t₀ τ ρ ρ_perp w w' x := by
  rw [scaledWolffWaveGrad_def, scaledWolffWaveGrad_def, smul_smul]
  congr 1
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Fréchet derivative of `PaperLib.PDE.scaledWolffWave t τ ρ ρ_perp w` at `x`. -/
theorem hasFDerivAt_scaledWolffWave {t τ : ℝ} {ρ ρ_perp : E} {w w' : ℝ → ℝ} {x : E}
    (hw : HasDerivAt w (w' (τ * ⟪ρ_perp, x⟫_ℝ)) (τ * ⟪ρ_perp, x⟫_ℝ)) :
    HasFDerivAt (scaledWolffWave t τ ρ ρ_perp w)
      (innerSL ℝ (scaledWolffWaveGrad t τ ρ ρ_perp w w' x)) x := by
  have hfun : scaledWolffWave t τ ρ ρ_perp w =
      fun y ↦ Real.exp (-τ * t) * wolffPlaneWave (-ρ) ρ_perp w (τ • y) :=
    funext fun y ↦ scaledWolffWave_eq_mul_wolffPlaneWave t τ ρ ρ_perp w y
  rw [hfun]
  have hw' : HasDerivAt w (w' ⟪ρ_perp, τ • x⟫_ℝ) ⟪ρ_perp, τ • x⟫_ℝ := by
    simpa only [inner_smul_right] using hw
  have hcomp : HasFDerivAt (fun y : E ↦ wolffPlaneWave (-ρ) ρ_perp w (τ • y))
      ((innerSL ℝ (wolffPlaneWaveGrad (-ρ) ρ_perp w w' (τ • x))).comp
        (τ • ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_wolffPlaneWave (ρ := -ρ) hw').comp x
      ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul τ)
  have hmul := hcomp.const_mul (Real.exp (-τ * t))
  convert hmul using 1
  ext v
  rw [scaledWolffWaveGrad_eq_smul_wolffPlaneWaveGrad]
  simp only [innerSL_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    smul_eq_mul]
  ring

/-- `C^n`-regularity of `PaperLib.PDE.scaledWolffWave t τ ρ ρ_perp w` whenever `w` is `C^n`. -/
theorem contDiff_scaledWolffWave {n : WithTop ℕ∞} {t τ : ℝ} {ρ ρ_perp : E} {w : ℝ → ℝ}
    (hw : ContDiff ℝ n w) : ContDiff ℝ n (scaledWolffWave t τ ρ ρ_perp w) := by
  have hfun : scaledWolffWave t τ ρ ρ_perp w =
      fun y ↦ Real.exp (-τ * t) * wolffPlaneWave (-ρ) ρ_perp w (τ • y) :=
    funext fun y ↦ scaledWolffWave_eq_mul_wolffPlaneWave t τ ρ ρ_perp w y
  rw [hfun]
  exact contDiff_const.mul ((contDiff_wolffPlaneWave hw).comp (contDiff_const.smul contDiff_id))

/-- Squared Euclidean norm of `PaperLib.PDE.scaledWolffWaveGrad` for orthogonal unit vectors
`ρ, ρ_perp`. -/
theorem norm_scaledWolffWaveGrad_sq {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (t τ : ℝ) (w w' : ℝ → ℝ) (x : E) :
    ‖scaledWolffWaveGrad t τ ρ ρ_perp w w' x‖ ^ 2 =
      τ ^ 2 * Real.exp (2 * τ * (⟪ρ, x⟫_ℝ - t)) *
        (w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2 + w' (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2) := by
  rw [scaledWolffWaveGrad_eq_smul_wolffPlaneWaveGrad, norm_smul, mul_pow,
    norm_wolffPlaneWaveGrad_sq (by rwa [norm_neg]) hρp (by rw [inner_neg_left, horth, neg_zero]),
    Real.norm_eq_abs, sq_abs, mul_pow, inner_neg_left, inner_smul_right, inner_smul_right]
  have hexp : Real.exp (-τ * t) ^ 2 * Real.exp (-2 * -(τ * ⟪ρ, x⟫_ℝ)) =
      Real.exp (2 * τ * (⟪ρ, x⟫_ℝ - t)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination τ ^ 2 * (w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2 + w' (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2) * hexp

/-- Exact Euclidean norm of `PaperLib.PDE.scaledWolffWaveGrad` for orthogonal unit vectors
`ρ, ρ_perp` and `0 < τ`. -/
theorem norm_scaledWolffWaveGrad {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (w w' : ℝ → ℝ) (x : E) :
    ‖scaledWolffWaveGrad t τ ρ ρ_perp w w' x‖ =
      τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) *
        Real.sqrt (w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2 + w' (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2) := by
  have hsq := norm_scaledWolffWaveGrad_sq hρ hρp horth t τ w w' x
  have hnn : 0 ≤ τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) *
      Real.sqrt (w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2 + w' (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2) := by
    positivity
  apply sq_eq_sq₀ (norm_nonneg _) hnn |>.mp
  rw [hsq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hexp : Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) ^ 2 = Real.exp (2 * τ * (⟪ρ, x⟫_ℝ - t)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]

/-- Non-vanishing of `PaperLib.PDE.scaledWolffWaveGrad` for orthogonal unit vectors, `0 < τ`, and
`(w (τ * ⟪ρ_perp, x⟫), w' (τ * ⟪ρ_perp, x⟫)) ≠ (0, 0)`. -/
theorem scaledWolffWaveGrad_ne_zero {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) {w w' : ℝ → ℝ} {x : E}
    (hne : (w (τ * ⟪ρ_perp, x⟫_ℝ), w' (τ * ⟪ρ_perp, x⟫_ℝ)) ≠ (0, 0)) :
    scaledWolffWaveGrad t τ ρ ρ_perp w w' x ≠ 0 := by
  rw [← norm_pos_iff, norm_scaledWolffWaveGrad hρ hρp horth t hτ]
  exact mul_pos (mul_pos hτ (Real.exp_pos _)) (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hne))

section CompleteSpace

variable [CompleteSpace E]

/-- Gradient derivative of `PaperLib.PDE.scaledWolffWave t τ ρ ρ_perp w` on a real Hilbert space
`E`. -/
theorem hasGradientAt_scaledWolffWave {t τ : ℝ} {ρ ρ_perp : E} {w w' : ℝ → ℝ} {x : E}
    (hw : HasDerivAt w (w' (τ * ⟪ρ_perp, x⟫_ℝ)) (τ * ⟪ρ_perp, x⟫_ℝ)) :
    HasGradientAt (scaledWolffWave t τ ρ ρ_perp w) (scaledWolffWaveGrad t τ ρ ρ_perp w w' x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_scaledWolffWave hw

/-- Pointwise evaluation `gradient (scaledWolffWave t τ ρ ρ_perp w) x =
scaledWolffWaveGrad t τ ρ ρ_perp w (deriv w) x` whenever `w` is differentiable at
`τ * ⟪ρ_perp, x⟫`. -/
theorem gradient_scaledWolffWave {t τ : ℝ} {ρ ρ_perp : E} {w : ℝ → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w (τ * ⟪ρ_perp, x⟫_ℝ)) :
    gradient (scaledWolffWave t τ ρ ρ_perp w) x =
      scaledWolffWaveGrad t τ ρ ρ_perp w (deriv w) x :=
  (hasGradientAt_scaledWolffWave hw.hasDerivAt).gradient

/-- Exact gradient norm of `PaperLib.PDE.scaledWolffWave` for orthogonal unit vectors and
`0 < τ`. -/
theorem norm_gradient_scaledWolffWave {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) {w : ℝ → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w (τ * ⟪ρ_perp, x⟫_ℝ)) :
    ‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖ =
      τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) *
        Real.sqrt (w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2 + deriv w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2) := by
  rw [gradient_scaledWolffWave hw, norm_scaledWolffWaveGrad hρ hρp horth t hτ]

end CompleteSpace

end ScaledWave

/-! ### 4. Classical $p$-Harmonicity of Scaled Wolff Plane Waves -/

section ScaledPHarmonic

variable {d : ℕ}

private lemma fderivDivergence_smul_comp_smul
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c τ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ F y j) (τ • x)) :
    fderivDivergence (fun y ↦ c • F (τ • y)) x = c * τ * fderivDivergence F (τ • x) := by
  rw [fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (c • F (τ • y)) j) =
      fun y ↦ c * F (τ • y) j := funext fun y ↦ by simp
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ F (τ • y) j)
      ((fderiv ℝ (fun y ↦ F y j) (τ • x)).comp (τ • ContinuousLinearMap.id ℝ _)) x :=
    (hF j).hasFDerivAt.comp x ((ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul τ)
  rw [hfun, (hcomp.const_mul c).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- **Classical $p$-harmonicity of scaled Wolff plane waves.** For `1 < p`, `0 < τ`, orthogonal
unit vectors `ρ, ρ_perp : EuclideanSpace ℝ (Fin d)`, and any global Wolff ODE solution `w`, the
scaled Wolff plane wave `scaledWolffWave t τ ρ ρ_perp w` is classically $p$-harmonic on all of
`EuclideanSpace ℝ (Fin d)`. -/
theorem fderivDivergence_pLaplaceVec_gradient_scaledWolffWave_eq_zero {p : ℝ} (hp : 1 < p)
    (t : ℝ) {τ : ℝ} (hτ : 0 < τ) {ρ ρ_perp : EuclideanSpace ℝ (Fin d)}
    (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {w : ℝ → ℝ} (hw : IsWolffSolution p w) (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun y ↦ pLaplaceVec p (gradient (scaledWolffWave t τ ρ ρ_perp w) y)) x =
      0 := by
  have hdiff : ∀ s, DifferentiableAt ℝ w s :=
    fun s ↦ ((isWolffSolution_iff p w).mp hw s).1.differentiableAt
  have hρ_neg : ‖-ρ‖ = 1 := by rwa [norm_neg]
  have horth_neg : ⟪-ρ, ρ_perp⟫_ℝ = 0 := by rw [inner_neg_left, horth, neg_zero]
  have hc_nn : 0 ≤ τ * Real.exp (-τ * t) := mul_nonneg hτ.le (Real.exp_pos _).le
  have hfun : (fun y ↦ pLaplaceVec p (gradient (scaledWolffWave t τ ρ ρ_perp w) y)) =
      fun y ↦ (τ * Real.exp (-τ * t)) ^ (p - 1) •
        pLaplaceVec p (gradient (wolffPlaneWave (-ρ) ρ_perp w) (τ • y)) := by
    ext y
    rw [gradient_scaledWolffWave (hdiff _), gradient_wolffPlaneWave (hdiff _),
      scaledWolffWaveGrad_eq_smul_wolffPlaneWaveGrad, pLaplaceVec_smul_of_nonneg hp hc_nn]
  rw [hfun, fderivDivergence_smul_comp_smul
    (differentiableAt_pLaplaceVec_gradient_wolffPlaneWave_coord hρ_neg hρp horth_neg hw (τ • x)),
    fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_eq_zero hp hρ_neg hρp horth_neg hw,
    mul_zero]

/-- Scaled Wolff plane waves generated by `PaperLib.PDE.wolffSolution p a₀ b₀` are classically
$p$-harmonic on `EuclideanSpace ℝ (Fin d)` for all `1 < p`, `0 < τ`, and `(a₀, b₀) ≠ (0, 0)`. -/
theorem fderivDivergence_pLaplaceVec_gradient_scaledWolffWave_wolffSolution_eq_zero
    {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0)) (t : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {ρ ρ_perp : EuclideanSpace ℝ (Fin d)} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1)
    (horth : ⟪ρ, ρ_perp⟫_ℝ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence
      (fun y ↦ pLaplaceVec p (gradient (scaledWolffWave t τ ρ ρ_perp (wolffSolution p a₀ b₀)) y))
      x = 0 :=
  fderivDivergence_pLaplaceVec_gradient_scaledWolffWave_eq_zero hp t hτ hρ hρp horth
    (isWolffSolution_wolffSolution hp hab) x

/-- Smoothness (`C^∞`) of the scaled Wolff $p$-Laplace flux
`y ↦ pLaplaceVec p (gradient (scaledWolffWave t τ ρ ρ_perp w) y)` for `1 < p`, `0 < τ`, `C^∞`
profile `w`, and non-vanishing phase `(w s, deriv w s) ≠ (0, 0)`. -/
theorem contDiff_pLaplaceVec_gradient_scaledWolffWave {p : ℝ} (hp : 1 < p)
    (t : ℝ) {τ : ℝ} (hτ : 0 < τ) {ρ ρ_perp : EuclideanSpace ℝ (Fin d)}
    (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hne : ∀ s, (w s, deriv w s) ≠ (0, 0)) :
    ContDiff ℝ ∞ (fun y ↦ pLaplaceVec p (gradient (scaledWolffWave t τ ρ ρ_perp w) y)) := by
  have hdiff : ∀ s, DifferentiableAt ℝ w s := fun s ↦ hw.differentiable (by simp) s
  have hc_nn : 0 ≤ τ * Real.exp (-τ * t) := mul_nonneg hτ.le (Real.exp_pos _).le
  have hfun : (fun y ↦ pLaplaceVec p (gradient (scaledWolffWave t τ ρ ρ_perp w) y)) =
      fun y ↦ (τ * Real.exp (-τ * t)) ^ (p - 1) •
        pLaplaceVec p (gradient (wolffPlaneWave (-ρ) ρ_perp w) (τ • y)) := by
    ext y
    rw [gradient_scaledWolffWave (hdiff _), gradient_wolffPlaneWave (hdiff _),
      scaledWolffWaveGrad_eq_smul_wolffPlaneWaveGrad, pLaplaceVec_smul_of_nonneg hp hc_nn]
  rw [hfun]
  have hflux := contDiff_pLaplaceVec_gradient_wolffPlaneWave (p := p) (ρ := -ρ)
    (by rwa [norm_neg]) hρp (by rw [inner_neg_left, horth, neg_zero]) hw hne
  have hscale : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ τ • y) :=
    (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).contDiff
  exact (contDiff_const (c := (τ * Real.exp (-τ * t)) ^ (p - 1))).smul (hflux.comp hscale)

end ScaledPHarmonic

/-! ### 5. Half-Space Exponential Decay and Blow-Up Asymptotics -/

section HalfSpaceAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise amplitude bound `|scaledWolffWave t τ ρ ρ_perp w x| ≤ √C * exp (τ * (⟪ρ, x⟫ - t))`
under a uniform upper phase-plane bound `w s ^ 2 + w' s ^ 2 ≤ C`. -/
theorem abs_scaledWolffWave_le {C : ℝ} {w w' : ℝ → ℝ}
    (hC : ∀ s, w s ^ 2 + w' s ^ 2 ≤ C) (t τ : ℝ) (ρ ρ_perp x : E) :
    |scaledWolffWave t τ ρ ρ_perp w x| ≤ Real.sqrt C * Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) := by
  rw [scaledWolffWave_def, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hsq : w (τ * ⟪ρ_perp, x⟫_ℝ) ^ 2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hC (τ * ⟪ρ_perp, x⟫_ℝ))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Two-sided pointwise gradient-norm envelope
`√c * τ * exp (τ * (⟪ρ, x⟫ - t)) ≤ ‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖ ≤
√C * τ * exp (τ * (⟪ρ, x⟫ - t))` under uniform phase-plane bounds. -/
theorem norm_gradient_scaledWolffWave_bounds [CompleteSpace E]
    {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {c C : ℝ} {w : ℝ → ℝ} (hw : ∀ s, DifferentiableAt ℝ w s)
    (hbounds : ∀ s, c ≤ w s ^ 2 + deriv w s ^ 2 ∧ w s ^ 2 + deriv w s ^ 2 ≤ C)
    (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : E) :
    Real.sqrt c * (τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) ≤
        ‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖ ∧
      ‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖ ≤
        Real.sqrt C * (τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) := by
  rw [norm_gradient_scaledWolffWave hρ hρp horth t hτ (hw _),
    mul_comm (Real.sqrt c), mul_comm (Real.sqrt C)]
  have hfac : 0 ≤ τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t)) := mul_nonneg hτ.le (Real.exp_pos _).le
  obtain ⟨hlo, hhi⟩ := hbounds (τ * ⟪ρ_perp, x⟫_ℝ)
  exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) hfac,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhi) hfac⟩

/-- Exponential decay of `scaledWolffWave t τ ρ ρ_perp w x` to `0` as `τ → ∞` in the low-energy
half-space `⟪ρ, x⟫ < t`. -/
theorem tendsto_scaledWolffWave_zero_of_lt {C : ℝ} {w w' : ℝ → ℝ}
    (hC : ∀ s, w s ^ 2 + w' s ^ 2 ≤ C) {t : ℝ} {ρ ρ_perp x : E} (hlt : ⟪ρ, x⟫_ℝ < t) :
    Tendsto (fun τ : ℝ ↦ scaledWolffWave t τ ρ ρ_perp w x) atTop (𝓝 0) := by
  have hδ : 0 < t - ⟪ρ, x⟫_ℝ := sub_pos.mpr hlt
  have hexp : Tendsto (fun τ : ℝ ↦ Real.sqrt C * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun τ : ℝ ↦ τ * (⟪ρ, x⟫_ℝ - t)) atTop atBot := by
      have hneg : ⟪ρ, x⟫_ℝ - t < 0 := sub_neg.mpr hlt
      exact tendsto_id.atTop_mul_const_of_neg hneg
    have h1 : Tendsto (fun τ : ℝ ↦ Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa only [mul_zero] using h1.const_mul (Real.sqrt C)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hexp
  simpa only [Real.norm_eq_abs] using abs_scaledWolffWave_le hC t τ ρ ρ_perp x

/-- Exponential decay `‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖ → 0` as `τ → ∞` in the
low-energy half-space `⟪ρ, x⟫ < t`. -/
theorem tendsto_norm_gradient_scaledWolffWave_zero_of_lt [CompleteSpace E]
    {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {C : ℝ} {w : ℝ → ℝ} (hw : ∀ s, DifferentiableAt ℝ w s)
    (hC : ∀ s, w s ^ 2 + deriv w s ^ 2 ≤ C) {t : ℝ} {x : E} (hlt : ⟪ρ, x⟫_ℝ < t) :
    Tendsto (fun τ : ℝ ↦ ‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖) atTop (𝓝 0) := by
  set δ : ℝ := t - ⟪ρ, x⟫_ℝ
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hbase : Tendsto (fun τ : ℝ ↦ τ ^ (1 : ℝ) * Real.exp (-δ * τ)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ
  have hupper : Tendsto (fun τ : ℝ ↦ Real.sqrt C * (τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun τ : ℝ ↦ Real.sqrt C * (τ ^ (1 : ℝ) * Real.exp (-δ * τ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hbase.const_mul (Real.sqrt C)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hexp : -δ * τ = τ * (⟪ρ, x⟫_ℝ - t) := by dsimp only [δ]; ring
    rw [Real.rpow_one, hexp]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hbounds : ∀ s, (0 : ℝ) ≤ w s ^ 2 + deriv w s ^ 2 ∧ w s ^ 2 + deriv w s ^ 2 ≤ C :=
    fun s ↦ ⟨by positivity, hC s⟩
  exact (norm_gradient_scaledWolffWave_bounds hρ hρp horth hw hbounds t hτ x).2

/-- Exponential blow-up `‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖ → ∞` as `τ → ∞` in the
high-energy half-space `t < ⟪ρ, x⟫`. -/
theorem tendsto_norm_gradient_scaledWolffWave_atTop_of_gt [CompleteSpace E]
    {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {c : ℝ} (hc : 0 < c) {w : ℝ → ℝ} (hw : ∀ s, DifferentiableAt ℝ w s)
    (hlo : ∀ s, c ≤ w s ^ 2 + deriv w s ^ 2) {t : ℝ} {x : E} (hgt : t < ⟪ρ, x⟫_ℝ) :
    Tendsto (fun τ : ℝ ↦ ‖gradient (scaledWolffWave t τ ρ ρ_perp w) x‖) atTop atTop := by
  have hδ : 0 < ⟪ρ, x⟫_ℝ - t := sub_pos.mpr hgt
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hlower : Tendsto (fun τ : ℝ ↦ Real.sqrt c * (τ * Real.exp (τ * (⟪ρ, x⟫_ℝ - t))))
      atTop atTop := by
    have h1 : Tendsto (fun τ : ℝ ↦ Real.exp (τ * (⟪ρ, x⟫_ℝ - t))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hδ)
    exact (tendsto_id.atTop_mul_atTop₀ h1).const_mul_atTop hsqrt_pos
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [norm_gradient_scaledWolffWave hρ hρp horth t hτ (hw _), mul_comm (Real.sqrt c)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlo _))
    (mul_nonneg hτ.le (Real.exp_pos _).le)

/-- Half-space decay of `‖gradient (scaledWolffWave t τ ρ ρ_perp (wolffSolution p a₀ b₀)) x‖`
as `τ → ∞` whenever `⟪ρ, x⟫ < t`. -/
theorem tendsto_norm_gradient_scaledWolffWave_wolffSolution_zero [CompleteSpace E]
    {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0))
    {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {t : ℝ} {x : E} (hlt : ⟪ρ, x⟫_ℝ < t) :
    Tendsto
      (fun τ : ℝ ↦ ‖gradient (scaledWolffWave t τ ρ ρ_perp (wolffSolution p a₀ b₀)) x‖)
      atTop (𝓝 0) := by
  obtain ⟨_, C, _, hbounds⟩ := wolffSolution_phase_bounds hp hab
  have hw : ∀ s, DifferentiableAt ℝ (wolffSolution p a₀ b₀) s :=
    fun s ↦ (hasDerivAt_wolffSolution hp a₀ b₀ s).differentiableAt
  exact tendsto_norm_gradient_scaledWolffWave_zero_of_lt hρ hρp horth hw
    (fun s ↦ (hbounds s).2.le) hlt

/-- Half-space blow-up of `‖gradient (scaledWolffWave t τ ρ ρ_perp (wolffSolution p a₀ b₀)) x‖`
as `τ → ∞` whenever `t < ⟪ρ, x⟫`. -/
theorem tendsto_norm_gradient_scaledWolffWave_wolffSolution_atTop [CompleteSpace E]
    {p a₀ b₀ : ℝ} (hp : 1 < p) (hab : (a₀, b₀) ≠ (0, 0))
    {ρ ρ_perp : E} (hρ : ‖ρ‖ = 1) (hρp : ‖ρ_perp‖ = 1) (horth : ⟪ρ, ρ_perp⟫_ℝ = 0)
    {t : ℝ} {x : E} (hgt : t < ⟪ρ, x⟫_ℝ) :
    Tendsto
      (fun τ : ℝ ↦ ‖gradient (scaledWolffWave t τ ρ ρ_perp (wolffSolution p a₀ b₀)) x‖)
      atTop atTop := by
  obtain ⟨c, _, hc, hbounds⟩ := wolffSolution_phase_bounds hp hab
  have hw : ∀ s, DifferentiableAt ℝ (wolffSolution p a₀ b₀) s :=
    fun s ↦ (hasDerivAt_wolffSolution hp a₀ b₀ s).differentiableAt
  exact tendsto_norm_gradient_scaledWolffWave_atTop_of_gt hρ hρp horth hc hw
    (fun s ↦ (hbounds s).1.le) hgt

end HalfSpaceAsymptotics

/-! ### 6. Concrete Positive Witness in `ℝ²` -/

/-- Concrete positive witness in `ℝ²` (`p = 3`, `(a₀, b₀) = (1, 0)`): the canonical basis vectors
`e₀ = EuclideanSpace.single 0 1` and `e₁ = EuclideanSpace.single 1 1` generate a globally
$3$-harmonic Wolff plane wave with non-vanishing gradient, together with its $3$-harmonic scaled
enclosure family exhibiting decay in `{x₀ < 0}` and blow-up in `{x₀ > 0}`. -/
theorem wolffPlaneWave_witness_three_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let w : ℝ → ℝ := wolffSolution 3 1 0
    (∀ x, fderivDivergence (fun y ↦ pLaplaceVec 3 (gradient (wolffPlaneWave e₀ e₁ w) y)) x = 0) ∧
      (∀ x, gradient (wolffPlaneWave e₀ e₁ w) x ≠ 0) ∧
      (∀ τ > 0, ∀ x,
        fderivDivergence
          (fun y ↦ pLaplaceVec 3 (gradient (scaledWolffWave 0 τ e₀ e₁ w) y)) x = 0) ∧
      Tendsto (fun τ : ℝ ↦ ‖gradient (scaledWolffWave 0 τ e₀ e₁ w) (-e₀)‖) atTop (𝓝 0) ∧
      Tendsto (fun τ : ℝ ↦ ‖gradient (scaledWolffWave 0 τ e₀ e₁ w) e₀‖) atTop atTop := by
  intro e₀ e₁ w
  have hp : (1 : ℝ) < 3 := by norm_num
  have hab : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by simp
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply, PiLp.single_apply]
  have hinner_neg : ⟪e₀, -e₀⟫_ℝ < 0 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, he₀]
    norm_num
  have hinner_pos : (0 : ℝ) < ⟪e₀, e₀⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, he₀]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact fderivDivergence_pLaplaceVec_gradient_wolffPlaneWave_wolffSolution_eq_zero
      hp hab he₀ he₁ horth x
  · intro x
    have hws := (isWolffSolution_iff 3 w).mp (isWolffSolution_wolffSolution hp hab) ⟪e₁, x⟫_ℝ
    rw [gradient_wolffPlaneWave hws.1.differentiableAt]
    exact wolffPlaneWaveGrad_ne_zero he₀ he₁ horth hws.2.2
  · intro τ hτ x
    exact fderivDivergence_pLaplaceVec_gradient_scaledWolffWave_wolffSolution_eq_zero
      hp hab 0 hτ he₀ he₁ horth x
  · exact tendsto_norm_gradient_scaledWolffWave_wolffSolution_zero
      hp hab he₀ he₁ horth hinner_neg
  · exact tendsto_norm_gradient_scaledWolffWave_wolffSolution_atTop
      hp hab he₀ he₁ horth hinner_pos

end

end PaperLib.PDE
