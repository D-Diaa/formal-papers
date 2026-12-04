/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Wirtinger Gradient Calculus and Complex Linear Least-Squares Descent

Reusable first-order Wirtinger calculus for real-valued objective functions `f : (ι → ℂ) → ℝ` on
finite-dimensional complex coordinate spaces, built on `TauCeti.conjWirtingerDeriv`:

1. **Coordinate partial derivatives and conjugate Wirtinger gradients**: real and imaginary
   coordinate directional derivatives (`PaperLib.Optimization.realCoordDeriv`,
   `PaperLib.Optimization.imagCoordDeriv`), the conjugate Wirtinger gradient
   (`PaperLib.Optimization.wirtingerGrad`), the Wirtinger gradient descent update
   (`PaperLib.Optimization.wirtingerDescentStep`), and the coordinate-derivative bridge
   (`PaperLib.Optimization.wirtingerGrad_eq_coordDeriv`) with `.re` and `.im` projections
   (`PaperLib.Optimization.wirtingerGrad_re`, `PaperLib.Optimization.wirtingerGrad_im`).
2. **Weighted complex linear least-squares (`PaperLib.Optimization.weightedComplexMSE`)**:
   coordinate `HasDerivAt` formulas (`PaperLib.Optimization.hasDerivAt_weightedComplexMSE_real`,
   `PaperLib.Optimization.hasDerivAt_weightedComplexMSE_imag`), exact Wirtinger gradient and
   descent-step formulas (`PaperLib.Optimization.wirtingerGrad_weightedComplexMSE`,
   `PaperLib.Optimization.wirtingerDescentStep_weightedComplexMSE`), exact quadratic perturbation
   expansion (`PaperLib.Optimization.weightedComplexMSE_add_eq`), exact descent identity
   (`PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_sub`), exact strict-descent and
   overshoot characterizations
   (`PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_lt_iff`,
   `PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_gt_iff`), strict monotone decrease
   under the sharp step-size condition
   (`PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_lt`), global optimality
   equivalence (`PaperLib.Optimization.wirtingerGrad_weightedComplexMSE_eq_zero_iff_isMinOn`), and
   unit-circle normalization (`PaperLib.Optimization.unitCircleNormalize`).
3. **Nontrivial `Fin 2 → ℂ` witnesses**: strict descent
   (`PaperLib.Optimization.exists_weightedComplexMSE_strict_descent_finTwo`) and step-size
   overshoot sharpness
   (`PaperLib.Optimization.exists_weightedComplexMSE_overshoot_sharpness_finTwo`).

## Main declarations

* `PaperLib.Optimization.realCoordDeriv`, `PaperLib.Optimization.realCoordDeriv_def`,
  `PaperLib.Optimization.realCoordDeriv_apply`.
* `PaperLib.Optimization.imagCoordDeriv`, `PaperLib.Optimization.imagCoordDeriv_def`,
  `PaperLib.Optimization.imagCoordDeriv_apply`.
* `PaperLib.Optimization.wirtingerGrad`, `PaperLib.Optimization.wirtingerGrad_def`,
  `PaperLib.Optimization.wirtingerGrad_apply`.
* `PaperLib.Optimization.wirtingerDescentStep`, `PaperLib.Optimization.wirtingerDescentStep_def`,
  `PaperLib.Optimization.wirtingerDescentStep_apply`.
* `PaperLib.Optimization.wirtingerGrad_eq_coordDeriv`, `PaperLib.Optimization.wirtingerGrad_re`,
  `PaperLib.Optimization.wirtingerGrad_im`.
* `PaperLib.Optimization.weightedComplexMSE`, `PaperLib.Optimization.weightedComplexMSE_def`,
  `PaperLib.Optimization.weightedComplexMSE_apply`,
  `PaperLib.Optimization.weightedComplexMSE_nonneg`,
  `PaperLib.Optimization.hasDerivAt_weightedComplexMSE_real`,
  `PaperLib.Optimization.hasDerivAt_weightedComplexMSE_imag`,
  `PaperLib.Optimization.wirtingerGrad_weightedComplexMSE`,
  `PaperLib.Optimization.wirtingerDescentStep_weightedComplexMSE`,
  `PaperLib.Optimization.weightedComplexMSE_add_eq`,
  `PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_sub`,
  `PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_lt_iff`,
  `PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_gt_iff`,
  `PaperLib.Optimization.weightedComplexMSE_wirtingerDescentStep_lt`,
  `PaperLib.Optimization.wirtingerGrad_weightedComplexMSE_eq_zero_iff_isMinOn`.
* `PaperLib.Optimization.unitCircleNormalize`, `PaperLib.Optimization.unitCircleNormalize_def`,
  `PaperLib.Optimization.norm_unitCircleNormalize`,
  `PaperLib.Optimization.unitCircleNormalize_eq_self`.
* `PaperLib.Optimization.exists_weightedComplexMSE_strict_descent_finTwo`,
  `PaperLib.Optimization.exists_weightedComplexMSE_overshoot_sharpness_finTwo`.
-/

public section

open Complex Matrix

noncomputable section

namespace PaperLib.Optimization

/-! ### 1. Coordinate partial derivatives and conjugate Wirtinger gradients -/

section CoordinateDerivatives

variable {ι : Type*} [DecidableEq ι]

/-- Real-coordinate directional derivative `∂f / ∂x_m` of a real-valued function `f : (ι → ℂ) → ℝ`
at `z` in coordinate `m`. -/
def realCoordDeriv (f : (ι → ℂ) → ℝ) (z : ι → ℂ) (m : ι) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update z m (z m + (t : ℂ)))) 0

/-- Definitional unfolding of `PaperLib.Optimization.realCoordDeriv`. -/
theorem realCoordDeriv_def (f : (ι → ℂ) → ℝ) (z : ι → ℂ) :
    realCoordDeriv f z = fun m ↦
      deriv (fun t : ℝ ↦ f (Function.update z m (z m + (t : ℂ)))) 0 := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.realCoordDeriv`. -/
theorem realCoordDeriv_apply (f : (ι → ℂ) → ℝ) (z : ι → ℂ) (m : ι) :
    realCoordDeriv f z m =
      deriv (fun t : ℝ ↦ f (Function.update z m (z m + (t : ℂ)))) 0 := by
  rfl

/-- Imaginary-coordinate directional derivative `∂f / ∂y_m` of a real-valued function
`f : (ι → ℂ) → ℝ` at `z` in coordinate `m`. -/
def imagCoordDeriv (f : (ι → ℂ) → ℝ) (z : ι → ℂ) (m : ι) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update z m (z m + (t : ℂ) * Complex.I))) 0

/-- Definitional unfolding of `PaperLib.Optimization.imagCoordDeriv`. -/
theorem imagCoordDeriv_def (f : (ι → ℂ) → ℝ) (z : ι → ℂ) :
    imagCoordDeriv f z = fun m ↦
      deriv (fun t : ℝ ↦ f (Function.update z m (z m + (t : ℂ) * Complex.I))) 0 := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.imagCoordDeriv`. -/
@[simp, grind =]
theorem imagCoordDeriv_apply (f : (ι → ℂ) → ℝ) (z : ι → ℂ) (m : ι) :
    imagCoordDeriv f z m =
      deriv (fun t : ℝ ↦ f (Function.update z m (z m + (t : ℂ) * Complex.I))) 0 := by
  rfl

private lemma update_add_eq_add_single (z : ι → ℂ) (m : ι) (u : ℂ) :
    Function.update z m (z m + u) = z + Pi.single m u := by
  ext j
  rcases eq_or_ne j m with rfl | hjm <;> simp [*]

private lemma hasDerivAt_comp_update_single_smul {f : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℝ f z) (m : ι) (u : ℂ) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update z m (z m + t • u)))
      (fderiv ℝ f z (Pi.single m u)) 0 := by
  let v : ι → ℂ := Pi.single m u
  let L : ℝ →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (v j)
  have hfun : (fun t : ℝ ↦ Function.update z m (z m + t • u)) = fun t : ℝ ↦ z + L t := by
    ext t j
    rw [update_add_eq_add_single, Pi.single_smul]
    simp only [L, v, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  have hL1 : L 1 = Pi.single m u := by
    ext j
    simp [L, v]
  have hcont : Filter.Tendsto (fun t : ℝ ↦ z + L t) (nhds 0) (nhds z) := by
    convert (continuous_const.add L.continuous).continuousAt (x := (0 : ℝ)) |>.tendsto using 1
    simp
  have ho : (fun t : ℝ ↦ f (z + L t) - f z - (fderiv ℝ f z) (L t)) =o[ℝ; nhds 0] L := by
    simpa [Function.comp_def] using hf.hasFDerivAt.isLittleOTVS.comp_tendsto hcont
  have hO : (L : ℝ → (ι → ℂ)) =O[ℝ; nhds 0] (fun t : ℝ ↦ t - 0) := by
    refine (L.isBigOTVS_comp (f := fun t : ℝ ↦ t - 0)
      (l := nhds (0 : ℝ))).congr_left fun t ↦ ?_
    simp
  have hcompF : HasFDerivAt (fun t : ℝ ↦ f (z + L t)) ((fderiv ℝ f z).comp L) 0 := by
    rw [hasFDerivAt_iff_isLittleOTVS]
    refine (ho.trans_isBigOTVS hO).congr_left fun t ↦ ?_
    simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Function.update z m (z m + t • u)))
      ((fderiv ℝ f z) (L 1)) 0 := by
    change HasDerivAt (fun t : ℝ ↦ f (Function.update z m (z m + t • u)))
      (((fderiv ℝ f z).comp L) 1) 0
    simp_rw [show ∀ t : ℝ, Function.update z m (z m + t • u) = z + L t from
      fun t ↦ congr_fun hfun t]
    exact hcompF.hasDerivAt
  rwa [hL1] at hcomp

/-- For a real-differentiable function `f : (ι → ℂ) → ℝ`, `realCoordDeriv f z m` equals the real
Fréchet derivative applied to the `m`-th standard basis vector. -/
theorem realCoordDeriv_eq_fderiv {f : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℝ f z) (m : ι) :
    realCoordDeriv f z m = fderiv ℝ f z (Pi.single m 1) := by
  have h := hasDerivAt_comp_update_single_smul hf m (1 : ℂ)
  simpa [realCoordDeriv, Complex.real_smul] using h.deriv

/-- For a real-differentiable function `f : (ι → ℂ) → ℝ`, `imagCoordDeriv f z m` equals the real
Fréchet derivative applied to `I` times the `m`-th standard basis vector. -/
theorem imagCoordDeriv_eq_fderiv {f : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℝ f z) (m : ι) :
    imagCoordDeriv f z m = fderiv ℝ f z (Pi.single m Complex.I) := by
  have h := hasDerivAt_comp_update_single_smul hf m Complex.I
  simpa [imagCoordDeriv, Complex.real_smul] using h.deriv

end CoordinateDerivatives

section WirtingerGrad

variable {ι : Type*} [Fintype ι]

/-- Conjugate Wirtinger gradient `2 ∂f / ∂(conj z_m)` of a real-valued objective
`f : (ι → ℂ) → ℝ` at `z` in coordinate `m`. -/
def wirtingerGrad (f : (ι → ℂ) → ℝ) (z : ι → ℂ) (m : ι) : ℂ := by
  classical
  exact 2 * TauCeti.conjWirtingerDeriv (fun w ↦ (f w : ℂ)) z (Pi.single m 1)

/-- Definitional unfolding of `PaperLib.Optimization.wirtingerGrad`. -/
theorem wirtingerGrad_def [DecidableEq ι] (f : (ι → ℂ) → ℝ) (z : ι → ℂ) :
    wirtingerGrad f z = fun m ↦
      2 * TauCeti.conjWirtingerDeriv (fun w ↦ (f w : ℂ)) z (Pi.single m 1) := by
  ext m
  rw [wirtingerGrad]
  refine congr_arg (fun v : ι → ℂ ↦ 2 * TauCeti.conjWirtingerDeriv (fun w ↦ (f w : ℂ)) z v) ?_
  ext j
  simp [Pi.single_apply]

/-- Evaluation formula for `PaperLib.Optimization.wirtingerGrad`. -/
@[simp, grind =]
theorem wirtingerGrad_apply [DecidableEq ι] (f : (ι → ℂ) → ℝ) (z : ι → ℂ) (m : ι) :
    wirtingerGrad f z m =
      2 * TauCeti.conjWirtingerDeriv (fun w ↦ (f w : ℂ)) z (Pi.single m 1) := by
  rw [wirtingerGrad]
  refine congr_arg (fun v : ι → ℂ ↦ 2 * TauCeti.conjWirtingerDeriv (fun w ↦ (f w : ℂ)) z v) ?_
  ext j
  simp [Pi.single_apply]

/-- One Wirtinger gradient descent step with real step size `μ` from `z` for objective `f`. -/
def wirtingerDescentStep (f : (ι → ℂ) → ℝ) (μ : ℝ) (z : ι → ℂ) (m : ι) : ℂ :=
  z m - ((μ / 2 : ℝ) : ℂ) * wirtingerGrad f z m

/-- Definitional unfolding of `PaperLib.Optimization.wirtingerDescentStep`. -/
theorem wirtingerDescentStep_def (f : (ι → ℂ) → ℝ) (μ : ℝ) (z : ι → ℂ) :
    wirtingerDescentStep f μ z = fun m ↦ z m - ((μ / 2 : ℝ) : ℂ) * wirtingerGrad f z m := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.wirtingerDescentStep`. -/
@[simp, grind =]
theorem wirtingerDescentStep_apply (f : (ι → ℂ) → ℝ) (μ : ℝ) (z : ι → ℂ) (m : ι) :
    wirtingerDescentStep f μ z m = z m - ((μ / 2 : ℝ) : ℂ) * wirtingerGrad f z m := by
  rfl

/-- **Coordinate bridge for the Wirtinger gradient**: at any real-differentiable point `z`,
`wirtingerGrad f z m = realCoordDeriv f z m + I * imagCoordDeriv f z m`. -/
theorem wirtingerGrad_eq_coordDeriv [DecidableEq ι] {f : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℝ f z) (m : ι) :
    wirtingerGrad f z m =
      (realCoordDeriv f z m : ℂ) + Complex.I * (imagCoordDeriv f z m : ℂ) := by
  rw [wirtingerGrad_apply, TauCeti.conjWirtingerDeriv_apply]
  have hI : Complex.I • Pi.single m (1 : ℂ) = Pi.single m Complex.I := by
    ext j
    rcases eq_or_ne j m with rfl | hjm <;> simp [*]
  rw [hI, TauCeti.fderiv_ofReal_comp_apply, TauCeti.fderiv_ofReal_comp_apply,
    ← realCoordDeriv_eq_fderiv hf m, ← imagCoordDeriv_eq_fderiv hf m]
  simp only [smul_eq_mul]
  ring

/-- Real part of `PaperLib.Optimization.wirtingerGrad` at a real-differentiable point. -/
theorem wirtingerGrad_re [DecidableEq ι] {f : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℝ f z) (m : ι) :
    (wirtingerGrad f z m).re = realCoordDeriv f z m := by
  rw [wirtingerGrad_eq_coordDeriv hf m]
  simp

/-- Imaginary part of `PaperLib.Optimization.wirtingerGrad` at a real-differentiable point. -/
theorem wirtingerGrad_im [DecidableEq ι] {f : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℝ f z) (m : ι) :
    (wirtingerGrad f z m).im = imagCoordDeriv f z m := by
  rw [wirtingerGrad_eq_coordDeriv hf m]
  simp

end WirtingerGrad

/-! ### 2. Weighted complex linear least-squares objective and Wirtinger descent -/

section WeightedComplexMSE

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Weighted complex linear mean-squared-error objective
`J(z) = ∑ k, w k * ‖(A *ᵥ z) k - b k‖^2`. -/
def weightedComplexMSE (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ k : κ, w k * ‖(A *ᵥ z) k - b k‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.weightedComplexMSE`. -/
theorem weightedComplexMSE_def (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ) :
    weightedComplexMSE A b w = fun z ↦ ∑ k : κ, w k * ‖(A *ᵥ z) k - b k‖ ^ 2 := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.weightedComplexMSE`. -/
@[simp, grind =]
theorem weightedComplexMSE_apply (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ) (z : ι → ℂ) :
    weightedComplexMSE A b w z = ∑ k : κ, w k * ‖(A *ᵥ z) k - b k‖ ^ 2 := by
  rfl

/-- Nonnegativity of `PaperLib.Optimization.weightedComplexMSE` under nonnegative weights. -/
theorem weightedComplexMSE_nonneg {A : Matrix κ ι ℂ} {b : κ → ℂ} {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (z : ι → ℂ) :
    0 ≤ weightedComplexMSE A b w z :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

private lemma norm_add_sq_eq (ξ η : ℂ) :
    ‖ξ + η‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * (star ξ * η).re + ‖η‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_conj_mul_mul_conj (r a d : ℂ) :
    (star a * r * star d).re = (star r * (a * d)).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma weightedComplexMSE_add_eq_aux (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ)
    (z d : ι → ℂ) :
    weightedComplexMSE A b w (z + d) =
      weightedComplexMSE A b w z +
        ∑ m : ι,
          ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) * star (d m)).re +
        ∑ k : κ, w k * ‖(A *ᵥ d) k‖ ^ 2 := by
  have hquad : weightedComplexMSE A b w (z + d) =
      weightedComplexMSE A b w z +
        (∑ k : κ, 2 * w k * (star ((A *ᵥ z) k - b k) * (A *ᵥ d) k).re) +
        ∑ k : κ, w k * ‖(A *ᵥ d) k‖ ^ 2 := by
    simp only [weightedComplexMSE_apply, Matrix.mulVec_add, Pi.add_apply]
    have hterm : ∀ k : κ,
        w k * ‖(A *ᵥ z) k + (A *ᵥ d) k - b k‖ ^ 2 =
          w k * ‖(A *ᵥ z) k - b k‖ ^ 2 +
            2 * w k * (star ((A *ᵥ z) k - b k) * (A *ᵥ d) k).re +
            w k * ‖(A *ᵥ d) k‖ ^ 2 := by
      intro k
      have hsub : (A *ᵥ z) k + (A *ᵥ d) k - b k = ((A *ᵥ z) k - b k) + (A *ᵥ d) k := by ring
      rw [hsub, norm_add_sq_eq]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hlin : ∑ m : ι,
      ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) * star (d m)).re =
      ∑ k : κ, 2 * w k * (star ((A *ᵥ z) k - b k) * (A *ᵥ d) k).re := by
    have hgm : ∀ m : ι,
        ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) * star (d m)).re =
          ∑ k : κ, 2 * w k * (star ((A *ᵥ z) k - b k) * (A k m * d m)).re := by
      intro m
      rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : 2 * ((w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) * star (d m) =
          ((2 * w k : ℝ) : ℂ) * (star (A k m) * ((A *ᵥ z) k - b k) * star (d m)) := by
        push_cast
        ring
      rw [hmul, Complex.re_ofReal_mul, re_conj_mul_mul_conj]
    simp_rw [hgm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
  rw [hquad, hlin]

private lemma hasDerivAt_quadratic_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add c₀
  have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂
  convert h1.add h2 using 1
  ring

/-- Real-differentiability of `PaperLib.Optimization.weightedComplexMSE` everywhere on `ι → ℂ`. -/
theorem differentiableAt_weightedComplexMSE (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ)
    (z : ι → ℂ) :
    DifferentiableAt ℝ (weightedComplexMSE A b w) z := by
  have hcoord : ∀ j : ι, DifferentiableAt ℝ (fun x : ι → ℂ ↦ x j) z := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j).differentiableAt
  have hres : ∀ k : κ, DifferentiableAt ℝ (fun x : ι → ℂ ↦ (A *ᵥ x) k - b k) z := fun k ↦ by
    have hsum : DifferentiableAt ℝ (fun x : ι → ℂ ↦ ∑ j : ι, A k j * x j) z :=
      DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).const_mul (A k j)
    simpa [Matrix.mulVec, dotProduct] using hsum.sub_const (b k)
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have hre : DifferentiableAt ℝ (fun x : ι → ℂ ↦ ((A *ᵥ x) k - b k).re) z :=
    Complex.reCLM.differentiableAt.comp z (hres k)
  have him : DifferentiableAt ℝ (fun x : ι → ℂ ↦ ((A *ᵥ x) k - b k).im) z :=
    Complex.imCLM.differentiableAt.comp z (hres k)
  have hnorm : (fun x : ι → ℂ ↦ w k * ‖(A *ᵥ x) k - b k‖ ^ 2) =
      fun x : ι → ℂ ↦ w k * (((A *ᵥ x) k - b k).re ^ 2 + ((A *ᵥ x) k - b k).im ^ 2) := by
    ext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnorm]
  exact ((hre.pow 2).add (him.pow 2)).const_mul (w k)

private lemma weightedComplexMSE_update_eq [DecidableEq ι] (A : Matrix κ ι ℂ) (b : κ → ℂ)
    (w : κ → ℝ) (z : ι → ℂ) (m : ι) (u : ℂ) :
    weightedComplexMSE A b w (Function.update z m (z m + u)) =
      weightedComplexMSE A b w z +
        ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) * star u).re +
        (∑ k : κ, w k * ‖A k m‖ ^ 2) * ‖u‖ ^ 2 := by
  rw [update_add_eq_add_single, weightedComplexMSE_add_eq_aux]
  have hlin : ∑ j : ι,
      ((2 * ∑ k : κ, (w k : ℂ) * star (A k j) * ((A *ᵥ z) k - b k)) *
        star ((Pi.single m u : ι → ℂ) j)).re =
      ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) * star u).re := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm]
    · simp
  have hquad : ∑ k : κ, w k * ‖(A *ᵥ (Pi.single m u : ι → ℂ)) k‖ ^ 2 =
      (∑ k : κ, w k * ‖A k m‖ ^ 2) * ‖u‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmv : (A *ᵥ (Pi.single m u : ι → ℂ)) k = A k m * u := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        simp [hjm]
      · simp
    rw [hmv, norm_mul, mul_pow]
    ring
  rw [hlin, hquad]

private lemma re_neg_I_mul (ζ : ℂ) : (-Complex.I * ζ).re = ζ.im := by
  simp

/-- Exact real-coordinate `HasDerivAt` formula for `PaperLib.Optimization.weightedComplexMSE`. -/
theorem hasDerivAt_weightedComplexMSE_real [DecidableEq ι] (A : Matrix κ ι ℂ) (b : κ → ℂ)
    (w : κ → ℝ) (z : ι → ℂ) (m : ι) :
    HasDerivAt
      (fun t : ℝ ↦ weightedComplexMSE A b w (Function.update z m (z m + (t : ℂ))))
      (2 * ∑ k : κ, w k * (star (A k m) * ((A *ᵥ z) k - b k)).re) 0 := by
  let c₀ := weightedComplexMSE A b w z
  let c₁ := 2 * ∑ k : κ, w k * (star (A k m) * ((A *ᵥ z) k - b k)).re
  let c₂ := ∑ k : κ, w k * ‖A k m‖ ^ 2
  refine (hasDerivAt_quadratic_zero c₀ c₁ c₂).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  dsimp only
  rw [weightedComplexMSE_update_eq]
  have hre : ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) *
      star (t : ℂ)).re = c₁ * t := by
    have hmul : (2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) *
        star (t : ℂ) =
        (t : ℂ) * ∑ k : κ,
          ((2 * w k : ℝ) : ℂ) * (star (A k m) * ((A *ᵥ z) k - b k)) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [c₁, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    ring
  have hnorm : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hre, hnorm]

/-- Exact imaginary-coordinate `HasDerivAt` formula for
`PaperLib.Optimization.weightedComplexMSE`. -/
theorem hasDerivAt_weightedComplexMSE_imag [DecidableEq ι] (A : Matrix κ ι ℂ) (b : κ → ℂ)
    (w : κ → ℝ) (z : ι → ℂ) (m : ι) :
    HasDerivAt
      (fun t : ℝ ↦
        weightedComplexMSE A b w (Function.update z m (z m + (t : ℂ) * Complex.I)))
      (2 * ∑ k : κ, w k * (star (A k m) * ((A *ᵥ z) k - b k)).im) 0 := by
  let c₀ := weightedComplexMSE A b w z
  let c₁ := 2 * ∑ k : κ, w k * (star (A k m) * ((A *ᵥ z) k - b k)).im
  let c₂ := ∑ k : κ, w k * ‖A k m‖ ^ 2
  refine (hasDerivAt_quadratic_zero c₀ c₁ c₂).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  dsimp only
  rw [weightedComplexMSE_update_eq]
  have him : ((2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) *
      star ((t : ℂ) * Complex.I)).re = c₁ * t := by
    have hmul : (2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) *
        star ((t : ℂ) * Complex.I) =
        (t : ℂ) * ∑ k : κ,
          ((2 * w k : ℝ) : ℂ) * (-Complex.I * (star (A k m) * ((A *ᵥ z) k - b k))) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [c₁, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_ofReal_mul, re_neg_I_mul]
    ring
  have hnorm : ‖(t : ℂ) * Complex.I‖ ^ 2 = t ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, sq_abs]
  rw [him, hnorm]

/-- Closed-form conjugate Wirtinger gradient of `PaperLib.Optimization.weightedComplexMSE`. -/
theorem wirtingerGrad_weightedComplexMSE (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ)
    (z : ι → ℂ) (m : ι) :
    wirtingerGrad (weightedComplexMSE A b w) z m =
      2 * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k) := by
  classical
  rw [wirtingerGrad_eq_coordDeriv (differentiableAt_weightedComplexMSE A b w z) m]
  have hre : realCoordDeriv (weightedComplexMSE A b w) z m =
      2 * ∑ k : κ, w k * (star (A k m) * ((A *ᵥ z) k - b k)).re :=
    (hasDerivAt_weightedComplexMSE_real A b w z m).deriv
  have him : imagCoordDeriv (weightedComplexMSE A b w) z m =
      2 * ∑ k : κ, w k * (star (A k m) * ((A *ᵥ z) k - b k)).im :=
    (hasDerivAt_weightedComplexMSE_imag A b w z m).deriv
  rw [hre, him]
  push_cast
  have hsum1 : (2 : ℂ) * ∑ k : κ, ((w k : ℂ) * ((star (A k m) * ((A *ᵥ z) k - b k)).re : ℂ)) =
      ∑ k : κ, 2 * ((w k : ℂ) * ((star (A k m) * ((A *ᵥ z) k - b k)).re : ℂ)) :=
    Finset.mul_sum _ _ _
  have hsum2 : (2 : ℂ) * ∑ k : κ, ((w k : ℂ) * ((star (A k m) * ((A *ᵥ z) k - b k)).im : ℂ)) =
      ∑ k : κ, 2 * ((w k : ℂ) * ((star (A k m) * ((A *ᵥ z) k - b k)).im : ℂ)) :=
    Finset.mul_sum _ _ _
  have hsum3 : (2 : ℂ) * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k) =
      ∑ k : κ, 2 * ((w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) :=
    Finset.mul_sum _ _ _
  rw [hsum1, hsum2, hsum3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hri := Complex.re_add_im (star (A k m) * ((A *ᵥ z) k - b k))
  calc
    2 * ((w k : ℂ) * ((star (A k m) * ((A *ᵥ z) k - b k)).re : ℂ)) +
        Complex.I * (2 * ((w k : ℂ) * ((star (A k m) * ((A *ᵥ z) k - b k)).im : ℂ)))
        = 2 * (w k : ℂ) *
            (((star (A k m) * ((A *ᵥ z) k - b k)).re : ℂ) +
              ((star (A k m) * ((A *ᵥ z) k - b k)).im : ℂ) * Complex.I) := by ring
    _ = 2 * (w k : ℂ) * (star (A k m) * ((A *ᵥ z) k - b k)) := by rw [hri]
    _ = 2 * ((w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k)) := by ring

/-- Closed-form Wirtinger gradient descent step for `PaperLib.Optimization.weightedComplexMSE`. -/
theorem wirtingerDescentStep_weightedComplexMSE (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ)
    (μ : ℝ) (z : ι → ℂ) (m : ι) :
    wirtingerDescentStep (weightedComplexMSE A b w) μ z m =
      z m - (μ : ℂ) * ∑ k : κ, (w k : ℂ) * star (A k m) * ((A *ᵥ z) k - b k) := by
  rw [wirtingerDescentStep_apply, wirtingerGrad_weightedComplexMSE]
  push_cast
  ring

/-- **Exact quadratic expansion** of `PaperLib.Optimization.weightedComplexMSE` under an arbitrary
complex perturbation `d : ι → ℂ`. -/
theorem weightedComplexMSE_add_eq (A : Matrix κ ι ℂ) (b : κ → ℂ) (w : κ → ℝ) (z d : ι → ℂ) :
    weightedComplexMSE A b w (z + d) =
      weightedComplexMSE A b w z +
        ∑ m : ι, (wirtingerGrad (weightedComplexMSE A b w) z m * star (d m)).re +
        ∑ k : κ, w k * ‖(A *ᵥ d) k‖ ^ 2 := by
  simp_rw [wirtingerGrad_weightedComplexMSE]
  exact weightedComplexMSE_add_eq_aux A b w z d

/-- **Exact quadratic descent identity** for one Wirtinger gradient descent step on
`PaperLib.Optimization.weightedComplexMSE`. -/
theorem weightedComplexMSE_wirtingerDescentStep_sub (A : Matrix κ ι ℂ) (b : κ → ℂ)
    (w : κ → ℝ) (μ : ℝ) (z : ι → ℂ) :
    weightedComplexMSE A b w (wirtingerDescentStep (weightedComplexMSE A b w) μ z) -
      weightedComplexMSE A b w z =
      -(μ / 2) * ∑ m : ι, ‖wirtingerGrad (weightedComplexMSE A b w) z m‖ ^ 2 +
        (μ ^ 2 / 4) *
          ∑ k : κ, w k * ‖(A *ᵥ wirtingerGrad (weightedComplexMSE A b w) z) k‖ ^ 2 := by
  let g := wirtingerGrad (weightedComplexMSE A b w) z
  let c : ℂ := (((-(μ / 2) : ℝ) : ℂ))
  have hstep : wirtingerDescentStep (weightedComplexMSE A b w) μ z = z + c • g := by
    ext m
    simp [wirtingerDescentStep_apply, c, g, sub_eq_add_neg]
  rw [hstep, weightedComplexMSE_add_eq]
  have hlin : ∑ m : ι, (g m * star ((c • g) m)).re = -(μ / 2) * ∑ m : ι, ‖g m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal, c]
    have hmul : g m * (((-(μ / 2) : ℝ) : ℂ) * (starRingEnd ℂ) (g m)) =
        (((-(μ / 2) : ℝ) : ℂ)) * (g m * (starRingEnd ℂ) (g m)) := by ring
    rw [hmul, Complex.re_ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hquad : ∑ k : κ, w k * ‖(A *ᵥ (c • g)) k‖ ^ 2 =
      (μ ^ 2 / 4) * ∑ k : κ, w k * ‖(A *ᵥ g) k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, c, mul_pow, sq_abs]
    ring
  rw [hlin, hquad]
  ring

/-- **Strict monotone decrease** for one Wirtinger gradient descent step on
`PaperLib.Optimization.weightedComplexMSE` when `0 < μ` and
`μ * ∑ k, w k * ‖(A *ᵥ g) k‖^2 < 2 * ∑ m, ‖g m‖^2`. -/
theorem weightedComplexMSE_wirtingerDescentStep_lt {A : Matrix κ ι ℂ} {b : κ → ℂ} {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) {z : ι → ℂ} (hg : wirtingerGrad (weightedComplexMSE A b w) z ≠ 0)
    {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : μ * (∑ k : κ, w k * ‖(A *ᵥ wirtingerGrad (weightedComplexMSE A b w) z) k‖ ^ 2) <
      2 * ∑ m : ι, ‖wirtingerGrad (weightedComplexMSE A b w) z m‖ ^ 2) :
    weightedComplexMSE A b w (wirtingerDescentStep (weightedComplexMSE A b w) μ z) <
      weightedComplexMSE A b w z := by
  have hsub := weightedComplexMSE_wirtingerDescentStep_sub A b w μ z
  have hSAg : 0 ≤ ∑ k : κ, w k * ‖(A *ᵥ wirtingerGrad (weightedComplexMSE A b w) z) k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
  have hSg : 0 < ∑ m : ι, ‖wirtingerGrad (weightedComplexMSE A b w) z m‖ ^ 2 := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, wirtingerGrad (weightedComplexMSE A b w) z m₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (funext h)
    exact Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, by positivity⟩
  nlinarith

/-- **Global optimality equivalence**: under nonnegative weights, `z` is a global minimizer of
`PaperLib.Optimization.weightedComplexMSE` if and only if its Wirtinger gradient vanishes at `z`. -/
theorem wirtingerGrad_weightedComplexMSE_eq_zero_iff_isMinOn {A : Matrix κ ι ℂ} {b : κ → ℂ}
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (z : ι → ℂ) :
    wirtingerGrad (weightedComplexMSE A b w) z = 0 ↔
      IsMinOn (weightedComplexMSE A b w) Set.univ z := by
  constructor
  · intro hg y _
    change weightedComplexMSE A b w z ≤ weightedComplexMSE A b w y
    have hy : y = z + (y - z) := by ring
    rw [hy, weightedComplexMSE_add_eq]
    have hlin : ∑ m : ι,
        (wirtingerGrad (weightedComplexMSE A b w) z m * star ((y - z) m)).re = 0 := by
      simp [hg]
    have hquad : 0 ≤ ∑ k : κ, w k * ‖(A *ᵥ (y - z)) k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
    linarith
  · intro hmin
    by_contra hg
    let g := wirtingerGrad (weightedComplexMSE A b w) z
    let S_g := ∑ m : ι, ‖g m‖ ^ 2
    let S_Ag := ∑ k : κ, w k * ‖(A *ᵥ g) k‖ ^ 2
    have hSg : 0 < S_g := by
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, g m₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hg (funext h)
      exact Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, by positivity⟩
    have hSAg : 0 ≤ S_Ag := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
    let μ := S_g / (S_Ag + 1)
    have hμ0 : 0 < μ := div_pos hSg (by linarith)
    have hμ : μ * S_Ag < 2 * S_g := by
      have hdiv : S_Ag / (S_Ag + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hmul : μ * S_Ag = S_g * (S_Ag / (S_Ag + 1)) := by
        dsimp [μ]
        ring
      nlinarith
    have hlt := weightedComplexMSE_wirtingerDescentStep_lt hw hg hμ0 hμ
    exact absurd (hmin (Set.mem_univ _)) (not_le_of_gt hlt)

end WeightedComplexMSE

/-! ### 3. Unit-circle normalization and `Fin 2 → ℂ` witnesses -/

/-- Radial projection of a complex scalar onto the unit circle, sending `0` to `1`. -/
def unitCircleNormalize (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Definitional unfolding of `PaperLib.Optimization.unitCircleNormalize`. -/
theorem unitCircleNormalize_def (z : ℂ) :
    unitCircleNormalize z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  rfl

/-- `PaperLib.Optimization.unitCircleNormalize` maps `0` to `1`. -/
@[simp]
theorem unitCircleNormalize_zero : unitCircleNormalize 0 = 1 := by
  simp [unitCircleNormalize]

/-- On nonzero complex numbers, `PaperLib.Optimization.unitCircleNormalize z = z / ‖z‖`. -/
theorem unitCircleNormalize_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    unitCircleNormalize z = z / (‖z‖ : ℂ) := by
  simp [unitCircleNormalize, hz]

/-- Every value of `PaperLib.Optimization.unitCircleNormalize` has unit modulus. -/
@[simp, grind =]
theorem norm_unitCircleNormalize (z : ℂ) : ‖unitCircleNormalize z‖ = 1 := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [unitCircleNormalize_of_ne_zero hz, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr hz)

/-- Unit-modulus complex numbers are fixed by `PaperLib.Optimization.unitCircleNormalize`. -/
theorem unitCircleNormalize_eq_self {z : ℂ} (hz : ‖z‖ = 1) :
    unitCircleNormalize z = z := by
  have hne : z ≠ 0 := by
    intro h0
    subst h0
    simp at hz
  rw [unitCircleNormalize_of_ne_zero hne, hz, Complex.ofReal_one, div_one]

private noncomputable def finTwoWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => 1
    | 1, 1 => -Complex.I

private noncomputable def finTwoWitnessB : Fin 2 → ℂ := fun k : Fin 2 ↦ match k with
  | 0 => 2
  | 1 => 0

private noncomputable def finTwoWitnessZ : Fin 2 → ℂ := fun m : Fin 2 ↦ match m with
  | 0 => 0
  | 1 => Complex.I

private lemma finTwo_witness_sums :
    wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
        finTwoWitnessZ 0 = -4 ∧
      wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
        finTwoWitnessZ 1 = 8 * Complex.I ∧
      (∑ m : Fin 2,
        ‖wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
          finTwoWitnessZ m‖ ^ 2 = 80) ∧
      (∑ k : Fin 2,
        (1 : ℝ) * ‖(finTwoWitnessA *ᵥ
          wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
            finTwoWitnessZ) k‖ ^ 2 = 160) := by
  have hmulZ0 : (finTwoWitnessA *ᵥ finTwoWitnessZ) 0 - finTwoWitnessB 0 = -3 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (1 : ℂ) * 0 + Complex.I * Complex.I - 2 = -3
    rw [mul_zero, zero_add, Complex.I_mul_I]
    norm_num
  have hmulZ1 : (finTwoWitnessA *ᵥ finTwoWitnessZ) 1 - finTwoWitnessB 1 = 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (1 : ℂ) * 0 + -Complex.I * Complex.I - 0 = 1
    rw [mul_zero, zero_add, neg_mul, Complex.I_mul_I]
    norm_num
  have hg0 : wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
      finTwoWitnessZ 0 = -4 := by
    rw [wirtingerGrad_weightedComplexMSE, Fin.sum_univ_two, hmulZ0, hmulZ1]
    change 2 * (((1 : ℝ) : ℂ) * star (1 : ℂ) * (-3) +
      ((1 : ℝ) : ℂ) * star (1 : ℂ) * 1) = -4
    norm_num
  have hg1 : wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
      finTwoWitnessZ 1 = 8 * Complex.I := by
    rw [wirtingerGrad_weightedComplexMSE, Fin.sum_univ_two, hmulZ0, hmulZ1]
    change 2 * (((1 : ℝ) : ℂ) * star Complex.I * (-3) +
      ((1 : ℝ) : ℂ) * star (-Complex.I) * 1) = 8 * Complex.I
    simp only [Complex.ofReal_one, one_mul, Complex.star_def, Complex.conj_I, map_neg, neg_neg]
    ring
  have hSg : ∑ m : Fin 2,
      ‖wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
        finTwoWitnessZ m‖ ^ 2 = 80 := by
    rw [Fin.sum_univ_two, hg0, hg1]
    norm_num
  have hSAg : ∑ k : Fin 2,
      (1 : ℝ) * ‖(finTwoWitnessA *ᵥ
        wirtingerGrad (weightedComplexMSE finTwoWitnessA finTwoWitnessB (fun _ ↦ 1))
          finTwoWitnessZ) k‖ ^ 2 = 160 := by
    simp only [Fin.sum_univ_two, one_mul, Matrix.mulVec, dotProduct, hg0, hg1]
    have h0 : finTwoWitnessA 0 0 * (-4) + finTwoWitnessA 0 1 * (8 * Complex.I) = -12 := by
      change (1 : ℂ) * (-4) + Complex.I * (8 * Complex.I) = -12
      calc
        (1 : ℂ) * (-4) + Complex.I * (8 * Complex.I)
            = -4 + 8 * (Complex.I * Complex.I) := by ring
        _ = -12 := by rw [Complex.I_mul_I]; norm_num
    have h1 : finTwoWitnessA 1 0 * (-4) + finTwoWitnessA 1 1 * (8 * Complex.I) = 4 := by
      change (1 : ℂ) * (-4) + -Complex.I * (8 * Complex.I) = 4
      calc
        (1 : ℂ) * (-4) + -Complex.I * (8 * Complex.I)
            = -4 - 8 * (Complex.I * Complex.I) := by ring
        _ = 4 := by rw [Complex.I_mul_I]; norm_num
    rw [h0, h1]
    norm_num
  exact ⟨hg0, hg1, hSg, hSAg⟩

/-- **Strict descent witness on `Fin 2 → ℂ`**: explicit non-diagonal complex least-squares
instance with positive weights, nonzero Wirtinger gradient, and strict objective decrease. -/
theorem exists_weightedComplexMSE_strict_descent_finTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2 → ℂ) (w : Fin 2 → ℝ)
      (z : Fin 2 → ℂ) (μ : ℝ),
      (∀ k, 0 < w k) ∧
      wirtingerGrad (weightedComplexMSE A b w) z ≠ 0 ∧
      0 < μ ∧
      weightedComplexMSE A b w (wirtingerDescentStep (weightedComplexMSE A b w) μ z) <
        weightedComplexMSE A b w z := by
  obtain ⟨hg0, _, hSg, hSAg⟩ := finTwo_witness_sums
  refine ⟨finTwoWitnessA, finTwoWitnessB, fun _ ↦ 1, finTwoWitnessZ, 1 / 2,
    fun _ ↦ one_pos, ?_, by norm_num, ?_⟩
  · intro hg
    have h0 := congr_fun hg 0
    rw [hg0] at h0
    norm_num at h0
  · rw [← sub_lt_zero, weightedComplexMSE_wirtingerDescentStep_sub, hSg, hSAg]
    norm_num

/-- **Step-size overshoot sharpness witness on `Fin 2 → ℂ`**: explicit non-diagonal complex
least-squares instance with positive weights and nonzero gradient where every step size `μ`
exceeding `2 * ∑ m, ‖g m‖^2 / ∑ k, w k * ‖(A *ᵥ g) k‖^2` strictly increases the objective. -/
theorem exists_weightedComplexMSE_overshoot_sharpness_finTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2 → ℂ) (w : Fin 2 → ℝ) (z : Fin 2 → ℂ),
      (∀ k, 0 < w k) ∧
      wirtingerGrad (weightedComplexMSE A b w) z ≠ 0 ∧
      0 < ∑ k : Fin 2,
        w k * ‖(A *ᵥ wirtingerGrad (weightedComplexMSE A b w) z) k‖ ^ 2 ∧
      ∀ μ : ℝ,
        2 * (∑ m : Fin 2, ‖wirtingerGrad (weightedComplexMSE A b w) z m‖ ^ 2) /
          (∑ k : Fin 2,
            w k * ‖(A *ᵥ wirtingerGrad (weightedComplexMSE A b w) z) k‖ ^ 2) < μ →
        weightedComplexMSE A b w z <
          weightedComplexMSE A b w (wirtingerDescentStep (weightedComplexMSE A b w) μ z) := by
  obtain ⟨hg0, _, hSg, hSAg⟩ := finTwo_witness_sums
  refine ⟨finTwoWitnessA, finTwoWitnessB, fun _ ↦ 1, finTwoWitnessZ,
    fun _ ↦ one_pos, ?_, ?_, fun μ hμ ↦ ?_⟩
  · intro hg
    have h0 := congr_fun hg 0
    rw [hg0] at h0
    norm_num at h0
  · rw [hSAg]
    norm_num
  · rw [hSg, hSAg] at hμ
    have hμ1 : 1 < μ := by linarith
    rw [← sub_pos, weightedComplexMSE_wirtingerDescentStep_sub, hSg, hSAg]
    nlinarith

end PaperLib.Optimization

end
