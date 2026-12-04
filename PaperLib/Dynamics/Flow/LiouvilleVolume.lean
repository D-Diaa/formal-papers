/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Liouville Volume Contraction and Spectral Non-Repelling Bounds

Coordinate and intrinsic trace calculus of Euclidean vector fields on $\mathbb{R}^n$
(`Fin n → ℝ`), Jacobi's determinant derivative formula, the Abel–Jacobi–Liouville propagator
determinant identity for `TauCeti.dysonSeriesLeft`, flow Jacobian determinants and Liouville
Lebesgue volume evolution and contraction theorems for `TauCeti.timeDependentFlow` and
`TauCeti.flowOfLipschitz`, dissipative obstructions to invariant sets of positive finite volume,
complex spectral non-repelling obstructions for negative-trace and sub-unit-determinant real
matrices, and concrete planar dynamical and matrix examples. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Dynamics.traceCLM`: continuous linear trace functional on endomorphisms of `Fin n → ℝ`.
* `Dynamics.planarLinearSink`: planar linear sink vector field `x ↦ -x` on `Fin 2 → ℝ`.
* `Dynamics.cwPlanarHarmonicVec`: divergence-free clockwise planar harmonic rotation vector field
  `x ↦ ![x 1, -x 0]` on `Fin 2 → ℝ`.
* `Dynamics.planarSaddleMatrix`: hyperbolic saddle matrix `diag(-2, 1)` on `Fin 2`.

## Main results

* **Coordinate Jacobian, trace, and divergence**:
  `Dynamics.divergence_eq_trace_coordJacobianMatrix`,
  `Dynamics.coordJacobianMatrix_eq_toMatrix'`, `Dynamics.det_coordJacobianMatrix_eq_det_fderiv`,
  `Dynamics.divergence_eq_linearMap_trace`.
* **Jacobi derivative and Abel–Jacobi–Liouville**: `Dynamics.hasFDerivAt_det_id`,
  `Dynamics.hasDerivAt_det_of_hasDerivAt_comp`,
  `Dynamics.det_dysonSeriesLeft_eq_exp_integral_trace`,
  `Dynamics.det_fderiv_timeDependentFlow_eq_exp_integral_divergence`,
  `Dynamics.det_fderiv_flowOfLipschitz_eq_exp_integral_divergence`.
* **Liouville Lebesgue volume evolution and dissipative non-invariance**:
  `Dynamics.volume_image_timeDependentFlow_eq`,
  `Dynamics.volume_image_timeDependentFlow_le_of_divergence_le`,
  `Dynamics.volume_image_timeDependentFlow_of_const_divergence`,
  `Dynamics.volume_image_timeDependentFlow_of_divergence_eq_zero`,
  `Dynamics.volume_image_flowOfLipschitz_eq`,
  `Dynamics.volume_image_flowOfLipschitz_le_of_divergence_le`,
  `Dynamics.volume_image_flowOfLipschitz_of_const_divergence`,
  `Dynamics.volume_image_flowOfLipschitz_of_divergence_eq_zero`,
  `Dynamics.not_invariant_pos_finite_volume_of_divergence_lt`,
  `Dynamics.image_flowOfLipschitz_ne_self_of_divergence_lt`.
* **Spectral non-repelling obstructions**:
  `Dynamics.exists_mem_spectrum_complex_re_lt_zero_of_trace_neg`,
  `Dynamics.not_forall_mem_spectrum_complex_re_nonneg_of_trace_neg`,
  `Dynamics.exists_mem_spectrum_complex_re_nonpos_of_trace_nonpos`,
  `Dynamics.exists_mem_spectrum_complex_norm_lt_one_of_abs_det_lt_one`,
  `Dynamics.not_forall_mem_spectrum_complex_norm_ge_one_of_abs_det_lt_one`,
  `Dynamics.exists_mem_spectrum_complex_norm_le_one_of_abs_det_le_one`.
* **Planar examples**: `Dynamics.volume_image_flowOfLipschitz_planarLinearSink`,
  `Dynamics.not_unitBall_subset_image_planarLinearSink`,
  `Dynamics.volume_image_flowOfLipschitz_cwPlanarHarmonicVec`,
  `Dynamics.exists_mem_spectrum_planarSaddleMatrix_re_lt_zero`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer-Verlag, New York, 1989, `doi:10.1007/978-1-4757-2063-1`.
* C. Chicone, *Ordinary Differential Equations with Applications*, Texts in Applied Mathematics
  34, Springer, New York, 1999, `doi:10.1007/b97645`.
* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer-Verlag, New York, 2001, `doi:10.1007/978-1-4613-0003-8`.
-/

public section

open PaperLib.Dynamics

namespace Dynamics

open scoped Matrix NNReal ENNReal Topology

/-! ### Coordinate Jacobian matrix, endomorphism trace, and divergence -/

section CoordJacobianAndDivergence

variable {n : ℕ}

private lemma linearMap_trace_eq_trace_toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    LinearMap.trace ℝ (Fin n → ℝ) L = (LinearMap.toMatrix' L).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)) L]
  rfl

/-- Unconditional equality between coordinate divergence and the trace of the coordinate Jacobian
matrix: $\nabla \cdot f(x) = \mathrm{tr}(\mathrm{J}f(x))$ for every
$f : \mathbb{R}^n \to \mathbb{R}^n$ and $x \in \mathbb{R}^n$. -/
theorem divergence_eq_trace_coordJacobianMatrix (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    divergence f x = (coordJacobianMatrix f x).trace := by
  rw [divergence_def, Matrix.trace]
  rfl

/-- When $f : \mathbb{R}^n \to \mathbb{R}^n$ is differentiable at $x$, its coordinate Jacobian
matrix coincides with the standard-basis matrix `LinearMap.toMatrix'` of `fderiv ℝ f x`. -/
theorem coordJacobianMatrix_eq_toMatrix' {f : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordJacobianMatrix f x =
      LinearMap.toMatrix' (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  ext i j
  have hproj : HasFDerivAt (fun y ↦ f y i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ f x)) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (f x)).comp x hf.hasFDerivAt
  rw [coordJacobianMatrix_apply, partialDeriv_apply, hproj.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]

/-- When $f : \mathbb{R}^n \to \mathbb{R}^n$ is differentiable at $x$, the determinant of its
coordinate Jacobian matrix equals the endomorphism determinant of `fderiv ℝ f x`. -/
theorem det_coordJacobianMatrix_eq_det_fderiv {f : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    (coordJacobianMatrix f x).det =
      LinearMap.det (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  rw [coordJacobianMatrix_eq_toMatrix' hf, LinearMap.det_toMatrix']

/-- When $f : \mathbb{R}^n \to \mathbb{R}^n$ is differentiable at $x$, its coordinate divergence
equals the linear-algebraic trace of its Fréchet derivative `fderiv ℝ f x`. -/
theorem divergence_eq_linearMap_trace {f : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    divergence f x =
      LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  rw [divergence_eq_trace_coordJacobianMatrix, coordJacobianMatrix_eq_toMatrix' hf,
    linearMap_trace_eq_trace_toMatrix']

end CoordJacobianAndDivergence

/-! ### Jacobi determinant derivative and Abel–Jacobi–Liouville formula -/

section AbelJacobiLiouville

/-- Continuous linear trace functional on bounded endomorphisms of `Fin n → ℝ`, sending
`A ↦ LinearMap.trace ℝ (Fin n → ℝ) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))`. -/
@[expose] noncomputable def traceCLM (n : ℕ) : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ (Fin n → ℝ)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

/-- Definitional unfolding of `Dynamics.traceCLM`. -/
theorem traceCLM_def (n : ℕ) :
    traceCLM n =
      ((LinearMap.trace ℝ (Fin n → ℝ)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap :=
  rfl

/-- Evaluation of `Dynamics.traceCLM n` on a continuous linear endomorphism `A`. -/
@[simp, grind =]
theorem traceCLM_apply (n : ℕ) (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    traceCLM n A = LinearMap.trace ℝ (Fin n → ℝ) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
  rfl

section FixedDim

variable {n : ℕ}

/-- The Fréchet derivative of the endomorphism determinant on `(Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` at
the identity operator `ContinuousLinearMap.id ℝ (Fin n → ℝ)` is `traceCLM n`. -/
theorem hasFDerivAt_det_id :
    HasFDerivAt
      (fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦
        LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      (traceCLM n)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  open scoped Matrix.Norms.Operator in
  let toMat : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.toMatrix'.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have htoMat_apply (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
      toMat A = LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ) = toMat (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    rw [htoMat_apply]
    exact LinearMap.toMatrix'_id.symm
  have hcomp :=
    (hid ▸ Matrix.hasFDerivAt_det_one).comp (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      toMat.hasFDerivAt
  have hfun : ((Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) ∘ toMat) =
      fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦
        LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    funext A
    exact LinearMap.det_toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext H
  change (toMat H).trace = traceCLM n H
  rw [htoMat_apply, traceCLM_apply, linearMap_trace_eq_trace_toMatrix']

/-- **Jacobi's derivative formula** on `Fin n → ℝ`: if `Φ` is invertible at `t` and satisfies
`HasDerivAt Φ (M.comp (Φ t)) t`, then `s ↦ det (Φ s)` has derivative
`trace M * det (Φ t)` at `t`. -/
theorem hasDerivAt_det_of_hasDerivAt_comp {Φ : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {M : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {t : ℝ}
    (hunit : IsUnit (Φ t)) (hΦ : HasDerivAt Φ (M.comp (Φ t)) t) :
    HasDerivAt
      (fun s ↦ LinearMap.det (Φ s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      (LinearMap.trace ℝ (Fin n → ℝ) (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) *
        LinearMap.det (Φ t : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      t := by
  obtain ⟨u, hu⟩ := hunit
  let Ψ : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun s ↦ (Φ s).comp (↑u⁻¹ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  have hΨt : Ψ t = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    change Φ t * ↑u⁻¹ = 1
    rw [← hu, Units.mul_inv]
  have hΨ_deriv : HasDerivAt Ψ M t := by
    have hc := hΦ.clm_comp (hasDerivAt_const t (↑u⁻¹ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    refine hc.congr_deriv ?_
    ext v
    have hinv_v : Φ t ((↑u⁻¹ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) = v :=
      DFunLike.congr_fun hΨt v
    simp [hinv_v]
  have hdetΨ : HasDerivAt
      (fun s ↦ LinearMap.det (Ψ s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      (traceCLM n M) t :=
    hasFDerivAt_det_id.comp_hasDerivAt_of_eq t hΨ_deriv hΨt.symm
  have hmul := hdetΨ.mul_const (LinearMap.det (Φ t : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
  refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hΦs : Φ s = (Ψ s).comp (Φ t) := by
    change Φ s = (Φ s * ↑u⁻¹) * Φ t
    rw [mul_assoc, ← hu, Units.inv_mul, mul_one]
  conv_lhs => rw [hΦs]
  exact LinearMap.det_comp (Ψ s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (Φ t : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- **Abel–Jacobi–Liouville formula** for the left Dyson propagator `TauCeti.dysonSeriesLeft`:
for a continuous operator path `M : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))` and every `t : ℝ`,
the determinant of `TauCeti.dysonSeriesLeft M t` equals the exponential of the integrated trace
of `M` from `0` to `t`. -/
theorem det_dysonSeriesLeft_eq_exp_integral_trace
    {M : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hM : Continuous M) (t : ℝ) :
    LinearMap.det (TauCeti.dysonSeriesLeft M t).toLinearMap =
      Real.exp
        (∫ r in (0 : ℝ)..t,
          LinearMap.trace ℝ (Fin n → ℝ) (M r : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) := by
  let Φ := TauCeti.dysonSeriesLeft M
  let trM : ℝ → ℝ := fun r ↦ traceCLM n (M r)
  have htrM_cont : Continuous trM := (traceCLM n).continuous.comp hM
  have hdet_deriv (s : ℝ) : HasDerivAt
      (fun q ↦ LinearMap.det (Φ q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      (trM s * LinearMap.det (Φ s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) s :=
    hasDerivAt_det_of_hasDerivAt_comp (TauCeti.isUnit_dysonSeriesLeft hM s)
      (TauCeti.hasDerivAt_dysonSeriesLeft hM s)
  have hint_deriv (s : ℝ) : HasDerivAt (fun q ↦ ∫ r in (0 : ℝ)..q, trM r) (trM s) s :=
    (htrM_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hexp_deriv (s : ℝ) :
      HasDerivAt (fun q ↦ Real.exp (-∫ r in (0 : ℝ)..q, trM r))
        (Real.exp (-∫ r in (0 : ℝ)..s, trM r) * (-trM s)) s :=
    (hint_deriv s).neg.exp
  have hprod_deriv (s : ℝ) :
      HasDerivAt
        (fun q ↦ LinearMap.det (Φ q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) *
          Real.exp (-∫ r in (0 : ℝ)..q, trM r))
        0 s :=
    ((hdet_deriv s).mul (hexp_deriv s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hprod_deriv s).differentiableAt)
    (fun s ↦ (hprod_deriv s).deriv) t 0
  have hzero : LinearMap.det (Φ 0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) *
      Real.exp (-∫ r in (0 : ℝ)..(0 : ℝ), trM r) = 1 := by
    simp [Φ]
  rw [hzero] at hconst
  have heq := congrArg (· * Real.exp (∫ r in (0 : ℝ)..t, trM r)) hconst
  simpa only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul, Φ, trM,
    traceCLM_apply] using heq

private lemma continuous_fderiv_timeDependentFlow_along
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    (s : ℝ) (x : Fin n → ℝ) :
    Continuous fun τ ↦ fderiv ℝ (v τ) (TauCeti.timeDependentFlow v hv s τ x) :=
  (hvs.fderiv (contDiff_zero.2 ((TauCeti.continuous_timeDependentFlow v hv).comp
    (by fun_prop : Continuous fun τ : ℝ ↦ ((s, τ), x)))) le_rfl).continuous

private lemma differentiable_slice_of_contDiff_prod
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2) (τ : ℝ) :
    Differentiable ℝ (v τ) :=
  (hvs.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero

private lemma continuous_divergence_timeDependentFlow
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    (s : ℝ) (x : Fin n → ℝ) :
    Continuous fun τ ↦ divergence (v τ) (TauCeti.timeDependentFlow v hv s τ x) := by
  have hfun : (fun τ ↦ divergence (v τ) (TauCeti.timeDependentFlow v hv s τ x)) =
      fun τ ↦ traceCLM n (fderiv ℝ (v τ) (TauCeti.timeDependentFlow v hv s τ x)) := by
    funext τ
    exact divergence_eq_linearMap_trace (differentiable_slice_of_contDiff_prod hvs τ _)
  rw [hfun]
  exact (traceCLM n).continuous.comp (continuous_fderiv_timeDependentFlow_along hv hvs s x)

/-- **Flow Jacobian determinant formula for time-dependent flows**: for a jointly $C^1$
time-dependent vector field `v` on `Fin n → ℝ` whose autonomous suspension is globally Lipschitz,
the determinant of `fderiv ℝ (TauCeti.timeDependentFlow v hv s t) x` equals the exponential of
the integral of `divergence (v τ)` along the trajectory from `s` to `t`. -/
theorem det_fderiv_timeDependentFlow_eq_exp_integral_divergence
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    (s t : ℝ) (x : Fin n → ℝ) :
    LinearMap.det
      (fderiv ℝ (TauCeti.timeDependentFlow v hv s t) x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Real.exp (∫ τ in s..t, divergence (v τ) (TauCeti.timeDependentFlow v hv s τ x)) := by
  rw [TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft hv hvs s t x]
  have hM : Continuous fun r ↦
      fderiv ℝ (v (s + r)) (TauCeti.timeDependentFlow v hv s (s + r) x) :=
    (continuous_fderiv_timeDependentFlow_along hv hvs s x).comp
      (continuous_const.add continuous_id)
  rw [det_dysonSeriesLeft_eq_exp_integral_trace hM (t - s)]
  congr 1
  have hint_eq :
      (fun r ↦ LinearMap.trace ℝ (Fin n → ℝ)
        (fderiv ℝ (v (s + r)) (TauCeti.timeDependentFlow v hv s (s + r) x) :
          (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) =
      fun r ↦ divergence (v (s + r)) (TauCeti.timeDependentFlow v hv s (s + r) x) := by
    funext r
    exact (divergence_eq_linearMap_trace (differentiable_slice_of_contDiff_prod hvs (s + r) _)).symm
  rw [hint_eq,
    intervalIntegral.integral_comp_add_left
      (fun τ ↦ divergence (v τ) (TauCeti.timeDependentFlow v hv s τ x)) s]
  simp

private lemma lipschitzWith_timeDependentSuspension_const
    {E : Type*} [PseudoMetricSpace E]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) :
    LipschitzWith K (TauCeti.timeDependentSuspension fun _ : ℝ ↦ v) := by
  intro p q
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply, Prod.edist_eq,
    edist_self, zero_max, Prod.edist_eq p q]
  exact (hv p.2 q.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)

private lemma timeDependentFlow_const_eq_flowOfLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    TauCeti.timeDependentFlow (fun _ : ℝ ↦ v) (lipschitzWith_timeDependentSuspension_const hv)
        0 t x =
      TauCeti.flowOfLipschitz v hv t x := by
  let hvS := lipschitzWith_timeDependentSuspension_const hv
  have hsol := TauCeti.eq_flowOfLipschitz hv
    (γ := fun u ↦ TauCeti.timeDependentFlow (fun _ : ℝ ↦ v) hvS 0 u x)
    (fun u ↦ TauCeti.hasDerivAt_timeDependentFlow (fun _ : ℝ ↦ v) hvS 0 u x) t
  simpa only [TauCeti.timeDependentFlow_self] using hsol

private lemma flowOfLipschitz_eq_timeDependentFlow_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) :
    TauCeti.flowOfLipschitz v hv t =
      TauCeti.timeDependentFlow (fun _ : ℝ ↦ v)
        (lipschitzWith_timeDependentSuspension_const hv) 0 t :=
  funext fun y ↦ (timeDependentFlow_const_eq_flowOfLipschitz hv t y).symm

/-- **Autonomous flow Jacobian determinant formula**: for a globally Lipschitz $C^1$ autonomous
vector field `v` on `Fin n → ℝ`, the determinant of `fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x`
equals the exponential of the integral of `divergence v` along the orbit from `0` to `t`. -/
theorem det_fderiv_flowOfLipschitz_eq_exp_integral_divergence
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (t : ℝ) (x : Fin n → ℝ) :
    LinearMap.det
      (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Real.exp (∫ τ in (0 : ℝ)..t, divergence v (TauCeti.flowOfLipschitz v hv τ x)) := by
  rw [flowOfLipschitz_eq_timeDependentFlow_const hv t,
    det_fderiv_timeDependentFlow_eq_exp_integral_divergence
      (lipschitzWith_timeDependentSuspension_const hv) (hvs.comp contDiff_snd) 0 t x]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [timeDependentFlow_const_eq_flowOfLipschitz hv τ x]

end FixedDim

end AbelJacobiLiouville

/-! ### Liouville Lebesgue volume evolution and dissipative non-invariance -/

section LiouvilleVolume

variable {n : ℕ}

/-- **Liouville's Lebesgue volume theorem (time-dependent flows)**: for a jointly $C^1$
time-dependent vector field `v` on `Fin n → ℝ` with globally Lipschitz suspension and any
measurable set `S`, the Lebesgue measure of `TauCeti.timeDependentFlow v hv s t '' S` equals the
integral over `S` of the exponential time-integrated divergence along each trajectory. -/
theorem volume_image_timeDependentFlow_eq
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    (s t : ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.timeDependentFlow v hv s t '' S) =
      ∫⁻ x in S,
        ENNReal.ofReal
          (Real.exp (∫ τ in s..t, divergence (v τ) (TauCeti.timeDependentFlow v hv s τ x)))
        ∂MeasureTheory.volume := by
  let φ := TauCeti.timeDependentFlow v hv s t
  have hdiff := TauCeti.differentiable_timeDependentFlow hv hvs s t
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume hS
    (f := φ) (f' := fun x ↦ fderiv ℝ φ x)
    (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt)
    (TauCeti.bijective_timeDependentFlow v hv s t).injective.injOn
  rw [← hjac]
  refine MeasureTheory.setLIntegral_congr_fun hS fun x _ ↦ ?_
  change ENNReal.ofReal
      |LinearMap.det (fderiv ℝ φ x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = _
  rw [det_fderiv_timeDependentFlow_eq_exp_integral_divergence hv hvs s t x,
    abs_of_pos (Real.exp_pos _)]

/-- **Liouville volume upper bound (time-dependent flows)**: if `s ≤ t` and `divergence (v τ) y ≤ d`
everywhere, then `TauCeti.timeDependentFlow v hv s t` scales the Lebesgue volume of any measurable
set `S` by at most `exp (d * (t - s))`. -/
theorem volume_image_timeDependentFlow_le_of_divergence_le
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    {s t d : ℝ} (hst : s ≤ t) (hdiv : ∀ τ y, divergence (v τ) y ≤ d)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.timeDependentFlow v hv s t '' S) ≤
      ENNReal.ofReal (Real.exp (d * (t - s))) * MeasureTheory.volume S := by
  rw [volume_image_timeDependentFlow_eq hv hvs s t hS]
  refine (MeasureTheory.lintegral_mono fun x ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans_eq
    (MeasureTheory.setLIntegral_const S (ENNReal.ofReal (Real.exp (d * (t - s)))))
  have hle := intervalIntegral.integral_mono_on hst
    ((continuous_divergence_timeDependentFlow hv hvs s x).intervalIntegrable s t)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ d) MeasureTheory.volume s t)
    fun τ _ ↦ hdiv τ _
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- **Exact Liouville volume scaling for constant divergence (time-dependent flows)**: if
`divergence (v τ) y = d` everywhere, then for all `s, t : ℝ` and measurable `S`,
`volume (timeDependentFlow v hv s t '' S) = ENNReal.ofReal (exp (d * (t - s))) * volume S`. -/
theorem volume_image_timeDependentFlow_of_const_divergence
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    {d : ℝ} (hdiv : ∀ τ y, divergence (v τ) y = d)
    (s t : ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.timeDependentFlow v hv s t '' S) =
      ENNReal.ofReal (Real.exp (d * (t - s))) * MeasureTheory.volume S := by
  rw [volume_image_timeDependentFlow_eq hv hvs s t hS]
  simp only [hdiv, intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) d,
    MeasureTheory.setLIntegral_const]

/-- **Divergence-free volume preservation (time-dependent flows)**: if `divergence (v τ) y = 0`
identically, then `TauCeti.timeDependentFlow v hv s t` preserves the Lebesgue measure of every
measurable set `S`. -/
theorem volume_image_timeDependentFlow_of_divergence_eq_zero
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) ↦ v p.1 p.2)
    (hdiv : ∀ τ y, divergence (v τ) y = 0)
    (s t : ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.timeDependentFlow v hv s t '' S) = MeasureTheory.volume S := by
  simpa using volume_image_timeDependentFlow_of_const_divergence hv hvs hdiv s t hS

/-- **Liouville's Lebesgue volume theorem (autonomous flows)**: for a globally Lipschitz $C^1$
vector field `v` on `Fin n → ℝ` and any measurable set `S`, the Lebesgue measure of
`TauCeti.flowOfLipschitz v hv t '' S` equals the integral over `S` of the exponential orbit-averaged
divergence. -/
theorem volume_image_flowOfLipschitz_eq
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (t : ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.flowOfLipschitz v hv t '' S) =
      ∫⁻ x in S,
        ENNReal.ofReal
          (Real.exp (∫ τ in (0 : ℝ)..t, divergence v (TauCeti.flowOfLipschitz v hv τ x)))
        ∂MeasureTheory.volume := by
  rw [flowOfLipschitz_eq_timeDependentFlow_const hv t,
    volume_image_timeDependentFlow_eq (lipschitzWith_timeDependentSuspension_const hv)
      (hvs.comp contDiff_snd) 0 t hS]
  refine MeasureTheory.setLIntegral_congr_fun hS fun x _ ↦ ?_
  congr 2
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [timeDependentFlow_const_eq_flowOfLipschitz hv τ x]

/-- **Liouville volume upper bound (autonomous flows)**: if `0 ≤ t` and `divergence v y ≤ d`
everywhere, then `TauCeti.flowOfLipschitz v hv t` scales the Lebesgue measure of any measurable set
`S` by at most `exp (d * t)`. -/
theorem volume_image_flowOfLipschitz_le_of_divergence_le
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {t d : ℝ} (ht : 0 ≤ t) (hdiv : ∀ y, divergence v y ≤ d)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.flowOfLipschitz v hv t '' S) ≤
      ENNReal.ofReal (Real.exp (d * t)) * MeasureTheory.volume S := by
  rw [flowOfLipschitz_eq_timeDependentFlow_const hv t]
  simpa only [sub_zero] using volume_image_timeDependentFlow_le_of_divergence_le
    (lipschitzWith_timeDependentSuspension_const hv) (hvs.comp contDiff_snd) ht
    (fun _ y ↦ hdiv y) hS

/-- **Exact Liouville volume scaling for constant divergence (autonomous flows)**: if
`divergence v y = d` everywhere, then for every `t : ℝ` and measurable set `S`,
`volume (flowOfLipschitz v hv t '' S) = ENNReal.ofReal (exp (d * t)) * volume S`. -/
theorem volume_image_flowOfLipschitz_of_const_divergence
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {d : ℝ} (hdiv : ∀ y, divergence v y = d)
    (t : ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.flowOfLipschitz v hv t '' S) =
      ENNReal.ofReal (Real.exp (d * t)) * MeasureTheory.volume S := by
  rw [flowOfLipschitz_eq_timeDependentFlow_const hv t]
  simpa only [sub_zero] using volume_image_timeDependentFlow_of_const_divergence
    (lipschitzWith_timeDependentSuspension_const hv) (hvs.comp contDiff_snd)
    (fun _ y ↦ hdiv y) 0 t hS

/-- **Classical Liouville volume-preservation theorem (autonomous divergence-free flows)**: if
`divergence v y = 0` everywhere, then `TauCeti.flowOfLipschitz v hv t` preserves the Lebesgue
measure of every measurable set `S` for all `t : ℝ`. -/
theorem volume_image_flowOfLipschitz_of_divergence_eq_zero
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (hdiv : ∀ y, divergence v y = 0)
    (t : ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.flowOfLipschitz v hv t '' S) = MeasureTheory.volume S := by
  simpa using volume_image_flowOfLipschitz_of_const_divergence hv hvs hdiv t hS

/-- **Dissipative obstruction to positive-finite-volume invariant sets**: if `divergence v y ≤ d`
everywhere with `d < 0`, then for every `t > 0`, no measurable set `S` with
`0 < MeasureTheory.volume S` and `MeasureTheory.volume S < ⊤` can satisfy
`S ⊆ TauCeti.flowOfLipschitz v hv t '' S`. -/
theorem not_invariant_pos_finite_volume_of_divergence_lt
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {d : ℝ} (hd : d < 0) (hdiv : ∀ y, divergence v y ≤ d)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hpos : 0 < MeasureTheory.volume S) (hfin : MeasureTheory.volume S < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ¬ S ⊆ TauCeti.flowOfLipschitz v hv t '' S := by
  intro hsub
  have hle1 : MeasureTheory.volume S ≤
      MeasureTheory.volume (TauCeti.flowOfLipschitz v hv t '' S) :=
    MeasureTheory.measure_mono hsub
  have hle2 := volume_image_flowOfLipschitz_le_of_divergence_le hv hvs ht.le hdiv hS
  have hexp_lt : ENNReal.ofReal (Real.exp (d * t)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hd ht))
  have hmul_lt :
      ENNReal.ofReal (Real.exp (d * t)) * MeasureTheory.volume S < MeasureTheory.volume S := by
    rw [mul_comm]
    simpa only [mul_one] using ENNReal.mul_lt_mul_right hpos.ne' hfin.ne hexp_lt
  exact lt_irrefl (MeasureTheory.volume S) ((hle1.trans hle2).trans_lt hmul_lt)

/-- Under uniform negative divergence `divergence v y ≤ d < 0`, no measurable set `S` of positive
finite Lebesgue measure can be strictly invariant (`flowOfLipschitz v hv t '' S = S`) at any
positive time `t > 0`. -/
theorem image_flowOfLipschitz_ne_self_of_divergence_lt
    {v : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {d : ℝ} (hd : d < 0) (hdiv : ∀ y, divergence v y ≤ d)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hpos : 0 < MeasureTheory.volume S) (hfin : MeasureTheory.volume S < ⊤)
    {t : ℝ} (ht : 0 < t) :
    TauCeti.flowOfLipschitz v hv t '' S ≠ S :=
  fun heq ↦ not_invariant_pos_finite_volume_of_divergence_lt hv hvs hd hdiv hS hpos hfin ht
    heq.symm.subset

end LiouvilleVolume

/-! ### Spectral non-repelling obstructions (no sources / no repelling periodic orbits) -/

section SpectralObstructions

variable {n : ℕ}

private lemma mem_spectrum_of_mem_charpoly_roots {B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hμ : μ ∈ B.charpoly.roots) : μ ∈ spectrum ℂ B :=
  Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hμ)

private lemma charpoly_roots_card_eq_dim (B : Matrix (Fin n) (Fin n) ℂ) :
    B.charpoly.roots.card = n := by
  rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

private lemma trace_eq_sum_re_charpoly_roots (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace = ((A.map Complex.ofReal).charpoly.roots.map Complex.re).sum := by
  have htr : (A.map Complex.ofReal).trace = (A.trace : ℂ) := by
    simp [Matrix.trace, Matrix.diag]
  have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦
    Multiset.induction_on s (by simp) fun a t ih ↦ by simp [ih]
  have hre := congrArg Complex.re (Matrix.trace_eq_sum_roots_charpoly (A.map Complex.ofReal))
  rw [htr, Complex.ofReal_re, hre_sum] at hre
  exact hre

private lemma abs_det_eq_prod_norm_charpoly_roots (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| = ((M.map Complex.ofReal).charpoly.roots.map norm).prod := by
  have hmap : M.map Complex.ofReal = RingHom.mapMatrix Complex.ofRealHom M := rfl
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by
    rw [hmap, ← RingHom.map_det]
    rfl
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s ↦
    Multiset.induction_on s (by simp) fun a t ih ↦ by simp [ih]
  have hnorm := congrArg norm (Matrix.det_eq_prod_roots_charpoly (M.map Complex.ofReal))
  rw [hdet, Complex.norm_real, Real.norm_eq_abs, hnorm_prod] at hnorm
  exact hnorm

/-- **Negative-trace spectral obstruction (no linear sources)**: if a real `n × n` matrix `A` has
strictly negative trace `A.trace < 0`, then its complexification `A.map Complex.ofReal` possesses
at least one spectral value `μ ∈ spectrum ℂ (A.map Complex.ofReal)` with strictly negative real
part `μ.re < 0`. -/
theorem exists_mem_spectrum_complex_re_lt_zero_of_trace_neg
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re < 0 := by
  by_contra h
  push Not at h
  have hnonneg : 0 ≤ ((A.map Complex.ofReal).charpoly.roots.map Complex.re).sum := by
    refine Multiset.sum_nonneg fun r hr ↦ ?_
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
    exact h μ (mem_spectrum_of_mem_charpoly_roots hμ)
  linarith [trace_eq_sum_re_charpoly_roots A]

/-- If `A : Matrix (Fin n) (Fin n) ℝ` satisfies `A.trace < 0`, it cannot have all complex
eigenvalues in the closed right half-plane `0 ≤ μ.re`. -/
theorem not_forall_mem_spectrum_complex_re_nonneg_of_trace_neg
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) :
    ¬ ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), 0 ≤ μ.re := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_complex_re_lt_zero_of_trace_neg htr
  exact fun hall ↦ not_le_of_gt hre (hall μ hμ)

/-- **Nonpositive-trace boundary spectral obstruction**: in positive dimension `[NeZero n]`, if
`A.trace ≤ 0`, then there exists `μ ∈ spectrum ℂ (A.map Complex.ofReal)` with `μ.re ≤ 0`. -/
theorem exists_mem_spectrum_complex_re_nonpos_of_trace_nonpos [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace ≤ 0) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re ≤ 0 := by
  by_contra h
  push Not at h
  let R := (A.map Complex.ofReal).charpoly.roots.map Complex.re
  have hcard : 0 < R.card := by
    rw [Multiset.card_map, charpoly_roots_card_eq_dim]
    exact NeZero.pos n
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hr₀
  have hr₀_pos : 0 < r₀ := by
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr₀
    exact h μ (mem_spectrum_of_mem_charpoly_roots hμ)
  have hR'_nonneg : 0 ≤ R'.sum := by
    refine Multiset.sum_nonneg fun r hr ↦ ?_
    have hrmem : r ∈ R := hR' ▸ Multiset.mem_cons_of_mem hr
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hrmem
    exact (h μ (mem_spectrum_of_mem_charpoly_roots hμ)).le
  have hsum_pos : 0 < R.sum := by
    rw [hR', Multiset.sum_cons]
    linarith
  linarith [trace_eq_sum_re_charpoly_roots A]

/-- **Sub-unit-determinant spectral obstruction (no repelling periodic orbits / fixed points)**:
if a real `n × n` matrix `M` satisfies `|M.det| < 1`, then its complexification
`M.map Complex.ofReal` possesses at least one spectral value `μ ∈ spectrum ℂ (M.map Complex.ofReal)`
inside the open unit disk `‖μ‖ < 1`. -/
theorem exists_mem_spectrum_complex_norm_lt_one_of_abs_det_lt_one
    {M : Matrix (Fin n) (Fin n) ℝ} (hdet : |M.det| < 1) :
    ∃ μ ∈ spectrum ℂ (M.map Complex.ofReal), ‖μ‖ < 1 := by
  by_contra h
  push Not at h
  have hge_one : 1 ≤ ((M.map Complex.ofReal).charpoly.roots.map norm).prod := by
    refine Multiset.one_le_prod fun r hr ↦ ?_
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
    exact h μ (mem_spectrum_of_mem_charpoly_roots hμ)
  linarith [abs_det_eq_prod_norm_charpoly_roots M]

/-- If `M : Matrix (Fin n) (Fin n) ℝ` satisfies `|M.det| < 1`, it cannot have all complex
eigenvalues outside the open unit disk (`1 ≤ ‖μ‖`). -/
theorem not_forall_mem_spectrum_complex_norm_ge_one_of_abs_det_lt_one
    {M : Matrix (Fin n) (Fin n) ℝ} (hdet : |M.det| < 1) :
    ¬ ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), 1 ≤ ‖μ‖ := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_complex_norm_lt_one_of_abs_det_lt_one hdet
  exact fun hall ↦ not_le_of_gt hnorm (hall μ hμ)

/-- **Closed-unit-determinant boundary spectral obstruction**: in positive dimension `[NeZero n]`,
if `|M.det| ≤ 1`, then there exists `μ ∈ spectrum ℂ (M.map Complex.ofReal)` with `‖μ‖ ≤ 1`. -/
theorem exists_mem_spectrum_complex_norm_le_one_of_abs_det_le_one [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hdet : |M.det| ≤ 1) :
    ∃ μ ∈ spectrum ℂ (M.map Complex.ofReal), ‖μ‖ ≤ 1 := by
  by_contra h
  push Not at h
  let R := (M.map Complex.ofReal).charpoly.roots.map norm
  have hcard : 0 < R.card := by
    rw [Multiset.card_map, charpoly_roots_card_eq_dim]
    exact NeZero.pos n
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hr₀
  have hr₀_gt : 1 < r₀ := by
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr₀
    exact h μ (mem_spectrum_of_mem_charpoly_roots hμ)
  have hR'_ge : 1 ≤ R'.prod := by
    refine Multiset.one_le_prod fun r hr ↦ ?_
    have hrmem : r ∈ R := hR' ▸ Multiset.mem_cons_of_mem hr
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hrmem
    exact (h μ (mem_spectrum_of_mem_charpoly_roots hμ)).le
  have hprod_gt : 1 < R.prod := by
    rw [hR', Multiset.prod_cons]
    nlinarith
  linarith [abs_det_eq_prod_norm_charpoly_roots M]

end SpectralObstructions

/-! ### Concrete planar dynamical and matrix examples -/

section Witnesses

/-- Planar linear sink vector field `x ↦ -x` on `Fin 2 → ℝ`, with constant negative divergence
`-2` and exponential volume contraction `e^{-2t}`. -/
@[expose] def planarLinearSink (x : Fin 2 → ℝ) : Fin 2 → ℝ := -x

/-- Definitional unfolding of `Dynamics.planarLinearSink`. -/
theorem planarLinearSink_def : planarLinearSink = fun x : Fin 2 → ℝ ↦ -x := rfl

/-- Evaluation of `Dynamics.planarLinearSink` at `x`. -/
@[simp, grind =]
theorem planarLinearSink_apply (x : Fin 2 → ℝ) : planarLinearSink x = -x := rfl

/-- `planarLinearSink` has constant coordinate divergence `-2` everywhere on `Fin 2 → ℝ`. -/
theorem divergence_planarLinearSink (x : Fin 2 → ℝ) : divergence planarLinearSink x = -2 := by
  rw [planarLinearSink_def, divergence_neg, divergence_def, Fin.sum_univ_two,
    partialDeriv_coord_self, partialDeriv_coord_self]
  norm_num

/-- `planarLinearSink` is globally `1`-Lipschitz on `Fin 2 → ℝ`. -/
theorem lipschitzWith_planarLinearSink : LipschitzWith 1 planarLinearSink :=
  isometry_neg.lipschitzWith

/-- `planarLinearSink` is $C^1$ on `Fin 2 → ℝ`. -/
theorem contDiff_planarLinearSink : ContDiff ℝ 1 planarLinearSink :=
  contDiff_id.neg

/-- Exact exponential Lebesgue area contraction `e^{-2t}` along the flow of `planarLinearSink`. -/
theorem volume_image_flowOfLipschitz_planarLinearSink (t : ℝ) {S : Set (Fin 2 → ℝ)}
    (hS : MeasurableSet S) :
    MeasureTheory.volume
      (TauCeti.flowOfLipschitz planarLinearSink lipschitzWith_planarLinearSink t '' S) =
      ENNReal.ofReal (Real.exp (-2 * t)) * MeasureTheory.volume S :=
  volume_image_flowOfLipschitz_of_const_divergence lipschitzWith_planarLinearSink
    contDiff_planarLinearSink divergence_planarLinearSink t hS

/-- No measurable subset `S ⊆ (Fin 2 → ℝ)` of positive finite area satisfies
`S ⊆ flowOfLipschitz planarLinearSink _ t '' S` for `t > 0`. -/
theorem not_invariant_planarLinearSink {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (hpos : 0 < MeasureTheory.volume S) (hfin : MeasureTheory.volume S < ⊤) {t : ℝ} (ht : 0 < t) :
    ¬ S ⊆ TauCeti.flowOfLipschitz planarLinearSink lipschitzWith_planarLinearSink t '' S :=
  not_invariant_pos_finite_volume_of_divergence_lt lipschitzWith_planarLinearSink
    contDiff_planarLinearSink (d := -2) (by norm_num)
    (fun y ↦ (divergence_planarLinearSink y).le) hS hpos hfin ht

/-- Concrete example: the open unit ball `Metric.ball 0 1` in `Fin 2 → ℝ` has positive
finite Lebesgue measure and is strictly contracted (`¬ Metric.ball 0 1 ⊆ φ_t '' Metric.ball 0 1`)
for every `t > 0`. -/
theorem not_unitBall_subset_image_planarLinearSink {t : ℝ} (ht : 0 < t) :
    ¬ Metric.ball (0 : Fin 2 → ℝ) 1 ⊆
      TauCeti.flowOfLipschitz planarLinearSink lipschitzWith_planarLinearSink t ''
        Metric.ball (0 : Fin 2 → ℝ) 1 :=
  not_invariant_planarLinearSink measurableSet_ball
    (Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr zero_lt_one))
    MeasureTheory.measure_ball_lt_top ht

/-- Clockwise (canonical Hamiltonian) planar harmonic rotation vector field
`x ↦ ![x 1, -x 0]` on `Fin 2 → ℝ`, with identically zero divergence and exact Lebesgue area
preservation. -/
@[expose] def cwPlanarHarmonicVec (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 1, -x 0]

/-- Definitional unfolding of `Dynamics.cwPlanarHarmonicVec`. -/
theorem cwPlanarHarmonicVec_def : cwPlanarHarmonicVec = fun x : Fin 2 → ℝ ↦ ![x 1, -x 0] := rfl

/-- First coordinate of `Dynamics.cwPlanarHarmonicVec x`. -/
@[simp, grind =]
theorem cwPlanarHarmonicVec_apply_zero (x : Fin 2 → ℝ) : cwPlanarHarmonicVec x 0 = x 1 := rfl

/-- Second coordinate of `Dynamics.cwPlanarHarmonicVec x`. -/
@[simp, grind =]
theorem cwPlanarHarmonicVec_apply_one (x : Fin 2 → ℝ) : cwPlanarHarmonicVec x 1 = -x 0 := rfl

/-- `cwPlanarHarmonicVec` is divergence-free everywhere on `Fin 2 → ℝ`. -/
theorem divergence_cwPlanarHarmonicVec (x : Fin 2 → ℝ) : divergence cwPlanarHarmonicVec x = 0 := by
  rw [divergence_def, Fin.sum_univ_two]
  simp only [cwPlanarHarmonicVec_apply_zero, cwPlanarHarmonicVec_apply_one, partialDeriv_neg]
  rw [partialDeriv_coord_of_ne (by decide), partialDeriv_coord_of_ne (by decide)]
  ring

/-- `cwPlanarHarmonicVec` is globally `1`-Lipschitz on `Fin 2 → ℝ` (for the sup-norm). -/
theorem lipschitzWith_cwPlanarHarmonicVec : LipschitzWith 1 cwPlanarHarmonicVec := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  exact Fin.forall_fin_two.mpr
    ⟨by simpa only [cwPlanarHarmonicVec_apply_zero] using dist_le_pi_dist x y 1,
      by simpa only [cwPlanarHarmonicVec_apply_one, dist_neg_neg] using dist_le_pi_dist x y 0⟩

/-- `cwPlanarHarmonicVec` is $C^1$ on `Fin 2 → ℝ`. -/
theorem contDiff_cwPlanarHarmonicVec : ContDiff ℝ 1 cwPlanarHarmonicVec :=
  contDiff_pi.mpr (Fin.forall_fin_two.mpr
    ⟨contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1, (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).neg⟩)

/-- Exact Lebesgue area preservation along the flow of `cwPlanarHarmonicVec` for every measurable
set `S ⊆ (Fin 2 → ℝ)` and every `t : ℝ`. -/
theorem volume_image_flowOfLipschitz_cwPlanarHarmonicVec (t : ℝ) {S : Set (Fin 2 → ℝ)}
    (hS : MeasurableSet S) :
    MeasureTheory.volume
      (TauCeti.flowOfLipschitz cwPlanarHarmonicVec lipschitzWith_cwPlanarHarmonicVec t '' S) =
      MeasureTheory.volume S :=
  volume_image_flowOfLipschitz_of_divergence_eq_zero lipschitzWith_cwPlanarHarmonicVec
    contDiff_cwPlanarHarmonicVec divergence_cwPlanarHarmonicVec t hS

/-- Non-repelling hyperbolic saddle matrix `diag(-2, 1)` on `Fin 2`, having strictly negative trace
`-1 < 0`, an unstable eigenvalue `1`, and a contracting eigenvalue `-2 < 0`. -/
@[expose] def planarSaddleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -2 else if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Dynamics.planarSaddleMatrix`. -/
theorem planarSaddleMatrix_def :
    planarSaddleMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -2 else if i = 1 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Entry `(i, j)` of `Dynamics.planarSaddleMatrix`. -/
@[simp, grind =]
theorem planarSaddleMatrix_apply (i j : Fin 2) :
    planarSaddleMatrix i j =
      if i = 0 ∧ j = 0 then -2 else if i = 1 ∧ j = 1 then 1 else 0 :=
  rfl

/-- `planarSaddleMatrix` has trace `-1`. -/
theorem trace_planarSaddleMatrix : planarSaddleMatrix.trace = -1 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, planarSaddleMatrix_apply]
  norm_num

/-- `planarSaddleMatrix` has strictly negative trace. -/
theorem trace_planarSaddleMatrix_lt_zero : planarSaddleMatrix.trace < 0 := by
  rw [trace_planarSaddleMatrix]
  norm_num

/-- Explicit contracting eigenvalue `-2 ∈ spectrum ℂ (planarSaddleMatrix.map Complex.ofReal)`. -/
theorem neg_two_mem_spectrum_planarSaddleMatrix :
    (-2 : ℂ) ∈ spectrum ℂ (planarSaddleMatrix.map Complex.ofReal) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp [Matrix.algebraMap_eq_diagonal]

/-- Concrete instance of `exists_mem_spectrum_complex_re_lt_zero_of_trace_neg` for
`planarSaddleMatrix`: `-2` lies in the complex spectrum and has real part `-2 < 0`. -/
theorem exists_mem_spectrum_planarSaddleMatrix_re_lt_zero :
    ∃ μ ∈ spectrum ℂ (planarSaddleMatrix.map Complex.ofReal), μ.re < 0 :=
  ⟨-2, neg_two_mem_spectrum_planarSaddleMatrix, by norm_num⟩

end Witnesses

end Dynamics
