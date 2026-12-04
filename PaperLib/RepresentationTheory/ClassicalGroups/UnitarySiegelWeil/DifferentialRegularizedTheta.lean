module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Differential Regularized Theta Operators and Euler Integration by Parts

Paper-independent analytic foundations for the Kudla--Rallis boundary-killing differential
operator on Schwartz spaces over finite-dimensional real normed spaces, verified under
standard Lean axioms.

## Main definitions

* `PaperLib.UnitarySiegelWeil.eulerDerivCLM`:
  the continuous `ℂ`-linear Euler derivation `(E φ)(x) = Dφ(x)(x)` on `𝓢(V, ℂ)`.
* `PaperLib.UnitarySiegelWeil.krBoundaryKillingOp`:
  the Kudla--Rallis boundary-killing operator `D_α = E + α · Id` on `𝓢(V, ℂ)`.

## Main results

* `PaperLib.UnitarySiegelWeil.eulerDerivCLM_compCLMOfContinuousLinearEquiv`,
  `PaperLib.UnitarySiegelWeil.integral_eulerDerivCLM`:
  `GL(V)`-equivariance of `eulerDerivCLM` and integration by parts
  `∫ x, E φ(x) ∂μ = -(dim ℝ V) * ∫ x, φ(x) ∂μ` for any additive Haar measure `μ`.
* `PaperLib.UnitarySiegelWeil.krBoundaryKillingOp_compCLMOfContinuousLinearEquiv`,
  `PaperLib.UnitarySiegelWeil.integral_krBoundaryKillingOp_zero`:
  `GL(V)`-commutation of `D_α` and vanishing of `∫ D_{dim V} φ ∂μ`.
* `PaperLib.UnitarySiegelWeil.krRegularizedOperatorIntertwining`,
  `PaperLib.UnitarySiegelWeil.krRegularizedZIndependent`:
  unimodular intertwining of `D_α` with Haar integration, scaling (`z`-parameter) invariance,
  and vanishing derivative of the normalized dilated theta integral.

## References

* S. S. Kudla and S. Rallis, *A regularized Siegel–Weil formula: the first term identity*, Ann. of
  Math. (2) 140 (1994), 1–80.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004), 241–277.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped SchwartzMap Topology

namespace PaperLib.UnitarySiegelWeil

section EulerDerivation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The continuous `ℂ`-linear Euler derivation on `𝓢(V, ℂ)`, mapping a Schwartz function `φ` to
`x ↦ fderiv ℝ φ x x`. -/
@[expose]
def eulerDerivCLM : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  let b := Module.finBasis ℝ V
  ∑ i,
    (SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ (b.repr x i : ℂ))).comp
      ((SchwartzMap.evalCLM ℂ V ℂ (b i)).comp
        (SchwartzMap.fderivCLM ℂ V ℂ))

/-- Explicit finite-basis expansion of `eulerDerivCLM`. -/
theorem eulerDerivCLM_def :
    (eulerDerivCLM : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)) =
      let b := Module.finBasis ℝ V
      ∑ i,
        (SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ (b.repr x i : ℂ))).comp
          ((SchwartzMap.evalCLM ℂ V ℂ (b i)).comp
            (SchwartzMap.fderivCLM ℂ V ℂ)) :=
  rfl

/-- Pointwise evaluation of the Euler derivation `eulerDerivCLM φ` as `fderiv ℝ φ x x`. -/
@[simp]
theorem eulerDerivCLM_apply (φ : 𝓢(V, ℂ)) (x : V) :
    eulerDerivCLM φ x = fderiv ℝ φ x x := by
  set b := Module.finBasis ℝ V
  have htemp (i : Fin (Module.finrank ℝ V)) :
      (fun y : V ↦ (b.repr y i : ℂ)).HasTemperateGrowth := by
    let L : V →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (b.coord i))
    rw [show (fun y : V ↦ (b.repr y i : ℂ)) = L from
      funext fun y ↦ by simp [L]]
    exact L.hasTemperateGrowth
  have hsum : eulerDerivCLM φ x =
      ∑ i, (b.repr x i : ℂ) • fderiv ℝ φ x (b i) := by
    rw [eulerDerivCLM_def]
    dsimp only [b]
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (htemp i), SchwartzMap.evalCLM_apply_apply,
      SchwartzMap.fderivCLM_apply]
  rw [hsum]
  rw [show fderiv ℝ φ x x = fderiv ℝ φ x (∑ i, b.repr x i • b i) by rw [b.sum_repr]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Complex.real_smul, smul_eq_mul]

/-- The Euler derivation of any Schwartz function vanishes at the origin `0`. -/
theorem eulerDerivCLM_apply_zero (φ : 𝓢(V, ℂ)) :
    eulerDerivCLM φ 0 = 0 := by
  simp

/-- Equivariance of `eulerDerivCLM` under pullback by any continuous `ℝ`-linear equivalence
`e : V ≃L[ℝ] V`. -/
theorem eulerDerivCLM_compCLMOfContinuousLinearEquiv (e : V ≃L[ℝ] V) (φ : 𝓢(V, ℂ)) :
    eulerDerivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (eulerDerivCLM φ) := by
  ext x
  simp only [eulerDerivCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply]
  change fderiv ℝ (φ ∘ e) x x = fderiv ℝ φ (e x) (e x)
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

end EulerDerivation

section IntegrationByParts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise `t`-derivative of the dilation flow `t ↦ φ (Real.exp t • x)`. -/
private lemma hasDerivAt_comp_exp_smul (φ : 𝓢(V, ℂ)) (x : V) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ (Real.exp t • x))
      (eulerDerivCLM φ (Real.exp u • x)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t • x) (Real.exp u • x) u :=
    (Real.hasDerivAt_exp u).smul_const x
  have h2 : HasDerivAt (fun t : ℝ ↦ φ (Real.exp t • x))
      (fderiv ℝ φ (Real.exp u • x) (Real.exp u • x)) u :=
    φ.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rwa [← eulerDerivCLM_apply] at h2

omit [FiniteDimensional ℝ V] in
/-- Norm bound `‖x‖ ≤ Real.exp (|t₀| + 1) * ‖Real.exp t • x‖` for `t ∈ Metric.ball t₀ 1`. -/
private lemma norm_le_exp_mul_norm_exp_smul {t₀ t : ℝ} (ht : t ∈ Metric.ball t₀ 1) (x : V) :
    ‖x‖ ≤ Real.exp (|t₀| + 1) * ‖Real.exp t • x‖ := by
  have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
  have hneg : -t ≤ |t₀| + 1 := by
    have h1 : -t ≤ |t| := neg_le_abs t
    have h2 : |t| ≤ |t - t₀| + |t₀| := by
      simpa using abs_add_le (t - t₀) t₀
    linarith
  have hexp_le : Real.exp (-t) ≤ Real.exp (|t₀| + 1) := Real.exp_le_exp.mpr hneg
  calc
    ‖x‖ = ‖Real.exp (-t) • (Real.exp t • x)‖ := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) * ‖Real.exp t • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (|t₀| + 1) * ‖Real.exp t • x‖ :=
      mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)

variable [MeasurableSpace V] [BorelSpace V]

/-- Differentiation under the integral sign along the radial dilation flow `t ↦ ∫ φ(e^t • x) dμ`
at any parameter `t₀ : ℝ`. -/
private lemma hasDerivAt_integral_comp_exp_smul (μ : Measure V) [μ.IsAddHaarMeasure]
    (φ : 𝓢(V, ℂ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : V, φ (Real.exp t • x) ∂μ)
      (∫ x : V, eulerDerivCLM φ (Real.exp t₀ • x) ∂μ) t₀ := by
  let F : ℝ → V → ℂ := fun t x ↦ φ (Real.exp t • x)
  let F' : ℝ → V → ℂ := fun t x ↦ eulerDerivCLM φ (Real.exp t • x)
  let h : 𝓢(V, ℂ) := eulerDerivCLM φ
  let p : ℕ := μ.integrablePower
  let R : ℝ := Real.exp (|t₀| + 1)
  let C₁ : ℝ := SchwartzMap.seminorm ℂ 0 0 h
  let C₂ : ℝ := R ^ p * SchwartzMap.seminorm ℂ p 0 h
  let C : ℝ := 2 ^ p * (C₁ + C₂)
  let bound : V → ℝ := fun x ↦ C * (1 + ‖x‖) ^ (-(p : ℝ))
  have hbound_int : Integrable bound μ :=
    (Measure.integrable_pow_neg_integrablePower μ).const_mul C
  have hbound_le (x : V) (t : ℝ) (ht : t ∈ Metric.ball t₀ 1) :
      ‖F' t x‖ ≤ bound x := by
    dsimp only [bound]
    have hlow : ‖x‖ ≤ R * ‖Real.exp t • x‖ := norm_le_exp_mul_norm_exp_smul ht x
    have h1 : ‖F' t x‖ ≤ C₁ := SchwartzMap.norm_le_seminorm ℂ h _
    have h2 : ‖x‖ ^ p * ‖F' t x‖ ≤ C₂ := by
      calc
        ‖x‖ ^ p * ‖F' t x‖
            ≤ (R * ‖Real.exp t • x‖) ^ p * ‖F' t x‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hlow p) (norm_nonneg _)
        _ = R ^ p * (‖Real.exp t • x‖ ^ p * ‖h (Real.exp t • x)‖) := by
              rw [mul_pow]; ring
        _ ≤ R ^ p * SchwartzMap.seminorm ℂ p 0 h :=
              mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℂ h p _)
                (by positivity)
    have hpos1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hpos1 p)]
    have hpow : (1 + ‖x‖) ^ p ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by
      by_cases hx : ‖x‖ ≤ 1
      · calc
          (1 + ‖x‖) ^ p ≤ (1 + 1) ^ p := pow_le_pow_left₀ hpos1.le (by linarith) p
          _ = 2 ^ p * 1 := by norm_num
          _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by gcongr; linarith [pow_nonneg (norm_nonneg x) p]
      · push Not at hx
        calc
          (1 + ‖x‖) ^ p ≤ (‖x‖ + ‖x‖) ^ p := pow_le_pow_left₀ hpos1.le (by linarith) p
          _ = 2 ^ p * ‖x‖ ^ p := by rw [← two_mul, mul_pow]
          _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by gcongr; linarith
    calc
      ‖F' t x‖ * (1 + ‖x‖) ^ p ≤ ‖F' t x‖ * (2 ^ p * (1 + ‖x‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ p * (‖F' t x‖ + ‖x‖ ^ p * ‖F' t x‖) := by ring
      _ ≤ 2 ^ p * (C₁ + C₂) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds t₀ zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · exact Filter.Eventually.of_forall fun t ↦
      (φ.continuous.comp (continuous_const_smul (Real.exp t))).aestronglyMeasurable
  · exact φ.integrable.comp_smul (Real.exp_pos t₀).ne'
  · exact ((eulerDerivCLM φ).continuous.comp
      (continuous_const_smul (Real.exp t₀))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall hbound_le
  · exact Filter.Eventually.of_forall fun x t _ ↦ hasDerivAt_comp_exp_smul φ x t

/-- **Integration by parts for the Euler derivation** on any finite-dimensional real normed space
`V` equipped with an additive Haar measure `μ`:
`∫ x : V, eulerDerivCLM φ x ∂μ = -(Module.finrank ℝ V : ℂ) * ∫ x : V, φ x ∂μ`. -/
theorem integral_eulerDerivCLM {μ : Measure V} [μ.IsAddHaarMeasure] (φ : 𝓢(V, ℂ)) :
    ∫ x : V, eulerDerivCLM φ x ∂μ = -(Module.finrank ℝ V : ℂ) * ∫ x : V, φ x ∂μ := by
  let d : ℕ := Module.finrank ℝ V
  have hderiv_int :
      HasDerivAt (fun t : ℝ ↦ ∫ x : V, φ (Real.exp t • x) ∂μ)
        (∫ x : V, eulerDerivCLM φ x ∂μ) 0 := by
    simpa only [Real.exp_zero, one_smul] using hasDerivAt_integral_comp_exp_smul μ φ 0
  have hformula (t : ℝ) :
      ∫ x : V, φ (Real.exp t • x) ∂μ =
        (Real.exp (-(t * (d : ℝ))) : ℂ) * ∫ x : V, φ x ∂μ := by
    rw [Measure.integral_comp_smul_of_nonneg μ (φ : V → ℂ) (Real.exp t)
      (hR := (Real.exp_pos t).le)]
    rw [← Real.exp_nat_mul, ← Real.exp_neg, Complex.real_smul]
    dsimp only [d]
    rw [mul_comm (Module.finrank ℝ V : ℝ) t]
  have hderiv_rhs :
      HasDerivAt (fun t : ℝ ↦ ∫ x : V, φ (Real.exp t • x) ∂μ)
        (-(d : ℂ) * ∫ x : V, φ x ∂μ) 0 := by
    rw [show (fun t : ℝ ↦ ∫ x : V, φ (Real.exp t • x) ∂μ) =
      fun t : ℝ ↦ (Real.exp (-(t * (d : ℝ))) : ℂ) * ∫ x : V, φ x ∂μ from funext hformula]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * (d : ℝ)))) (-(d : ℝ)) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ t * (-(d : ℝ))) (-(d : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-(d : ℝ))
      rw [show (fun t : ℝ ↦ t * (-(d : ℝ))) = fun t ↦ -(t * (d : ℝ)) from
        funext fun _ ↦ by ring] at harg
      simpa using harg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.exp (-(t * (d : ℝ))) : ℂ)) (-(d : ℂ)) 0 := by
      simpa using h1.ofReal_comp
    exact h2.mul_const (∫ x : V, φ x ∂μ)
  exact hderiv_int.unique hderiv_rhs

end IntegrationByParts

section KudlaRallisOperator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **Kudla--Rallis boundary-killing differential operator** `D_α = E + α · Id` on
`𝓢(V, ℂ)`, where `E = eulerDerivCLM` is the Euler derivation and `α : ℂ`. At the critical index
`α = Module.finrank ℝ V`, `D_α` annihilates the Haar integral on `V`. -/
def krBoundaryKillingOp (α : ℂ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  eulerDerivCLM + α • ContinuousLinearMap.id ℂ 𝓢(V, ℂ)

/-- Definitional expansion of `krBoundaryKillingOp α`. -/
theorem krBoundaryKillingOp_def (α : ℂ) :
    (krBoundaryKillingOp α : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)) =
      eulerDerivCLM + α • ContinuousLinearMap.id ℂ 𝓢(V, ℂ) := by
  rw [krBoundaryKillingOp]

/-- Pointwise evaluation of `krBoundaryKillingOp α φ`. -/
@[simp]
theorem krBoundaryKillingOp_apply (α : ℂ) (φ : 𝓢(V, ℂ)) (x : V) :
    krBoundaryKillingOp α φ x = fderiv ℝ φ x x + α * φ x := by
  rw [krBoundaryKillingOp_def]
  simp [smul_eq_mul]

/-- The Kudla--Rallis operator `krBoundaryKillingOp α` commutes with pullback by any continuous
`ℝ`-linear equivalence `e : V ≃L[ℝ] V`. -/
theorem krBoundaryKillingOp_compCLMOfContinuousLinearEquiv (e : V ≃L[ℝ] V) (α : ℂ)
    (φ : 𝓢(V, ℂ)) :
    krBoundaryKillingOp α (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (krBoundaryKillingOp α φ) := by
  ext x
  simp only [krBoundaryKillingOp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply]
  change fderiv ℝ (φ ∘ e) x x + α * φ (e x) = fderiv ℝ φ (e x) (e x) + α * φ (e x)
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

variable [MeasurableSpace V] [BorelSpace V]

/-- At `α = Module.finrank ℝ V`, the Kudla--Rallis boundary-killing operator `krBoundaryKillingOp`
has vanishing Haar integral on `V`. -/
theorem integral_krBoundaryKillingOp_zero {μ : Measure V} [μ.IsAddHaarMeasure]
    (φ : 𝓢(V, ℂ)) :
    ∫ x : V, krBoundaryKillingOp (Module.finrank ℝ V : ℂ) φ x ∂μ = 0 := by
  have hadd : ∫ x : V, krBoundaryKillingOp (Module.finrank ℝ V : ℂ) φ x ∂μ =
      ∫ x : V, (eulerDerivCLM φ x + (Module.finrank ℝ V : ℂ) * φ x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  rw [hadd, integral_add (eulerDerivCLM φ).integrable (φ.integrable.const_mul _),
    integral_const_mul, integral_eulerDerivCLM]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Determinant of a continuous `ℝ`-linear equivalence is nonzero. -/
private lemma det_continuousLinearEquiv_ne_zero (U : V ≃L[ℝ] V) :
    LinearMap.det (U : V →ₗ[ℝ] V) ≠ 0 := by
  intro h
  have hcomp : ((U.symm : V →ₗ[ℝ] V).comp (U : V →ₗ[ℝ] V)) = LinearMap.id := by
    ext x; simp
  have h1 : LinearMap.det ((U.symm : V →ₗ[ℝ] V).comp (U : V →ₗ[ℝ] V)) = 1 := by
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp, h, mul_zero] at h1
  exact zero_ne_one h1

/-- Haar integral change of variables for Schwartz pullback by a continuous linear equivalence. -/
private lemma integral_compCLMOfContinuousLinearEquiv (μ : Measure V) [μ.IsAddHaarMeasure]
    (U : V ≃L[ℝ] V) (φ : 𝓢(V, ℂ)) :
    |LinearMap.det (U : V →ₗ[ℝ] V)| •
        ∫ x : V, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ x ∂μ =
      ∫ x : V, φ x ∂μ := by
  have hdet : LinearMap.det (U : V →ₗ[ℝ] V) ≠ 0 := det_continuousLinearEquiv_ne_zero U
  have hmap : Measure.map U μ =
      ENNReal.ofReal |(LinearMap.det (U : V →ₗ[ℝ] V))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have h1 := integral_map_equiv (μ := μ) U.toHomeomorph.toMeasurableEquiv (φ : V → ℂ)
  change ∫ y : V, φ y ∂Measure.map U μ =
    ∫ x : V, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ x ∂μ at h1
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h1
  have habs_ne : |LinearMap.det (U : V →ₗ[ℝ] V)| ≠ 0 := abs_ne_zero.mpr hdet
  rw [← h1, smul_smul, mul_inv_cancel₀ habs_ne, one_smul]

/-- **Operator intertwining and Haar invariance**: for any continuous `ℝ`-linear equivalence
`U : V ≃L[ℝ] V` with unimodular determinant `|det U| = 1` and any `α : ℂ`, pullback by `U`
commutes with `krBoundaryKillingOp α` and preserves both the Haar integral of `φ` and the Haar
integral of `krBoundaryKillingOp α φ`. -/
theorem krRegularizedOperatorIntertwining {μ : Measure V} [μ.IsAddHaarMeasure]
    (U : V ≃L[ℝ] V) (hdet : |LinearMap.det (U : V →ₗ[ℝ] V)| = 1) (α : ℂ) (φ : 𝓢(V, ℂ)) :
    krBoundaryKillingOp α (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ) =
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U (krBoundaryKillingOp α φ) ∧
      ∫ x : V, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ x ∂μ = ∫ x : V, φ x ∂μ ∧
      ∫ x : V, krBoundaryKillingOp α
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ) x ∂μ =
        ∫ x : V, krBoundaryKillingOp α φ x ∂μ := by
  have hcomm := krBoundaryKillingOp_compCLMOfContinuousLinearEquiv U α φ
  have hint (ψ : 𝓢(V, ℂ)) :
      ∫ x : V, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U ψ x ∂μ = ∫ x : V, ψ x ∂μ := by
    have hcov := integral_compCLMOfContinuousLinearEquiv μ U ψ
    rwa [hdet, one_smul] at hcov
  refine ⟨hcomm, hint φ, ?_⟩
  rw [hcomm]
  exact hint (krBoundaryKillingOp α φ)

/-- **Scaling (`z`-parameter) independence of the regularized theta integral**: for any
`φ : 𝓢(V, ℂ)`, the normalized dilation family
`u ↦ ∫ x : V, (Real.exp (u * finrank ℝ V) : ℂ) * φ (Real.exp u • x) ∂μ` has `u`-derivative
governed by `krBoundaryKillingOp (finrank ℝ V) φ`, has vanishing derivative everywhere, and is
identically equal to `∫ x : V, φ x ∂μ` for all `t : ℝ`. -/
theorem krRegularizedZIndependent {μ : Measure V} [μ.IsAddHaarMeasure] (φ : 𝓢(V, ℂ)) :
    (∀ t : ℝ,
      HasDerivAt
        (fun u : ℝ ↦
          ∫ x : V, (Real.exp (u * (Module.finrank ℝ V : ℝ)) : ℂ) * φ (Real.exp u • x) ∂μ)
        ((Real.exp (t * (Module.finrank ℝ V : ℝ)) : ℂ) *
          ∫ x : V, krBoundaryKillingOp (Module.finrank ℝ V : ℂ) φ (Real.exp t • x) ∂μ) t) ∧
    (∀ t : ℝ,
      deriv
        (fun u : ℝ ↦
          ∫ x : V, (Real.exp (u * (Module.finrank ℝ V : ℝ)) : ℂ) * φ (Real.exp u • x) ∂μ) t =
        0) ∧
    (∀ t : ℝ,
      (Real.exp (t * (Module.finrank ℝ V : ℝ)) : ℂ) * ∫ x : V, φ (Real.exp t • x) ∂μ =
        ∫ x : V, φ x ∂μ) := by
  let d : ℕ := Module.finrank ℝ V
  have hpull (u : ℝ) :
      ∫ x : V, (Real.exp (u * (d : ℝ)) : ℂ) * φ (Real.exp u • x) ∂μ =
        (Real.exp (u * (d : ℝ)) : ℂ) * ∫ x : V, φ (Real.exp u • x) ∂μ :=
    integral_const_mul _ _
  have hderiv (t : ℝ) :
      HasDerivAt
        (fun u : ℝ ↦
          ∫ x : V, (Real.exp (u * (d : ℝ)) : ℂ) * φ (Real.exp u • x) ∂μ)
        ((Real.exp (t * (d : ℝ)) : ℂ) *
          ∫ x : V, krBoundaryKillingOp (d : ℂ) φ (Real.exp t • x) ∂μ) t := by
    rw [show (fun u : ℝ ↦
        ∫ x : V, (Real.exp (u * (d : ℝ)) : ℂ) * φ (Real.exp u • x) ∂μ) =
      fun u : ℝ ↦ (Real.exp (u * (d : ℝ)) : ℂ) * ∫ x : V, φ (Real.exp u • x) ∂μ from
      funext hpull]
    have hexp_real :
        HasDerivAt (fun u : ℝ ↦ Real.exp (u * (d : ℝ)))
          (Real.exp (t * (d : ℝ)) * (d : ℝ)) t := by
      have harg : HasDerivAt (fun u : ℝ ↦ u * (d : ℝ)) (d : ℝ) t := by
        simpa using (hasDerivAt_id t).mul_const (d : ℝ)
      exact harg.exp
    have hexp :
        HasDerivAt (fun u : ℝ ↦ (Real.exp (u * (d : ℝ)) : ℂ))
          ((Real.exp (t * (d : ℝ)) : ℂ) * (d : ℂ)) t := by
      simpa using hexp_real.ofReal_comp
    have hprod := hexp.mul (hasDerivAt_integral_comp_exp_smul μ φ t)
    have hRHS :
        (Real.exp (t * (d : ℝ)) : ℂ) * (d : ℂ) * ∫ x : V, φ (Real.exp t • x) ∂μ +
            (Real.exp (t * (d : ℝ)) : ℂ) * ∫ x : V, eulerDerivCLM φ (Real.exp t • x) ∂μ =
          (Real.exp (t * (d : ℝ)) : ℂ) *
            ∫ x : V, krBoundaryKillingOp (d : ℂ) φ (Real.exp t • x) ∂μ := by
      have hint1 : Integrable (fun x : V ↦ eulerDerivCLM φ (Real.exp t • x)) μ :=
        (eulerDerivCLM φ).integrable.comp_smul (Real.exp_pos t).ne'
      have hint2 : Integrable (fun x : V ↦ (d : ℂ) * φ (Real.exp t • x)) μ :=
        (φ.integrable.comp_smul (Real.exp_pos t).ne').const_mul (d : ℂ)
      have hadd :
          ∫ x : V, krBoundaryKillingOp (d : ℂ) φ (Real.exp t • x) ∂μ =
            ∫ x : V, eulerDerivCLM φ (Real.exp t • x) ∂μ +
              (d : ℂ) * ∫ x : V, φ (Real.exp t • x) ∂μ := by
        rw [← integral_const_mul, ← integral_add hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp
      rw [hadd]
      ring
    rwa [hRHS] at hprod
  have hvanish (t : ℝ) :
      (Real.exp (t * (d : ℝ)) : ℂ) *
        ∫ x : V, krBoundaryKillingOp (d : ℂ) φ (Real.exp t • x) ∂μ = 0 := by
    rw [Measure.integral_comp_smul_of_nonneg μ (krBoundaryKillingOp (d : ℂ) φ : V → ℂ)
      (Real.exp t) (hR := (Real.exp_pos t).le), integral_krBoundaryKillingOp_zero, smul_zero,
      mul_zero]
  have hconst (t : ℝ) :
      (Real.exp (t * (d : ℝ)) : ℂ) * ∫ x : V, φ (Real.exp t • x) ∂μ = ∫ x : V, φ x ∂μ := by
    rw [Measure.integral_comp_smul_of_nonneg μ (φ : V → ℂ) (Real.exp t)
      (hR := (Real.exp_pos t).le)]
    rw [Complex.real_smul, ← mul_assoc, ← Real.exp_nat_mul]
    have hmul : (Real.exp (t * (d : ℝ)) : ℂ) * ((Real.exp ((d : ℝ) * t))⁻¹ : ℝ) = 1 := by
      norm_cast
      rw [mul_comm (d : ℝ) t, mul_inv_cancel₀ (Real.exp_pos _).ne']
    rw [hmul, one_mul]
  refine ⟨hderiv, fun t ↦ ?_, hconst⟩
  have hd0 := hderiv t
  rw [hvanish t] at hd0
  exact hd0.deriv

end KudlaRallisOperator

section Witness

/-- Pointwise Euler derivative of the standard complex Gaussian on a real inner product space. -/
private lemma eulerDerivCLM_gaussian_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    eulerDerivCLM (SchwartzMap.gaussian (V := E) (by norm_num : (0 : ℝ) < (1 : ℂ).re)) x =
      -2 * (‖x‖ ^ 2 : ℂ) * Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  have hcoe : (g : E → ℂ) = fun y : E ↦ Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y
    simp [g, SchwartzMap.gaussian_apply]
  have hinner :
      HasFDerivAt (fun y : E ↦ -((‖y‖ ^ 2 : ℝ) : ℂ))
        ((-Complex.ofRealCLM).comp (2 • innerSL ℝ x)) x :=
    (-Complex.ofRealCLM).hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hexp :
      HasFDerivAt (g : E → ℂ)
        (Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ)) •
          ((-Complex.ofRealCLM).comp (2 • innerSL ℝ x))) x := by
    rw [hcoe]
    exact hinner.cexp
  rw [eulerDerivCLM_apply, hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, smul_eq_mul]
  ring

/-- Non-degenerate sanity check on `EuclideanSpace ℝ (Fin 2)` using the standard Gaussian
`g(x) = exp (-‖x‖²)`: `dim ℝ = 2`, the Euler derivation is nonzero at the unit basis vector `x₀`,
the Kudla--Rallis boundary-killing operator `D_2` vanishes at `x₀` (unit sphere), is nonzero at
`x₁ = 2 • x₀`, and has vanishing integral over `EuclideanSpace ℝ (Fin 2)`. -/
example :
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • x₀
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      x₀ ≠ 0 ∧
      eulerDerivCLM g x₀ = -2 * Complex.exp (-1) ∧
      eulerDerivCLM g x₀ ≠ 0 ∧
      krBoundaryKillingOp 2 g x₀ = 0 ∧
      krBoundaryKillingOp 2 g x₁ = -6 * Complex.exp (-4) ∧
      krBoundaryKillingOp 2 g x₁ ≠ 0 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), krBoundaryKillingOp 2 g x = 0 := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • x₀
  have hx₀_norm_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]
  have hx₀_norm : ‖x₀‖ = 1 := by nlinarith [norm_nonneg x₀]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm : ‖x₀‖ = 0 := by simp [h0]
    linarith [hx₀_norm]
  have hx₁_norm : ‖x₁‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx₀_norm]
    norm_num
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have heuler0 : eulerDerivCLM g x₀ = -2 * Complex.exp (-1) := by
    rw [eulerDerivCLM_gaussian_one x₀, hx₀_norm]
    norm_num
  have heuler0_ne : eulerDerivCLM g x₀ ≠ 0 := by
    rw [heuler0]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hkr0 : krBoundaryKillingOp 2 g x₀ = 0 := by
    rw [krBoundaryKillingOp_apply, ← eulerDerivCLM_apply, heuler0]
    simp only [g, SchwartzMap.gaussian_apply, one_mul, neg_mul]
    rw [hx₀_norm]
    norm_num
  have heuler1 : eulerDerivCLM g x₁ = -8 * Complex.exp (-4) := by
    rw [eulerDerivCLM_gaussian_one x₁, hx₁_norm]
    norm_num
  have hkr1 : krBoundaryKillingOp 2 g x₁ = -6 * Complex.exp (-4) := by
    rw [krBoundaryKillingOp_apply, ← eulerDerivCLM_apply, heuler1]
    simp only [g, SchwartzMap.gaussian_apply, one_mul, neg_mul]
    rw [hx₁_norm]
    norm_num
    ring
  have hkr1_ne : krBoundaryKillingOp 2 g x₁ ≠ 0 := by
    rw [hkr1]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hint0 : ∫ x : EuclideanSpace ℝ (Fin 2), krBoundaryKillingOp 2 g x = 0 := by
    simpa [hfin] using integral_krBoundaryKillingOp_zero (μ := volume) g
  exact ⟨hfin, hx₀_ne, heuler0, heuler0_ne, hkr0, hkr1, hkr1_ne, hint0⟩

end Witness

end PaperLib.UnitarySiegelWeil

end
