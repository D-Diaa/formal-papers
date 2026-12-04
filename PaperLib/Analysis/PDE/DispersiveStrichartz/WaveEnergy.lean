/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Classical Wave Operator, Energy Conservation, and Inhomogeneous Energy Estimates

This module develops the classical wave operator, energy functionals, and energy estimates for
`C³` solutions of the linear wave equation on a finite-dimensional real inner product space `E`
equipped with an additive Haar measure `μ`:

1. **Wave Operator and Energy Functionals**:
   `timeDeriv`, `timeSecondDeriv`, `waveOperator`, `waveEnergyDensity`, `waveEnergy`, and
   `waveBallEnergy`, together with `@[simp]` scaling, nonnegativity, and ball-radius monotonicity.
2. **Spacetime Regularity, Energy Conservation, and Inhomogeneous Energy Inequality**:
   `hasDerivAt_waveEnergy`, `waveEnergy_conservation_identity`, and the sharp and textbook
   inhomogeneous Duhamel-type energy estimates `waveEnergy_inhomogeneous_inequality` and
   `waveEnergy_inhomogeneous_inequality_le`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace PDE.DispersiveStrichartz

/-! ### 1. Classical Wave Operator, Energy Density, and Energy Functionals -/

section EnergyDefinitions

variable {E : Type*}

/-- Classical first time derivative `∂_t u(t, x)` of a spacetime scalar field `u : ℝ → E → ℝ`. -/
@[expose]
def timeDeriv (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ u s x) t

/-- Definitional unfolding of `PDE.DispersiveStrichartz.timeDeriv`. -/
theorem timeDeriv_def (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by
  rfl

/-- Time derivative of the zero field vanishes identically. -/
@[simp]
theorem timeDeriv_zero (t : ℝ) (x : E) :
    timeDeriv (0 : ℝ → E → ℝ) t x = 0 := by
  simp [timeDeriv_def]

/-- Scalar homogeneity of the first time derivative `∂_t (c • u) = c * ∂_t u`. -/
@[simp]
theorem timeDeriv_const_smul (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv (c • u) t x = c * timeDeriv u t x := by
  simpa only [timeDeriv_def, Pi.smul_apply, smul_eq_mul] using
    deriv_const_mul_field (v := fun s ↦ u s x) c

/-- Negation linearity of the first time derivative `∂_t (-u) = -∂_t u`. -/
@[simp]
theorem timeDeriv_neg (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv (-u) t x = -timeDeriv u t x := by
  rw [timeDeriv_def, timeDeriv_def]
  exact deriv.neg (f := fun s ↦ u s x) (x := t)

/-- Classical second time derivative `∂_t² u(t, x)` of a spacetime scalar field `u : ℝ → E → ℝ`. -/
@[expose]
def timeSecondDeriv (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ timeDeriv u s x) t

/-- Definitional unfolding of `PDE.DispersiveStrichartz.timeSecondDeriv`. -/
theorem timeSecondDeriv_def (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeSecondDeriv u t x = deriv (fun s ↦ timeDeriv u s x) t := by
  rfl

/-- Second time derivative of the zero field vanishes identically. -/
@[simp]
theorem timeSecondDeriv_zero (t : ℝ) (x : E) :
    timeSecondDeriv (0 : ℝ → E → ℝ) t x = 0 := by
  simp [timeSecondDeriv_def]

/-- Scalar homogeneity of the second time derivative `∂_t² (c • u) = c * ∂_t² u`. -/
@[simp]
theorem timeSecondDeriv_const_smul (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeSecondDeriv (c • u) t x = c * timeSecondDeriv u t x := by
  simp only [timeSecondDeriv_def, timeDeriv_const_smul]
  exact deriv_const_mul_field c

/-- Negation linearity of the second time derivative `∂_t² (-u) = -∂_t² u`. -/
@[simp]
theorem timeSecondDeriv_neg (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeSecondDeriv (-u) t x = -timeSecondDeriv u t x := by
  rw [timeSecondDeriv_def, timeSecondDeriv_def]
  simp_rw [timeDeriv_neg]
  exact deriv.neg (f := fun s ↦ timeDeriv u s x) (x := t)

/-- Classical linear d'Alembertian wave operator `□ u(t, x) = ∂_t² u(t, x) - Δ_x u(t, x)`. -/
@[expose]
def waveOperator [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  timeSecondDeriv u t x - Δ (u t) x

/-- Definitional unfolding of `PDE.DispersiveStrichartz.waveOperator`. -/
theorem waveOperator_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveOperator u t x = timeSecondDeriv u t x - Δ (u t) x := by
  rfl

/-- Wave operator applied to the zero field vanishes identically. -/
@[simp]
theorem waveOperator_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (t : ℝ) (x : E) :
    waveOperator (0 : ℝ → E → ℝ) t x = 0 := by
  simp [waveOperator_def, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (E := E)]

/-- Negation linearity of the linear wave operator `□ (-u) = -□ u`. -/
@[simp]
theorem waveOperator_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveOperator (-u) t x = -waveOperator u t x := by
  simp only [waveOperator_def, timeSecondDeriv_neg, Pi.neg_apply, laplacian_neg]
  ring

/-- Scalar homogeneity of the linear wave operator `□ (c • u) = c * □ u` for spatially `C²`
fields. -/
theorem waveOperator_const_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hu : ContDiffAt ℝ 2 (u t) x) :
    waveOperator (c • u) t x = c * waveOperator u t x := by
  rw [waveOperator_def, waveOperator_def, timeSecondDeriv_const_smul]
  change c * timeSecondDeriv u t x - Δ (c • u t) x = c * (timeSecondDeriv u t x - Δ (u t) x)
  rw [laplacian_smul c hu, smul_eq_mul]
  ring

/-- Classical local wave energy density `(1 / 2) * ((∂_t u(t, x))^2 + ‖∇_x u(t, x)‖^2)`. -/
@[expose]
def waveEnergyDensity [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ((timeDeriv u t x) ^ 2 + ‖∇ (u t) x‖ ^ 2)

/-- Definitional unfolding of `PDE.DispersiveStrichartz.waveEnergyDensity`. -/
theorem waveEnergyDensity_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveEnergyDensity u t x = (1 / 2 : ℝ) * ((timeDeriv u t x) ^ 2 + ‖∇ (u t) x‖ ^ 2) := by
  rfl

/-- Pointwise nonnegativity of the local wave energy density `0 ≤ e(u)(t, x)`. -/
theorem waveEnergyDensity_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 ≤ waveEnergyDensity u t x := by
  rw [waveEnergyDensity_def]
  positivity

/-- Local wave energy density of the zero field vanishes identically. -/
@[simp]
theorem waveEnergyDensity_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (t : ℝ) (x : E) :
    waveEnergyDensity (0 : ℝ → E → ℝ) t x = 0 := by
  simp [waveEnergyDensity_def]

/-- Quadratic scaling of the local wave energy density `e(c • u) = c^2 * e(u)`. -/
@[simp]
theorem waveEnergyDensity_const_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveEnergyDensity (c • u) t x = c ^ 2 * waveEnergyDensity u t x := by
  rw [waveEnergyDensity_def, waveEnergyDensity_def, timeDeriv_const_smul]
  have hgrad : ∇ ((c • u) t) x = c • ∇ (u t) x := by
    simpa only [Pi.smul_apply, starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := u t) (x := x) c
  rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs c]
  ring

/-- Negation invariance of the local wave energy density `e(-u) = e(u)`. -/
@[simp]
theorem waveEnergyDensity_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveEnergyDensity (-u) t x = waveEnergyDensity u t x := by
  simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using
    waveEnergyDensity_const_smul (-1 : ℝ) u t x

/-- Total spatial wave energy `E(t) = ∫ x, waveEnergyDensity u t x ∂μ`. -/
@[expose]
def waveEnergy [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (t : ℝ) : ℝ :=
  ∫ x, waveEnergyDensity u t x ∂μ

/-- Definitional unfolding of `PDE.DispersiveStrichartz.waveEnergy`. -/
theorem waveEnergy_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (t : ℝ) :
    waveEnergy μ u t = ∫ x, waveEnergyDensity u t x ∂μ := by
  rfl

/-- Nonnegativity of the total spatial wave energy `0 ≤ E(t)`. -/
theorem waveEnergy_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (t : ℝ) :
    0 ≤ waveEnergy μ u t :=
  integral_nonneg (waveEnergyDensity_nonneg u t)

/-- Total spatial wave energy of the zero field vanishes identically. -/
@[simp]
theorem waveEnergy_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (t : ℝ) :
    waveEnergy μ (0 : ℝ → E → ℝ) t = 0 := by
  simp [waveEnergy_def]

/-- Quadratic scaling of the total spatial wave energy `E(c • u)(t) = c^2 * E(u)(t)`. -/
@[simp]
theorem waveEnergy_const_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) :
    waveEnergy μ (c • u) t = c ^ 2 * waveEnergy μ u t := by
  simp only [waveEnergy_def, waveEnergyDensity_const_smul, integral_const_mul]

/-- Negation invariance of the total spatial wave energy `E(-u)(t) = E(u)(t)`. -/
@[simp]
theorem waveEnergy_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (t : ℝ) :
    waveEnergy μ (-u) t = waveEnergy μ u t := by
  simp only [waveEnergy_def, waveEnergyDensity_neg]

/-- Local spatial wave energy on `Metric.ball x₀ r` at time `t`. -/
def waveBallEnergy [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (x₀ : E) (r t : ℝ) : ℝ :=
  ∫ x in Metric.ball x₀ r, waveEnergyDensity u t x ∂μ

/-- Definitional unfolding of `PDE.DispersiveStrichartz.waveBallEnergy`. -/
theorem waveBallEnergy_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (x₀ : E) (r t : ℝ) :
    waveBallEnergy μ u x₀ r t = ∫ x in Metric.ball x₀ r, waveEnergyDensity u t x ∂μ := by
  rfl

/-- Nonnegativity of the local spatial ball wave energy `0 ≤ E(B(x₀, r); t)`. -/
theorem waveBallEnergy_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ)
    (x₀ : E) (r t : ℝ) :
    0 ≤ waveBallEnergy μ u x₀ r t :=
  setIntegral_nonneg measurableSet_ball fun x _ ↦ waveEnergyDensity_nonneg u t x

/-- Local spatial ball wave energy of the zero field vanishes identically. -/
@[simp]
theorem waveBallEnergy_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (x₀ : E) (r t : ℝ) :
    waveBallEnergy μ (0 : ℝ → E → ℝ) x₀ r t = 0 := by
  simp [waveBallEnergy_def]

/-- Quadratic scaling of the local spatial ball wave energy
`E(B(x₀, r); c • u, t) = c^2 * E(B(x₀, r); u, t)`. -/
@[simp]
theorem waveBallEnergy_const_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (c : ℝ) (u : ℝ → E → ℝ) (x₀ : E) (r t : ℝ) :
    waveBallEnergy μ (c • u) x₀ r t = c ^ 2 * waveBallEnergy μ u x₀ r t := by
  simp only [waveBallEnergy_def, waveEnergyDensity_const_smul, integral_const_mul]

/-- Negation invariance of the local spatial ball wave energy
`E(B(x₀, r); -u, t) = E(B(x₀, r); u, t)`. -/
@[simp]
theorem waveBallEnergy_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (x₀ : E) (r t : ℝ) :
    waveBallEnergy μ (-u) x₀ r t = waveBallEnergy μ u x₀ r t := by
  simp only [waveBallEnergy_def, waveEnergyDensity_neg]

/-- Local ball wave energy vanishes whenever the radius is nonpositive (`r ≤ 0`). -/
@[simp]
theorem waveBallEnergy_nonpos_radius [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (x₀ : E)
    {r : ℝ} (hr : r ≤ 0) (t : ℝ) :
    waveBallEnergy μ u x₀ r t = 0 := by
  rw [waveBallEnergy_def, Metric.ball_eq_empty.mpr hr, setIntegral_empty]

/-- Radius monotonicity of local ball wave energy under an integrability hypothesis on the larger
ball. -/
theorem waveBallEnergy_mono_radius_of_integrableOn [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (u : ℝ → E → ℝ) (x₀ : E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (t : ℝ)
    (hint : IntegrableOn (waveEnergyDensity u t) (Metric.ball x₀ r₂) μ) :
    waveBallEnergy μ u x₀ r₁ t ≤ waveBallEnergy μ u x₀ r₂ t :=
  setIntegral_mono_set hint (Eventually.of_forall fun x ↦ waveEnergyDensity_nonneg u t x)
    (Eventually.of_forall fun _ h ↦ Metric.ball_subset_ball hr h)

/-- Local ball wave energy is bounded above by the total spatial wave energy when the energy density
is globally integrable. -/
theorem waveBallEnergy_le_waveEnergy_of_integrable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ) (x₀ : E) (r t : ℝ)
    (hint : Integrable (waveEnergyDensity u t) μ) :
    waveBallEnergy μ u x₀ r t ≤ waveEnergy μ u t :=
  setIntegral_le_integral hint (Eventually.of_forall fun x ↦ waveEnergyDensity_nonneg u t x)

end EnergyDefinitions

/-! ### 2. Spacetime Regularity, Energy Conservation, and Inhomogeneous Energy Inequality -/

section EnergyConservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def restrictSpatialCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ F)

@[simp]
private lemma restrictSpatialCLM_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F →L[ℝ] ℝ) :
    restrictSpatialCLM F L = L.comp (ContinuousLinearMap.inr ℝ ℝ F) := rfl

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_pair_left (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_pair_right (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_timeDeriv {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ u s x) (timeDeriv u t x) t := by
  have hd : HasDerivAt (Function.uncurry u ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_left t x)
  have hd' : HasDerivAt (fun s ↦ u s x)
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := hd
  rw [timeDeriv_def, hd'.deriv]
  exact hd'

omit [FiniteDimensional ℝ E] in
private lemma timeDeriv_eq_fderiv_uncurry {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  have hd : HasDerivAt (Function.uncurry u ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_left t x)
  exact (hasDerivAt_timeDeriv hu t x).unique hd

omit [FiniteDimensional ℝ E] in
private lemma contDiff_timeDeriv {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeDeriv u)) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : Function.uncurry (timeDeriv u) =
      fun p : ℝ × E ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    ext ⟨t, x⟩
    exact timeDeriv_eq_fderiv_uncurry (hu.of_le hm1) t x
  rw [heq]
  exact (hu.fderiv_right hn).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_timeSecondDeriv {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ timeDeriv u s x) (timeSecondDeriv u t x) t :=
  hasDerivAt_timeDeriv (contDiff_timeDeriv (n := 1) hu (by norm_num)) t x

omit [FiniteDimensional ℝ E] in
private lemma contDiff_timeSecondDeriv {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 2 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeSecondDeriv u)) :=
  contDiff_timeDeriv (contDiff_timeDeriv (n := n + 1) hu
    (by convert hn using 1; norm_num [add_assoc])) (by simp)

omit [FiniteDimensional ℝ E] in
private lemma contDiff_spatial_slice {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_spatial_slice {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    fderiv ℝ (u t) x = restrictSpatialCLM E (fderiv ℝ (Function.uncurry u) (t, x)) := by
  rw [restrictSpatialCLM_apply]
  exact ((hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_pair_right t x)).fderiv

private lemma contDiff_spatialGradient {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × E ↦ ∇ (u p.1) p.2) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : (fun p : ℝ × E ↦ ∇ (u p.1) p.2) =
      fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm
        (restrictSpatialCLM E (fderiv ℝ (Function.uncurry u) p)) := by
    ext ⟨t, x⟩
    rw [gradient, fderiv_spatial_slice (hu.of_le hm1) t x]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((restrictSpatialCLM E).contDiff.comp (hu.fderiv_right hn))

private lemma hasDerivAt_spatialGradient {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (timeDeriv u t) x) t := by
  let U := Function.uncurry u
  have hu1 : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (m := 1) (by norm_num)
  have hDf : HasDerivAt (fderiv ℝ U ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) t :=
    (hu1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_left t x)
  let Φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E := Φ.comp (restrictSpatialCLM E)
  have hG : HasDerivAt (fun s ↦ ∇ (u s) x) (L (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0))) t := by
    have heq : (fun s ↦ ∇ (u s) x) = fun s ↦ L (fderiv ℝ U (s, x)) := by
      ext s
      have hs := fderiv_spatial_slice (hu.of_le (m := 1) (by norm_num)) s x
      dsimp only [L, Φ, U]
      rw [gradient, ContinuousLinearMap.coe_comp, Function.comp_apply, hs]; rfl
    rw [heq]
    exact L.hasFDerivAt.comp_hasDerivAt t hDf
  have hcomm : restrictSpatialCLM E (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) =
      fderiv ℝ (timeDeriv u t) x := by
    ext v
    have hdt : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
      contDiff_timeDeriv (n := 1) hu (by norm_num)
    have heq_dt : Function.uncurry (timeDeriv u) = fun q : ℝ × E ↦ fderiv ℝ U q (1, 0) := by
      ext ⟨s, y⟩
      exact timeDeriv_eq_fderiv_uncurry (hu.of_le (m := 1) (by norm_num)) s y
    rw [fderiv_spatial_slice hdt t x, restrictSpatialCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, heq_dt]
    change (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) (0, v) =
      (fderiv ℝ (fun q : ℝ × E ↦ fderiv ℝ U q (1, 0)) (t, x)) (0, v)
    rw [TauCeti.fderiv_clm_apply_const_apply (hu1.differentiable one_ne_zero (t, x)) (1, 0) (0, v)]
    exact (hu.contDiffAt (x := (t, x)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)
  have hLeq : L (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) = ∇ (timeDeriv u t) x := by
    simp [L, Φ, hcomm, gradient]
  rwa [hLeq] at hG

private lemma continuous_waveEnergyDensity {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveEnergyDensity u p.1 p.2) := by
  simp only [waveEnergyDensity_def]
  exact continuous_const.mul
    (((contDiff_timeDeriv (n := 1) hu (by norm_num)).continuous.pow 2).add
      ((contDiff_spatialGradient (n := 1) hu (by norm_num)).continuous.norm.pow 2))

private lemma continuous_waveOperator {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveOperator u p.1 p.2) := by
  have hdtt := (contDiff_timeSecondDeriv (n := 1) hu (by norm_num)).continuous
  have hgrad1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) =
        fun p : ℝ × E ↦ restrictSpatialCLM E (fderiv ℝ (Function.uncurry u) p) := by
      funext ⟨t, x⟩; exact fderiv_spatial_slice (hu.of_le (m := 1) (by norm_num)) t x
    rw [heq]; exact (restrictSpatialCLM E).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
  let b := stdOrthonormalBasis ℝ E
  have hΔ : Continuous (fun p : ℝ × E ↦ Δ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E ↦ Δ (u p.1) p.2) =
        fun p : ℝ × E ↦ ∑ i, fderiv ℝ (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2 (b i)) p (0, b i) := by
      ext ⟨t, x⟩
      have hut := contDiff_spatial_slice (hu.of_le (m := 2) (by norm_num)) t
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hut.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := hgrad1.clm_apply (contDiff_const (c := b i))
      have hd := (h1.differentiable one_ne_zero (t,
        x)).hasFDerivAt.comp x (hasFDerivAt_pair_right t x)
      have hfd := hd.fderiv
      have h2 : fderiv ℝ (fun y : E ↦ fderiv ℝ (u t) y (b i)) x =
          fderiv ℝ ((fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2 (b i)) ∘ fun y : E ↦ (t, y)) x := rfl
      rw [h2, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦
      ((hgrad1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [waveOperator_def]; exact hdtt.sub hΔ

private lemma hasDerivAt_waveEnergyDensity {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ waveEnergyDensity u s x)
      (timeDeriv u t x * timeSecondDeriv u t x +
        ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) t := by
  have h1 := (hasDerivAt_timeSecondDeriv hu t x).pow 2
  have h2 := (hasDerivAt_spatialGradient hu t x).inner ℝ (hasDerivAt_spatialGradient hu t x)
  refine ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.pow_apply]
    rw [waveEnergyDensity_def, real_inner_self_eq_norm_sq]
  · rw [real_inner_comm (∇ (timeDeriv u t) x) (∇ (u t) x)]; ring

omit [FiniteDimensional ℝ E] in
private lemma timeDeriv_eq_zero_of_Ioo {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    {s : ℝ} (hs : s ∈ Set.Icc a b) {x : E} (hx : x ∉ K) :
    timeDeriv u s x = 0 := by
  have hcont : Continuous (fun r ↦ timeDeriv u r x) :=
    (contDiff_timeDeriv (n := 0) hu (by norm_num)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hIoo : ∀ r ∈ Set.Ioo a b, timeDeriv u r x = 0 := fun r hr ↦ by
    have hev : (fun q ↦ u q x) =ᶠ[𝓝 r] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp q (Ioo_subset_Icc_self hq) h)
    simp [timeDeriv_def, hev.deriv_eq]
  rw [← closure_Ioo hab.ne] at hs
  exact closure_minimal (fun r hr ↦ hIoo r hr) (isClosed_eq hcont continuous_const) hs

omit [FiniteDimensional ℝ E] in
private lemma timeSecondDeriv_eq_zero_of_Ioo {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    {s : ℝ} (hs : s ∈ Set.Icc a b) {x : E} (hx : x ∉ K) :
    timeSecondDeriv u s x = 0 := by
  have hcont : Continuous (fun r ↦ timeSecondDeriv u r x) :=
    (contDiff_timeSecondDeriv (n := 0) hu (by norm_num)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hIoo : ∀ r ∈ Set.Ioo a b, timeSecondDeriv u r x = 0 := fun r hr ↦ by
    have hev : (fun q ↦ timeDeriv u q x) =ᶠ[𝓝 r] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
      exact timeDeriv_eq_zero_of_Ioo (hu.of_le (m := 1) (by norm_num)) hab hsupp
        (Ioo_subset_Icc_self hq) hx
    simp [timeSecondDeriv_def, hev.deriv_eq]
  rw [← closure_Ioo hab.ne] at hs
  exact closure_minimal (fun r hr ↦ hIoo r hr) (isClosed_eq hcont continuous_const) hs

private lemma wave_vanish_outside_compact {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {a b : ℝ} (hab : a < b)
    {K : Set E} (hsupp : ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K)
    {s : ℝ} (hs : s ∈ Set.Icc a b) {x : E} (hx : x ∉ K) :
    u s x = 0 ∧ timeDeriv u s x = 0 ∧ timeSecondDeriv u s x = 0 ∧
      ∇ (u s) x = 0 ∧ Δ (u s) x = 0 ∧ waveOperator u s x = 0 := by
  have hu_x : u s x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)
  have hdt := timeDeriv_eq_zero_of_Ioo (hu.of_le (m := 1) (by norm_num)) hab hsupp hs hx
  have hdtt := timeSecondDeriv_eq_zero_of_Ioo (hu.of_le (m := 2) (by norm_num)) hab hsupp hs hx
  have hgrad : ∇ (u s) x = 0 := TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)
  have hΔ : Δ (u s) x = 0 := image_eq_zero_of_notMem_tsupport
    fun h ↦ hx (hsupp s hs (TauCeti.tsupport_laplacian_subset _ h))
  exact ⟨hu_x, hdt, hdtt, hgrad, hΔ, by simp [waveOperator_def, hdtt, hΔ]⟩

private lemma exists_bound_on_compact_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {K : Set Y} (hS : IsCompact S) (hS_ne : S.Nonempty) (hK : IsCompact K)
    {f : X → Y → ℝ} (hf : ContinuousOn (fun p : X × Y ↦ f p.1 p.2) (S ×ˢ K)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ S, ∀ x ∈ K, ‖f s x‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, le_rfl, fun _ _ _ hx ↦ hx.elim⟩
  · obtain ⟨p, _, hp⟩ :=
      (hS.prod hK).exists_isMaxOn ⟨(hS_ne.some, hK_ne.some), hS_ne.some_mem, hK_ne.some_mem⟩ hf.norm
    exact ⟨max 0 ‖f p.1 p.2‖, le_max_left _ _, fun s hs x hx ↦
      (hp (⟨hs, hx⟩ : (s, x) ∈ S ×ˢ K)).trans (le_max_right _ _)⟩

private lemma continuous_slice_of_continuousOn_prod
    {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S : Set X} {K U : Set Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {H : X → Y → ℝ} (hH_cont : ContinuousOn (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U))
    {s : X} (hs : s ∈ S) (hH_van : ∀ x ∉ K, H s x = 0) :
    Continuous (H s) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ K
  · have hc1 : ContinuousWithinAt (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U) (s, x) :=
      hH_cont (s, x) ⟨hs, hKU hx⟩
    have hc2 : ContinuousWithinAt (fun y : Y ↦ (s, y)) U x :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    have hc3 : ContinuousWithinAt (fun y : Y ↦ H s y) U x :=
      hc1.comp hc2 fun y hy ↦ ⟨hs, hy⟩
    exact hc3.continuousAt (hU.mem_nhds (hKU hx))
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (hH_van y hy).symm)

private lemma integrable_slice_of_continuousOn_prod
    {X : Type*} [TopologicalSpace X] {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} {K U : Set Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (H : X → Y → ℝ) (hH_cont : ContinuousOn (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U))
    {s : X} (hs : s ∈ S) (hH_van : ∀ x ∉ K, H s x = 0) :
    Integrable (H s) μ :=
  (continuous_slice_of_continuousOn_prod hK hU hKU hH_cont hs
    hH_van).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxn ↦ hx (hH_van x hxn))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuousOn_integral_of_continuousOn_of_support_subset
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {a b : ℝ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {G : ℝ → E → ℝ} (hG_cont : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U))
    (hG_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, G s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, G s x ∂μ) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨B, _, hB⟩ := exists_bound_on_compact_prod isCompact_Icc ⟨a, left_mem_Icc.mpr hab⟩ hK
      (hG_cont.mono (prod_mono_right hKU))
    let bound : E → ℝ := K.indicator fun _ ↦ B
    have hbound_int : Integrable bound μ :=
      (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
    refine continuousOn_of_dominated (bound := bound)
      (fun s hs ↦ (continuous_slice_of_continuousOn_prod hK hU hKU hG_cont hs
        (hG_supp s hs)).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦ ?_) hbound_int (Eventually.of_forall fun x s hs ↦ ?_)
    · by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]; exact hB s hs x hx
      · simp only [bound, indicator_of_notMem hx, hG_supp s hs x hx, norm_zero, le_refl]
    · by_cases hx : x ∈ K
      · have hc1 : ContinuousWithinAt (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U) (s, x) :=
          hG_cont (s, x) ⟨hs, hKU hx⟩
        have hc2 : ContinuousWithinAt (fun r : ℝ ↦ (r, x)) (Set.Icc a b) s :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        have hc3 : ContinuousWithinAt (fun r : ℝ ↦ G r x) (Set.Icc a b) s :=
          ContinuousWithinAt.comp (g := fun p : ℝ × E ↦ G p.1 p.2) (f := fun r : ℝ ↦ (r, x))
            hc1 hc2 fun r hr ↦ ⟨hr, hKU hx⟩
        exact hc3
      · exact continuousWithinAt_const.congr (fun r hr ↦ hG_supp r hr x hx) (hG_supp s hs x hx)
  · rw [Set.Icc_eq_empty hab]; exact continuousOn_empty _

/-- Radius monotonicity of local ball wave energy for `C²` spacetime fields under an additive
Haar measure. -/
theorem waveBallEnergy_mono_radius [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x₀ : E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (t : ℝ) :
    waveBallEnergy μ u x₀ r₁ t ≤ waveBallEnergy μ u x₀ r₂ t := by
  refine waveBallEnergy_mono_radius_of_integrableOn μ u x₀ hr t ?_
  have hcont : Continuous (waveEnergyDensity u t) :=
    (continuous_waveEnergyDensity hu).comp (continuous_const.prodMk continuous_id)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r₂)).mono_set
    ball_subset_closedBall

/-- **Time derivative of total wave energy**: if `u : ℝ → E → ℝ` is `C³` and has uniform compact
spatial support on a neighborhood of `t`, then `s ↦ waveEnergy μ u s` is differentiable at `t`
with derivative `∫ x, timeDeriv u t x * waveOperator u t x ∂μ`. -/
theorem hasDerivAt_waveEnergy [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {t : ℝ}
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∃ s₀ ∈ 𝓝 t, ∀ s ∈ s₀, tsupport (u s) ⊆ K) :
    HasDerivAt (waveEnergy μ u) (∫ x, timeDeriv u t x * waveOperator u t x ∂μ) t := by
  obtain ⟨K, hK, s₀, hs₀, hu_supp⟩ := hsupp
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hs₀
  let η : ℝ := ε / 2
  have hη_pos : 0 < η := half_pos hε_pos
  have hη_lt : η < ε := half_lt_self hε_pos
  have hI_sub : Metric.closedBall t η ⊆ s₀ := (Metric.closedBall_subset_ball hη_lt).trans hε
  let F : ℝ → E → ℝ := fun s x ↦ waveEnergyDensity u s x
  let F' : ℝ → E → ℝ := fun s x ↦
    timeDeriv u s x * timeSecondDeriv u s x + ⟪∇ (u s) x, ∇ (timeDeriv u s) x⟫_ℝ
  have hF_cont : Continuous (fun p : ℝ × E ↦ F p.1 p.2) :=
    continuous_waveEnergyDensity (hu.of_le (m := 2) (by norm_num))
  have hdt2 := contDiff_timeDeriv (n := 2) hu (by norm_num)
  have hF'_cont : Continuous (fun p : ℝ × E ↦ F' p.1 p.2) :=
    (hdt2.continuous.mul (contDiff_timeSecondDeriv (n := 1) hu (by norm_num)).continuous).add
      ((contDiff_spatialGradient (n := 2) hu (by norm_num)).continuous.inner
        (contDiff_spatialGradient (n := 1) hdt2 (by norm_num)).continuous)
  have hvanish : ∀ s ∈ Metric.closedBall t η, ∀ x ∉ K, F s x = 0 ∧ F' s x = 0 := by
    intro s hs x hx
    have hs_mem : s ∈ Metric.ball t ε := Metric.closedBall_subset_ball hη_lt hs
    have hu_ev : (fun q ↦ u q x) =ᶠ[𝓝 s] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs_mem] with q hq
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hu_supp q (hε hq) h)
    have hdt_ev : (fun q ↦ timeDeriv u q x) =ᶠ[𝓝 s] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs_mem] with q hq
      have hu_evq : (fun r ↦ u r x) =ᶠ[𝓝 q] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq] with r hr
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hu_supp r (hε hr) h)
      simp [timeDeriv_def, hu_evq.deriv_eq]
    have hgu_s : ∇ (u s) x = 0 :=
      TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hu_supp s (hI_sub hs) h)
    simp [F, F', waveEnergyDensity_def, timeDeriv_def, timeSecondDeriv_def,
      hu_ev.deriv_eq, hgu_s]
  obtain ⟨B, _, hB⟩ := exists_bound_on_compact_prod (isCompact_closedBall t η)
    ⟨t, Metric.mem_closedBall_self hη_pos.le⟩ hK hF'_cont.continuousOn
  let bound : E → ℝ := K.indicator fun _ ↦ B
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  have hF_supp : HasCompactSupport (F t) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxn ↦ hx (hvanish t (Metric.mem_closedBall_self hη_pos.le) x hxn).1
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.closedBall_mem_nhds t hη_pos)
    (Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hF_supp)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ by
      by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]; exact hB s hs x hx
      · simp only [bound, indicator_of_notMem hx, (hvanish s hs x hx).2, norm_zero, le_refl])
    hbound_int
    (Eventually.of_forall fun x s _ ↦
      hasDerivAt_waveEnergyDensity (hu.of_le (m := 2) (by norm_num)) s x)).2
  have hdt_supp : HasCompactSupport (timeDeriv u t) := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxn ↦ hx ?_
    have hev : (fun q ↦ u q x) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with q hq
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hxn (hu_supp q (hε hq) h)
    simp [timeDeriv_def, hev.deriv_eq]
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
    (contDiff_spatial_slice (hu.of_le (m := 2) (by norm_num)) t)
    (contDiff_spatial_slice (hdt2.of_le (m := 1) (by norm_num)) t) hdt_supp
  have hint1 : Integrable (fun x ↦ timeDeriv u t x * timeSecondDeriv u t x) μ :=
    ((hdt2.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((contDiff_timeSecondDeriv (n := 1) hu (by norm_num)).continuous.comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hdt_supp.mul_right
  have hint2 : Integrable (fun x ↦ ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) μ :=
    (((contDiff_spatialGradient (n := 2) hu (by norm_num)).continuous.comp
      (continuous_const.prodMk continuous_id)).inner
      ((contDiff_spatialGradient (n := 1) hdt2 (by norm_num)).continuous.comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hdt_supp fun x hx ↦
        by_contra fun hxn ↦ hx (by
          simp only [TauCeti.gradient_of_notMem_tsupport hxn, inner_zero_right]))
  have hint3 : Integrable (fun x ↦ timeDeriv u t x * Δ (u t) x) μ :=
    ((hdt2.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (contDiff_spatial_slice (hu.of_le (m := 2) (by norm_num))
        t).continuous_laplacian).integrable_of_hasCompactSupport hdt_supp.mul_right
  have hderiv_eq : ∫ x, F' t x ∂μ = ∫ x, timeDeriv u t x * waveOperator u t x ∂μ := by
    have hsub : ∫ x, timeDeriv u t x * waveOperator u t x ∂μ =
        (∫ x, timeDeriv u t x * timeSecondDeriv u t x ∂μ) -
          ∫ x, timeDeriv u t x * Δ (u t) x ∂μ := by
      rw [← integral_sub hint1 hint3]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [waveOperator_def]; ring
    have hadd : ∫ x, F' t x ∂μ =
        (∫ x, timeDeriv u t x * timeSecondDeriv u t x ∂μ) +
          ∫ x, ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ ∂μ := by
      dsimp only [F']
      exact integral_add hint1 hint2
    linarith [hibp]
  have hfun_eq : (fun s ↦ ∫ x, F s x ∂μ) = waveEnergy μ u := by
    ext s
    rfl
  rwa [hderiv_eq, hfun_eq] at hparam

/-- **Exact energy conservation** for classical `C³` solutions of the homogeneous wave equation
`□ u = 0` with uniform compact spatial support on `[t₀, t₁]`. -/
theorem waveEnergy_conservation_identity [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {t₀ t₁ : ℝ}
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ s ∈ Set.uIcc t₀ t₁, tsupport (u s) ⊆ K)
    (hwave : ∀ s ∈ Set.uIcc t₀ t₁, ∀ x : E, waveOperator u s x = 0) :
    waveEnergy μ u t₁ = waveEnergy μ u t₀ := by
  suffices h : ∀ a b : ℝ, a ≤ b →
      (∃ K : Set E, IsCompact K ∧ ∀ s ∈ Set.Icc a b, tsupport (u s) ⊆ K) →
      (∀ s ∈ Set.Icc a b, ∀ x : E, waveOperator u s x = 0) →
      waveEnergy μ u b = waveEnergy μ u a by
    rcases le_total t₀ t₁ with hle | hle
    · rw [Set.uIcc_of_le hle] at hsupp hwave; exact h t₀ t₁ hle hsupp hwave
    · rw [Set.uIcc_of_ge hle] at hsupp hwave; exact (h t₁ t₀ hle hsupp hwave).symm
  intro a b hab ⟨K, hK, hu_supp⟩ hw
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  have hcont : ContinuousOn (waveEnergy μ u) (Set.Icc a b) :=
    continuousOn_integral_of_continuousOn_of_support_subset hK isOpen_univ (subset_univ K)
      (continuous_waveEnergyDensity (hu.of_le (m := 2) (by norm_num))).continuousOn
      fun s hs x hx ↦ by
        have hv := wave_vanish_outside_compact hu hlt hu_supp hs hx
        simp [waveEnergyDensity_def, hv.2.1, hv.2.2.2.1]
  have hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt (waveEnergy μ u) 0 s := fun s hs ↦ by
    have hd := hasDerivAt_waveEnergy (μ := μ) hu
      ⟨K, hK, Set.Ioo a b, isOpen_Ioo.mem_nhds hs, fun r hr ↦ hu_supp r (Ioo_subset_Icc_self hr)⟩
    have hzero : ∫ x, timeDeriv u s x * waveOperator u s x ∂μ = 0 := by
      simp [hw s (Ioo_subset_Icc_self hs)]
    rwa [hzero] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (continuousOn_const.intervalIntegrable_of_Icc hab)
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Sharp inhomogeneous wave energy inequality**: for `0 ≤ T` and `□ u = F` on `[0, T]`,
`√(E(T)) ≤ √(E(0)) + (1 / √2) ∫₀ᵀ ‖F(s)‖_{L²(μ)} ds`. -/
theorem waveEnergy_inhomogeneous_inequality [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {T : ℝ} (hT : 0 ≤ T)
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ s ∈ Set.Icc 0 T, tsupport (u s) ⊆ K)
    {F : ℝ → E → ℝ} (hwave : ∀ s ∈ Set.Icc 0 T, ∀ x : E, waveOperator u s x = F s x) :
    Real.sqrt (waveEnergy μ u T) ≤
      Real.sqrt (waveEnergy μ u 0) +
        (1 / Real.sqrt 2) * ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (F s x) ^ 2 ∂μ) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  obtain ⟨K, hK, hu_supp⟩ := hsupp
  have hE_cont : ContinuousOn (waveEnergy μ u) (Set.Icc 0 T) :=
    continuousOn_integral_of_continuousOn_of_support_subset hK isOpen_univ (subset_univ K)
      (continuous_waveEnergyDensity (hu.of_le (m := 2) (by norm_num))).continuousOn
      fun s hs x hx ↦ by
        have hv := wave_vanish_outside_compact hu hT_pos hu_supp hs hx
        simp [waveEnergyDensity_def, hv.2.1, hv.2.2.2.1]
  have hFsq_cont : ContinuousOn (fun s ↦ ∫ x, (waveOperator u s x) ^ 2 ∂μ) (Set.Icc 0 T) :=
    continuousOn_integral_of_continuousOn_of_support_subset hK isOpen_univ (subset_univ K)
      ((continuous_waveOperator hu).pow 2).continuousOn fun s hs x hx ↦ by
        simp [(wave_vanish_outside_compact hu hT_pos hu_supp hs hx).2.2.2.2.2]
  have h_eps : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (waveEnergy μ u T + ε) - Real.sqrt (waveEnergy μ u 0 + ε) ≤
        (1 / Real.sqrt 2) * ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ +
          ε) := by
    intro ε hε
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (waveEnergy μ u s + ε)
    let g' : ℝ → ℝ := fun s ↦
      (∫ x, timeDeriv u s x * waveOperator u s x ∂μ) / (2 * Real.sqrt (waveEnergy μ u s + ε))
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := (hE_cont.add continuousOn_const).sqrt
    have hg_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hEs := hasDerivAt_waveEnergy (μ := μ) hu
        ⟨K, hK, Set.Ioo 0 T, isOpen_Ioo.mem_nhds hs, fun r hr ↦ hu_supp r (Ioo_subset_Icc_self hr)⟩
      have hpos : waveEnergy μ u s + ε ≠ 0 := by linarith [waveEnergy_nonneg μ u s]
      refine ((Real.hasDerivAt_sqrt hpos).comp s (hEs.add_const ε)).congr_deriv ?_
      dsimp only [g']; ring
    have hnum_cont : ContinuousOn (fun s ↦ ∫ x, timeDeriv u s x * waveOperator u s x ∂μ)
        (Set.Icc 0 T) :=
      continuousOn_integral_of_continuousOn_of_support_subset hK isOpen_univ (subset_univ K)
        (((contDiff_timeDeriv (n := 2) hu (by norm_num)).continuous.mul
          (continuous_waveOperator hu)).continuousOn) fun s hs x hx ↦ by
            simp [(wave_vanish_outside_compact hu hT_pos hu_supp hs hx).2.2.2.2.2]
    have hg'_cont : ContinuousOn g' (Set.Ioo 0 T) :=
      (hnum_cont.mono Ioo_subset_Icc_self).div
        (continuousOn_const.mul ((hE_cont.mono Ioo_subset_Icc_self).add continuousOn_const).sqrt)
        fun s _ ↦ by
          have : 0 < Real.sqrt (waveEnergy μ u s + ε) :=
            Real.sqrt_pos.mpr (by linarith [waveEnergy_nonneg μ u s])
          positivity
    have hg'_le : ∀ s ∈ Set.Icc 0 T,
        g' s ≤ (1 / Real.sqrt 2) * Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + ε) := by
      intro s hs
      let M : ℝ := Real.sqrt (2 * (waveEnergy μ u s + ε))
      let N : ℝ := Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + ε)
      have hM_pos : 0 < M := Real.sqrt_pos.mpr (by linarith [waveEnergy_nonneg μ u s])
      have hN_pos : 0 < N := Real.sqrt_pos.mpr (by
        linarith [integral_nonneg (μ := μ) fun x ↦ sq_nonneg (waveOperator u s x)])
      have hM_sq : M ^ 2 = 2 * (waveEnergy μ u s + ε) :=
        Real.sq_sqrt (by linarith [waveEnergy_nonneg μ u s])
      have hN_sq : N ^ 2 = ∫ x, (waveOperator u s x) ^ 2 ∂μ + ε :=
        Real.sq_sqrt (by linarith [integral_nonneg (μ := μ) fun x ↦ sq_nonneg (waveOperator u s x)])
      have hint_dt2 := integrable_slice_of_continuousOn_prod (μ := μ) hK isOpen_univ (subset_univ K)
        (fun r x ↦ (timeDeriv u r x) ^ 2)
        ((contDiff_timeDeriv (n := 2) hu (by norm_num)).continuous.pow 2).continuousOn hs
        fun x hx ↦ by
          rw [(wave_vanish_outside_compact hu hT_pos hu_supp hs hx).2.1, sq, mul_zero]
      have hint_grad2 := integrable_slice_of_continuousOn_prod (μ :=
        μ) hK isOpen_univ (subset_univ K)
        (fun r x ↦ ‖∇ (u r) x‖ ^ 2)
        ((contDiff_spatialGradient (n := 2) hu (by norm_num)).continuous.norm.pow 2).continuousOn hs
        fun x hx ↦ by
          rw [(wave_vanish_outside_compact hu hT_pos hu_supp hs hx).2.2.2.1, norm_zero, sq,
            mul_zero]
      have hint_W2 := integrable_slice_of_continuousOn_prod (μ := μ) hK isOpen_univ (subset_univ K)
        (fun r x ↦ (waveOperator u r x) ^ 2)
        ((continuous_waveOperator hu).pow 2).continuousOn hs
        fun x hx ↦ by
          rw [(wave_vanish_outside_compact hu hT_pos hu_supp hs hx).2.2.2.2.2, sq, mul_zero]
      have hint_prod := integrable_slice_of_continuousOn_prod (μ :=
        μ) hK isOpen_univ (subset_univ K)
        (fun r x ↦ timeDeriv u r x * waveOperator u r x)
        ((contDiff_timeDeriv (n := 2) hu (by norm_num)).continuous.mul
          (continuous_waveOperator hu)).continuousOn hs
        fun x hx ↦ by
          rw [(wave_vanish_outside_compact hu hT_pos hu_supp hs hx).2.2.2.2.2, mul_zero]
      have himono : ∫ x, (2 : ℝ) * (timeDeriv u s x * waveOperator u s x) ∂μ ≤
          ∫ x, ((N / M) * (timeDeriv u s x) ^ 2 + (M / N) * (waveOperator u s x) ^ 2) ∂μ := by
        refine integral_mono (hint_prod.const_mul 2)
          ((hint_dt2.const_mul (N / M)).add (hint_W2.const_mul (M / N))) fun x ↦ ?_
        have hsq := two_mul_le_add_sq (Real.sqrt (N / M) * timeDeriv u s x)
          (Real.sqrt (M / N) * waveOperator u s x)
        have hNM : Real.sqrt (N / M) * Real.sqrt (M / N) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]; simp [hM_pos.ne', hN_pos.ne']
        have h1 : (Real.sqrt (N / M) * timeDeriv u s x) ^ 2 =
            (N / M) * (timeDeriv u s x) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : (Real.sqrt (M / N) * waveOperator u s x) ^ 2 =
            (M / N) * (waveOperator u s x) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h3 : 2 * (Real.sqrt (N / M) * timeDeriv u s x) *
            (Real.sqrt (M / N) * waveOperator u s x) =
            2 * (timeDeriv u s x * waveOperator u s x) := by
          calc 2 * (Real.sqrt (N / M) * timeDeriv u s x) * (Real.sqrt (M / N) * waveOperator u s x)
              = 2 * (Real.sqrt (N / M) * Real.sqrt (M / N)) *
                  (timeDeriv u s x * waveOperator u s x) := by ring
            _ = 2 * (timeDeriv u s x * waveOperator u s x) := by rw [hNM, mul_one]
        dsimp only [Pi.add_apply]
        linarith
      rw [integral_const_mul, integral_add (hint_dt2.const_mul _) (hint_W2.const_mul _),
        integral_const_mul, integral_const_mul] at himono
      have hdt2_le : ∫ x, (timeDeriv u s x) ^ 2 ∂μ ≤ 2 * waveEnergy μ u s := by
        have heq : 2 * waveEnergy μ u s =
            (∫ x, (timeDeriv u s x) ^ 2 ∂μ) + ∫ x, ‖∇ (u s) x‖ ^ 2 ∂μ := by
          rw [waveEnergy_def, ← integral_add hint_dt2 hint_grad2, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [Pi.add_apply]
          rw [waveEnergyDensity_def]
          ring
        linarith [integral_nonneg (μ := μ) fun x ↦ sq_nonneg ‖∇ (u s) x‖]
      have hcs : ∫ x, timeDeriv u s x * waveOperator u s x ∂μ ≤ M * N := by
        have h1 : (N / M) * (∫ x, (timeDeriv u s x) ^ 2 ∂μ) ≤ (N / M) * M ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hM_sq]) (by positivity)
        have h2 : (M / N) * (∫ x, (waveOperator u s x) ^ 2 ∂μ) ≤ (M / N) * N ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hN_sq]) (by positivity)
        have h3 : (N / M) * M ^ 2 + (M / N) * N ^ 2 = 2 * (M * N) := by
          field_simp [hM_pos.ne', hN_pos.ne']; ring
        linarith
      have hM_eq : M = Real.sqrt 2 * Real.sqrt (waveEnergy μ u s + ε) := by
        dsimp only [M]; rw [Real.sqrt_mul zero_le_two]
      dsimp only [g', N]
      rw [hM_eq] at hcs
      have hden_pos : 0 < 2 * Real.sqrt (waveEnergy μ u s + ε) :=
        mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [waveEnergy_nonneg μ u s]))
      rw [div_le_iff₀ hden_pos]
      calc ∫ x, timeDeriv u s x * waveOperator u s x ∂μ
          ≤ Real.sqrt 2 * Real.sqrt (waveEnergy μ u s + ε) *
              Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + ε) := hcs
        _ = (1 / Real.sqrt 2) * Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + ε) *
              (2 * Real.sqrt (waveEnergy μ u s + ε)) := by
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
            field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]; nlinarith [hsq2]
    obtain ⟨s0, _, hs0⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩ hnum_cont.norm
    let Cnum := max 0 ‖∫ x, timeDeriv u s0 x * waveOperator u s0 x ∂μ‖
    have hg'_int : IntervalIntegrable g' volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le).mpr
        (IntegrableOn.of_bound measure_Ioo_lt_top (hg'_cont.aestronglyMeasurable measurableSet_Ioo)
          (Cnum / (2 * Real.sqrt ε)) (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
            have hden_pos : 0 < 2 * Real.sqrt (waveEnergy μ u s + ε) :=
              mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [waveEnergy_nonneg μ u s]))
            dsimp only [g']
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
            exact div_le_div₀ (by positivity)
              ((hs0 (Ioo_subset_Icc_self hs)).trans (le_max_right _ _))
              (mul_pos two_pos (Real.sqrt_pos.mpr hε))
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [waveEnergy_nonneg μ u s]))
                zero_le_two)))
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_pos.le hg_cont hg_deriv hg'_int
    have hrhs_int : IntervalIntegrable
        (fun s ↦ (1 / Real.sqrt 2) * Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + ε)) volume 0 T :=
      (continuousOn_const.mul (hFsq_cont.add continuousOn_const).sqrt).intervalIntegrable_of_Icc
        hT_pos.le
    have himono : ∫ s in (0 : ℝ)..T, g' s ≤
        ∫ s in (0 : ℝ)..T, (1 / Real.sqrt 2) * Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ +
          ε) := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp hg'_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp hrhs_int)
        measurableSet_Ioc fun s hs ↦ hg'_le s ⟨hs.1.le, hs.2⟩
    rw [intervalIntegral.integral_const_mul] at himono
    linarith
  let u_seq : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hu_tend : Tendsto u_seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h_lhs_tend : Tendsto
      (fun n ↦ Real.sqrt (waveEnergy μ u T + u_seq n) - Real.sqrt (waveEnergy μ u 0 + u_seq n))
      atTop (𝓝 (Real.sqrt (waveEnergy μ u T) - Real.sqrt (waveEnergy μ u 0))) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (waveEnergy μ u T + u_seq n)) atTop
        (𝓝 (Real.sqrt (waveEnergy μ u T))) := by
      simpa only [Function.comp_def, add_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hu_tend)
    have h2 : Tendsto (fun n ↦ Real.sqrt (waveEnergy μ u 0 + u_seq n)) atTop
        (𝓝 (Real.sqrt (waveEnergy μ u 0))) := by
      simpa only [Function.comp_def, add_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hu_tend)
    exact h1.sub h2
  have h_rhs_tend : Tendsto
      (fun n ↦ (1 / Real.sqrt 2) *
        ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + u_seq n))
      atTop
      (𝓝 ((1 / Real.sqrt 2) * ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x,
        (waveOperator u s x) ^ 2 ∂μ))) := by
    refine Tendsto.const_mul (1 / Real.sqrt 2) ?_
    let bound_s : ℝ → ℝ := fun s ↦ Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ + 1)
    have hbound_s_int : IntervalIntegrable bound_s volume 0 T :=
      (hFsq_cont.add continuousOn_const).sqrt.intervalIntegrable_of_Icc hT_pos.le
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound_s
      (Eventually.of_forall fun n ↦
        ((hFsq_cont.add continuousOn_const).sqrt.aestronglyMeasurable
          measurableSet_Icc).mono_measure
          (Measure.restrict_mono (Set.uIoc_of_le hT_pos.le ▸ Ioc_subset_Icc_self) le_rfl))
      (Eventually.of_forall fun n ↦ ?_) hbound_s_int ?_
    · rw [Set.uIoc_of_le hT_pos.le]
      refine Eventually.of_forall fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hle1 : u_seq n ≤ 1 := by dsimp only [u_seq]; rw [div_le_one (by positivity)]; linarith
      linarith
    · refine Eventually.of_forall fun s _ ↦ ?_
      simpa only [Function.comp_def, add_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hu_tend)
  have h_lim : Real.sqrt (waveEnergy μ u T) - Real.sqrt (waveEnergy μ u 0) ≤
      (1 / Real.sqrt 2) * ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ) :=
    le_of_tendsto_of_tendsto' h_lhs_tend h_rhs_tend fun n ↦ h_eps (u_seq n) (by positivity)
  have hcongr : ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (waveOperator u s x) ^ 2 ∂μ) =
      ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (F s x) ^ 2 ∂μ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hT_pos.le] at hs
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hwave s hs x])
  rw [hcongr] at h_lim
  linarith

/-- **Textbook inhomogeneous wave energy inequality**: for `0 ≤ T` and `□ u = F` on `[0, T]`,
`√(E(T)) ≤ √(E(0)) + ∫₀ᵀ ‖F(s)‖_{L²(μ)} ds`. -/
theorem waveEnergy_inhomogeneous_inequality_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {T : ℝ} (hT : 0 ≤ T)
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ s ∈ Set.Icc 0 T, tsupport (u s) ⊆ K)
    {F : ℝ → E → ℝ} (hwave : ∀ s ∈ Set.Icc 0 T, ∀ x : E, waveOperator u s x = F s x) :
    Real.sqrt (waveEnergy μ u T) ≤
      Real.sqrt (waveEnergy μ u 0) +
        ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (F s x) ^ 2 ∂μ) := by
  have hsharp := waveEnergy_inhomogeneous_inequality (μ := μ) hu hT hsupp hwave
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, Real.sqrt (∫ x, (F s x) ^ 2 ∂μ) :=
    intervalIntegral.integral_nonneg hT fun s _ ↦ Real.sqrt_nonneg _
  have hle_one : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  nlinarith

end EnergyConservation

end PDE.DispersiveStrichartz

end
