/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Spherical Projected Normal Distribution and Its Fréchet Mean

Develops the spherical projected normal distribution `ProbabilityTheory.projectedNormalMeasure`,
defined as the pushforward of the isotropic Gaussian law
$\mathcal{N}(\mu, \sigma^2 I_E)$ on a finite-dimensional real inner product space $E$ along
`TauCeti.sphereDirection e` to the unit sphere $S(E) = \{y \in E \mid \|y\| = 1\}$.

## Main declarations

* `ProbabilityTheory.projectedNormalWeight`,
  `ProbabilityTheory.projectedNormalWeight_def`,
  `ProbabilityTheory.projectedNormalWeight_pos`,
  `ProbabilityTheory.projectedNormalWeight_lt_of_inner_lt`,
  `ProbabilityTheory.projectedNormalWeight_map`: radial-Gaussian density weight
  on $S(E)$, strict monotonicity in $\langle \mu, y \rangle$, and $\mathrm{O}(E)$-equivariance.
* `ProbabilityTheory.projectedNormalMeasure`,
  `ProbabilityTheory.projectedNormalMeasure_def`,
  `ProbabilityTheory.projectedNormalMeasure_eq_withDensity`,
  `ProbabilityTheory.projectedNormalMeasure_eq_withDensity_toSphere`,
  `ProbabilityTheory.projectedNormalMeasure_eq_withDensity_uniform`,
  `ProbabilityTheory.isProbabilityMeasure_projectedNormalMeasure`,
  `ProbabilityTheory.hasLaw_sphereDirection_of_hasLaw_multivariateGaussian`: spherical projected
  normal law and its explicit density representations with respect to Riemannian volume,
  `toSphere`, and uniform sphere measure.
* `ProbabilityTheory.integral_sphereDist_sq_projectedNormalMeasure_lt`: uniqueness of the
  intrinsic Fréchet mean $\mathrm{pr}(\mu) = \mu / \|\mu\|$ on $S(E)$ whenever $\dim E \ge 2$,
  $\mu \neq 0$, and $\sigma > 0$.
-/

@[expose] public section

open MeasureTheory Metric Module Real Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Manifold NNReal

noncomputable section

namespace ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Projected Normal Density Weight and Normalization -/

section Weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_smul_sub_sq_of_mem_sphere (r : ℝ) (μ : E) (y : sphere (0 : E) 1) :
    ‖r • (y : E) - μ‖ ^ 2 = r ^ 2 - 2 * r * ⟪μ, (y : E)⟫ + ‖μ‖ ^ 2 := by
  have hy : ⟪(y : E), (y : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere y, mul_one, sq_abs,
    real_inner_smul_left, real_inner_comm]
  ring

/-- Radial-Gaussian weight function of the projected normal distribution on `sphere (0 : E) 1`:
`w(μ, σ, y) = ∫ r in Ioi 0, r ^ (finrank ℝ E - 1) * exp (-‖r • y - μ‖ ^ 2 / (2 * σ ^ 2))`. -/
def projectedNormalWeight [FiniteDimensional ℝ E] (μ : E) (σ : ℝ) (y : sphere (0 : E) 1) : ℝ :=
  let _ := stdOrthonormalBasis ℝ E
  ∫ r in Ioi (0 : ℝ),
    r ^ (finrank ℝ E - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `ProbabilityTheory.projectedNormalWeight`. -/
theorem projectedNormalWeight_def [FiniteDimensional ℝ E] (μ : E) (σ : ℝ) (y : sphere (0 : E) 1) :
    projectedNormalWeight μ σ y =
      ∫ r in Ioi (0 : ℝ),
        r ^ (finrank ℝ E - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

private lemma radial_gaussian_bound (μ : E) {σ : ℝ} (hσ : 0 < σ) (y : sphere (0 : E) 1)
    {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    ‖r ^ (finrank ℝ E - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))‖ ≤
      Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)) *
        (r ^ (finrank ℝ E - 1) * Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2))) := by
  have hr0 : 0 ≤ r := hr.le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (Real.exp_nonneg _))]
  have htri : r ^ 2 ≤ 2 * ‖r • (y : E) - μ‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
    have h1 : ‖r • (y : E)‖ ≤ ‖r • (y : E) - μ‖ + ‖μ‖ := by
      simpa using norm_add_le (r • (y : E) - μ) μ
    have h2 : r = ‖r • (y : E)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere y, mul_one]
    have hsq : r ^ 2 ≤ (‖r • (y : E) - μ‖ + ‖μ‖) ^ 2 := by
      conv_lhs => rw [h2]
      exact sq_le_sq' (by linarith [norm_nonneg (r • (y : E) - μ), norm_nonneg μ]) h1
    nlinarith [sq_nonneg (‖r • (y : E) - μ‖ - ‖μ‖)]
  have hexp :
      -‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2) ≤
        2 * ‖μ‖ ^ 2 / (2 * σ ^ 2) + -((1 / (4 * σ ^ 2)) * r ^ 2) := by
    have hden : 0 < 2 * σ ^ 2 := by positivity
    have hquad : r ^ 2 / 2 - 2 * ‖μ‖ ^ 2 ≤ ‖r • (y : E) - μ‖ ^ 2 := by
      linarith [sq_nonneg ‖μ‖]
    have hdiv :
        (r ^ 2 / 2 - 2 * ‖μ‖ ^ 2) / (2 * σ ^ 2) ≤ ‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right hquad hden.le
    have hnorm : (r ^ 2 / 2 - 2 * ‖μ‖ ^ 2) / (2 * σ ^ 2) =
        (1 / (4 * σ ^ 2)) * r ^ 2 - 2 * ‖μ‖ ^ 2 / (2 * σ ^ 2) := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp [hσ_ne]
      ring
    have hneg_div : -‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2) = -(‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2)) :=
      neg_div _ _
    linarith [hdiv, hnorm, hneg_div]
  have hle := Real.exp_le_exp.mpr hexp
  rw [Real.exp_add] at hle
  calc
    r ^ (finrank ℝ E - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))
        ≤ r ^ (finrank ℝ E - 1) * (Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)) *
            Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2))) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hr0 _)
    _ = Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)) *
          (r ^ (finrank ℝ E - 1) * Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2))) := by ring

/-- The radial integrand in `projectedNormalWeight` is integrable on `(0, ∞)` when `σ > 0`. -/
theorem integrableOn_Ioi_projectedNormalWeight (μ : E) {σ : ℝ} (hσ : 0 < σ)
    (y : sphere (0 : E) 1) :
    IntegrableOn
      (fun r : ℝ ↦ r ^ (finrank ℝ E - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2)))
      (Ioi (0 : ℝ)) := by
  let d : ℕ := finrank ℝ E - 1
  have hint_dom :
      IntegrableOn (fun r : ℝ ↦ r ^ d * Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ ^ 2))
      (s := (d : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, neg_mul]
  refine (hint_dom.const_mul (Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)))).mono'
    ((by fun_prop : Continuous _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact radial_gaussian_bound μ hσ y hr

/-- `projectedNormalWeight μ σ y` is always nonnegative. -/
theorem projectedNormalWeight_nonneg [FiniteDimensional ℝ E] (μ : E) (σ : ℝ)
    (y : sphere (0 : E) 1) : 0 ≤ projectedNormalWeight μ σ y := by
  rw [projectedNormalWeight_def]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
  exact mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _)

/-- `projectedNormalWeight μ σ y` is strictly positive whenever `σ > 0`. -/
theorem projectedNormalWeight_pos [FiniteDimensional ℝ E] (μ : E) {σ : ℝ} (hσ : 0 < σ)
    (y : sphere (0 : E) 1) : 0 < projectedNormalWeight μ σ y := by
  let f : ℝ → ℝ :=
    fun r ↦ r ^ (finrank ℝ E - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))
  have hint : IntegrableOn f (Ioi 0) := integrableOn_Ioi_projectedNormalWeight μ hσ y
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _)
  rw [projectedNormalWeight_def, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun r hr ↦ by
    refine ⟨?_, hr⟩
    have hrpos : 0 < r := hr
    exact ne_of_gt (mul_pos (pow_pos hrpos _) (Real.exp_pos _))
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Orthogonal equivariance of `projectedNormalWeight`: applying any linear isometry
`L : E ≃ₗᵢ[ℝ] E` to both `μ` and `y` leaves `projectedNormalWeight` invariant. -/
theorem projectedNormalWeight_map [FiniteDimensional ℝ E] (L : E ≃ₗᵢ[ℝ] E) (μ : E) (σ : ℝ)
    (y : sphere (0 : E) 1) :
    projectedNormalWeight (L μ) σ (L.unitSphereEquiv y) = projectedNormalWeight μ σ y := by
  simp only [projectedNormalWeight_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← map_smul, ← map_sub, L.norm_map]

/-- Uniform bound on `projectedNormalWeight μ σ y` independent of `y ∈ sphere (0 : E) 1`. -/
theorem projectedNormalWeight_le [FiniteDimensional ℝ E] (μ : E) {σ : ℝ} (hσ : 0 < σ)
    (y : sphere (0 : E) 1) :
    projectedNormalWeight μ σ y ≤
      Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)) *
        ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2)) := by
  let d : ℕ := finrank ℝ E - 1
  have hint1 : IntegrableOn
      (fun r : ℝ ↦ r ^ d * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
    integrableOn_Ioi_projectedNormalWeight μ hσ y
  have hint2 : IntegrableOn
      (fun r : ℝ ↦ Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)) *
        (r ^ d * Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2)))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ ^ 2))
      (s := (d : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    exact (h.congr_fun (fun r _ ↦ by simp only [Real.rpow_natCast, neg_mul])
      measurableSet_Ioi).const_mul _
  rw [projectedNormalWeight_def, ← integral_const_mul]
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun r hr ↦ ?_
  have hle := radial_gaussian_bound μ hσ y hr
  rwa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _))] at hle

/-- Continuity of `y ↦ projectedNormalWeight μ σ y` on `sphere (0 : E) 1` when `σ > 0`. -/
theorem continuous_projectedNormalWeight [FiniteDimensional ℝ E] (μ : E) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (projectedNormalWeight μ σ) := by
  let d : ℕ := finrank ℝ E - 1
  let g : sphere (0 : E) 1 → ℝ → ℝ :=
    fun y r ↦ r ^ d * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))
  let bound : ℝ → ℝ :=
    fun r ↦ Real.exp (2 * ‖μ‖ ^ 2 / (2 * σ ^ 2)) *
      (r ^ d * Real.exp (-((1 / (4 * σ ^ 2)) * r ^ 2)))
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ ^ 2))
      (s := (d : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    exact (h.congr_fun (fun r _ ↦ by simp only [Real.rpow_natCast, neg_mul])
      measurableSet_Ioi).const_mul _
  refine continuous_of_dominated (F := g) (bound := bound) (μ := volume.restrict (Ioi 0))
    (fun y ↦ (by fun_prop : Continuous (g y)).aestronglyMeasurable) ?_ hbound_int ?_
  · refine fun y ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radial_gaussian_bound μ hσ y hr
  · filter_upwards with r
    dsimp [g]
    fun_prop

/-- Measurability of `projectedNormalWeight μ σ` on `sphere (0 : E) 1`. -/
theorem measurable_projectedNormalWeight [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : E) {σ : ℝ} (hσ : 0 < σ) :
    Measurable (projectedNormalWeight μ σ) :=
  (continuous_projectedNormalWeight μ hσ).measurable

/-- Strict monotonicity of the spherical projected normal weight in `⟪μ, y⟫`:
when `σ > 0`, `⟪μ, y₁⟫ < ⟪μ, y₂⟫` implies
`projectedNormalWeight μ σ y₁ < projectedNormalWeight μ σ y₂`. -/
theorem projectedNormalWeight_lt_of_inner_lt [FiniteDimensional ℝ E] (μ : E) {σ : ℝ} (hσ : 0 < σ)
    {y₁ y₂ : sphere (0 : E) 1} (hlt : ⟪μ, (y₁ : E)⟫ < ⟪μ, (y₂ : E)⟫) :
    projectedNormalWeight μ σ y₁ < projectedNormalWeight μ σ y₂ := by
  let d : ℕ := finrank ℝ E - 1
  let f₁ : ℝ → ℝ := fun r ↦ r ^ d * Real.exp (-‖r • (y₁ : E) - μ‖ ^ 2 / (2 * σ ^ 2))
  let f₂ : ℝ → ℝ := fun r ↦ r ^ d * Real.exp (-‖r • (y₂ : E) - μ‖ ^ 2 / (2 * σ ^ 2))
  have hint₁ : IntegrableOn f₁ (Ioi 0) := integrableOn_Ioi_projectedNormalWeight μ hσ y₁
  have hint₂ : IntegrableOn f₂ (Ioi 0) := integrableOn_Ioi_projectedNormalWeight μ hσ y₂
  have hdiff_int : IntegrableOn (fun r ↦ f₂ r - f₁ r) (Ioi 0) := hint₂.sub hint₁
  have hpos_on : ∀ r ∈ Ioi (0 : ℝ), 0 < f₂ r - f₁ r := by
    intro r hr
    have hrpos : 0 < r := hr
    have hexp_lt :
        -‖r • (y₁ : E) - μ‖ ^ 2 / (2 * σ ^ 2) < -‖r • (y₂ : E) - μ‖ ^ 2 / (2 * σ ^ 2) := by
      rw [norm_smul_sub_sq_of_mem_sphere, norm_smul_sub_sq_of_mem_sphere]
      have hden : 0 < 2 * σ ^ 2 := by positivity
      refine div_lt_div_of_pos_right ?_ hden
      nlinarith [hrpos, hlt]
    have hexp :
        Real.exp (-‖r • (y₁ : E) - μ‖ ^ 2 / (2 * σ ^ 2)) <
          Real.exp (-‖r • (y₂ : E) - μ‖ ^ 2 / (2 * σ ^ 2)) :=
      Real.exp_lt_exp.mpr hexp_lt
    dsimp [f₁, f₂]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left hexp (pow_pos hrpos d))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun r ↦ f₂ r - f₁ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hpos_on r hr).le
  have hsub_pos : 0 < ∫ r in Ioi (0 : ℝ), (f₂ r - f₁ r) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hdiff_int]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r ↦ f₂ r - f₁ r) ∩ Ioi 0 :=
      fun r hr ↦ ⟨ne_of_gt (hpos_on r hr), hr⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hdiff_eq :
      ∫ r in Ioi (0 : ℝ), (f₂ r - f₁ r) =
        projectedNormalWeight μ σ y₂ - projectedNormalWeight μ σ y₁ := by
    rw [integral_sub hint₂ hint₁]
    rfl
  linarith

/-- If `⟪μ, y₁⟫ = ⟪μ, y₂⟫`, then `projectedNormalWeight μ σ y₁ = projectedNormalWeight μ σ y₂`. -/
theorem projectedNormalWeight_eq_of_inner_eq [FiniteDimensional ℝ E] (μ : E) (σ : ℝ)
    {y₁ y₂ : sphere (0 : E) 1} (heq : ⟪μ, (y₁ : E)⟫ = ⟪μ, (y₂ : E)⟫) :
    projectedNormalWeight μ σ y₁ = projectedNormalWeight μ σ y₂ := by
  simp only [projectedNormalWeight_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [norm_smul_sub_sq_of_mem_sphere, norm_smul_sub_sq_of_mem_sphere, heq]

end Weight

/-! ### Section 2: Projected Normal Measure and Explicit Spherical Densities -/

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushforward measure of the isotropic Gaussian law on `E` with mean `μ` and variance `σ ^ 2`
along `TauCeti.sphereDirection e` onto `sphere (0 : E) 1`. Constructed directly via Lebesgue
density `(2πσ²)^(-d/2) exp(-‖x - μ‖²/(2σ²))` so that it works on any abstract finite-dimensional
real inner product space `E`. -/
def projectedNormalMeasure (e : sphere (0 : E) 1) (μ : E) (σ : ℝ) :
    Measure (sphere (0 : E) 1) :=
  let d : ℕ := finrank ℝ E
  ((volume : Measure E).withDensity fun x : E ↦
    ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)))).map (sphereDirection e)

/-- Definitional expansion of `ProbabilityTheory.projectedNormalMeasure`. -/
theorem projectedNormalMeasure_def (e : sphere (0 : E) 1) (μ : E) (σ : ℝ) :
    projectedNormalMeasure e μ σ =
      ((volume : Measure E).withDensity fun x : E ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)))).map (sphereDirection e) :=
  rfl

/-- Explicit spherical density of `projectedNormalMeasure` with respect to
`(volume : Measure E).toSphere` when `σ > 0` and `E` is nontrivial. -/
theorem projectedNormalMeasure_eq_withDensity_toSphere (e : sphere (0 : E) 1) (μ : E)
    {σ : ℝ} (hσ : 0 < σ) :
    projectedNormalMeasure e μ σ =
      (volume : Measure E).toSphere.withDensity (fun y : sphere (0 : E) 1 ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
          projectedNormalWeight μ σ y)) := by
  have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  let d : ℕ := finrank ℝ E
  let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  let φ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)))
  have hφ : Measurable φ := by fun_prop
  ext s hs
  rw [projectedNormalMeasure_def, Measure.map_apply (measurable_sphereDirection e) hs,
    withDensity_apply _ ((measurable_sphereDirection e) hs),
    ← lintegral_indicator ((measurable_sphereDirection e) hs),
    lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (f := (sphereDirection e ⁻¹' s).indicator φ)
      (hφ.indicator ((measurable_sphereDirection e) hs)),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
    have hinner :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            (sphereDirection e ⁻¹' s).indicator φ (r • (y : E))) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
            (r ^ (d - 1) * (C * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hdir : sphereDirection e (r • (y : E)) = y := sphereDirection_smul_of_pos e hr y
      have hmem : r • (y : E) ∈ sphereDirection e ⁻¹' s := by
        rw [mem_preimage, hdir]
        exact hy
      rw [indicator_of_mem hmem]
      dsimp [φ]
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    rw [hinner]
    have hint_mul : IntegrableOn
        (fun r : ℝ ↦ r ^ (d - 1) * (C * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))))
        (Ioi 0) := by
      have hw : IntegrableOn
          (fun r : ℝ ↦ r ^ (d - 1) * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2)))
          (Ioi 0) := integrableOn_Ioi_projectedNormalWeight μ hσ y
      exact (hw.const_mul C).congr (.of_forall fun r ↦ by dsimp only; ring)
    have hnn : ∀ r ∈ Ioi (0 : ℝ),
        0 ≤ r ^ (d - 1) * (C * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2))) :=
      fun r hr ↦ mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (by positivity) (Real.exp_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_mul
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
    have heq_int :
        (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * (C * Real.exp (-‖r • (y : E) - μ‖ ^ 2 / (2 * σ ^ 2)))) =
          C * projectedNormalWeight μ σ y := by
      rw [projectedNormalWeight_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      ring
    rw [heq_int]
  · rw [indicator_of_notMem hy]
    symm
    have hzero : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) * (sphereDirection e ⁻¹' s).indicator φ (r • (y : E)) = 0 := by
      intro r hr
      have hdir : sphereDirection e (r • (y : E)) = y := sphereDirection_smul_of_pos e hr y
      have hnot : r • (y : E) ∉ sphereDirection e ⁻¹' s := by
        rw [mem_preimage, hdir]
        exact hy
      rw [indicator_of_notMem hnot, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]

/-- Explicit density of `projectedNormalMeasure` with respect to `TauCeti.riemannianVolume` on
`sphere (0 : E) 1` when `finrank ℝ E = d + 1`. -/
theorem projectedNormalMeasure_eq_withDensity {d : ℕ} [Fact (finrank ℝ E = d + 1)]
    (e : sphere (0 : E) 1) (μ : E) {σ : ℝ} (hσ : 0 < σ) :
    projectedNormalMeasure e μ σ =
      (riemannianVolume (𝓡 d) (sphere (0 : E) 1)).withDensity (fun y : sphere (0 : E) 1 ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
          projectedNormalWeight μ σ y)) := by
  rw [projectedNormalMeasure_eq_withDensity_toSphere e μ hσ, riemannianVolume_sphere_eq_toSphere]

/-- Explicit density of `projectedNormalMeasure` with respect to `uniformSphereMeasure E`
when `σ > 0`. -/
theorem projectedNormalMeasure_eq_withDensity_uniform (e : sphere (0 : E) 1) (μ : E)
    {σ : ℝ} (hσ : 0 < σ) :
    projectedNormalMeasure e μ σ =
      (uniformSphereMeasure E).withDensity (fun y : sphere (0 : E) 1 ↦
        ENNReal.ofReal (roundSphereVolume (finrank ℝ E - 1) *
          (2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
          projectedNormalWeight μ σ y)) := by
  have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hd_pos : 1 ≤ finrank ℝ E := Module.finrank_pos
  have hcast : ((finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hd_pos
  have hV : 0 < roundSphereVolume (finrank ℝ E - 1) := roundSphereVolume_pos _
  have hV_eq :
      (volume : Measure E).toSphere Set.univ =
        ENNReal.ofReal (roundSphereVolume (finrank ℝ E - 1)) := by
    rw [toSphere_volume_apply_univ, roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hcast]
  rw [projectedNormalMeasure_eq_withDensity_toSphere e μ hσ, uniformSphereMeasure_def, hV_eq,
    withDensity_smul_measure]
  ext s hs
  have hmeas_w : Measurable (fun y : sphere (0 : E) 1 ↦ ENNReal.ofReal
      (roundSphereVolume (finrank ℝ E - 1) * (2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
        projectedNormalWeight μ σ y)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_projectedNormalWeight μ hσ))
  rw [withDensity_apply _ hs, _root_.smul_apply, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul _ hmeas_w]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ENNReal.ofReal_inv_of_pos hV, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
  congr 1
  field_simp [hV.ne']

/-- `projectedNormalMeasure` does not depend on the fallback pole `e` at the origin, because `{0}`
has Lebesgue measure zero. -/
theorem projectedNormalMeasure_congr_pole (e₁ e₂ : sphere (0 : E) 1) (μ : E) {σ : ℝ}
    (hσ : 0 < σ) :
    projectedNormalMeasure e₁ μ σ = projectedNormalMeasure e₂ μ σ := by
  rw [projectedNormalMeasure_eq_withDensity_toSphere e₁ μ hσ,
    projectedNormalMeasure_eq_withDensity_toSphere e₂ μ hσ]

/-- Identification of `projectedNormalMeasure` on `EuclideanSpace ℝ ι` (`Nonempty ι`) with the
pushforward of `multivariateGaussian μ ((σ ^ 2 : ℝ) • 1)`. -/
theorem map_sphereDirection_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ) :
    (multivariateGaussian μ ((σ ^ 2 : ℝ) • (1 : Matrix ι ι ℝ))).map (sphereDirection e) =
      projectedNormalMeasure e μ σ := by
  have hS : ((σ ^ 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [multivariateGaussian_eq_withDensity hS μ, projectedNormalMeasure_def]
  congr 1
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : ((σ ^ 2 : ℝ) • (1 : Matrix ι ι ℝ)).det = (σ ^ 2) ^ Fintype.card ι := by
    simp
  have hinv : ((σ ^ 2 : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', one_smul]
  have hdet_rpow : ((σ ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      (σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.rpow_natCast (σ ^ 2) (Fintype.card ι), ← Real.rpow_mul (sq_nonneg σ)]
    congr 1
    ring
  have hpi_mul :
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hinner :
      ⟪x - μ, Matrix.toEuclideanLin ((σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) (x - μ)⟫ =
        ‖x - μ‖ ^ 2 / σ ^ 2 := by
    have h1 : Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) = LinearMap.id := by
      ext v i
      simp
    rw [map_smul, h1, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [hdet, hdet_rpow, hinv, hinner, finrank_euclideanSpace, hpi_mul]
  congr 2
  ring_nf

/-- For `σ > 0`, `projectedNormalMeasure` is a probability measure on `sphere (0 : E) 1`. -/
theorem isProbabilityMeasure_projectedNormalMeasure (e : sphere (0 : E) 1) (μ : E) {σ : ℝ}
    (hσ : 0 < σ) :
    IsProbabilityMeasure (projectedNormalMeasure e μ σ) := by
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  have hmp_vol : MeasurePreserving L volume volume := L.measurePreserving
  let e' : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1 := L.unitSphereEquiv e
  have hmap_dens :
      Measure.map L ((volume : Measure E).withDensity fun x : E ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)))) =
      (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E)))).withDensity fun y ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - L μ‖ ^ 2 / (2 * σ ^ 2))) := by
    ext s hs
    rw [Measure.map_apply L.continuous.measurable hs,
      withDensity_apply _ (hs.preimage L.continuous.measurable),
      withDensity_apply _ hs, ← hmp_vol.setLIntegral_comp_preimage_emb
        L.toHomeomorph.measurableEmbedding _ s]
    refine setLIntegral_congr_fun (hs.preimage L.continuous.measurable) fun x _ ↦ ?_
    simp only [← map_sub L x μ, L.norm_map]
  have hmap :
      (projectedNormalMeasure e μ σ).map L.unitSphereEquiv =
        projectedNormalMeasure e' (L μ) σ := by
    rw [projectedNormalMeasure_def, projectedNormalMeasure_def,
      Measure.map_map (L.isometry_unitSphereEquiv.continuous.measurable)
        (measurable_sphereDirection e)]
    have hcomp :
        (L.unitSphereEquiv ∘ sphereDirection e) =ᵐ[volume]
          (sphereDirection e' ∘ L) := by
      have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
      have h0 : (volume : Measure E) {0} = 0 := measure_singleton 0
      filter_upwards [ae_iff.mpr (show (volume : Measure E) {x | ¬ (x ≠ 0)} = 0 by
        simp [h0])] with x hx
      have hx0 : x ≠ 0 := hx
      have hLx0 : L x ≠ 0 := fun h ↦ hx0 (L.injective (by simpa using h))
      apply Subtype.ext
      simp only [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        coe_sphereDirection_of_ne_zero e hx0, coe_sphereDirection_of_ne_zero e' hLx0,
        NormedSpace.normalize, map_smul, L.norm_map]
    have hcomp_dens :
        (L.unitSphereEquiv ∘ sphereDirection e) =ᵐ[
          (volume : Measure E).withDensity fun x : E ↦
            ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
              Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)))]
          (sphereDirection e' ∘ L) :=
      (withDensity_absolutelyContinuous _ _).ae_eq hcomp
    rw [Measure.map_congr hcomp_dens,
      ← Measure.map_map (measurable_sphereDirection e') L.continuous.measurable, hmap_dens]
    congr 2
    ext y
    simp only [L.toLinearEquiv.finrank_eq]
  rw [← map_sphereDirection_multivariateGaussian e' (L μ) hσ] at hmap
  refine ⟨?_⟩
  have huniv := congrArg (fun ν : Measure _ ↦ ν Set.univ) hmap
  rw [Measure.map_apply L.isometry_unitSphereEquiv.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ] at huniv
  have h1 :
      (Measure.map (sphereDirection e')
        (multivariateGaussian (L μ) ((σ ^ 2 : ℝ) • (1 : Matrix _ _ ℝ)))) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_sphereDirection e') MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  exact huniv.trans h1

/-- Bridge to random variables with isotropic Gaussian law on `EuclideanSpace ℝ ι`:
`sphereDirection e ∘ X` has law `projectedNormalMeasure e μ σ`. -/
theorem hasLaw_sphereDirection_of_hasLaw_multivariateGaussian {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (e : sphere (0 : EuclideanSpace ℝ ι) 1) {μ : EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (multivariateGaussian μ ((σ ^ 2 : ℝ) • (1 : Matrix ι ι ℝ))) P) :
    HasLaw (fun ω ↦ sphereDirection e (X ω)) (projectedNormalMeasure e μ σ) P :=
  HasLaw.comp ⟨(measurable_sphereDirection e).aemeasurable,
    map_sphereDirection_multivariateGaussian e μ hσ⟩ hX

end Measure

/-! ### Section 3: Uniqueness of the Fréchet Mean on the Sphere -/

section FrechetMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Reflection invariance of `(volume : Measure E).toSphere`: any linear isometry `R : E ≃ₗᵢ[ℝ] E`
preserves `toSphere`. -/
private lemma toSphere_map_linearIsometryEquiv (R : E ≃ₗᵢ[ℝ] E) :
    (volume : Measure E).toSphere.map R.unitSphereEquiv = (volume : Measure E).toSphere := by
  have h := R.map_toSphere (volume : Measure E)
  rw [R.measurePreserving.map_eq] at h
  have hcoe : (fun x : sphere (0 : E) 1 ↦
      Subtype.map (R : E → E) (fun y hy ↦ (R.map_mem_unitSphere_iff y).2 hy) x) =
      ⇑R.unitSphereEquiv := by
    ext x
    simp
  simpa only [hcoe] using h

/-- **Uniqueness of the intrinsic Fréchet mean of the spherical projected normal distribution.**
If `dim E ≥ 2` (`d ≥ 1`), `μ ≠ 0`, and `σ > 0`, let `m = sphereDirection e μ = μ / ‖μ‖`.
Then for every `p ∈ S(E)` with `p ≠ m`,
`∫ y, sphereDist m y ^ 2 dP_{pr(X)}(y) < ∫ y, sphereDist p y ^ 2 dP_{pr(X)}(y)`. -/
theorem integral_sphereDist_sq_projectedNormalMeasure_lt {d : ℕ} (hd : 1 ≤ d)
    [Fact (finrank ℝ E = d + 1)] (e : sphere (0 : E) 1) {μ : E} (hμ : μ ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) {p : sphere (0 : E) 1} (hp : p ≠ sphereDirection e μ) :
    ∫ y : sphere (0 : E) 1, sphereDist (sphereDirection e μ) y ^ 2
        ∂projectedNormalMeasure e μ σ <
      ∫ y : sphere (0 : E) 1, sphereDist p y ^ 2
        ∂projectedNormalMeasure e μ σ := by
  let m : sphere (0 : E) 1 := sphereDirection e μ
  let Rlin : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((m : E) - (p : E)))ᗮ.reflection
  let R : sphere (0 : E) 1 → sphere (0 : E) 1 := Rlin.unitSphereEquiv
  have hRm : R m = p := by
    apply Subtype.ext
    simpa [R, Rlin] using
      Submodule.reflection_sub (v := (m : E)) (w := (p : E))
        (by rw [norm_eq_of_mem_sphere m, norm_eq_of_mem_sphere p])
  have hRp : R p = m := by
    have hinv : R (R m) = m := by
      apply Subtype.ext
      simp [R, Rlin]
    rwa [hRm] at hinv
  have hdist_Rm (y : sphere (0 : E) 1) : sphereDist m (R y) = sphereDist p y := by
    rw [← hRp]
    exact sphereDist_map_linearIsometryEquiv Rlin p y
  have hdist_Rp (y : sphere (0 : E) 1) : sphereDist p (R y) = sphereDist m y := by
    rw [← hRm]
    exact sphereDist_map_linearIsometryEquiv Rlin m y
  let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)
  have hC : 0 < C := by positivity
  let f : sphere (0 : E) 1 → ℝ := fun y ↦
    (sphereDist p y ^ 2 - sphereDist m y ^ 2) * (C * projectedNormalWeight μ σ y)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun y : sphere (0 : E) 1 ↦ sphereDist p y) :=
      (continuous_sphereDist (E := E)).comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun y : sphere (0 : E) 1 ↦ sphereDist m y) :=
      (continuous_sphereDist (E := E)).comp (continuous_const.prodMk continuous_id)
    exact ((h1.pow 2).sub (h2.pow 2)).mul
      (continuous_const.mul (continuous_projectedNormalWeight μ hσ))
  have : IsFiniteMeasure (volume : Measure E).toSphere := by
    rw [← riemannianVolume_sphere_eq_toSphere (n := d)]
    exact isFiniteMeasure_riemannianVolume_sphere
  have hf_int : Integrable f (volume : Measure E).toSphere :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hm_norm : ‖μ‖ > 0 := norm_pos_iff.mpr hμ
  have hμ_eq : μ = ‖μ‖ • (m : E) := (norm_smul_sphereDirection e μ).symm
  let Hpos : Set (sphere (0 : E) 1) := {y | ⟪(p : E), (y : E)⟫ < ⟪(m : E), (y : E)⟫}
  let Hneg : Set (sphere (0 : E) 1) := {y | ⟪(m : E), (y : E)⟫ < ⟪(p : E), (y : E)⟫}
  let Heq : Set (sphere (0 : E) 1) := {y | ⟪(m : E), (y : E)⟫ = ⟪(p : E), (y : E)⟫}
  have hHpos_open : IsOpen Hpos :=
    isOpen_lt (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)
  have hHpos_meas : MeasurableSet Hpos := hHpos_open.measurableSet
  have hHneg_meas : MeasurableSet Hneg :=
    (isOpen_lt (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)).measurableSet
  have hHeq_meas : MeasurableSet Heq :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)).measurableSet
  have hRm_val : Rlin (m : E) = (p : E) := by
    simpa [R] using congrArg Subtype.val hRm
  have hRp_val : Rlin (p : E) = (m : E) := by
    simpa [R] using congrArg Subtype.val hRp
  have hR_pre_Hpos : R ⁻¹' Hpos = Hneg := by
    ext y
    simp only [mem_preimage, Hpos, Hneg, Set.mem_ofPred_eq, R,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hm1 : ⟪(p : E), Rlin (y : E)⟫ = ⟪(m : E), (y : E)⟫ := by
      have h1 : ⟪(p : E), Rlin (y : E)⟫ = ⟪Rlin (m : E), Rlin (y : E)⟫ := by rw [hRm_val]
      exact h1.trans (Rlin.inner_map_map _ _)
    have hp1 : ⟪(m : E), Rlin (y : E)⟫ = ⟪(p : E), (y : E)⟫ := by
      have h1 : ⟪(m : E), Rlin (y : E)⟫ = ⟪Rlin (p : E), Rlin (y : E)⟫ := by rw [hRp_val]
      exact h1.trans (Rlin.inner_map_map _ _)
    rw [hm1, hp1]
  have hR_mp : MeasurePreserving R (volume : Measure E).toSphere (volume : Measure E).toSphere :=
    ⟨Rlin.isometry_unitSphereEquiv.continuous.measurable, toSphere_map_linearIsometryEquiv Rlin⟩
  have hR_emb : MeasurableEmbedding R := by
    have hcoe : ⇑Rlin.unitSphereIsometryEquiv.toHomeomorph = R := funext fun x ↦ by
      apply Subtype.ext
      simp [R]
    exact hcoe ▸ Rlin.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  have hRR : ∀ y : sphere (0 : E) 1, R (R y) = y := fun y ↦ by
    apply Subtype.ext
    simp [R, Rlin]
  have hf_Hneg :
      ∫ y in Hneg, f y ∂(volume : Measure E).toSphere =
        ∫ y in Hpos, f (R y) ∂(volume : Measure E).toSphere := by
    rw [← hR_pre_Hpos]
    have hsub := hR_mp.setIntegral_preimage_emb hR_emb (fun z ↦ f (R z)) Hpos
    have hcongr :
        ∫ y in R ⁻¹' Hpos, f y ∂(volume : Measure E).toSphere =
          ∫ y in R ⁻¹' Hpos, f (R (R y)) ∂(volume : Measure E).toSphere :=
      setIntegral_congr_fun (hHpos_meas.preimage hR_emb.measurable) fun y _ ↦ by rw [hRR]
    exact hcongr.trans hsub
  have hR_isom_inner (y : sphere (0 : E) 1) :
      ⟪(m : E), (R y : E)⟫ = ⟪(p : E), (y : E)⟫ := by
    have h1 : ⟪(m : E), (R y : E)⟫ = ⟪Rlin (p : E), Rlin (y : E)⟫ := by
      rw [hRp_val]
      simp [R]
    exact h1.trans (Rlin.inner_map_map _ _)
  have hinner_Icc (x y : sphere (0 : E) 1) : ⟪(x : E), (y : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (x : E) (y : E)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
    exact abs_le.mp h
  have hf_add :
      0 < ∫ y in Hpos, (f y + f (R y)) ∂(volume : Measure E).toSphere := by
    have hpos_integrand : ∀ y ∈ Hpos, 0 < f y + f (R y) := by
      intro y hy
      have hy_lt : ⟪(p : E), (y : E)⟫ < ⟪(m : E), (y : E)⟫ := hy
      have hdist_lt : sphereDist m y < sphereDist p y := by
        rw [sphereDist_def, sphereDist_def]
        exact Real.arccos_lt_arccos (hinner_Icc p y).1 hy_lt (hinner_Icc m y).2
      have hdist_sq : sphereDist m y ^ 2 < sphereDist p y ^ 2 := by
        have hnn1 : 0 ≤ sphereDist m y := sphereDist_nonneg m y
        nlinarith [hdist_lt]
      have hμ_lt : ⟪μ, (R y : E)⟫ < ⟪μ, (y : E)⟫ := by
        rw [hμ_eq, real_inner_smul_left, real_inner_smul_left, hR_isom_inner]
        exact mul_lt_mul_of_pos_left hy_lt hm_norm
      have hw_lt : projectedNormalWeight μ σ (R y) < projectedNormalWeight μ σ y :=
        projectedNormalWeight_lt_of_inner_lt μ hσ hμ_lt
      have hsum_eq :
          f y + f (R y) =
            (sphereDist p y ^ 2 - sphereDist m y ^ 2) *
              (C * (projectedNormalWeight μ σ y - projectedNormalWeight μ σ (R y))) := by
        dsimp [f]
        rw [hdist_Rm, hdist_Rp]
        ring
      rw [hsum_eq]
      exact mul_pos (sub_pos.mpr hdist_sq) (mul_pos hC (sub_pos.mpr hw_lt))
    have hm_mem_Hpos : m ∈ Hpos := by
      change ⟪(p : E), (m : E)⟫ < ⟪(m : E), (m : E)⟫
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere m, one_pow]
      have hne1 : ⟪(p : E), (m : E)⟫ ≠ 1 := by
        intro h
        exact hp (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
          (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere m)).mp h))
      exact lt_of_le_of_ne (hinner_Icc p m).2 hne1
    have hHpos_pos : 0 < (volume : Measure E).toSphere Hpos := by
      let U : Set (EuclideanSpace ℝ (Fin d)) := (equatorialStereoInv d (-m)) ⁻¹' Hpos
      have hU_open : IsOpen U := hHpos_open.preimage (continuous_equatorialStereoInv d (-m))
      have hU_ne : U.Nonempty := ⟨0, by simp [U, hm_mem_Hpos]⟩
      have hU_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) U :=
        hU_open.measure_pos _ hU_ne
      have hdens : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ d)) := by fun_prop
      have hvol_eq : riemannianVolume (𝓡 d) (sphere (0 : E) 1) Hpos =
          ∫⁻ y in U, ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ d) ∂volume := by
        rw [← map_withDensity_equatorialStereoInv d hd (-m),
          Measure.map_apply (measurableEmbedding_equatorialStereoInv d (-m)).measurable hHpos_meas,
          withDensity_apply _ hU_open.measurableSet]
      rw [← riemannianVolume_sphere_eq_toSphere (n := d), hvol_eq, setLIntegral_pos_iff hdens]
      refine lt_of_lt_of_le hU_pos (measure_mono fun y hy ↦ ⟨?_, hy⟩)
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hfR_int : IntegrableOn (fun y ↦ f y + f (R y)) Hpos (volume : Measure E).toSphere :=
      hf_int.integrableOn.add
        ((hf_cont.comp Rlin.isometry_unitSphereEquiv.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
    have hnonneg : 0 ≤ᵐ[(volume : Measure E).toSphere.restrict Hpos] (fun y ↦ f y + f (R y)) := by
      filter_upwards [ae_restrict_mem hHpos_meas] with y hy
      exact (hpos_integrand y hy).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hfR_int]
    have hsub : Hpos ⊆ Function.support (fun y ↦ f y + f (R y)) ∩ Hpos :=
      fun y hy ↦ ⟨ne_of_gt (hpos_integrand y hy), hy⟩
    exact lt_of_lt_of_le hHpos_pos (measure_mono hsub)
  have hf_Heq : ∫ y in Heq, f y ∂(volume : Measure E).toSphere = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have heq_inner : ⟪(m : E), (y : E)⟫ = ⟪(p : E), (y : E)⟫ := hy
    have hdist_eq : sphereDist p y = sphereDist m y := by
      rw [sphereDist_def, sphereDist_def, heq_inner]
    simp [f, hdist_eq]
  have hunion : Hpos ∪ Hneg ∪ Heq = Set.univ := by
    ext y
    simp only [mem_union, Hpos, Hneg, Heq, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy ⟪(p : E), (y : E)⟫ ⟪(m : E), (y : E)⟫ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint Hpos Hneg := by
    rw [Set.disjoint_iff]
    intro y ⟨hy1, hy2⟩
    dsimp only [Hpos, Hneg, Set.mem_ofPred_eq] at hy1 hy2
    exact lt_asymm hy1 hy2
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Heq := by
    rw [Set.disjoint_iff]
    intro y ⟨hy1, hy2⟩
    have hy1' : ⟪(p : E), (y : E)⟫ < ⟪(m : E), (y : E)⟫ ∨ ⟪(m : E), (y : E)⟫ < ⟪(p : E), (y : E)⟫ :=
      hy1
    have hy2' : ⟪(m : E), (y : E)⟫ = ⟪(p : E), (y : E)⟫ := hy2
    rcases hy1' with hlt | hlt <;> linarith
  have hfR_sum :
      ∫ y in Hpos, f y ∂(volume : Measure E).toSphere +
          ∫ y in Hpos, f (R y) ∂(volume : Measure E).toSphere =
        ∫ y in Hpos, (f y + f (R y)) ∂(volume : Measure E).toSphere :=
    (integral_add hf_int.integrableOn
      ((hf_cont.comp Rlin.isometry_unitSphereEquiv.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn).symm
  have hf_total : 0 < ∫ y : sphere (0 : E) 1, f y ∂(volume : Measure E).toSphere := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj2 hHeq_meas hf_int.integrableOn hf_int.integrableOn,
      setIntegral_union hdisj1 hHneg_meas hf_int.integrableOn hf_int.integrableOn,
      hf_Heq, add_zero, hf_Hneg, hfR_sum]
    exact hf_add
  have hmeas_dens : Measurable (fun y : sphere (0 : E) 1 ↦
      ENNReal.ofReal (C * projectedNormalWeight μ σ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_projectedNormalWeight μ hσ))
  have hdens_lt_top : ∀ᵐ y ∂(volume : Measure E).toSphere,
      ENNReal.ofReal (C * projectedNormalWeight μ σ y) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hdens_int (q : sphere (0 : E) 1) :
      Integrable (fun y : sphere (0 : E) 1 ↦
        sphereDist q y ^ 2 * (C * projectedNormalWeight μ σ y)) (volume : Measure E).toSphere := by
    have hcq : Continuous (fun y : sphere (0 : E) 1 ↦
        sphereDist q y ^ 2 * (C * projectedNormalWeight μ σ y)) :=
      ((continuous_sphereDist.comp (continuous_const.prodMk continuous_id)).pow 2).mul
        (continuous_const.mul (continuous_projectedNormalWeight μ hσ))
    exact hcq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew (q : sphere (0 : E) 1) :
      ∫ y : sphere (0 : E) 1, sphereDist q y ^ 2 ∂projectedNormalMeasure e μ σ =
        ∫ y : sphere (0 : E) 1, sphereDist q y ^ 2 * (C * projectedNormalWeight μ σ y)
          ∂(volume : Measure E).toSphere := by
    rw [projectedNormalMeasure_eq_withDensity_toSphere e μ hσ,
      integral_withDensity_eq_integral_toReal_smul hmeas_dens hdens_lt_top]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hC.le (projectedNormalWeight_nonneg μ σ y)),
      mul_comm]
  rw [hrew m, hrew p]
  have hsub_eq :
      (∫ y : sphere (0 : E) 1, sphereDist p y ^ 2 * (C * projectedNormalWeight μ σ y)
          ∂(volume : Measure E).toSphere) -
        (∫ y : sphere (0 : E) 1, sphereDist m y ^ 2 * (C * projectedNormalWeight μ σ y)
          ∂(volume : Measure E).toSphere) =
        ∫ y : sphere (0 : E) 1, f y ∂(volume : Measure E).toSphere := by
    rw [← integral_sub (hdens_int p) (hdens_int m)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [f]
    ring
  linarith

end FrechetMean

end ProbabilityTheory
