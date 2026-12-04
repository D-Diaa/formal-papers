module

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Density

/-!
# Gaussian Smoothing Kernel and Gaussian Parzen–Rosenblatt Density Estimator

Specialization of `PaperLib.Statistics.Nonparametric.KernelDensity` to the standard normal
probability density kernel `gaussianPDFReal 0 1`: density and second-order smoothing kernel
verification, arbitrary nonnegative real-order absolute polynomial moments, exact $L^2$ norm and
second moment $\int K^2 = (2\sqrt{\pi})^{-1}$, bandwidth rescaling into
`gaussianPDFReal (x i) (Real.toNNReal (h ^ 2))`, explicit closed-form Gaussian
Parzen–Rosenblatt kernel density estimator, Bochner consistency, differentiable Hölder bias,
explicit $O((|\kappa| h)^{-1})$ variance bound, and Hölder MSE rate.

## Main declarations

- `ProbabilityTheory.isDensityKernel_gaussianPDFReal`,
  `ProbabilityTheory.integrable_abs_pow_mul_gaussianPDFReal`,
  `ProbabilityTheory.integrable_abs_rpow_mul_gaussianPDFReal`,
  `ProbabilityTheory.integrable_pow_mul_gaussianPDFReal`,
  `ProbabilityTheory.isSecondOrderKernel_gaussianPDFReal`,
  `ProbabilityTheory.integral_sq_mul_gaussianPDFReal_zero`,
  `ProbabilityTheory.integral_sq_mul_gaussianPDFReal_zero_one`: density and second-order smoothing
  kernel properties of `gaussianPDFReal 0 1` with polynomial moment integrability and variance.
- `ProbabilityTheory.gaussianPDFReal_sq`, `ProbabilityTheory.integrable_sq_gaussianPDFReal`,
  `ProbabilityTheory.integral_sq_gaussianPDFReal`,
  `ProbabilityTheory.integral_sq_gaussianPDFReal_zero_one`: exact $L^2$ scaling identity and
  energy $\int (K(u))^2\,du = (2\sqrt{\pi})^{-1}$.
- `ProbabilityTheory.scaledKernel_gaussianPDFReal`,
  `ProbabilityTheory.parzenRosenblattKDE_gaussian_eq`,
  `ProbabilityTheory.parzenRosenblattKDE_gaussian_nonneg`,
  `ProbabilityTheory.integrable_parzenRosenblattKDE_gaussian`,
  `ProbabilityTheory.integral_parzenRosenblattKDE_gaussian_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_withDensity_parzenRosenblattKDE_gaussian`: rescaled
  Gaussian kernel formula and finite-sample probability density properties.
- `ProbabilityTheory.tendsto_integral_parzenRosenblattKDE_gaussian_nhdsGT_zero`,
  `ProbabilityTheory.abs_integral_parzenRosenblattKDE_gaussian_sub_le_of_hasDerivAt_holder`,
  `ProbabilityTheory.variance_parzenRosenblattKDE_gaussian_le`,
  `ProbabilityTheory.integral_parzenRosenblattKDE_gaussian_sub_sq_le_of_holder`,
  `ProbabilityTheory.witness_parzenRosenblattKDE_gaussian`: Bochner consistency, bias, variance,
  and Hölder MSE bounds for the Gaussian Parzen–Rosenblatt KDE with a concrete witness.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Standard Gaussian density and second-order kernel verification -/

/-- The standard normal density `gaussianPDFReal 0 1` is a probability density kernel. -/
theorem isDensityKernel_gaussianPDFReal : IsDensityKernel (gaussianPDFReal 0 1) :=
  ⟨integrable_gaussianPDFReal 0 1, gaussianPDFReal_nonneg 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- For every `n : ℕ`, `u ↦ |u| ^ n * gaussianPDFReal μ v u` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_gaussianPDFReal (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun u : ℝ ↦ |u| ^ n * gaussianPDFReal μ v u) volume := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianPDFReal_zero_var]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [pow_zero, one_mul] using integrable_gaussianPDFReal μ v
  · have hmem : MemLp id n (gaussianReal μ v) := memLp_id_gaussianReal n
    have hint_gauss : Integrable (fun u : ℝ ↦ ‖u‖ ^ n) (gaussianReal μ v) :=
      hmem.integrable_norm_pow (by exact_mod_cast hn)
    rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_gaussianPDFReal μ v).aemeasurable
        (ae_of_all _ (gaussianPDFReal_nonneg μ v))] at hint_gauss
    refine hint_gauss.congr (ae_of_all _ fun u ↦ ?_)
    simp [smul_eq_mul, Real.norm_eq_abs, mul_comm]

/-- For every nonnegative real order `p ≥ 0`, `u ↦ |u| ^ p * gaussianPDFReal μ v u` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_abs_rpow_mul_gaussianPDFReal {p : ℝ} (hp : 0 ≤ p) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun u : ℝ ↦ |u| ^ p * gaussianPDFReal μ v u) volume := by
  have hmaj : Integrable (fun u : ℝ ↦ (1 + |u| ^ Nat.ceil p) * gaussianPDFReal μ v u) volume :=
    ((integrable_gaussianPDFReal μ v).add
      (integrable_abs_pow_mul_gaussianPDFReal (Nat.ceil p) μ v)).congr
        (ae_of_all _ fun u ↦ by simp [add_mul])
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ |u| ^ p * gaussianPDFReal μ v u) volume :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp).measurable.mul
      (measurable_gaussianPDFReal μ v)).aestronglyMeasurable
  refine hmaj.mono' hmeas (ae_of_all _ fun u ↦ ?_)
  have hnn : 0 ≤ |u| ^ p * gaussianPDFReal μ v u :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg u) p) (gaussianPDFReal_nonneg μ v u)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg μ v u)
  rcases le_or_gt |u| 1 with hu | hu
  · exact (Real.rpow_le_one (abs_nonneg u) hu hp).trans
      (le_add_of_nonneg_right (pow_nonneg (abs_nonneg u) _))
  · calc |u| ^ p
        ≤ |u| ^ ((Nat.ceil p : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hu.le (Nat.le_ceil p)
      _ = |u| ^ Nat.ceil p := Real.rpow_natCast |u| _
      _ ≤ 1 + |u| ^ Nat.ceil p := le_add_of_nonneg_left zero_le_one

/-- For every `n : ℕ`, `u ↦ u ^ n * gaussianPDFReal μ v u` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_gaussianPDFReal (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun u : ℝ ↦ u ^ n * gaussianPDFReal μ v u) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ n * gaussianPDFReal μ v u) volume :=
    ((measurable_id.pow_const n).mul (measurable_gaussianPDFReal μ v)).aestronglyMeasurable
  refine (integrable_abs_pow_mul_gaussianPDFReal n μ v).mono' hmeas (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg μ v u)]

/-- The standard normal density `gaussianPDFReal 0 1` is a second-order smoothing kernel. -/
theorem isSecondOrderKernel_gaussianPDFReal : IsSecondOrderKernel (gaussianPDFReal 0 1) :=
  isSecondOrderKernel_of_even
    (fun u ↦ by simp only [gaussianPDFReal_def, sub_zero, neg_sq])
    (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    (by simpa only [pow_one] using integrable_pow_mul_gaussianPDFReal 1 0 1)
    (integrable_pow_mul_gaussianPDFReal 2 0 1)

/-- Second moment of the centered Gaussian density `gaussianPDFReal 0 v`:
`∫ u, u ^ 2 * gaussianPDFReal 0 v u = if v = 0 then 0 else (v : ℝ)`. -/
theorem integral_sq_mul_gaussianPDFReal_zero (v : ℝ≥0) :
    ∫ u : ℝ, u ^ 2 * gaussianPDFReal 0 v u = if v = 0 then 0 else (v : ℝ) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianPDFReal_zero_var]
  · simp only [hv, ↓reduceIte]
    have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 v] = (v : ℝ) := variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simp only [sub_zero] at hvar
    rw [integral_gaussianReal_eq_integral_smul hv] at hvar
    simpa only [smul_eq_mul, mul_comm (gaussianPDFReal 0 v _)] using hvar

/-- Exact second moment of the standard normal kernel: `∫ u, u ^ 2 * gaussianPDFReal 0 1 u = 1`. -/
@[simp]
theorem integral_sq_mul_gaussianPDFReal_zero_one :
    ∫ u : ℝ, u ^ 2 * gaussianPDFReal 0 1 u = 1 := by
  simp [integral_sq_mul_gaussianPDFReal_zero]

/-! ### Exact $L^2$ energy and Gaussian kernel rescaling -/

/-- Exact pointwise squaring identity for Gaussian densities:
`(gaussianPDFReal μ v x) ^ 2 = (2 * √(π * v))⁻¹ * gaussianPDFReal μ (v / 2) x`. -/
theorem gaussianPDFReal_sq (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ^ 2 = (2 * √(Real.pi * v))⁻¹ * gaussianPDFReal μ (v / 2) x := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianPDFReal_zero_var]
  · simp only [gaussianPDFReal_def, mul_pow]
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have h2piv : √(2 * Real.pi * ((v / 2 : ℝ≥0) : ℝ)) = √(Real.pi * v) := by
      congr 1
      simp only [NNReal.coe_div, NNReal.coe_ofNat]
      ring
    have hexp_eq :
        Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) ^ 2 =
          Real.exp (-(x - μ) ^ 2 / (2 * ((v / 2 : ℝ≥0) : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [NNReal.coe_div, NNReal.coe_ofNat, Nat.cast_ofNat]
      field_simp
    have hpref :
        ((√(2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 =
          (2 * √(Real.pi * v))⁻¹ * (√(2 * Real.pi * ((v / 2 : ℝ≥0) : ℝ)))⁻¹ := by
      rw [h2piv, inv_pow, ← mul_inv, Real.sq_sqrt (by positivity),
        show (2 : ℝ) * √(Real.pi * v) * √(Real.pi * v) =
          2 * (√(Real.pi * v) * √(Real.pi * v)) by ring,
        Real.mul_self_sqrt (by positivity), mul_assoc]
    rw [hpref, hexp_eq, mul_assoc]

/-- For every mean `μ` and variance `v`, `x ↦ gaussianPDFReal μ v x ^ 2` is integrable. -/
theorem integrable_sq_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal μ v x ^ 2) volume := by
  simp_rw [gaussianPDFReal_sq]
  exact (integrable_gaussianPDFReal μ (v / 2)).const_mul _

/-- Exact $L^2$ energy of a nondegenerate Gaussian density:
`∫ x, gaussianPDFReal μ v x ^ 2 = (2 * √(π * v))⁻¹` whenever `v ≠ 0`. -/
theorem integral_sq_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, gaussianPDFReal μ v x ^ 2 = (2 * √(Real.pi * v))⁻¹ := by
  simp_rw [gaussianPDFReal_sq]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one μ (div_ne_zero hv two_ne_zero), mul_one]

/-- Exact $L^2$ energy of the standard normal kernel:
`∫ u, gaussianPDFReal 0 1 u ^ 2 = (2 * √π)⁻¹`. -/
@[simp]
theorem integral_sq_gaussianPDFReal_zero_one :
    ∫ u : ℝ, gaussianPDFReal 0 1 u ^ 2 = (2 * √Real.pi)⁻¹ := by
  simpa using integral_sq_gaussianPDFReal 0 one_ne_zero

/-! ### Gaussian Parzen–Rosenblatt kernel density estimator -/

/-- Bandwidth rescaling `h > 0` turns the standard Gaussian kernel into the shifted Gaussian density
with mean `μ` and variance `h ^ 2`. -/
theorem scaledKernel_gaussianPDFReal {h : ℝ} (hh : 0 < h) (μ t : ℝ) :
    scaledKernel (gaussianPDFReal 0 1) h (t - μ) =
      gaussianPDFReal μ (Real.toNNReal (h ^ 2)) t := by
  simp only [scaledKernel_apply, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [Real.coe_toNNReal _ (sq_nonneg h)]
  have hsq : √(2 * Real.pi * h ^ 2) = h * √(2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le, mul_comm]
  rw [hsq, mul_inv, ← mul_assoc]
  congr 2
  field_simp

/-- Closed-form mixture formula for the Gaussian Parzen–Rosenblatt KDE:
`parzenRosenblattKDE (gaussianPDFReal 0 1) h x t` is the empirical average of `N(x i, h ^ 2)`
densities evaluated at `t`. -/
theorem parzenRosenblattKDE_gaussian_eq {κ : Type*} [Fintype κ] {h : ℝ} (hh : 0 < h)
    (x : κ → ℝ) (t : ℝ) :
    parzenRosenblattKDE (gaussianPDFReal 0 1) h x t =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ i, gaussianPDFReal (x i) (Real.toNNReal (h ^ 2)) t := by
  rw [parzenRosenblattKDE_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ scaledKernel_gaussianPDFReal hh (x i) t

/-- Pointwise nonnegativity of the Gaussian Parzen–Rosenblatt KDE for `h ≥ 0`. -/
theorem parzenRosenblattKDE_gaussian_nonneg {κ : Type*} [Fintype κ] {h : ℝ} (hh : 0 ≤ h)
    (x : κ → ℝ) (t : ℝ) : 0 ≤ parzenRosenblattKDE (gaussianPDFReal 0 1) h x t := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [parzenRosenblattKDE_apply, scaledKernel_apply]
  · exact parzenRosenblattKDE_nonneg isDensityKernel_gaussianPDFReal hh_pos x t

/-- Spatial Lebesgue integrability of the Gaussian Parzen–Rosenblatt KDE for `h > 0`. -/
theorem integrable_parzenRosenblattKDE_gaussian {κ : Type*} [Fintype κ] {h : ℝ} (hh : 0 < h)
    (x : κ → ℝ) : Integrable (parzenRosenblattKDE (gaussianPDFReal 0 1) h x) volume :=
  integrable_parzenRosenblattKDE isDensityKernel_gaussianPDFReal.integrable hh x

/-- Total unit mass of the Gaussian Parzen–Rosenblatt KDE over nonempty samples (`h > 0`). -/
theorem integral_parzenRosenblattKDE_gaussian_eq_one {κ : Type*} [Fintype κ] [Nonempty κ]
    {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    ∫ t, parzenRosenblattKDE (gaussianPDFReal 0 1) h x t = 1 :=
  isDensityKernel_gaussianPDFReal.integral_parzenRosenblattKDE_eq_one hh x

/-- Weighting Lebesgue measure by the Gaussian Parzen–Rosenblatt KDE produces a Borel probability
measure on `ℝ` for every nonempty finite sample and bandwidth `h > 0`. -/
theorem isProbabilityMeasure_withDensity_parzenRosenblattKDE_gaussian {κ : Type*} [Fintype κ]
    [Nonempty κ] {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    IsProbabilityMeasure
      (volume.withDensity fun t ↦
        ENNReal.ofReal (parzenRosenblattKDE (gaussianPDFReal 0 1) h x t)) :=
  isDensityKernel_gaussianPDFReal.isProbabilityMeasure_withDensity_parzenRosenblattKDE hh x

/-- Pointwise Bochner–Parzen expectation consistency for the Gaussian KDE at every continuity point
of a bounded marginal probability density `f`. -/
theorem tendsto_integral_parzenRosenblattKDE_gaussian_nhdsGT_zero {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {t : ℝ}
    (hf_cont : ContinuousAt f t) :
    Tendsto (fun h ↦ ∫ ω, parzenRosenblattKDE (gaussianPDFReal 0 1) h (fun i ↦ X i ω) t ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (f t)) :=
  tendsto_integral_parzenRosenblattKDE_nhdsGT_zero hX hf_meas hf_nonneg hf_le hQ
    (measurable_gaussianPDFReal 0 1) (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero) hf_cont

/-- Differentiable Hölder bias bound (`β = 1 + α`) for the Gaussian Parzen–Rosenblatt KDE:
all Gaussian polynomial moments are automatically finite without an auxiliary moment hypothesis. -/
theorem abs_integral_parzenRosenblattKDE_gaussian_sub_le_of_hasDerivAt_holder {Ω κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {t L α : ℝ}
    (hα : 0 ≤ α) (hf' : ∀ y, |f' y - f' t| ≤ L * |y - t| ^ α) {h : ℝ} (hh : 0 < h) :
    |∫ ω, parzenRosenblattKDE (gaussianPDFReal 0 1) h (fun i ↦ X i ω) t ∂μ - f t| ≤
      L * h ^ (1 + α) * ∫ u, |u| ^ (1 + α) * gaussianPDFReal 0 1 u := by
  simpa only [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using
    abs_integral_parzenRosenblattKDE_sub_le_of_hasDerivAt_holder hX hf hf_nonneg hf_le hQ
      (measurable_gaussianPDFReal 0 1) isSecondOrderKernel_gaussianPDFReal hα hf'
      (by
        simpa only [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using
          integrable_abs_rpow_mul_gaussianPDFReal (by linarith) 0 1)
      hh

/-- Explicit finite-sample variance bound `M / (2 * √π * |κ| * h)` for the Gaussian KDE under
pairwise independent observations with bounded marginal density `0 ≤ f ≤ M`. -/
theorem variance_parzenRosenblattKDE_gaussian_le {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ}
    (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {h : ℝ}
    (hh : 0 < h) (t : ℝ) :
    Var[fun ω ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) h (fun i ↦ X i ω) t; μ] ≤
      M * (2 * √Real.pi)⁻¹ / ((Fintype.card κ : ℝ) * h) := by
  simpa only [integral_sq_gaussianPDFReal_zero_one] using
    variance_parzenRosenblattKDE_le hX hindep hf_meas hf_nonneg hf_le hQ
      (measurable_gaussianPDFReal 0 1) (integrable_sq_gaussianPDFReal 0 1) hh t

/-- Explicit pointwise MSE bound for the Gaussian Parzen–Rosenblatt KDE under `β`-Hölder marginal
density (`0 ≤ β`): `E[(f̂(t) - f(t))^2] ≤ L^2 h^(2β) (∫ |u|^β φ(u) du)^2 + M / (2 √π |κ| h)`. -/
theorem integral_parzenRosenblattKDE_gaussian_sub_sq_le_of_holder {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ}
    (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {t L β : ℝ}
    (hβ : 0 ≤ β) (hhol : ∀ y, |f y - f t| ≤ L * |y - t| ^ β) {h : ℝ} (hh : 0 < h) :
    ∫ ω, (parzenRosenblattKDE (gaussianPDFReal 0 1) h (fun i ↦ X i ω) t - f t) ^ 2 ∂μ ≤
      (L * h ^ β * ∫ u, |u| ^ β * gaussianPDFReal 0 1 u) ^ 2 +
        M * (2 * √Real.pi)⁻¹ / ((Fintype.card κ : ℝ) * h) := by
  rw [integral_parzenRosenblattKDE_sub_sq hX hf_meas hf_nonneg hf_le hQ
    (measurable_gaussianPDFReal 0 1) (integrable_sq_gaussianPDFReal 0 1) hh t]
  have hbias := abs_integral_parzenRosenblattKDE_sub_le_of_holder hX hf_meas hf_nonneg hf_le hQ
    (measurable_gaussianPDFReal 0 1) (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero) hhol
    (by
      simpa only [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using
        integrable_abs_rpow_mul_gaussianPDFReal hβ 0 1)
    hh
  simp only [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] at hbias
  have hbias_sq :
      (∫ ω, parzenRosenblattKDE (gaussianPDFReal 0 1) h (fun i ↦ X i ω) t ∂μ - f t) ^ 2 ≤
        (L * h ^ β * ∫ u, |u| ^ β * gaussianPDFReal 0 1 u) ^ 2 :=
    sq_le_sq.mpr (hbias.trans_eq (abs_of_nonneg ((abs_nonneg _).trans hbias)).symm)
  exact add_le_add hbias_sq (variance_parzenRosenblattKDE_gaussian_le hX hindep hf_meas hf_nonneg
    hf_le hQ hh t)

/-- Concrete Gaussian KDE witness on a two-point sample `(0, 1)` at unit bandwidth `h = 1`:
positive everywhere, unit integral, second-order kernel verification, and explicit mixture sum. -/
theorem witness_parzenRosenblattKDE_gaussian :
    IsDensityKernel (gaussianPDFReal 0 1) ∧
      IsSecondOrderKernel (gaussianPDFReal 0 1) ∧
      (∫ u : ℝ, gaussianPDFReal 0 1 u ^ 2 = (2 * √Real.pi)⁻¹) ∧
      (let x : Fin 2 → ℝ := ![0, 1];
        (∀ t, 0 < parzenRosenblattKDE (gaussianPDFReal 0 1) 1 x t) ∧
          (∫ t, parzenRosenblattKDE (gaussianPDFReal 0 1) 1 x t = 1) ∧
          parzenRosenblattKDE (gaussianPDFReal 0 1) 1 x 0 =
            2⁻¹ * (gaussianPDFReal 0 1 0 + gaussianPDFReal 1 1 0)) := by
  refine ⟨isDensityKernel_gaussianPDFReal, isSecondOrderKernel_gaussianPDFReal,
    integral_sq_gaussianPDFReal_zero_one, ?_⟩
  dsimp only
  refine ⟨fun t ↦ ?_, integral_parzenRosenblattKDE_gaussian_eq_one one_pos _, ?_⟩
  · rw [parzenRosenblattKDE_gaussian_eq one_pos]
    refine mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
    simpa only [one_pow, Real.toNNReal_one] using gaussianPDFReal_pos _ (1 : ℝ≥0) _ (by simp)
  · rw [parzenRosenblattKDE_gaussian_eq one_pos]
    simp [Fin.sum_univ_two]

end ProbabilityTheory
