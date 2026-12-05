module

public import TauCeti.Probability.Finance.BlackScholes.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Tilted

/-!
# Black–Scholes Fundamental Solution, Gaussian Absorption, and Kernel Bounds

Develops the fundamental solution of `∂_t + β S ∂_S + (1 / 2) σ² S² ∂_S²` on `(0, ∞)` and proves
its Gaussian moment, absorption, derivative, PDE, and weighted `L¹`/tail estimates.

## Main definitions

* `PaperLib.BlackScholesMild.bsDriftMean`, `PaperLib.BlackScholesMild.bsVar`,
  `PaperLib.BlackScholesMild.bsZScore`: log-spot drift mean, variance, and standardized
  log-moneyness coordinate.
* `PaperLib.BlackScholesMild.bsKernel`, `PaperLib.BlackScholesMild.bsFundamentalSolution`:
  time-homogeneous Black–Scholes transition kernel and two-time fundamental solution on `(0, ∞)`.

## Main results

* `integrableOn_Ioi_bsKernel_mul_iff`, `integral_Ioi_bsKernel_mul`,
  `integral_Ioi_bsKernel_mul_eq_gaussianReal`, `integral_Ioi_bsKernel_eq_one`,
  `integral_Ioi_bsKernel_mul_id`, `integral_Ioi_bsKernel_mul_one_add_le`:
  log-Gaussian change of variables and linear-growth moment bounds.
* `rpow_mul_gaussianPDFReal_le`, `integrable_abs_pow_mul_exp_mul_gaussianPDFReal`:
  Gaussian absorption and polynomial-exponential moment estimates.
* `hasDerivAt_bsKernel_spot`, `hasDerivAt_deriv_bsKernel_spot`, `contDiffOn_bsKernel_spot`,
  `hasDerivAt_bsKernel_dt`, `bsFundamentalSolution_pde`:
  spatial/temporal derivatives and backward Kolmogorov PDE identity.
* `integral_Ioi_deriv_bsKernel_eq_zero`, `integral_Ioi_abs_deriv_bsKernel_mul_one_add_le`,
  `integral_gaussianPDFReal_hermite_sub_eq_zero`, `setIntegral_tail_gaussianPDFReal_mul_le`,
  `abs_setIntegral_ball_gaussianPDFReal_hermite_sub_le`,
  `setIntegral_Ioi_abs_deriv_deriv_bsKernel_mul_one_add_tail_le`,
  `abs_setIntegral_Ioi_ball_deriv_deriv_bsKernel_le`,
  `hasDerivAt_integral_bsKernel_indicator_Ici_one`,
  `tendsto_deriv_integral_bsKernel_indicator_Ici_one_atTop`:
  weighted `L¹`, truncated second-derivative, and sharp `1 / √dt` blow-up estimates.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva,
  *Linear and Quasi-linear Equations of Parabolic Type*, AMS, 1968.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1998.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983.
-/

public section

namespace PaperLib.BlackScholesMild

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology ContDiff

/-! ### Section 1: Black–Scholes fundamental solution -/

/-- Log-spot drift mean `(β - σ² / 2) * dt` over elapsed time `dt`. -/
noncomputable def bsDriftMean (β σ dt : ℝ) : ℝ := (β - σ ^ 2 / 2) * dt

lemma bsDriftMean_def : bsDriftMean = fun β σ dt ↦ (β - σ ^ 2 / 2) * dt := by rfl

@[simp, grind =] lemma bsDriftMean_apply (β σ dt : ℝ) :
    bsDriftMean β σ dt = (β - σ ^ 2 / 2) * dt := by rfl

/-- Log-spot variance `σ² * dt` over elapsed time `dt`. -/
noncomputable def bsVar (σ dt : ℝ) : ℝ := σ ^ 2 * dt

lemma bsVar_def : bsVar = fun σ dt ↦ σ ^ 2 * dt := by rfl

@[simp, grind =] lemma bsVar_apply (σ dt : ℝ) : bsVar σ dt = σ ^ 2 * dt := by rfl

lemma bsVar_pos {σ dt : ℝ} (hσ : σ ≠ 0) (hdt : 0 < dt) : 0 < bsVar σ dt := by
  rw [bsVar_apply]; positivity

lemma bsVar_nonneg (σ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) : 0 ≤ bsVar σ dt := by
  rw [bsVar_apply]; positivity

lemma bsVar_toNNReal_ne_zero {σ dt : ℝ} (hσ : σ ≠ 0) (hdt : 0 < dt) :
    (bsVar σ dt).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (bsVar_pos hσ hdt)).ne'

lemma coe_bsVar_toNNReal (σ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    ((bsVar σ dt).toNNReal : ℝ) = σ ^ 2 * dt := Real.coe_toNNReal _ (bsVar_nonneg σ hdt)

/-- Standardized log-moneyness `(log (z / S) - (β - σ² / 2) * dt) / (σ * √dt)`. -/
noncomputable def bsZScore (β σ dt S z : ℝ) : ℝ :=
  (Real.log (z / S) - bsDriftMean β σ dt) / (σ * Real.sqrt dt)

lemma bsZScore_def : bsZScore = fun β σ dt S z ↦
    (Real.log (z / S) - bsDriftMean β σ dt) / (σ * Real.sqrt dt) := by rfl

@[simp, grind =] lemma bsZScore_apply (β σ dt S z : ℝ) : bsZScore β σ dt S z =
    (Real.log (z / S) - bsDriftMean β σ dt) / (σ * Real.sqrt dt) := by rfl

/-- Time-homogeneous Black–Scholes transition kernel on `(0, ∞)` extended by `0` off
`0 < dt ∧ σ ≠ 0 ∧ 0 < S ∧ 0 < z`. -/
noncomputable def bsKernel (β σ dt S z : ℝ) : ℝ :=
  if 0 < dt ∧ σ ≠ 0 ∧ 0 < S ∧ 0 < z then
    z⁻¹ * gaussianPDFReal (bsDriftMean β σ dt) (bsVar σ dt).toNNReal (Real.log (z / S)) else 0

lemma bsKernel_def : bsKernel = fun β σ dt S z ↦
    if 0 < dt ∧ σ ≠ 0 ∧ 0 < S ∧ 0 < z then
      z⁻¹ * gaussianPDFReal (bsDriftMean β σ dt) (bsVar σ dt).toNNReal (Real.log (z / S))
    else 0 := by rfl

@[simp, grind =] lemma bsKernel_apply (β σ dt S z : ℝ) : bsKernel β σ dt S z =
    if 0 < dt ∧ σ ≠ 0 ∧ 0 < S ∧ 0 < z then
      z⁻¹ * gaussianPDFReal (bsDriftMean β σ dt) (bsVar σ dt).toNNReal (Real.log (z / S))
    else 0 := by rfl

lemma bsKernel_of_pos {β σ dt S z : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    bsKernel β σ dt S z =
      z⁻¹ * gaussianPDFReal (bsDriftMean β σ dt) (bsVar σ dt).toNNReal (Real.log (z / S)) := by
  simp [hdt, hσ, hS, hz]

/-- Everywhere nonnegativity of `bsKernel`. -/
lemma bsKernel_nonneg (β σ dt S z : ℝ) : 0 ≤ bsKernel β σ dt S z := by
  rw [bsKernel_apply]; split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr h.2.2.2.le) (gaussianPDFReal_nonneg _ _ _)
  · exact le_rfl

/-- Strict positivity of `bsKernel` on `0 < dt ∧ σ ≠ 0 ∧ 0 < S ∧ 0 < z`. -/
lemma bsKernel_pos {β σ dt S z : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    0 < bsKernel β σ dt S z := by
  rw [bsKernel_of_pos hdt hσ hS hz]
  exact mul_pos (inv_pos.mpr hz) (gaussianPDFReal_pos _ _ _ (bsVar_toNNReal_ne_zero hσ hdt))

lemma bsKernel_eq_zero_of_dt_nonpos {β σ dt S z : ℝ} (hdt : dt ≤ 0) : bsKernel β σ dt S z = 0 := by
  simp [bsKernel_apply, hdt.not_gt]

lemma bsKernel_eq_zero_of_sigma_zero (β dt S z : ℝ) : bsKernel β 0 dt S z = 0 := by
  simp [bsKernel_apply]

lemma bsKernel_eq_zero_of_spot_nonpos {β σ dt S z : ℝ} (hS : S ≤ 0) : bsKernel β σ dt S z = 0 := by
  simp [bsKernel_apply, hS.not_gt]

lemma bsKernel_eq_zero_of_z_nonpos {β σ dt S z : ℝ} (hz : z ≤ 0) : bsKernel β σ dt S z = 0 := by
  simp [bsKernel_apply, hz.not_gt]

/-- Characterization of the zero locus of `bsKernel`. -/
lemma bsKernel_eq_zero_iff (β σ dt S z : ℝ) :
    bsKernel β σ dt S z = 0 ↔ ¬(0 < dt ∧ σ ≠ 0 ∧ 0 < S ∧ 0 < z) :=
  ⟨fun h0 hd ↦ (bsKernel_pos hd.1 hd.2.1 hd.2.2.1 hd.2.2.2).ne' h0, fun h ↦ by simp [h]⟩

/-- Closed-form exponential representation of `bsKernel` on `0 < dt, σ ≠ 0, 0 < S, 0 < z`. -/
lemma bsKernel_eq_exp {β σ dt S z : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    bsKernel β σ dt S z = (z * Real.sqrt (2 * Real.pi * σ ^ 2 * dt))⁻¹ *
      Real.exp (-((Real.log (z / S) - (β - σ ^ 2 / 2) * dt) ^ 2) / (2 * σ ^ 2 * dt)) := by
  rw [bsKernel_of_pos hdt hσ hS hz, gaussianPDFReal_def, coe_bsVar_toNNReal σ hdt.le,
    bsDriftMean_apply, mul_inv_rev]
  dsimp only
  have h1 : 2 * Real.pi * (σ ^ 2 * dt) = 2 * Real.pi * σ ^ 2 * dt := by ring
  have h2 : -(Real.log (z / S) - (β - σ ^ 2 / 2) * dt) ^ 2 / (2 * (σ ^ 2 * dt)) =
      -((Real.log (z / S) - (β - σ ^ 2 / 2) * dt) ^ 2) / (2 * σ ^ 2 * dt) := by ring
  rw [h1, h2]; ring

/-- Joint measurability of `bsKernel` in `(β, σ, dt, S, z)`. -/
lemma measurable_bsKernel :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ bsKernel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  simp_rw [bsKernel_def]
  have hm_dt : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) := by fun_prop
  have hm_sig : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := by fun_prop
  have hm_S : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1) := by fun_prop
  have hm_z : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2) := by fun_prop
  have hcond : MeasurableSet
      {p : ℝ × ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.1 ≠ 0 ∧ 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2} :=
    (measurableSet_lt measurable_const hm_dt).inter
      ((measurableSet_eq_fun hm_sig measurable_const).compl.inter
        ((measurableSet_lt measurable_const hm_S).inter
          (measurableSet_lt measurable_const hm_z)))
  refine Measurable.ite hcond ?_ measurable_const
  have hm_mean : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ bsDriftMean p.1 p.2.1 p.2.2.1) := by
    simp only [bsDriftMean_def]; fun_prop
  have hm_var : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ (bsVar p.2.1 p.2.2.1).toNNReal) := by
    simp only [bsVar_def]; fun_prop
  exact (measurable_inv.comp hm_z).mul (measurable_uncurry_gaussianPDFReal.comp
    (hm_mean.prodMk (hm_var.prodMk (hm_z.div hm_S).log)))

@[fun_prop] lemma measurable_bsKernel_z (β σ dt S : ℝ) : Measurable (bsKernel β σ dt S) :=
  measurable_bsKernel.comp (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

/-- Two-time Black–Scholes fundamental solution `bsKernel β σ (u - t) S z`. -/
noncomputable def bsFundamentalSolution (β σ t S u z : ℝ) : ℝ := bsKernel β σ (u - t) S z

lemma bsFundamentalSolution_def :
    bsFundamentalSolution = fun β σ t S u z ↦ bsKernel β σ (u - t) S z := by rfl

@[simp, grind =] lemma bsFundamentalSolution_apply (β σ t S u z : ℝ) :
    bsFundamentalSolution β σ t S u z = bsKernel β σ (u - t) S z := by rfl

/-- Everywhere nonnegativity of `bsFundamentalSolution`. -/
lemma bsFundamentalSolution_nonneg (β σ t S u z : ℝ) :
    0 ≤ bsFundamentalSolution β σ t S u z := bsKernel_nonneg β σ (u - t) S z

/-- Strict positivity of `bsFundamentalSolution` for `t < u`, `σ ≠ 0`, `0 < S`, `0 < z`. -/
lemma bsFundamentalSolution_pos {β σ t S u z : ℝ}
    (htu : t < u) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    0 < bsFundamentalSolution β σ t S u z := bsKernel_pos (sub_pos.mpr htu) hσ hS hz

/-- Vanishing of `bsFundamentalSolution` when `u ≤ t`. -/
lemma bsFundamentalSolution_eq_zero_of_le {β σ t S u z : ℝ} (hut : u ≤ t) :
    bsFundamentalSolution β σ t S u z = 0 := bsKernel_eq_zero_of_dt_nonpos (sub_nonpos.mpr hut)

/-- Closed-form exponential representation of `bsFundamentalSolution`. -/
lemma bsFundamentalSolution_eq_exp {β σ t S u z : ℝ}
    (htu : t < u) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    bsFundamentalSolution β σ t S u z = (z * Real.sqrt (2 * Real.pi * σ ^ 2 * (u - t)))⁻¹ *
      Real.exp (-((Real.log (z / S) - (β - σ ^ 2 / 2) * (u - t)) ^ 2) /
        (2 * σ ^ 2 * (u - t))) := bsKernel_eq_exp (sub_pos.mpr htu) hσ hS hz

/-- Joint measurability of `bsFundamentalSolution`. -/
lemma measurable_bsFundamentalSolution :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      bsFundamentalSolution p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  simp_rw [bsFundamentalSolution_def]
  exact measurable_bsKernel.comp (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
    (p.1, p.2.1, p.2.2.2.2.1 - p.2.2.1, p.2.2.2.1, p.2.2.2.2.2))

@[fun_prop] lemma measurable_bsFundamentalSolution_z (β σ t S u : ℝ) :
    Measurable (bsFundamentalSolution β σ t S u) := measurable_bsKernel_z β σ (u - t) S

/-! ### Section 2: Change-of-variables & Gaussian expectation bridge -/

lemma bsZScore_terminalSpot {β σ dt S : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (y : ℝ) :
    bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)) = y := by
  rw [bsZScore_apply, mul_div_cancel_left₀ _ hS.ne', Real.log_exp, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (mul_ne_zero hσ (Real.sqrt_pos.mpr hdt).ne')]

lemma terminalSpot_bsZScore {β σ dt S z : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * bsZScore β σ dt S z) = z := by
  rw [bsZScore_apply, mul_div_cancel₀ _ (mul_ne_zero hσ (Real.sqrt_pos.mpr hdt).ne'),
    add_sub_cancel, Real.exp_log (div_pos hz hS), mul_div_cancel₀ _ hS.ne']

lemma terminalSpot_eq (S β σ dt y : ℝ) : TauCeti.BlackScholes.terminalSpot S β σ dt y =
    S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y) := by
  rw [TauCeti.BlackScholes.terminalSpot_def, bsDriftMean_apply]

lemma bsKernel_eq_gaussianPDFReal_bsZScore {β σ dt S z : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) : bsKernel β σ dt S z =
      (z * |σ| * Real.sqrt dt)⁻¹ * gaussianPDFReal 0 1 (bsZScore β σ dt S z) := by
  rw [bsKernel_of_pos hdt hσ hS hz, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    coe_bsVar_toNNReal σ hdt.le,
    show Real.sqrt (σ ^ 2 * dt) = |σ| * Real.sqrt dt by
      rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs],
    bsZScore_apply, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  rcases lt_or_gt_of_ne hσ with hσ_neg | hσ_pos
  · rw [abs_of_neg hσ_neg, neg_mul]; simp_rw [div_neg, neg_sq]
    field_simp [hz.ne', hσ, (Real.sqrt_pos.mpr hdt).ne']
  · rw [abs_of_pos hσ_pos]; field_simp [hz.ne', hσ, (Real.sqrt_pos.mpr hdt).ne']

private lemma logGaussian_map_spec {β σ dt S : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    let f : ℝ → ℝ := fun y ↦ S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)
    (∀ y, HasDerivAt f ((σ * Real.sqrt dt) * f y) y) ∧ InjOn f Set.univ ∧
      f '' Set.univ = Set.Ioi 0 := by
  intro f
  refine ⟨fun y ↦ ?_, fun y₁ _ y₂ _ hy ↦ mul_left_cancel₀
    (mul_ne_zero hσ (Real.sqrt_pos.mpr hdt).ne')
    (add_left_cancel (Real.exp_injective (mul_left_cancel₀ hS.ne' hy))), ?_⟩
  · have hlin : HasDerivAt (fun u ↦ bsDriftMean β σ dt + σ * Real.sqrt dt * u)
        (σ * Real.sqrt dt) y := by
      simpa using ((hasDerivAt_id y).const_mul (σ * Real.sqrt dt)).const_add (bsDriftMean β σ dt)
    convert (hlin.exp).const_mul S using 1; simp only [f]; ring
  · ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ mul_pos hS (Real.exp_pos _),
      fun hz ↦ ⟨bsZScore β σ dt S z, terminalSpot_bsZScore hdt hσ hS hz⟩⟩

private lemma logGaussian_pullback_eq {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (φ : ℝ → ℝ) (y : ℝ) :
    let f : ℝ → ℝ := fun y ↦ S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)
    |σ * Real.sqrt dt * f y| • (bsKernel β σ dt S (f y) * φ (f y)) =
      gaussianPDFReal 0 1 y * φ (f y) := by
  intro f
  have hfy : 0 < f y := mul_pos hS (Real.exp_pos _)
  have hsqrt : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  rw [smul_eq_mul, bsKernel_eq_gaussianPDFReal_bsZScore hdt hσ hS hfy,
    bsZScore_terminalSpot hdt hσ hS y, abs_mul, abs_mul, abs_of_pos hsqrt, abs_of_pos hfy]
  field_simp [hfy.ne', abs_ne_zero.mpr hσ, hsqrt.ne']

/-- Integrability equivalence on `(0, ∞)` under log-Gaussian substitution. -/
lemma integrableOn_Ioi_bsKernel_mul_iff {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (φ : ℝ → ℝ) :
    IntegrableOn (fun z ↦ bsKernel β σ dt S z * φ z) (Set.Ioi 0) ↔
      Integrable (fun y ↦ gaussianPDFReal 0 1 y *
        φ (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y))) := by
  obtain ⟨hf_deriv, hf_inj, hf_img⟩ := logGaussian_map_spec (β := β) hdt hσ hS
  rw [← hf_img, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ (hf_deriv y).hasDerivWithinAt) hf_inj, integrableOn_univ]
  exact integrable_congr (ae_of_all _ fun y ↦ logGaussian_pullback_eq hdt hσ hS φ y)

/-- Integrability equivalence on `(0, ∞)` under `gaussianReal 0 1` and `terminalSpot`. -/
lemma integrableOn_Ioi_bsKernel_mul_iff_gaussianReal {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (φ : ℝ → ℝ) :
    IntegrableOn (fun z ↦ bsKernel β σ dt S z * φ z) (Set.Ioi 0) ↔
      Integrable (fun y ↦ φ (TauCeti.BlackScholes.terminalSpot S β σ dt y))
        (gaussianReal 0 1) := by
  rw [integrableOn_Ioi_bsKernel_mul_iff hdt hσ hS φ,
    TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [smul_eq_mul, terminalSpot_eq]

/-- Log-Gaussian change of variables on `(0, ∞)`. -/
lemma integral_Ioi_bsKernel_mul {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (φ : ℝ → ℝ) :
    ∫ z in Set.Ioi 0, bsKernel β σ dt S z * φ z = ∫ y : ℝ, gaussianPDFReal 0 1 y *
      φ (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)) := by
  obtain ⟨hf_deriv, hf_inj, hf_img⟩ := logGaussian_map_spec (β := β) hdt hσ hS
  rw [← hf_img, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ (hf_deriv y).hasDerivWithinAt) hf_inj, setIntegral_univ]
  exact integral_congr_ae (ae_of_all _ fun y ↦ logGaussian_pullback_eq hdt hσ hS φ y)

/-- Expectation bridge from `bsKernel` to `TauCeti.BlackScholes.terminalSpot`. -/
lemma integral_Ioi_bsKernel_mul_eq_gaussianReal {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (φ : ℝ → ℝ) :
    ∫ z in Set.Ioi 0, bsKernel β σ dt S z * φ z =
      ∫ y, φ (TauCeti.BlackScholes.terminalSpot S β σ dt y) ∂gaussianReal 0 1 := by
  rw [integral_Ioi_bsKernel_mul hdt hσ hS φ, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, terminalSpot_eq]

/-- Integrability of `bsKernel β σ dt S` on `(0, ∞)`. -/
lemma integrableOn_Ioi_bsKernel {β σ dt S : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (bsKernel β σ dt S) (Set.Ioi 0) := by
  simpa only [mul_one] using (integrableOn_Ioi_bsKernel_mul_iff_gaussianReal
    (β := β) hdt hσ hS (fun _ ↦ (1 : ℝ))).mpr (integrable_const 1)

/-- Zeroth moment: `∫ z in Set.Ioi 0, bsKernel β σ dt S z = 1`. -/
lemma integral_Ioi_bsKernel_eq_one {β σ dt S : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    ∫ z in Set.Ioi 0, bsKernel β σ dt S z = 1 := by
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    integral_Ioi_bsKernel_mul_eq_gaussianReal (β := β) hdt hσ hS (fun _ ↦ (1 : ℝ))

/-- Integrability of `z ↦ bsKernel β σ dt S z * z` on `(0, ∞)`. -/
lemma integrableOn_Ioi_bsKernel_mul_id {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (fun z ↦ bsKernel β σ dt S z * z) (Set.Ioi 0) :=
  (integrableOn_Ioi_bsKernel_mul_iff_gaussianReal hdt hσ hS id).mpr
    (TauCeti.BlackScholes.integrable_terminalSpot S β σ dt)

/-- First moment: `∫ z in Set.Ioi 0, bsKernel β σ dt S z * z = S * exp (β * dt)`. -/
lemma integral_Ioi_bsKernel_mul_id {β σ dt S : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    ∫ z in Set.Ioi 0, bsKernel β σ dt S z * z = S * Real.exp (β * dt) := by
  change ∫ z in Set.Ioi 0, bsKernel β σ dt S z * id z = S * Real.exp (β * dt)
  rw [integral_Ioi_bsKernel_mul_eq_gaussianReal hdt hσ hS id]
  simp_rw [id_eq]
  rw [← setIntegral_univ, TauCeti.BlackScholes.setIntegral_terminalSpot S β σ hdt.le,
    probReal_univ, mul_one]

/-- Integrability of `z ↦ bsKernel β σ dt S z * (1 + z)` on `(0, ∞)`. -/
lemma integrableOn_Ioi_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (fun z ↦ bsKernel β σ dt S z * (1 + z)) (Set.Ioi 0) :=
  ((integrableOn_Ioi_bsKernel (β := β) hdt hσ hS).add
    (integrableOn_Ioi_bsKernel_mul_id (β := β) hdt hσ hS)).congr_fun
    (fun z _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- Exact linear-growth integral `∫ z in Set.Ioi 0, bsKernel β σ dt S z * (1 + z)`. -/
lemma integral_Ioi_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    ∫ z in Set.Ioi 0, bsKernel β σ dt S z * (1 + z) = 1 + S * Real.exp (β * dt) := by
  have h := integral_add (integrableOn_Ioi_bsKernel (β := β) hdt hσ hS)
    (integrableOn_Ioi_bsKernel_mul_id (β := β) hdt hσ hS)
  rw [integral_Ioi_bsKernel_eq_one hdt hσ hS, integral_Ioi_bsKernel_mul_id hdt hσ hS] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring

/-- Linear-growth integrability criterion on `(0, ∞)`. -/
lemma integrableOn_Ioi_bsKernel_mul_of_linear_growth {β σ dt S C : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hφ_bound : ∀ z ∈ Set.Ioi 0, |φ z| ≤ C * (1 + z)) :
    IntegrableOn (fun z ↦ bsKernel β σ dt S z * φ z) (Set.Ioi 0) := by
  refine ((integrableOn_Ioi_bsKernel_mul_one_add (β := β) hdt hσ hS).const_mul (max C 0)).mono'
    (((measurable_bsKernel_z β σ dt S).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).mul hφ_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hK := bsKernel_nonneg β σ dt S z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
  calc bsKernel β σ dt S z * |φ z| ≤ bsKernel β σ dt S z * (C * (1 + z)) :=
        mul_le_mul_of_nonneg_left (hφ_bound z hz) hK
    _ ≤ bsKernel β σ dt S z * (max C 0 * (1 + z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith [mem_Ioi.mp hz])) hK
    _ = max C 0 * (bsKernel β σ dt S z * (1 + z)) := by ring

/-- Horizon-uniform linear-growth bound for `0 < dt ≤ T`, `σ ≠ 0`, `0 < S`. -/
lemma integral_Ioi_bsKernel_mul_one_add_le {β σ dt T S : ℝ}
    (hdt : 0 < dt) (hdtT : dt ≤ T) (hσ : σ ≠ 0) (hS : 0 < S) :
    ∫ z in Set.Ioi 0, bsKernel β σ dt S z * (1 + z) ≤ Real.exp (max β 0 * T) * (1 + S) := by
  rw [integral_Ioi_bsKernel_mul_one_add hdt hσ hS]
  have h_one : (1 : ℝ) ≤ Real.exp (max β 0 * T) :=
    Real.one_le_exp (mul_nonneg (le_max_right β 0) (hdt.le.trans hdtT))
  have h_exp : Real.exp (β * dt) ≤ Real.exp (max β 0 * T) := Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_max_left β 0) hdt.le).trans
      (mul_le_mul_of_nonneg_left hdtT (le_max_right β 0)))
  nlinarith

/-! ### Section 3: Gaussian absorption inequality & polynomial Gaussian moments -/

private lemma rpow_mul_exp_neg_le {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p) {u : ℝ} (hu : 0 ≤ u) :
    u ^ p * Real.exp (-α * u ^ 2) ≤
      1 + ((Nat.ceil (p / 2)).factorial : ℝ) / α ^ Nat.ceil (p / 2) := by
  set k : ℕ := Nat.ceil (p / 2)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hαk_pos : 0 < α ^ k := pow_pos hα k
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 := mul_le_mul (Real.rpow_le_one hu hu1 hp) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg u)))
      (Real.exp_pos _).le zero_le_one
    linarith [(div_pos hk_pos hαk_pos).le]
  · have hceil : p / 2 ≤ (k : ℝ) := Nat.le_ceil (p / 2)
    have hup : u ^ p ≤ (u ^ 2) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le hu1.le (show p ≤ ((2 * k : ℕ) : ℝ) by
        push_cast; linarith)).trans_eq (by rw [Real.rpow_natCast, pow_mul])
    have hexp_fac : α ^ k * (u ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (α * u ^ 2) := by
      simpa only [mul_pow] using
        Real.pow_div_factorial_le_exp (α * u ^ 2) (mul_nonneg hα.le (sq_nonneg u)) k
    have hu_fac : (u ^ 2) ^ k * Real.exp (-α * u ^ 2) ≤ (k.factorial : ℝ) / α ^ k := by
      rw [show -α * u ^ 2 = -(α * u ^ 2) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      calc (u ^ 2) ^ k = (k.factorial : ℝ) / α ^ k * (α ^ k * (u ^ 2) ^ k / (k.factorial : ℝ)) := by
            field_simp [hαk_pos.ne', hk_pos.ne']
        _ ≤ (k.factorial : ℝ) / α ^ k * Real.exp (α * u ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_fac (by positivity)
    linarith [mul_le_mul_of_nonneg_right hup (Real.exp_pos (-α * u ^ 2)).le]

/-- Explicit Gaussian absorption inequality for `0 < lam < lam0` and `0 ≤ p`. -/
lemma rpow_mul_gaussianPDFReal_le_explicit {lam lam0 p : ℝ}
    (hlam : 0 < lam) (hlam0 : lam < lam0) (hp : 0 ≤ p) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (|x| / Real.sqrt t) ^ p * gaussianPDFReal 0 (lam * t).toNNReal x ≤
      Real.sqrt (lam0 / lam) * (1 + ((Nat.ceil (p / 2)).factorial : ℝ) /
        ((lam0 - lam) / (2 * lam * lam0)) ^ Nat.ceil (p / 2)) *
        gaussianPDFReal 0 (lam0 * t).toNNReal x := by
  have hlam0_pos : 0 < lam0 := hlam.trans hlam0
  set u : ℝ := |x| / Real.sqrt t
  set α : ℝ := (lam0 - lam) / (2 * lam * lam0)
  have hα : 0 < α := div_pos (sub_pos.mpr hlam0) (by positivity)
  rw [gaussianPDFReal_def, gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  simp only [sub_zero]
  have hsqrt_ratio : (Real.sqrt (2 * Real.pi * (lam * t)))⁻¹ =
      Real.sqrt (lam0 / lam) * (Real.sqrt (2 * Real.pi * (lam0 * t)))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (div_pos hlam0_pos hlam).le]
    congr 1; field_simp [hlam.ne', hlam0_pos.ne', ht.ne']
  have hexp_split : Real.exp (-x ^ 2 / (2 * (lam * t))) =
      Real.exp (-α * u ^ 2) * Real.exp (-x ^ 2 / (2 * (lam0 * t))) := by
    rw [← Real.exp_add]; congr 1
    rw [show u ^ 2 = x ^ 2 / t by rw [div_pow, sq_abs, Real.sq_sqrt ht.le]]
    simp only [α]; field_simp [hlam.ne', hlam0_pos.ne', ht.ne']; ring
  rw [hsqrt_ratio, hexp_split]
  have h_abs := rpow_mul_exp_neg_le hα hp (div_nonneg (abs_nonneg x) (Real.sqrt_nonneg t))
  have h_pdf_pos : 0 ≤ (Real.sqrt (2 * Real.pi * (lam0 * t)))⁻¹ *
      Real.exp (-x ^ 2 / (2 * (lam0 * t))) := by positivity
  calc u ^ p * (Real.sqrt (lam0 / lam) * (Real.sqrt (2 * Real.pi * (lam0 * t)))⁻¹ *
        (Real.exp (-α * u ^ 2) * Real.exp (-x ^ 2 / (2 * (lam0 * t)))))
      = Real.sqrt (lam0 / lam) * (u ^ p * Real.exp (-α * u ^ 2)) *
          ((Real.sqrt (2 * Real.pi * (lam0 * t)))⁻¹ * Real.exp (-x ^ 2 / (2 * (lam0 * t)))) := by
        ring
    _ ≤ Real.sqrt (lam0 / lam) *
          (1 + ((Nat.ceil (p / 2)).factorial : ℝ) / α ^ Nat.ceil (p / 2)) *
          ((Real.sqrt (2 * Real.pi * (lam0 * t)))⁻¹ * Real.exp (-x ^ 2 / (2 * (lam0 * t)))) := by
        gcongr

/-- Gaussian absorption inequality: for `0 < lam < lam0` and `0 ≤ p`, there exists `C > 0`
such that `(|x| / √t)^p * gaussianPDFReal 0 (lam * t).toNNReal x` is at most
`C * gaussianPDFReal 0 (lam0 * t).toNNReal x` for all `t > 0` and `x : ℝ`. -/
lemma rpow_mul_gaussianPDFReal_le {lam lam0 p : ℝ}
    (hlam : 0 < lam) (hlam0 : lam < lam0) (hp : 0 ≤ p) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      (|x| / Real.sqrt t) ^ p * gaussianPDFReal 0 (lam * t).toNNReal x ≤
        C * gaussianPDFReal 0 (lam0 * t).toNNReal x := by
  have hlam0_pos : 0 < lam0 := hlam.trans hlam0
  refine ⟨Real.sqrt (lam0 / lam) * (1 + ((Nat.ceil (p / 2)).factorial : ℝ) /
    ((lam0 - lam) / (2 * lam * lam0)) ^ Nat.ceil (p / 2)), by positivity,
    fun ht x ↦ rpow_mul_gaussianPDFReal_le_explicit hlam hlam0 hp ht x⟩

private lemma gaussianPDFReal_zero_one_mul_exp (a y : ℝ) :
    Real.exp (a * y) * gaussianPDFReal 0 1 y = Real.exp (a ^ 2 / 2) * gaussianPDFReal a 1 y := by
  have h := TauCeti.Probability.gaussianPDFReal_mul_exp_div_mgf 0 1 a y
  simp only [NNReal.coe_one, zero_mul, one_mul, zero_add] at h
  rw [mul_comm (Real.exp (a * y)), ← h]; field_simp

private lemma integrable_abs_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ k) (gaussianReal m v) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · simpa only [id_eq, Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ := m) (v := v)
      (k : ℝ≥0∞) (by simp)).integrable_norm_pow (Nat.cast_ne_zero.mpr hk)

private lemma integrable_abs_pow_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y - m| ^ k) (gaussianReal m v) := by
  have hmap : (gaussianReal m v).map (fun y ↦ y - m) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := m) (v := v) m
  have h0 : Integrable (fun x : ℝ ↦ |x| ^ k) ((gaussianReal m v).map (fun y ↦ y - m)) := by
    rw [hmap]; exact integrable_abs_pow_gaussianReal 0 v k
  exact (integrable_map_measure (f := fun y ↦ y - m) (g := fun x ↦ |x| ^ k)
    (by fun_prop) (by fun_prop)).mp h0

private lemma integral_abs_gaussianReal_le (m : ℝ) (v : ℝ≥0) :
    ∫ y : ℝ, |y| ∂gaussianReal m v ≤ |m| + Real.sqrt v := by
  have hint_cen : Integrable (fun y : ℝ ↦ |y - m|) (gaussianReal m v) := by
    simpa only [pow_one] using integrable_abs_pow_sub_gaussianReal m v 1
  have hadd : Integrable (fun y : ℝ ↦ |y - m| + |m|) (gaussianReal m v) :=
    hint_cen.add (integrable_const |m|)
  have hmono : ∫ y : ℝ, |y| ∂gaussianReal m v ≤ ∫ y : ℝ, (|y - m| + |m|) ∂gaussianReal m v :=
    integral_mono (TauCeti.Probability.integrable_abs_gaussianReal m v) hadd
      fun y ↦ by calc |y| = |(y - m) + m| := by ring_nf
        _ ≤ |y - m| + |m| := abs_add_le _ _
  have hcen_eq : ∫ y : ℝ, |y - m| ∂gaussianReal m v = ∫ y : ℝ, |y| ∂gaussianReal 0 v := by
    rw [← integral_map (by fun_prop) (by fun_prop)]; simp [gaussianReal_map_sub_const]
  have hcen_le : ∫ y : ℝ, |y| ∂gaussianReal 0 v ≤ Real.sqrt v := by
    rw [TauCeti.Probability.integral_abs_gaussianReal v]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.two_le_pi, NNReal.coe_nonneg v]
  rw [integral_add (f := fun y ↦ |y - m|) (g := fun _ ↦ |m|) hint_cen (integrable_const |m|),
    integral_const, probReal_univ, one_smul] at hmono
  linarith [hcen_eq ▸ hcen_le]

/-- Integrability of `y ↦ |y|^k * exp (a * y) * gaussianPDFReal 0 1 y`. -/
lemma integrable_abs_pow_mul_exp_mul_gaussianPDFReal (k : ℕ) (a : ℝ) :
    Integrable (fun y ↦ |y| ^ k * Real.exp (a * y) * gaussianPDFReal 0 1 y) := by
  have hpow := integrable_abs_pow_gaussianReal a 1 k
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at hpow
  refine (hpow.const_mul (Real.exp (a ^ 2 / 2))).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_assoc, gaussianPDFReal_zero_one_mul_exp a y]; ring

/-- Integrability of `y ↦ |y|^k * exp (a * |y|) * gaussianPDFReal 0 1 y`. -/
lemma integrable_abs_pow_mul_exp_abs_mul_gaussianPDFReal (k : ℕ) (a : ℝ) :
    Integrable (fun y ↦ |y| ^ k * Real.exp (a * |y|) * gaussianPDFReal 0 1 y) := by
  refine ((integrable_abs_pow_mul_exp_mul_gaussianPDFReal k |a|).add
    (integrable_abs_pow_mul_exp_mul_gaussianPDFReal k (-|a|))).mono' (by fun_prop)
    (ae_of_all _ fun y ↦ ?_)
  have hpdf : 0 ≤ gaussianPDFReal 0 1 y := gaussianPDFReal_nonneg 0 1 y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp_le : Real.exp (a * |y|) ≤ Real.exp (|a| * y) + Real.exp ((-|a|) * y) := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg y)
    rcases le_or_gt 0 y with hy | hy
    · have h1' : a * |y| ≤ |a| * y := by simpa [abs_of_nonneg hy] using h1
      exact (Real.exp_le_exp.mpr h1').trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have h1' : a * |y| ≤ (-|a|) * y := by
        rw [abs_of_neg hy] at h1 ⊢; linarith [show (-|a|) * y = |a| * (-y) by ring]
      exact (Real.exp_le_exp.mpr h1').trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (abs_nonneg y) k)) hpdf
  dsimp only [Pi.add_apply]; linarith

/-- Exact Gaussian exponential moment `∫ y, exp (a * y) * gaussianPDFReal 0 1 y = exp (a² / 2)`. -/
lemma integral_exp_mul_gaussianPDFReal (a : ℝ) :
    ∫ y : ℝ, Real.exp (a * y) * gaussianPDFReal 0 1 y = Real.exp (a ^ 2 / 2) := by
  simp_rw [gaussianPDFReal_zero_one_mul_exp]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one a one_ne_zero, mul_one]

/-- Exact Gaussian second exponential-polynomial moment `exp (a² / 2) * (1 + a²)`. -/
lemma integral_sq_mul_exp_mul_gaussianPDFReal (a : ℝ) :
    ∫ y : ℝ, y ^ 2 * Real.exp (a * y) * gaussianPDFReal 0 1 y =
      Real.exp (a ^ 2 / 2) * (1 + a ^ 2) := by
  rw [show (fun y : ℝ ↦ y ^ 2 * Real.exp (a * y) * gaussianPDFReal 0 1 y) =
      fun y ↦ Real.exp (a ^ 2 / 2) * (gaussianPDFReal a 1 y * y ^ 2) from
    funext fun y ↦ by rw [mul_assoc, gaussianPDFReal_zero_one_mul_exp a y]; ring,
    integral_const_mul, show ∫ y : ℝ, gaussianPDFReal a 1 y * y ^ 2 =
      ∫ y : ℝ, y ^ 2 ∂gaussianReal a 1 from by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp_rw [smul_eq_mul],
    TauCeti.Probability.integral_sq_gaussianReal a 1]
  simp [add_comm]

/-- Uniform first exponential-polynomial moment bound over `|a| ≤ A`. -/
lemma integral_abs_mul_exp_mul_gaussianPDFReal_le {a A : ℝ} (ha : |a| ≤ A) :
    ∫ y : ℝ, |y| * Real.exp (a * y) * gaussianPDFReal 0 1 y ≤ Real.exp (A ^ 2 / 2) * (A + 1) := by
  have ha_sq : a ^ 2 / 2 ≤ A ^ 2 / 2 := by nlinarith [abs_nonneg a, sq_abs a]
  rw [show (fun y : ℝ ↦ |y| * Real.exp (a * y) * gaussianPDFReal 0 1 y) =
      fun y ↦ Real.exp (a ^ 2 / 2) * (gaussianPDFReal a 1 y * |y|) from
    funext fun y ↦ by rw [mul_assoc, gaussianPDFReal_zero_one_mul_exp a y]; ring,
    integral_const_mul, show ∫ y : ℝ, gaussianPDFReal a 1 y * |y| =
      ∫ y : ℝ, |y| ∂gaussianReal a 1 from by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp_rw [smul_eq_mul]]
  have h1 := integral_abs_gaussianReal_le a 1
  simp only [NNReal.coe_one, Real.sqrt_one] at h1
  calc Real.exp (a ^ 2 / 2) * ∫ y : ℝ, |y| ∂gaussianReal a 1
      ≤ Real.exp (a ^ 2 / 2) * (A + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (A ^ 2 / 2) * (A + 1) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha_sq) (by linarith [abs_nonneg a])

/-- Uniform `k`-th exponential-polynomial moment bound over `|a| ≤ A`. -/
lemma integral_abs_pow_mul_exp_mul_gaussianPDFReal_le (k : ℕ) {a A : ℝ} (ha : |a| ≤ A) :
    ∫ y : ℝ, |y| ^ k * Real.exp (a * y) * gaussianPDFReal 0 1 y ≤ Real.exp (A ^ 2 / 2) *
      (2 ^ k * ((∫ y : ℝ, |y| ^ k * gaussianPDFReal 0 1 y) + A ^ k)) := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have ha_sq : a ^ 2 / 2 ≤ A ^ 2 / 2 := by nlinarith [abs_nonneg a, sq_abs a]
  rw [show (fun y : ℝ ↦ |y| ^ k * Real.exp (a * y) * gaussianPDFReal 0 1 y) =
      fun y ↦ Real.exp (a ^ 2 / 2) * (gaussianPDFReal a 1 y * |y| ^ k) from
    funext fun y ↦ by rw [mul_assoc, gaussianPDFReal_zero_one_mul_exp a y]; ring,
    integral_const_mul, show ∫ y : ℝ, gaussianPDFReal a 1 y * |y| ^ k =
      ∫ y : ℝ, |y| ^ k ∂gaussianReal a 1 from by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp_rw [smul_eq_mul]]
  have hpow_le : ∀ y : ℝ, |y| ^ k ≤ 2 ^ k * (|y - a| ^ k + A ^ k) := fun y ↦ by
    have h1 : |y| ≤ |y - a| + A := by
      calc |y| = |(y - a) + a| := by ring_nf
        _ ≤ |y - a| + |a| := abs_add_le _ _
        _ ≤ |y - a| + A := by linarith
    have h3 : (max |y - a| A) ^ k ≤ |y - a| ^ k + A ^ k := by
      rcases le_total |y - a| A with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) k)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hA k)
    calc |y| ^ k ≤ (2 * max |y - a| A) ^ k := pow_le_pow_left₀ (abs_nonneg y)
          (h1.trans (by linarith [le_max_left |y - a| A, le_max_right |y - a| A])) k
      _ = 2 ^ k * (max |y - a| A) ^ k := mul_pow 2 _ k
      _ ≤ 2 ^ k * (|y - a| ^ k + A ^ k) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hcen_eq : ∫ y : ℝ, |y - a| ^ k ∂gaussianReal a 1 =
      ∫ y : ℝ, |y| ^ k * gaussianPDFReal 0 1 y := by
    rw [TauCeti.Probability.integral_abs_sub_pow_gaussianReal a 1 k,
      ← TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 k,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
  have hadd : Integrable (fun y : ℝ ↦ 2 ^ k * (|y - a| ^ k + A ^ k)) (gaussianReal a 1) :=
    ((integrable_abs_pow_sub_gaussianReal a 1 k).add (integrable_const _)).const_mul _
  have hmono : ∫ y : ℝ, |y| ^ k ∂gaussianReal a 1 ≤
      2 ^ k * ((∫ y : ℝ, |y| ^ k * gaussianPDFReal 0 1 y) + A ^ k) := by
    calc ∫ y : ℝ, |y| ^ k ∂gaussianReal a 1
        ≤ ∫ y : ℝ, 2 ^ k * (|y - a| ^ k + A ^ k) ∂gaussianReal a 1 :=
          integral_mono (integrable_abs_pow_gaussianReal a 1 k) hadd hpow_le
      _ = 2 ^ k * ((∫ y : ℝ, |y - a| ^ k ∂gaussianReal a 1) + A ^ k) := by
          rw [integral_const_mul, integral_add (f := fun y ↦ |y - a| ^ k) (g := fun _ ↦ A ^ k)
            (integrable_abs_pow_sub_gaussianReal a 1 k) (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ = _ := by rw [hcen_eq]
  have h_int_nonneg : 0 ≤ ∫ y : ℝ, |y| ^ k * gaussianPDFReal 0 1 y :=
    integral_nonneg fun y ↦ mul_nonneg (pow_nonneg (abs_nonneg y) k) (gaussianPDFReal_nonneg _ _ _)
  calc Real.exp (a ^ 2 / 2) * ∫ y : ℝ, |y| ^ k ∂gaussianReal a 1
      ≤ Real.exp (a ^ 2 / 2) * (2 ^ k * ((∫ y : ℝ, |y| ^ k * gaussianPDFReal 0 1 y) + A ^ k)) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ ≤ Real.exp (A ^ 2 / 2) * (2 ^ k * ((∫ y : ℝ, |y| ^ k * gaussianPDFReal 0 1 y) + A ^ k)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha_sq)
          (mul_nonneg (by positivity) (add_nonneg h_int_nonneg (pow_nonneg hA k)))

/-! ### Section 4: Spatial derivatives, smoothness, and Kolmogorov PDE -/

private lemma hasDerivAt_log_div_spot {S z : ℝ} (hS : 0 < S) (hz : 0 < z) :
    HasDerivAt (fun s ↦ Real.log (z / s)) (-S⁻¹) S := by
  refine (((hasDerivAt_inv hS.ne').const_mul z).log
    (mul_pos hz (inv_pos.mpr hS)).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
  field_simp [hS.ne', hz.ne']

lemma hasDerivAt_bsZScore_spot (β σ dt : ℝ) {S z : ℝ} (hS : 0 < S) (hz : 0 < z) :
    HasDerivAt (fun s ↦ bsZScore β σ dt s z) (-1 / (S * σ * Real.sqrt dt)) S := by
  refine (((hasDerivAt_log_div_spot hS hz).sub_const (bsDriftMean β σ dt)).div_const
    (σ * Real.sqrt dt)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [bsZScore_apply]) |>.congr_deriv ?_
  rcases eq_or_ne (σ * Real.sqrt dt) 0 with h0 | h0
  · simp [h0, mul_assoc]
  · field_simp [hS.ne', h0]

/-- First spatial derivative of `bsKernel` in spot `S > 0`. -/
lemma hasDerivAt_bsKernel_spot {β σ dt S z : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    HasDerivAt (fun s ↦ bsKernel β σ dt s z)
      (bsKernel β σ dt S z * bsZScore β σ dt S z / (S * σ * Real.sqrt dt)) S := by
  have heq : ∀ᶠ s in 𝓝 S, bsKernel β σ dt s z =
      (z * |σ| * Real.sqrt dt)⁻¹ * gaussianPDFReal 0 1 (bsZScore β σ dt s z) := by
    filter_upwards [Ioi_mem_nhds hS] with s hs
    exact bsKernel_eq_gaussianPDFReal_bsZScore hdt hσ hs hz
  have h1 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (bsZScore β σ dt S z)
  have hpdf := h1.comp S (hasDerivAt_bsZScore_spot β σ dt hS hz)
  refine ((hpdf.const_mul (z * |σ| * Real.sqrt dt)⁻¹).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [bsKernel_eq_gaussianPDFReal_bsZScore hdt hσ hS hz]
  simp only [sub_zero, NNReal.coe_one, div_one]; ring

/-- Value of `deriv (fun s ↦ bsKernel β σ dt s z) S` on `0 < dt, σ ≠ 0, 0 < S, 0 < z`. -/
lemma deriv_bsKernel_spot {β σ dt S z : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    deriv (fun s ↦ bsKernel β σ dt s z) S =
      bsKernel β σ dt S z * bsZScore β σ dt S z / (S * σ * Real.sqrt dt) :=
  (hasDerivAt_bsKernel_spot hdt hσ hS hz).deriv

/-- Second spatial derivative of `bsKernel` in spot `S > 0`. -/
lemma hasDerivAt_deriv_bsKernel_spot {β σ dt S z : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ bsKernel β σ dt u z) s)
      (bsKernel β σ dt S z *
        (bsZScore β σ dt S z ^ 2 - 1 - σ * Real.sqrt dt * bsZScore β σ dt S z) /
          (S ^ 2 * σ ^ 2 * dt)) S := by
  have hsqrt_pos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have hprod := (((hasDerivAt_bsKernel_spot (β := β) hdt hσ hS hz).mul
    (hasDerivAt_bsZScore_spot β σ dt hS hz)).mul (hasDerivAt_inv hS.ne')).div_const
    (σ * Real.sqrt dt)
  have heq : ∀ᶠ s in 𝓝 S, deriv (fun u ↦ bsKernel β σ dt u z) s =
      bsKernel β σ dt s z * bsZScore β σ dt s z * s⁻¹ / (σ * Real.sqrt dt) := by
    filter_upwards [Ioi_mem_nhds hS] with s hs; rw [deriv_bsKernel_spot hdt hσ hs hz]; ring
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hsq : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt.le
  simp only [Pi.mul_apply]; field_simp [hS.ne', hσ, hsqrt_pos.ne', hdt.ne']; rw [hsq]; ring

/-- Value of `deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S` on `0 < dt, σ ≠ 0, 0 < S, 0 < z`. -/
lemma deriv_deriv_bsKernel_spot {β σ dt S z : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S = bsKernel β σ dt S z *
      (bsZScore β σ dt S z ^ 2 - 1 - σ * Real.sqrt dt * bsZScore β σ dt S z) /
        (S ^ 2 * σ ^ 2 * dt) := (hasDerivAt_deriv_bsKernel_spot hdt hσ hS hz).deriv

/-- Order-`n` smoothness of `s ↦ bsKernel β σ dt s z` on `(0, ∞)`. -/
lemma contDiffOn_bsKernel_spot_with (n : WithTop ℕ∞) (β σ dt z : ℝ) :
    ContDiffOn ℝ n (fun s ↦ bsKernel β σ dt s z) (Set.Ioi 0) := by
  by_cases hdom : 0 < dt ∧ σ ≠ 0 ∧ 0 < z
  · refine ContDiffOn.congr ?_ fun s hs ↦ bsKernel_of_pos hdom.1 hdom.2.1 hs hdom.2.2
    exact contDiffOn_const.mul ((TauCeti.Probability.contDiff_gaussianPDFReal _ _).comp_contDiffOn
      (ContDiffOn.log (contDiffOn_const.div contDiffOn_id fun _ hs ↦ hs.ne')
        fun _ hs ↦ (div_pos hdom.2.2 hs).ne'))
  · exact contDiffOn_const.congr fun s _ ↦ (bsKernel_eq_zero_iff _ _ _ _ _).mpr
      fun h ↦ hdom ⟨h.1, h.2.1, h.2.2.2⟩

/-- `C²` smoothness of `s ↦ bsKernel β σ dt s z` on `(0, ∞)`. -/
lemma contDiffOn_bsKernel_spot (β σ dt z : ℝ) :
    ContDiffOn ℝ 2 (fun s ↦ bsKernel β σ dt s z) (Set.Ioi 0) :=
  contDiffOn_bsKernel_spot_with 2 β σ dt z

/-- Temporal derivative of `τ ↦ bsKernel β σ τ S z` at `τ = dt > 0`. -/
lemma hasDerivAt_bsKernel_dt {β σ dt S z : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    HasDerivAt (fun τ ↦ bsKernel β σ τ S z) (bsKernel β σ dt S z *
      ((bsZScore β σ dt S z ^ 2 - 1) / (2 * dt) +
        (β - σ ^ 2 / 2) * bsZScore β σ dt S z / (σ * Real.sqrt dt))) dt := by
  have hsqrt_pos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have hden : σ * Real.sqrt dt ≠ 0 := mul_ne_zero hσ hsqrt_pos.ne'
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt.le
  have heq : ∀ᶠ τ in 𝓝 dt, bsKernel β σ τ S z = (z * |σ| * Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt τ)⁻¹ * Real.exp (-(bsZScore β σ τ S z) ^ 2 / 2) := by
    filter_upwards [Ioi_mem_nhds hdt] with τ hτ
    rw [bsKernel_eq_gaussianPDFReal_bsZScore hτ hσ hS hz,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    field_simp [hz.ne', abs_ne_zero.mpr hσ, (Real.sqrt_pos.mpr hτ).ne', h2pi]
  have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt dt)) dt := hasDerivAt_sqrt hdt.ne'
  have hinv_sqrt : HasDerivAt (fun τ ↦ (Real.sqrt τ)⁻¹) (-(2 * dt * Real.sqrt dt)⁻¹) dt := by
    refine (hsqrt_deriv.inv hsqrt_pos.ne').congr_deriv ?_
    field_simp [hsqrt_pos.ne', hdt.ne']; rw [hsq]
  have hw_deriv : HasDerivAt (fun τ ↦ bsZScore β σ τ S z)
      (-(β - σ ^ 2 / 2) / (σ * Real.sqrt dt) - bsZScore β σ dt S z / (2 * dt)) dt := by
    have hnum : HasDerivAt (fun τ ↦ Real.log (z / S) - (β - σ ^ 2 / 2) * τ)
        (-(β - σ ^ 2 / 2)) dt :=
      (((hasDerivAt_id dt).const_mul (β - σ ^ 2 / 2)).const_sub (Real.log (z / S))).congr_deriv
        (by ring)
    refine ((hnum.div (hsqrt_deriv.const_mul σ) hden).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [bsZScore_apply, bsDriftMean_apply])).congr_deriv ?_
    rw [bsZScore_apply, bsDriftMean_apply]
    field_simp [hσ, hsqrt_pos.ne', hdt.ne']; rw [hsq]
  have hexp_deriv : HasDerivAt (fun τ ↦ Real.exp (-(bsZScore β σ τ S z) ^ 2 / 2))
      (Real.exp (-(bsZScore β σ dt S z) ^ 2 / 2) * (-bsZScore β σ dt S z *
        (-(β - σ ^ 2 / 2) / (σ * Real.sqrt dt) - bsZScore β σ dt S z / (2 * dt)))) dt := by
    refine (((hw_deriv.pow 2).neg).div_const 2).exp.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]; ring
  refine (((hinv_sqrt.const_mul (z * |σ| * Real.sqrt (2 * Real.pi))⁻¹).mul
    hexp_deriv).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [heq.self_of_nhds]
  field_simp [hz.ne', abs_ne_zero.mpr hσ, hsqrt_pos.ne', hdt.ne', hσ, h2pi]; ring

/-- Value of `deriv (fun τ ↦ bsKernel β σ τ S z) dt` on `0 < dt, σ ≠ 0, 0 < S, 0 < z`. -/
lemma deriv_bsKernel_dt {β σ dt S z : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    deriv (fun τ ↦ bsKernel β σ τ S z) dt = bsKernel β σ dt S z *
      ((bsZScore β σ dt S z ^ 2 - 1) / (2 * dt) +
        (β - σ ^ 2 / 2) * bsZScore β σ dt S z / (σ * Real.sqrt dt)) :=
  (hasDerivAt_bsKernel_dt hdt hσ hS hz).deriv

/-- **Backward Kolmogorov equation** for `bsFundamentalSolution`. -/
theorem bsFundamentalSolution_pde {β σ t S u z : ℝ}
    (htu : t < u) (hσ : σ ≠ 0) (hS : 0 < S) (hz : 0 < z) :
    deriv (fun τ ↦ bsFundamentalSolution β σ τ S u z) t +
      β * S * deriv (fun s ↦ bsFundamentalSolution β σ t s u z) S +
      (1 / 2) * σ ^ 2 * S ^ 2 *
        deriv (deriv (fun s ↦ bsFundamentalSolution β σ t s u z)) S = 0 := by
  have hdt : 0 < u - t := sub_pos.mpr htu
  have ht_deriv : HasDerivAt (fun τ ↦ bsFundamentalSolution β σ τ S u z)
      (-(bsKernel β σ (u - t) S z *
        ((bsZScore β σ (u - t) S z ^ 2 - 1) / (2 * (u - t)) +
          (β - σ ^ 2 / 2) * bsZScore β σ (u - t) S z / (σ * Real.sqrt (u - t))))) t := by
    simpa only [bsFundamentalSolution_apply, neg_mul] using
      (hasDerivAt_bsKernel_dt (β := β) (S := S) (z := z) hdt hσ hS hz).comp_const_sub u t
  rw [ht_deriv.deriv]; simp only [bsFundamentalSolution_apply]
  rw [deriv_bsKernel_spot hdt hσ hS hz, deriv_deriv_bsKernel_spot hdt hσ hS hz]
  have hsqrt_pos : 0 < Real.sqrt (u - t) := Real.sqrt_pos.mpr hdt
  have hsq : Real.sqrt (u - t) ^ 2 = u - t := Real.sq_sqrt hdt.le
  field_simp [hS.ne', hσ, hdt.ne', hsqrt_pos.ne']; ring_nf; rw [hsq]; ring

/-! ### Section 5: Kernel derivative integral identities, tail bounds & sharpness witnesses -/

private lemma eqOn_Ioi_deriv_bsKernel {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    EqOn (fun z ↦ deriv (fun s ↦ bsKernel β σ dt s z) S)
      (fun z ↦ bsKernel β σ dt S z * (bsZScore β σ dt S z / (S * σ * Real.sqrt dt)))
      (Set.Ioi 0) := fun z hz ↦ by dsimp only; rw [deriv_bsKernel_spot hdt hσ hS hz]; ring

private lemma eqOn_Ioi_abs_deriv_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    EqOn (fun z ↦ |deriv (fun s ↦ bsKernel β σ dt s z) S| * (1 + z))
      (fun z ↦ bsKernel β σ dt S z *
        (|bsZScore β σ dt S z| / (S * |σ| * Real.sqrt dt) * (1 + z))) (Set.Ioi 0) := fun z hz ↦ by
  dsimp only
  rw [deriv_bsKernel_spot hdt hσ hS hz, abs_div, abs_mul, abs_of_pos (bsKernel_pos hdt hσ hS hz),
    abs_mul, abs_mul, abs_of_pos hS, abs_of_pos (Real.sqrt_pos.mpr hdt)]; ring

private lemma abs_hermite_sub_le (a y : ℝ) : |y ^ 2 - 1 - a * y| ≤ y ^ 2 + 1 + |a| * |y| := by
  calc |y ^ 2 - 1 - a * y| ≤ |y ^ 2 - 1| + |a * y| := abs_sub _ _
    _ ≤ (|y ^ 2| + |1|) + |a| * |y| := by rw [abs_mul]; gcongr; exact abs_sub _ _
    _ = y ^ 2 + 1 + |a| * |y| := by rw [abs_of_nonneg (sq_nonneg y), abs_one]

/-- Integrability of `z ↦ deriv (fun s ↦ bsKernel β σ dt s z) S` on `(0, ∞)`. -/
lemma integrableOn_Ioi_deriv_bsKernel {β σ dt S : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (fun z ↦ deriv (fun s ↦ bsKernel β σ dt s z) S) (Set.Ioi 0) := by
  rw [integrableOn_congr_fun (eqOn_Ioi_deriv_bsKernel hdt hσ hS) measurableSet_Ioi,
    integrableOn_Ioi_bsKernel_mul_iff hdt hσ hS]
  rw [show (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      (bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)) /
        (S * σ * Real.sqrt dt))) =
      fun y ↦ (S * σ * Real.sqrt dt)⁻¹ * (y * gaussianPDFReal 0 1 y) from
    funext fun y ↦ by rw [bsZScore_terminalSpot hdt hσ hS y]; ring]
  have h1 : Integrable (fun y : ℝ ↦ y * gaussianPDFReal 0 1 y) := by
    have hpow := integrable_abs_pow_gaussianReal 0 1 1
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at hpow
    refine hpow.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, smul_eq_mul, pow_one, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 y), mul_comm]
  exact h1.const_mul _

/-- First spatial derivative integral cancellation on `(0, ∞)`. -/
lemma integral_Ioi_deriv_bsKernel_eq_zero {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    ∫ z in Set.Ioi 0, deriv (fun s ↦ bsKernel β σ dt s z) S = 0 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_Ioi_deriv_bsKernel hdt hσ hS),
    integral_Ioi_bsKernel_mul hdt hσ hS,
    show (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      (bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)) /
        (S * σ * Real.sqrt dt))) =
      fun y ↦ (S * σ * Real.sqrt dt)⁻¹ * (gaussianPDFReal 0 1 y * y) from
    funext fun y ↦ by rw [bsZScore_terminalSpot hdt hσ hS y]; ring, integral_const_mul]
  have hmean : ∫ y : ℝ, gaussianPDFReal 0 1 y * y = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    simpa only [smul_eq_mul, id_eq] using h
  rw [hmean, mul_zero]

/-- Weighted `L¹` integrability of `|∂_S bsKernel β σ dt S z| * (1 + z)` on `(0, ∞)`. -/
lemma integrableOn_Ioi_abs_deriv_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (fun z ↦ |deriv (fun s ↦ bsKernel β σ dt s z) S| * (1 + z)) (Set.Ioi 0) := by
  rw [integrableOn_congr_fun (eqOn_Ioi_abs_deriv_bsKernel_mul_one_add hdt hσ hS) measurableSet_Ioi,
    integrableOn_Ioi_bsKernel_mul_iff hdt hσ hS]
  rw [show (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      (|bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y))| /
        (S * |σ| * Real.sqrt dt) *
          (1 + S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)))) =
      fun y ↦ (S * |σ| * Real.sqrt dt)⁻¹ * (|y| * gaussianPDFReal 0 1 y +
        S * Real.exp (bsDriftMean β σ dt) *
          (|y| * Real.exp (σ * Real.sqrt dt * y) * gaussianPDFReal 0 1 y)) from
    funext fun y ↦ by rw [bsZScore_terminalSpot hdt hσ hS y, Real.exp_add]; ring]
  have h1 := integrable_abs_pow_mul_exp_mul_gaussianPDFReal 1 0
  have h2 := integrable_abs_pow_mul_exp_mul_gaussianPDFReal 1 (σ * Real.sqrt dt)
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at h1
  simp only [pow_one] at h2
  exact (h1.add (h2.const_mul _)).const_mul _

/-- Weighted `L¹` bound for `∂_S bsKernel` on `(0, ∞)` uniform for `0 < dt ≤ T`. -/
lemma integral_Ioi_abs_deriv_bsKernel_mul_one_add_le (β σ T : ℝ) (hσ : σ ≠ 0) :
    ∃ C > 0, ∀ {dt S : ℝ}, 0 < dt → dt ≤ T → 0 < S →
      ∫ z in Set.Ioi 0, |deriv (fun s ↦ bsKernel β σ dt s z) S| * (1 + z) ≤
        C * (1 + S) / (S * Real.sqrt dt) := by
  set T₀ : ℝ := max T 0
  set A : ℝ := |σ| * Real.sqrt T₀
  set K : ℝ := Real.exp (max β 0 * T₀ + A ^ 2 / 2) * (A + 1)
  refine ⟨K / |σ|, div_pos (by positivity) (abs_pos.mpr hσ), fun {dt S} hdt hdtT hS ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have hT0 : T₀ = T := max_eq_left (hdt.le.trans hdtT)
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_Ioi_abs_deriv_bsKernel_mul_one_add hdt hσ hS),
    integral_Ioi_bsKernel_mul hdt hσ hS]
  have heq_y : (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      (|bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y))| /
        (S * |σ| * Real.sqrt dt) *
          (1 + S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)))) =
      fun y ↦ (S * |σ| * Real.sqrt dt)⁻¹ *
        (|y| * Real.exp (0 * y) * gaussianPDFReal 0 1 y + S * Real.exp (bsDriftMean β σ dt) *
          (|y| * Real.exp (σ * Real.sqrt dt * y) * gaussianPDFReal 0 1 y)) := by
    ext y; rw [bsZScore_terminalSpot hdt hσ hS y, Real.exp_add]; simp; ring
  have hi1 : Integrable (fun y : ℝ ↦ |y| * Real.exp (0 * y) * gaussianPDFReal 0 1 y) := by
    simpa using integrable_abs_pow_mul_exp_mul_gaussianPDFReal 1 0
  have hi2 : Integrable (fun y : ℝ ↦ S * Real.exp (bsDriftMean β σ dt) *
      (|y| * Real.exp (σ * Real.sqrt dt * y) * gaussianPDFReal 0 1 y)) := by
    have h2 : Integrable (fun y : ℝ ↦ |y| * Real.exp (σ * Real.sqrt dt * y) *
        gaussianPDFReal 0 1 y) := by
      simpa using integrable_abs_pow_mul_exp_mul_gaussianPDFReal 1 (σ * Real.sqrt dt)
    exact h2.const_mul _
  rw [heq_y, integral_const_mul, integral_add hi1 hi2, integral_const_mul]
  have h_abs_sig_dt : |σ * Real.sqrt dt| ≤ A := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdtT.trans (le_max_left T 0)))
      (abs_nonneg σ)
  have hb1 : ∫ y : ℝ, |y| * Real.exp (0 * y) * gaussianPDFReal 0 1 y ≤ 1 := by
    simpa using integral_abs_mul_exp_mul_gaussianPDFReal_le (a := 0) (A := 0) (by simp)
  have hb2 := integral_abs_mul_exp_mul_gaussianPDFReal_le h_abs_sig_dt
  have h_drift : Real.exp (bsDriftMean β σ dt) ≤ Real.exp (max β 0 * T₀) := by
    refine Real.exp_le_exp.mpr ?_; rw [bsDriftMean_apply, hT0]
    exact (mul_le_mul_of_nonneg_right ((sub_le_self β (by positivity)).trans (le_max_left β 0))
      hdt.le).trans (mul_le_mul_of_nonneg_left hdtT (le_max_right β 0))
  have hK_ge_one : 1 ≤ K := by
    have hA : 0 ≤ A := by positivity
    nlinarith [Real.one_le_exp (by positivity : 0 ≤ max β 0 * T₀ + A ^ 2 / 2)]
  have hK_exp : Real.exp (bsDriftMean β σ dt) * (Real.exp (A ^ 2 / 2) * (A + 1)) ≤ K :=
    (mul_le_mul_of_nonneg_right h_drift (by positivity)).trans_eq
      (by simp only [K, Real.exp_add]; ring)
  have hterm2 : S * Real.exp (bsDriftMean β σ dt) *
      (∫ y : ℝ, |y| * Real.exp (σ * Real.sqrt dt * y) * gaussianPDFReal 0 1 y) ≤ S * K := by
    calc S * Real.exp (bsDriftMean β σ dt) *
          (∫ y : ℝ, |y| * Real.exp (σ * Real.sqrt dt * y) * gaussianPDFReal 0 1 y)
        ≤ S * Real.exp (bsDriftMean β σ dt) * (Real.exp (A ^ 2 / 2) * (A + 1)) := by gcongr
      _ ≤ S * K := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK_exp hS.le
  calc (S * |σ| * Real.sqrt dt)⁻¹ *
        ((∫ y : ℝ, |y| * Real.exp (0 * y) * gaussianPDFReal 0 1 y) +
          S * Real.exp (bsDriftMean β σ dt) *
            (∫ y : ℝ, |y| * Real.exp (σ * Real.sqrt dt * y) * gaussianPDFReal 0 1 y))
      ≤ (S * |σ| * Real.sqrt dt)⁻¹ * (K * (1 + S)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = K / |σ| * (1 + S) / (S * Real.sqrt dt) := by
        field_simp [hS.ne', abs_ne_zero.mpr hσ, hsqrt_pos.ne']

/-- Hermite zero-mean integral identity: `∫ y, gaussianPDFReal 0 1 y * (y² - 1 - a * y) = 0`. -/
lemma integral_gaussianPDFReal_hermite_sub_eq_zero (a : ℝ) :
    ∫ y : ℝ, gaussianPDFReal 0 1 y * (y ^ 2 - 1 - a * y) = 0 := by
  rw [show (fun y : ℝ ↦ gaussianPDFReal 0 1 y * (y ^ 2 - 1 - a * y)) =
      fun y ↦ gaussianPDFReal 0 1 y • (y ^ 2 - 1 - a * y) from funext fun _ ↦ smul_eq_mul _ _,
    ← integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussianReal 0 1 2).congr (ae_of_all _ fun y ↦ sq_abs y)
  have hid : Integrable (fun y : ℝ ↦ a * y) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul a
  rw [integral_sub (f := fun y ↦ y ^ 2 - 1) (g := fun y ↦ a * y) (hsq.sub (integrable_const 1)) hid,
    integral_sub (f := fun y ↦ y ^ 2) (g := fun _ ↦ (1 : ℝ)) hsq (integrable_const 1),
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1, integral_const,
    probReal_univ, one_smul, integral_id_gaussianReal]
  simp

private lemma eqOn_Ioi_abs_deriv_deriv_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    EqOn (fun z ↦ |deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S| * (1 + z))
      (fun z ↦ bsKernel β σ dt S z *
        (|bsZScore β σ dt S z ^ 2 - 1 - σ * Real.sqrt dt * bsZScore β σ dt S z| /
          (S ^ 2 * σ ^ 2 * dt) * (1 + z))) (Set.Ioi 0) := fun z hz ↦ by
  dsimp only; rw [deriv_deriv_bsKernel_spot hdt hσ hS hz, abs_div, abs_mul,
    abs_of_pos (bsKernel_pos hdt hσ hS hz), abs_of_pos (by positivity : 0 < S ^ 2 * σ ^ 2 * dt)]
  ring

private lemma integrable_quad_lin_exp_gaussianPDFReal (c b : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * (y ^ 2 + 1 + c * |y|) * Real.exp (b * y)) := by
  have h0 := integrable_abs_pow_mul_exp_mul_gaussianPDFReal 0 b
  have h1 := integrable_abs_pow_mul_exp_mul_gaussianPDFReal 1 b
  have h2 := integrable_abs_pow_mul_exp_mul_gaussianPDFReal 2 b
  simp only [pow_zero, one_mul, pow_one, sq_abs] at h0 h1 h2
  exact ((h2.add h0).add (h1.const_mul c)).congr (ae_of_all _ fun y ↦ by
    simp only [Pi.add_apply]; ring)

/-- Weighted `L¹` integrability of `|∂_S² bsKernel β σ dt S z| * (1 + z)` on `(0, ∞)`. -/
lemma integrableOn_Ioi_abs_deriv_deriv_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (fun z ↦ |deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S| * (1 + z))
      (Set.Ioi 0) := by
  rw [integrableOn_congr_fun (eqOn_Ioi_abs_deriv_deriv_bsKernel_mul_one_add hdt hσ hS)
    measurableSet_Ioi, integrableOn_Ioi_bsKernel_mul_iff hdt hσ hS]
  set c : ℝ := (S ^ 2 * σ ^ 2 * dt)⁻¹
  set m : ℝ := Real.exp (bsDriftMean β σ dt)
  set b : ℝ := σ * Real.sqrt dt
  rw [show (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      (|bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + b * y)) ^ 2 - 1 -
          b * bsZScore β σ dt S (S * Real.exp (bsDriftMean β σ dt + b * y))| /
        (S ^ 2 * σ ^ 2 * dt) * (1 + S * Real.exp (bsDriftMean β σ dt + b * y)))) =
      fun y ↦ c * (|y ^ 2 - 1 - b * y| * (1 + S * (m * Real.exp (b * y))) *
        gaussianPDFReal 0 1 y) from
    funext fun y ↦ by rw [bsZScore_terminalSpot hdt hσ hS y]; simp only [c, m, Real.exp_add]; ring]
  have hdom : Integrable (fun y : ℝ ↦ c *
      (gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |b| * |y|) * Real.exp (0 * y) +
        S * m * (gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |b| * |y|) * Real.exp (b * y)))) :=
    ((integrable_quad_lin_exp_gaussianPDFReal |b| 0).add
      ((integrable_quad_lin_exp_gaussianPDFReal |b| b).const_mul (S * m))).const_mul c
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hpdf : 0 ≤ gaussianPDFReal 0 1 y := gaussianPDFReal_nonneg 0 1 y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right (abs_hermite_sub_le b y)
    (by positivity : 0 ≤ c * (1 + S * (m * Real.exp (b * y))) * gaussianPDFReal 0 1 y)
  simp only [zero_mul, Real.exp_zero, mul_one]; linarith

/-- Weighted `L¹` integrability of `∂_S² bsKernel β σ dt S z * (1 + z)` on `(0, ∞)`. -/
lemma integrableOn_Ioi_deriv_deriv_bsKernel_mul_one_add {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S) :
    IntegrableOn (fun z ↦ deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S * (1 + z))
      (Set.Ioi 0) := by
  refine (integrableOn_Ioi_abs_deriv_deriv_bsKernel_mul_one_add (β := β) hdt hσ hS).mono' ?_ ?_
  · have h_eq : (fun z ↦ deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S * (1 + z)) =
        fun z ↦ (if 0 < z then bsKernel β σ dt S z *
          (bsZScore β σ dt S z ^ 2 - 1 - σ * Real.sqrt dt * bsZScore β σ dt S z) /
            (S ^ 2 * σ ^ 2 * dt) else 0) * (1 + z) := by
      ext z; split_ifs with hz
      · rw [deriv_deriv_bsKernel_spot hdt hσ hS hz]
      · have h0 : deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S = 0 := by
          rw [show (fun s ↦ bsKernel β σ dt s z) = fun _ ↦ 0 from
            funext fun s ↦ bsKernel_eq_zero_of_z_nonpos (not_lt.mp hz)]
          simp
        rw [h0, zero_mul]
    rw [h_eq]
    have hm_z : Measurable (bsZScore β σ dt S) := by simp only [bsZScore_def]; fun_prop
    exact (((Measurable.ite measurableSet_Ioi
      (((measurable_bsKernel_z β σ dt S).mul
        (((hm_z.pow_const 2).sub measurable_const).sub (hm_z.const_mul _))).div_const _)
      measurable_const).mul (by fun_prop)).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [mem_Ioi.mp hz] : 0 ≤ 1 + z)]

private lemma gaussianPDFReal_zero_one_le_tail {M y : ℝ} (hM : 0 ≤ M) (hy : M ≤ |y|) :
    gaussianPDFReal 0 1 y ≤ Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * gaussianPDFReal 0 2 y := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_ofNat]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi) 2, Real.sqrt_mul zero_le_two]
  have hexp : Real.exp (-(y ^ 2 / 2)) ≤ Real.exp (-M ^ 2 / 4) * Real.exp (-y ^ 2 / (2 * 2)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : M ^ 2 ≤ y ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) hy
    linarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-M ^ 2 / 4) * Real.exp (-y ^ 2 / (2 * 2))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.sqrt 2 * Real.exp (-M ^ 2 / 4) *
          ((Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-y ^ 2 / (2 * 2))) := by
        rw [hsqrt]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma setIntegral_tail_gaussianPDFReal_mul_exp_gen
    {M c a A : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (ha : |a| ≤ A) :
    ∫ y in {y : ℝ | M ≤ |y|},
        gaussianPDFReal 0 1 y * (y ^ 2 + 1 + c * |y|) * Real.exp (a * y) ≤
      Real.sqrt 2 * Real.exp (A ^ 2) * (3 + 4 * A ^ 2 + c * (2 * A + 2)) *
        Real.exp (-M ^ 2 / 4) := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have h_tilt : ∀ y : ℝ, gaussianPDFReal 0 2 y * Real.exp (a * y) =
      Real.exp (a ^ 2) * gaussianPDFReal (2 * a) 2 y := fun y ↦ by
    have h := TauCeti.Probability.gaussianPDFReal_mul_exp_div_mgf 0 2 a y
    simp only [NNReal.coe_ofNat, zero_mul, zero_add] at h
    rw [show (2 : ℝ) * a ^ 2 / 2 = a ^ 2 by ring] at h
    rw [← h]; field_simp
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal (2 * a) 2) :=
    (integrable_abs_pow_gaussianReal (2 * a) 2 2).congr (ae_of_all _ fun y ↦ sq_abs y)
  have habs := (TauCeti.Probability.integrable_abs_gaussianReal (2 * a) 2).const_mul c
  have hint_tilt : Integrable (fun y : ℝ ↦
      gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|)) := by
    have h := (hsq.add (integrable_const 1)).add habs
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (by norm_num)] at h
    simpa only [smul_eq_mul, Pi.add_apply] using h
  have h_pt : ∀ y ∈ {y : ℝ | M ≤ |y|},
      gaussianPDFReal 0 1 y * (y ^ 2 + 1 + c * |y|) * Real.exp (a * y) ≤
        Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * Real.exp (a ^ 2) *
          (gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|)) := fun y hy ↦ by
    have h1 := mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_one_le_tail hM hy)
      (by positivity : 0 ≤ (y ^ 2 + 1 + c * |y|) * Real.exp (a * y))
    calc gaussianPDFReal 0 1 y * (y ^ 2 + 1 + c * |y|) * Real.exp (a * y)
        ≤ (Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * gaussianPDFReal 0 2 y) *
            ((y ^ 2 + 1 + c * |y|) * Real.exp (a * y)) := by linarith
      _ = Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * (gaussianPDFReal 0 2 y * Real.exp (a * y)) *
            (y ^ 2 + 1 + c * |y|) := by ring
      _ = Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * Real.exp (a ^ 2) *
            (gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|)) := by rw [h_tilt y]; ring
  have hval2 : ∫ y : ℝ, gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|) ≤
      3 + 4 * A ^ 2 + c * (2 * A + 2) := by
    rw [show (fun y : ℝ ↦ gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|)) =
        fun y ↦ gaussianPDFReal (2 * a) 2 y • (y ^ 2 + 1 + c * |y|) from
      funext fun _ ↦ smul_eq_mul _ _, ← integral_gaussianReal_eq_integral_smul (by norm_num),
      integral_add (f := fun y ↦ y ^ 2 + 1) (g := fun y ↦ c * |y|)
        (hsq.add (integrable_const 1)) habs,
      integral_add (f := fun y ↦ y ^ 2) (g := fun _ ↦ (1 : ℝ)) hsq (integrable_const 1),
      TauCeti.Probability.integral_sq_gaussianReal (2 * a) 2, integral_const, probReal_univ,
      one_smul, integral_const_mul]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have habs_le : ∫ y : ℝ, |y| ∂gaussianReal (2 * a) 2 ≤ 2 * A + 2 := by
      have h1 := integral_abs_gaussianReal_le (2 * a) 2
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      simp only [NNReal.coe_ofNat] at h1; rw [abs_mul, h2abs] at h1; linarith
    have ha_sq : a ^ 2 ≤ A ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
    simp only [NNReal.coe_ofNat]; nlinarith [mul_le_mul_of_nonneg_left habs_le hc]
  have ha_sq : a ^ 2 ≤ A ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
  calc ∫ y in {y : ℝ | M ≤ |y|},
        gaussianPDFReal 0 1 y * (y ^ 2 + 1 + c * |y|) * Real.exp (a * y)
      ≤ ∫ y in {y : ℝ | M ≤ |y|}, Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * Real.exp (a ^ 2) *
          (gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|)) :=
        setIntegral_mono_on (integrable_quad_lin_exp_gaussianPDFReal c a).integrableOn
          (hint_tilt.const_mul _).integrableOn
          (measurableSet_le measurable_const continuous_abs.measurable) h_pt
    _ = Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * Real.exp (a ^ 2) *
          ∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|) :=
        integral_const_mul _ _
    _ ≤ Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * Real.exp (a ^ 2) *
          ∫ y : ℝ, gaussianPDFReal (2 * a) 2 y * (y ^ 2 + 1 + c * |y|) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_tilt (ae_of_all _ fun _ ↦
          mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))) (by positivity)
    _ ≤ Real.sqrt 2 * Real.exp (-M ^ 2 / 4) * Real.exp (A ^ 2) *
          (3 + 4 * A ^ 2 + c * (2 * A + 2)) :=
        (mul_le_mul_of_nonneg_left hval2 (by positivity)).trans (by gcongr)
    _ = Real.sqrt 2 * Real.exp (A ^ 2) * (3 + 4 * A ^ 2 + c * (2 * A + 2)) *
          Real.exp (-M ^ 2 / 4) := by ring

/-- Exponential Gaussian tail bound on `{y | M ≤ |y|}` for `y² + 1 + a * |y|`. -/
lemma setIntegral_tail_gaussianPDFReal_mul_le {M a : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) :
    ∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * (y ^ 2 + 1 + a * |y|) ≤
      Real.sqrt 2 * (3 + 2 * a) * Real.exp (-M ^ 2 / 4) := by
  have h := setIntegral_tail_gaussianPDFReal_mul_exp_gen (M := M) (c := a) (a := 0) (A := 0)
    hM ha (by simp)
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  have h' : Real.sqrt 2 * Real.exp ((0 : ℝ) ^ 2) * (3 + 4 * 0 ^ 2 + a * (2 * 0 + 2)) *
      Real.exp (-M ^ 2 / 4) = Real.sqrt 2 * (3 + 2 * a) * Real.exp (-M ^ 2 / 4) := by
    norm_num; ring
  exact h.trans_eq h'

/-- Ball-cutoff cancellation bound needed for `J₂`. -/
lemma abs_setIntegral_ball_gaussianPDFReal_hermite_sub_le {M : ℝ} (hM : 0 ≤ M) (a : ℝ) :
    |∫ y in {y : ℝ | |y| < M}, gaussianPDFReal 0 1 y * (y ^ 2 - 1 - a * y)| ≤
      Real.sqrt 2 * (3 + 2 * |a|) * Real.exp (-M ^ 2 / 4) := by
  set f : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 1 y * (y ^ 2 - 1 - a * y)
  have hf_int : Integrable f := by
    have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
      (integrable_abs_pow_gaussianReal 0 1 2).congr (ae_of_all _ fun y ↦ sq_abs y)
    have hid : Integrable (fun y : ℝ ↦ a * y) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul a
    have h1 := (hsq.sub (integrable_const 1)).sub hid
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h1
    simpa only [smul_eq_mul, Pi.sub_apply, f] using h1
  have hm_ball : MeasurableSet {y : ℝ | |y| < M} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hcomp : {y : ℝ | |y| < M}ᶜ = {y : ℝ | M ≤ |y|} := by ext y; simp [not_lt]
  have hadd := integral_add_compl hm_ball hf_int
  rw [integral_gaussianPDFReal_hermite_sub_eq_zero a, hcomp] at hadd
  have hswap : ∫ y in {y : ℝ | |y| < M}, f y = - ∫ y in {y : ℝ | M ≤ |y|}, f y := by linarith
  have h_abs_tail : |∫ y in {y : ℝ | M ≤ |y|}, f y| ≤ ∫ y in {y : ℝ | M ≤ |y|}, |f y| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := f) (μ := volume.restrict {y : ℝ | M ≤ |y|})
  have hint_rhs : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|)) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      integrable_quad_lin_exp_gaussianPDFReal |a| 0
  calc |∫ y in {y : ℝ | |y| < M}, f y| = |∫ y in {y : ℝ | M ≤ |y|}, f y| := by rw [hswap, abs_neg]
    _ ≤ ∫ y in {y : ℝ | M ≤ |y|}, |f y| := h_abs_tail
    _ ≤ ∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) :=
        setIntegral_mono_on hf_int.abs.integrableOn hint_rhs.integrableOn
          (hcomp ▸ hm_ball.compl) fun y _ ↦ by
            simp only [f, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 y)]
            exact mul_le_mul_of_nonneg_left (abs_hermite_sub_le a y) (gaussianPDFReal_nonneg 0 1 y)
    _ ≤ Real.sqrt 2 * (3 + 2 * |a|) * Real.exp (-M ^ 2 / 4) :=
        setIntegral_tail_gaussianPDFReal_mul_le hM (abs_nonneg a)

/-- Exponentially tilted Gaussian tail bound over `{y | M ≤ |y|}` needed for `I₂`. -/
lemma setIntegral_tail_gaussianPDFReal_mul_exp_le {M a A : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ A) :
    ∫ y in {y : ℝ | M ≤ |y|},
        gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y) ≤
      Real.sqrt 2 * Real.exp (A ^ 2) * (3 + 4 * A ^ 2 + 2 * A * (2 * A + 2)) *
        Real.exp (-M ^ 2 / 4) := by
  have h := setIntegral_tail_gaussianPDFReal_mul_exp_gen hM (abs_nonneg a) ha
  have h2A : 0 ≤ 2 * A + 2 := by linarith [(abs_nonneg a).trans ha]
  calc _ ≤ Real.sqrt 2 * Real.exp (A ^ 2) * (3 + 4 * A ^ 2 + |a| * (2 * A + 2)) *
          Real.exp (-M ^ 2 / 4) := h
    _ ≤ Real.sqrt 2 * Real.exp (A ^ 2) * (3 + 4 * A ^ 2 + 2 * A * (2 * A + 2)) *
          Real.exp (-M ^ 2 / 4) := by gcongr; linarith [(abs_nonneg a).trans ha]

private lemma inv_mul_exp_neg_sq_le {σ dt δ : ℝ} (hσ : σ ≠ 0) (hdt : 0 < dt) (hδ : 0 < δ) :
    (σ ^ 2 * dt)⁻¹ * Real.exp (-(δ / (|σ| * Real.sqrt dt)) ^ 2 / 4) ≤ 4 / δ ^ 2 := by
  set x : ℝ := (δ / (|σ| * Real.sqrt dt)) ^ 2 / 4
  have hx_le : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; linarith [Real.add_one_le_exp x]
  have hsq : (|σ| * Real.sqrt dt) ^ 2 = σ ^ 2 * dt := by rw [mul_pow, sq_abs, Real.sq_sqrt hdt.le]
  have hx_eq : x = δ ^ 2 / (4 * (σ ^ 2 * dt)) := by simp only [x, div_pow, hsq]; ring
  rw [show -(δ / (|σ| * Real.sqrt dt)) ^ 2 / 4 = -x by ring]
  calc (σ ^ 2 * dt)⁻¹ * Real.exp (-x) = (4 / δ ^ 2) * (x * Real.exp (-x)) := by
        rw [hx_eq]; field_simp [hδ.ne', hσ, hdt.ne']
    _ ≤ 4 / δ ^ 2 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hδ)]

private lemma setIntegral_Ioi_logDev_eq {β σ dt S : ℝ}
    (hdt : 0 < dt) (hσ : σ ≠ 0) (hS : 0 < S)
    {P : ℝ → Prop} (hm_z : MeasurableSet {z : ℝ | P (bsZScore β σ dt S z)})
    (hm_y : MeasurableSet {y : ℝ | P y}) (φ : ℝ → ℝ) :
    ∫ z in Set.Ioi 0 ∩ {z : ℝ | P (bsZScore β σ dt S z)}, bsKernel β σ dt S z * φ z =
      ∫ y in {y : ℝ | P y}, gaussianPDFReal 0 1 y *
        φ (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y)) := by
  rw [← setIntegral_indicator hm_z]
  have h_ind : EqOn ({z : ℝ | P (bsZScore β σ dt S z)}.indicator
      (fun z ↦ bsKernel β σ dt S z * φ z)) (fun z ↦ bsKernel β σ dt S z *
      {z : ℝ | P (bsZScore β σ dt S z)}.indicator φ z) (Set.Ioi 0) := fun z _ ↦ by
    dsimp only [Set.indicator]; split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_ind, integral_Ioi_bsKernel_mul hdt hσ hS]
  have heq_y : (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      {z : ℝ | P (bsZScore β σ dt S z)}.indicator φ
        (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y))) =
      {y : ℝ | P y}.indicator (fun y ↦ gaussianPDFReal 0 1 y *
        φ (S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y))) := by
    ext y; have hb := bsZScore_terminalSpot (β := β) hdt hσ hS y
    by_cases hy : P y
    · have hz : S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y) ∈
          {z : ℝ | P (bsZScore β σ dt S z)} := by rw [Set.mem_ofPred_eq, hb]; exact hy
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show y ∈ {y : ℝ | P y} from hy)]
    · have hz : S * Real.exp (bsDriftMean β σ dt + σ * Real.sqrt dt * y) ∉
          {z : ℝ | P (bsZScore β σ dt S z)} := by rw [Set.mem_ofPred_eq, hb]; exact hy
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show y ∉ {y : ℝ | P y} from hy),
        mul_zero]
  rw [heq_y, integral_indicator hm_y]

private lemma set_logDev_ge_eq {β σ dt S δ : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) :
    {z ∈ Set.Ioi 0 | δ ≤ |Real.log (z / S) - bsDriftMean β σ dt|} =
      Set.Ioi 0 ∩ {z : ℝ | δ / (|σ| * Real.sqrt dt) ≤ |bsZScore β σ dt S z|} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, bsZScore_apply,
    abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hdt)]
  rw [div_le_div_iff_of_pos_right (mul_pos (abs_pos.mpr hσ) (Real.sqrt_pos.mpr hdt))]

private lemma set_logDev_lt_eq {β σ dt S δ : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) :
    {z ∈ Set.Ioi 0 | |Real.log (z / S) - bsDriftMean β σ dt| < δ} =
      Set.Ioi 0 ∩ {z : ℝ | |bsZScore β σ dt S z| < δ / (|σ| * Real.sqrt dt)} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, bsZScore_apply,
    abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hdt)]
  rw [div_lt_div_iff_of_pos_right (mul_pos (abs_pos.mpr hσ) (Real.sqrt_pos.mpr hdt))]

/-- Tail-cut weighted `L¹` bound for `∂_S² bsKernel` on `{z > 0 : δ ≤ |log(z/S) - m|}`. -/
lemma setIntegral_Ioi_abs_deriv_deriv_bsKernel_mul_one_add_tail_le
    (β σ T δ : ℝ) (hσ : σ ≠ 0) (hδ : 0 < δ) :
    ∃ C > 0, ∀ {dt S : ℝ}, 0 < dt → dt ≤ T → 0 < S →
      ∫ z in {z ∈ Set.Ioi 0 | δ ≤ |Real.log (z / S) - bsDriftMean β σ dt|},
        |deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S| * (1 + z) ≤
          C * (1 + S) / (S ^ 2 * Real.sqrt dt) := by
  set T₀ : ℝ := max T 1
  set A : ℝ := |σ| * Real.sqrt T₀
  set K₁ : ℝ := Real.sqrt 2 * (3 + 2 * A)
  set K₂ : ℝ := Real.exp (max β 0 * T₀) * Real.sqrt 2 * Real.exp (A ^ 2) *
    (3 + 4 * A ^ 2 + 2 * A * (2 * A + 2))
  refine ⟨4 / δ ^ 2 * (K₁ + K₂) * Real.sqrt T₀, by positivity, fun {dt S} hdt hdtT hS ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  set a : ℝ := σ * Real.sqrt dt
  set M : ℝ := δ / (|σ| * Real.sqrt dt)
  have hM : 0 ≤ M := by positivity
  have ha : |a| ≤ A := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdtT.trans (le_max_left T 1)))
      (abs_nonneg σ)
  have hm_bs : Measurable (bsZScore β σ dt S) := by simp only [bsZScore_def]; fun_prop
  have hm_z : MeasurableSet {z : ℝ | M ≤ |bsZScore β σ dt S z|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hm_bs)
  have hm_y : MeasurableSet {y : ℝ | M ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [set_logDev_ge_eq hdt hσ,
    setIntegral_congr_fun (measurableSet_Ioi.inter hm_z) fun z hz ↦
      eqOn_Ioi_abs_deriv_deriv_bsKernel_mul_one_add hdt hσ hS hz.1,
    setIntegral_Ioi_logDev_eq hdt hσ hS hm_z hm_y]
  simp only [bsZScore_terminalSpot hdt hσ hS]
  rw [show (fun y : ℝ ↦ gaussianPDFReal 0 1 y *
      (|y ^ 2 - 1 - a * y| / (S ^ 2 * σ ^ 2 * dt) *
        (1 + S * Real.exp (bsDriftMean β σ dt + a * y)))) =
      fun y ↦ (S ^ 2 * σ ^ 2 * dt)⁻¹ * (gaussianPDFReal 0 1 y * |y ^ 2 - 1 - a * y| *
        (1 + S * Real.exp (bsDriftMean β σ dt + a * y))) from funext fun _ ↦ by ring,
    integral_const_mul]
  have h_s1 : IntegrableOn (fun y : ℝ ↦ gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|))
      {y : ℝ | M ≤ |y|} := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      (integrable_quad_lin_exp_gaussianPDFReal |a| 0).integrableOn (s := {y : ℝ | M ≤ |y|})
  have h_s2 : IntegrableOn (fun y : ℝ ↦ S * Real.exp (bsDriftMean β σ dt) *
      (gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)))
      {y : ℝ | M ≤ |y|} :=
    ((integrable_quad_lin_exp_gaussianPDFReal |a| a).const_mul _).integrableOn
  have h_pt_maj : ∀ y : ℝ, gaussianPDFReal 0 1 y * |y ^ 2 - 1 - a * y| *
        (1 + S * Real.exp (bsDriftMean β σ dt + a * y)) ≤
      gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) + S * Real.exp (bsDriftMean β σ dt) *
        (gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)) := fun y ↦ by
    have hmul := mul_le_mul_of_nonneg_right (abs_hermite_sub_le a y)
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 y)
        (by positivity : 0 ≤ 1 + S * Real.exp (bsDriftMean β σ dt + a * y)))
    rw [Real.exp_add] at hmul ⊢; linarith
  have h_lhs : IntegrableOn (fun y : ℝ ↦ gaussianPDFReal 0 1 y * |y ^ 2 - 1 - a * y| *
      (1 + S * Real.exp (bsDriftMean β σ dt + a * y))) {y : ℝ | M ≤ |y|} := by
    refine (h_s1.add h_s2).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
      (gaussianPDFReal_nonneg 0 1 y) (abs_nonneg _)) (by positivity))]
    exact h_pt_maj y
  have h_maj : ∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * |y ^ 2 - 1 - a * y| *
        (1 + S * Real.exp (bsDriftMean β σ dt + a * y)) ≤
      (∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|)) +
        S * Real.exp (bsDriftMean β σ dt) * (∫ y in {y : ℝ | M ≤ |y|},
          gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)) := by
    calc _ ≤ ∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) +
          S * Real.exp (bsDriftMean β σ dt) *
            (gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)) :=
          setIntegral_mono_on h_lhs (h_s1.add h_s2) hm_y fun y _ ↦ h_pt_maj y
      _ = _ := by
          rw [integral_add (f := fun y ↦ gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|))
            (g := fun y ↦ S * Real.exp (bsDriftMean β σ dt) *
              (gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)))
            h_s1 h_s2, integral_const_mul]
  have hb1 : ∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) ≤
      K₁ * Real.exp (-M ^ 2 / 4) := (setIntegral_tail_gaussianPDFReal_mul_le hM
    (abs_nonneg a)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)) (Real.exp_pos _).le)
  have h_drift : Real.exp (bsDriftMean β σ dt) ≤ Real.exp (max β 0 * T₀) := by
    refine Real.exp_le_exp.mpr ?_; rw [bsDriftMean_apply]
    exact (mul_le_mul_of_nonneg_right ((sub_le_self β (by positivity)).trans (le_max_left β 0))
      hdt.le).trans (mul_le_mul_of_nonneg_left (hdtT.trans (le_max_left T 1)) (le_max_right β 0))
  have hb2 : S * Real.exp (bsDriftMean β σ dt) * (∫ y in {y : ℝ | M ≤ |y|},
      gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)) ≤
      S * K₂ * Real.exp (-M ^ 2 / 4) := by
    have h_nonneg : 0 ≤ ∫ y in {y : ℝ | M ≤ |y|},
        gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y) :=
      setIntegral_nonneg hm_y fun y _ ↦ mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (by positivity)) (Real.exp_pos _).le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h_drift hS.le)
      (setIntegral_tail_gaussianPDFReal_mul_exp_le hM ha) h_nonneg (by positivity)).trans_eq
      (by simp only [K₂]; ring)
  have h_comb : (∫ y in {y : ℝ | M ≤ |y|}, gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|)) +
      S * Real.exp (bsDriftMean β σ dt) * (∫ y in {y : ℝ | M ≤ |y|},
        gaussianPDFReal 0 1 y * (y ^ 2 + 1 + |a| * |y|) * Real.exp (a * y)) ≤
      (K₁ + K₂) * (1 + S) * Real.exp (-M ^ 2 / 4) := by
    have hK1 : 0 ≤ K₁ := by positivity
    have hK2 : 0 ≤ K₂ := by positivity
    calc _ ≤ (K₁ + S * K₂) * Real.exp (-M ^ 2 / 4) := by linarith [add_le_add hb1 hb2]
      _ ≤ (K₁ + K₂) * (1 + S) * Real.exp (-M ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  calc _ ≤ (S ^ 2 * σ ^ 2 * dt)⁻¹ * ((K₁ + K₂) * (1 + S) * Real.exp (-M ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (h_maj.trans h_comb) (by positivity)
    _ = ((σ ^ 2 * dt)⁻¹ * Real.exp (-M ^ 2 / 4)) * ((K₁ + K₂) * (1 + S) / S ^ 2) := by ring
    _ ≤ (4 / δ ^ 2) * ((K₁ + K₂) * (1 + S) / S ^ 2) * (Real.sqrt T₀ / Real.sqrt dt) :=
        le_mul_of_one_le_right (by positivity)
          ((one_le_div hsqrt_pos).mpr (Real.sqrt_le_sqrt (hdtT.trans (le_max_left T 1))))
          |> le_trans (mul_le_mul_of_nonneg_right (inv_mul_exp_neg_sq_le hσ hdt hδ) (by positivity))
    _ = 4 / δ ^ 2 * (K₁ + K₂) * Real.sqrt T₀ * (1 + S) / (S ^ 2 * Real.sqrt dt) := by ring

/-- Ball-cutoff second-derivative cancellation bound supporting `J₂`. -/
lemma abs_setIntegral_Ioi_ball_deriv_deriv_bsKernel_le
    (β σ T δ : ℝ) (hσ : σ ≠ 0) (hδ : 0 < δ) :
    ∃ C > 0, ∀ {dt S : ℝ}, 0 < dt → dt ≤ T → 0 < S →
      |∫ z in {z ∈ Set.Ioi 0 | |Real.log (z / S) - bsDriftMean β σ dt| < δ},
        deriv (deriv (fun s ↦ bsKernel β σ dt s z)) S| ≤ C / (S ^ 2 * Real.sqrt dt) := by
  set T₀ : ℝ := max T 1
  set A : ℝ := |σ| * Real.sqrt T₀
  set K : ℝ := Real.sqrt 2 * (3 + 2 * A)
  refine ⟨4 / δ ^ 2 * K * Real.sqrt T₀, by positivity, fun {dt S} hdt hdtT hS ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  set a : ℝ := σ * Real.sqrt dt
  set M : ℝ := δ / (|σ| * Real.sqrt dt)
  have hM : 0 ≤ M := by positivity
  have ha : |a| ≤ A := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdtT.trans (le_max_left T 1)))
      (abs_nonneg σ)
  have hm_bs : Measurable (bsZScore β σ dt S) := by simp only [bsZScore_def]; fun_prop
  have hm_z : MeasurableSet {z : ℝ | |bsZScore β σ dt S z| < M} :=
    measurableSet_lt (continuous_abs.measurable.comp hm_bs) measurable_const
  have hm_y : MeasurableSet {y : ℝ | |y| < M} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  rw [set_logDev_lt_eq hdt hσ,
    setIntegral_congr_fun (measurableSet_Ioi.inter hm_z)
      (g := fun z ↦ bsKernel β σ dt S z *
        ((bsZScore β σ dt S z ^ 2 - 1 - a * bsZScore β σ dt S z) / (S ^ 2 * σ ^ 2 * dt)))
      fun z hz ↦ by dsimp only; rw [deriv_deriv_bsKernel_spot hdt hσ hS hz.1]; ring,
    setIntegral_Ioi_logDev_eq hdt hσ hS hm_z hm_y]
  simp only [bsZScore_terminalSpot hdt hσ hS]
  rw [show (fun y : ℝ ↦ gaussianPDFReal 0 1 y * ((y ^ 2 - 1 - a * y) / (S ^ 2 * σ ^ 2 * dt))) =
      fun y ↦ (S ^ 2 * σ ^ 2 * dt)⁻¹ * (gaussianPDFReal 0 1 y * (y ^ 2 - 1 - a * y)) from
    funext fun _ ↦ by ring, integral_const_mul, abs_mul,
    abs_of_pos (by positivity : 0 < (S ^ 2 * σ ^ 2 * dt)⁻¹)]
  have hb' : |∫ y in {y : ℝ | |y| < M}, gaussianPDFReal 0 1 y * (y ^ 2 - 1 - a * y)| ≤
      K * Real.exp (-M ^ 2 / 4) :=
    (abs_setIntegral_ball_gaussianPDFReal_hermite_sub_le hM a).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2))
        (Real.exp_pos _).le)
  calc _ ≤ ((σ ^ 2 * dt)⁻¹ * Real.exp (-M ^ 2 / 4)) * (K / S ^ 2) :=
        (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring)
    _ ≤ (4 / δ ^ 2) * (K / S ^ 2) * (Real.sqrt T₀ / Real.sqrt dt) :=
        (mul_le_mul_of_nonneg_right (inv_mul_exp_neg_sq_le hσ hdt hδ) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity)
            ((one_le_div hsqrt_pos).mpr (Real.sqrt_le_sqrt (hdtT.trans (le_max_left T 1)))))
    _ = 4 / δ ^ 2 * K * Real.sqrt T₀ / (S ^ 2 * Real.sqrt dt) := by ring

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at `β = 0, σ = 1, dt = 1, S = 1`. -/
private lemma bsKernel_unit_witness :
    bsKernel 0 1 1 1 1 = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 8) ∧
    0 < bsKernel 0 1 1 1 1 ∧ bsZScore 0 1 1 1 1 = 1 / 2 ∧
    ∫ z in Set.Ioi 0, bsKernel 0 1 1 1 z = 1 ∧ ∫ z in Set.Ioi 0, bsKernel 0 1 1 1 z * z = 1 ∧
    ∫ z in Set.Ioi 0, deriv (fun s ↦ bsKernel 0 1 1 s z) 1 = 0 ∧
    deriv (fun τ ↦ bsFundamentalSolution 0 1 τ 1 1 1) 0 +
      0 * 1 * deriv (fun s ↦ bsFundamentalSolution 0 1 0 s 1 1) 1 +
      (1 / 2) * 1 ^ 2 * 1 ^ 2 *
        deriv (deriv (fun s ↦ bsFundamentalSolution 0 1 0 s 1 1)) 1 = 0 := by
  refine ⟨by rw [bsKernel_eq_exp one_pos one_ne_zero one_pos one_pos]; norm_num,
    bsKernel_pos one_pos one_ne_zero one_pos one_pos,
    by rw [bsZScore_apply, bsDriftMean_apply]; norm_num,
    integral_Ioi_bsKernel_eq_one one_pos one_ne_zero one_pos,
    by rw [integral_Ioi_bsKernel_mul_id one_pos one_ne_zero one_pos]; norm_num,
    integral_Ioi_deriv_bsKernel_eq_zero one_pos one_ne_zero one_pos,
    bsFundamentalSolution_pde one_pos one_ne_zero one_pos one_pos⟩

/-- Exact CDF identity for the step payoff `1_{[1, ∞)}` under `bsKernel 0 1 dt S`. -/
lemma integral_Ioi_bsKernel_indicator_Ici_one {dt S : ℝ} (hdt : 0 < dt) (hS : 0 < S) :
    ∫ z in Set.Ioi 0, bsKernel 0 1 dt S z * Set.indicator (Set.Ici 1) 1 z =
      cdf (gaussianReal 0 1) ((Real.log S - dt / 2) / Real.sqrt dt) := by
  rw [integral_Ioi_bsKernel_mul_eq_gaussianReal hdt one_ne_zero hS]
  have hsqrt : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have heq : (fun y : ℝ ↦ Set.indicator (Set.Ici 1) 1
      (TauCeti.BlackScholes.terminalSpot S 0 1 dt y)) =
      Set.indicator (Set.Ici ((dt / 2 - Real.log S) / Real.sqrt dt)) (fun _ ↦ (1 : ℝ)) := by
    ext y
    have hiff : 1 ≤ TauCeti.BlackScholes.terminalSpot S 0 1 dt y ↔
        (dt / 2 - Real.log S) / Real.sqrt dt ≤ y := by
      rw [TauCeti.BlackScholes.terminalSpot_def]; simp only [zero_sub, one_pow, one_mul]
      rw [← div_le_iff₀' hS, ← Real.log_le_iff_le_exp (div_pos one_pos hS),
        show Real.log (1 / S) = -Real.log S by simp [Real.log_inv], div_le_iff₀ hsqrt]
      constructor <;> intro h <;> linarith
    by_cases hy : (dt / 2 - Real.log S) / Real.sqrt dt ≤ y
    · simp [Set.mem_Ici, hiff.mpr hy, hy]
    · simp [Set.mem_Ici, mt hiff.mp hy, hy]
  rw [heq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hae : (Set.Ioi ((dt / 2 - Real.log S) / Real.sqrt dt) : Set ℝ) =ᵐ[gaussianReal 0 1]
      Set.Ici ((dt / 2 - Real.log S) / Real.sqrt dt) := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact Ioi_ae_eq_Ici
  rw [← measureReal_congr hae,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub]; congr 1; ring

/-- Exact spot derivative of `∫ z in Set.Ioi 0, bsKernel 0 1 dt S z * 1_{[1, ∞)}(z)` at `S = 1`. -/
lemma hasDerivAt_integral_bsKernel_indicator_Ici_one {dt : ℝ} (hdt : 0 < dt) :
    HasDerivAt (fun S ↦ ∫ z in Set.Ioi 0, bsKernel 0 1 dt S z * Set.indicator (Set.Ici 1) 1 z)
      (gaussianPDFReal 0 1 (Real.sqrt dt / 2) / Real.sqrt dt) 1 := by
  have hsqrt : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have heq : ∀ᶠ S in 𝓝 (1 : ℝ),
      ∫ z in Set.Ioi 0, bsKernel 0 1 dt S z * Set.indicator (Set.Ici 1) 1 z =
        cdf (gaussianReal 0 1) ((Real.log S - dt / 2) / Real.sqrt dt) := by
    filter_upwards [Ioi_mem_nhds one_pos] with S hS
    exact integral_Ioi_bsKernel_indicator_Ici_one hdt hS
  have harg : HasDerivAt (fun S ↦ (Real.log S - dt / 2) / Real.sqrt dt) (1 / Real.sqrt dt) 1 := by
    simpa only [inv_one] using
      ((hasDerivAt_log one_ne_zero).sub_const (dt / 2)).div_const (Real.sqrt dt)
  refine (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((Real.log 1 - dt / 2) / Real.sqrt dt)).comp 1 harg).congr_of_eventuallyEq heq).congr_deriv ?_
  have hsq : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt.le
  rw [show (Real.log 1 - dt / 2) / Real.sqrt dt = -(Real.sqrt dt / 2) by
    rw [Real.log_one, zero_sub]; field_simp [hsqrt.ne']; rw [hsq],
    TauCeti.Probability.gaussianPDFReal_zero_neg 1]
  ring

/-- Sharpness lower bound `gaussianPDFReal 0 1 (1 / 2) / √dt` for `0 < dt ≤ 1`. -/
lemma deriv_integral_bsKernel_indicator_Ici_one_ge {dt : ℝ} (hdt : 0 < dt) (hdt1 : dt ≤ 1) :
    gaussianPDFReal 0 1 (1 / 2) / Real.sqrt dt ≤
      deriv (fun S ↦ ∫ z in Set.Ioi 0, bsKernel 0 1 dt S z * Set.indicator (Set.Ici 1) 1 z) 1 := by
  rw [(hasDerivAt_integral_bsKernel_indicator_Ici_one hdt).deriv]
  have hle : Real.sqrt dt / 2 ≤ 1 / 2 := by have h1 := Real.sqrt_le_one.mpr hdt1; linarith
  exact div_le_div_of_nonneg_right (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
    (Set.mem_Ici.mpr (div_nonneg (Real.sqrt_nonneg dt) zero_le_two))
    (Set.mem_Ici.mpr (by norm_num)) hle) (Real.sqrt_pos.mpr hdt).le

/-- `1 / √dt` blow-up as `dt → 0⁺` of the spot derivative at `S = 1`. -/
lemma tendsto_deriv_integral_bsKernel_indicator_Ici_one_atTop :
    Tendsto (fun dt ↦
      deriv (fun S ↦ ∫ z in Set.Ioi 0, bsKernel 0 1 dt S z * Set.indicator (Set.Ici 1) 1 z) 1)
      (𝓝[>] 0) atTop := by
  have hc : 0 < gaussianPDFReal 0 1 (1 / 2) := gaussianPDFReal_pos 0 1 (1 / 2) one_ne_zero
  have hsqrt_tend : Tendsto (fun dt : ℝ ↦ (Real.sqrt dt)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact h0
    · filter_upwards [self_mem_nhdsWithin] with dt hdt; exact Real.sqrt_pos.mpr hdt
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (by
    simpa [one_div, div_eq_mul_inv] using hsqrt_tend.const_mul_atTop hc)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with dt hdt
  simpa [one_div, div_eq_mul_inv] using deriv_integral_bsKernel_indicator_Ici_one_ge hdt.1 hdt.2

end PaperLib.BlackScholesMild
