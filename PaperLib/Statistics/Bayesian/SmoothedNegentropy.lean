module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian-Smoothed Channel Densities, Nonlinearity Moments, and De Bruijn's Identity

This module establishes exponential-quadratic integrability and canonical nonlinearity moments under
$\mathcal{N}(0, 1)$, and develops the calculus of the Gaussian-smoothed density
$q_\tau(y) = \int_{\mathbb{R}} \phi_{\tau_+}(y - x)\,\mathrm{d}P_0(x)$, negentropy $E_{P_0}(\tau)$,
and Fisher information $J_{P_0}(\tau)$, proving the heat equation
$\partial_\tau q_\tau(y) = \frac{1}{2} q_\tau''(y)$, unconditional Fisher-score integrability,
integration by parts, and de Bruijn's identity $E_{P_0}'(\tau) = -\frac{1}{2} J_{P_0}(\tau)$.

## Main declarations

- `ProbabilityTheory.integrable_abs_pow_mul_exp_sq_gaussianReal_std`,
  `ProbabilityTheory.integral_pow_four_gaussianReal_std`,
  `ProbabilityTheory.integral_sq_sub_one_sq_gaussianReal_std`,
  `ProbabilityTheory.integral_relu_sq_gaussianReal_std`,
  `ProbabilityTheory.integral_relu_gaussianReal_std`,
  `ProbabilityTheory.integral_sign_mul_id_gaussianReal_std`: standard Gaussian exponential-quadratic
  integrability and canonical fourth, centered-square, rectified-linear, and sign moments.
- `ProbabilityTheory.gaussianSmoothedPDF`, `ProbabilityTheory.gaussianSmoothedNegentropy`,
  `ProbabilityTheory.gaussianSmoothedFisherInfo`, `ProbabilityTheory.smoothedLogDomConst`:
  Gaussian-smoothed density, differential negentropy, Fisher information, and log-envelope constant.
- `ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos`, `ProbabilityTheory.gaussianSmoothedPDF_pos`,
  `ProbabilityTheory.gaussianSmoothedPDF_le`, `ProbabilityTheory.integrable_gaussianSmoothedPDF`,
  `ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one`,
  `ProbabilityTheory.gaussianSmoothedPDF_ge_exp`,
  `ProbabilityTheory.abs_log_gaussianSmoothedPDF_add_one_le`,
  `ProbabilityTheory.integral_sq_mul_gaussianSmoothedPDF`: positive-variance kernel formula,
  envelope bounds, unit integral, log-envelope bound, and smoothed second moment $m_2 + \tau$.
- `ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF`,
  `ProbabilityTheory.hasDerivAt_deriv_gaussianSmoothedPDF`,
  `ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF_tau`,
  `ProbabilityTheory.deriv_gaussianSmoothedPDF_sq_div_le`,
  `ProbabilityTheory.integrable_gaussianSmoothedFisherInfo`,
  `ProbabilityTheory.integral_log_add_one_mul_deriv_deriv_gaussianSmoothedPDF`,
  `ProbabilityTheory.hasDerivAt_gaussianSmoothedNegentropy`,
  `ProbabilityTheory.deriv_gaussianSmoothedNegentropy`: spatial derivatives, heat equation, score
  domination, integration by parts, and de Bruijn's identity.
-/

@[expose] public section

open MeasureTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Standard Gaussian exponential integrability and nonlinearity moments -/

section StandardGaussianNonlinearityMoments

/-- Under the standard Gaussian measure $\mathcal{N}(0, 1)$, $|\xi|^k \exp(c \xi^2)$ belongs to
$L^1(\mathcal{N}(0, 1))$ for every $c < 1 / 2$ and every $k \in \mathbb{N}$. -/
theorem integrable_abs_pow_mul_exp_sq_gaussianReal_std {c : ℝ} (hc : c < 1 / 2) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * Real.exp (c * ξ ^ 2)) (gaussianReal 0 1) := by
  set b := (1 / 2 - c) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have he : Integrable (fun ξ : ℝ ↦ Real.exp ((c + b) * ξ ^ 2)) (gaussianReal 0 1) := by
    rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (ae_of_all _ fun ξ ↦ ?_)
    simp only [gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2; dsimp [b]; ring
  refine Integrable.mono' (he.const_mul (1 + (k.factorial : ℝ) / b ^ k))
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |ξ| ^ k ≤ 1 + (ξ ^ 2) ^ k := by
    rcases le_or_gt |ξ| 1 with h | h
    · linarith [pow_le_one₀ (n := k) (abs_nonneg ξ) h, pow_nonneg (sq_nonneg ξ) k]
    · linarith [pow_le_pow_left₀ (abs_nonneg ξ) (by nlinarith [sq_abs ξ] : |ξ| ≤ ξ ^ 2) k]
  have hfac := Real.pow_div_factorial_le_exp (b * ξ ^ 2) (by positivity) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hfac
  have h2 : (ξ ^ 2) ^ k ≤ (k.factorial : ℝ) / b ^ k * Real.exp (b * ξ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hb1 : 1 ≤ Real.exp (b * ξ ^ 2) := Real.one_le_exp (by positivity)
  exact (mul_le_mul_of_nonneg_right (h1.trans (add_le_add hb1 h2)) (Real.exp_pos _).le).trans_eq (by
    rw [show (Real.exp (b * ξ ^ 2) + (k.factorial : ℝ) / b ^ k * Real.exp (b * ξ ^ 2)) *
      Real.exp (c * ξ ^ 2) = (1 + (k.factorial : ℝ) / b ^ k) *
      (Real.exp (b * ξ ^ 2) * Real.exp (c * ξ ^ 2)) by ring, ← Real.exp_add]; congr 2; ring)

/-- Fourth moment $\int_{\mathbb{R}} \omega^4\,\mathrm{d}\mathcal{N}(0, 1)(\omega) = 3$ of the
standard Gaussian distribution. -/
theorem integral_pow_four_gaussianReal_std : ∫ ω : ℝ, ω ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using integral_sub_pow_four_gaussianReal 0 1

/-- Centered-square variance $\int_{\mathbb{R}} (w^2 - 1)^2\,\mathrm{d}\mathcal{N}(0, 1)(w) = 2$
under the standard Gaussian distribution. -/
theorem integral_sq_sub_one_sq_gaussianReal_std :
    ∫ w : ℝ, (w ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have hm4 : Integrable (fun w : ℝ ↦ w ^ 4) (gaussianReal 0 1) :=
    (integrable_abs_pow_mul_exp_sq_gaussianReal_std (c := 0) (by norm_num) 4).congr
      (ae_of_all _ fun w ↦ by dsimp only; rw [zero_mul, Real.exp_zero, mul_one,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
  have hm2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h12 : Integrable (fun w : ℝ ↦ w ^ 4 - 2 * w ^ 2) (gaussianReal 0 1) :=
    hm4.sub (hm2.const_mul 2)
  rw [show (fun w : ℝ ↦ (w ^ 2 - 1) ^ 2) = fun w ↦ (w ^ 4 - 2 * w ^ 2) + 1 by ext w; ring,
    integral_add h12 (integrable_const 1),
    integral_sub hm4 (hm2.const_mul 2), integral_pow_four_gaussianReal_std, integral_const_mul,
    show ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1 = 1 by simpa using integral_sq_gaussianReal 0 1,
    integral_const, probReal_univ, one_smul]; ring

/-- Second moment $\int_{\mathbb{R}} (\max(\xi, 0))^2\,\mathrm{d}\mathcal{N}(0, 1)(\xi) = 1 / 2$
of the rectified linear unit under the standard Gaussian distribution. -/
theorem integral_relu_sq_gaussianReal_std :
    ∫ ξ : ℝ, (max ξ 0) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have hrelu : Integrable (fun ξ : ℝ ↦ (max ξ 0) ^ 2) (gaussianReal 0 1) :=
    Integrable.mono' (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      ((measurable_id.max measurable_const).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rcases le_total ξ 0 with h | h <;> simp [h, sq_nonneg])
  have hm : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using @gaussianReal_map_neg 0 1
  have hrelu_neg : Integrable (fun ξ : ℝ ↦ (max (-ξ) 0) ^ 2) (gaussianReal 0 1) := by
    have hi := hrelu; rw [← hm] at hi; exact hi.comp_measurable measurable_neg
  have hneg_eq : ∫ ξ : ℝ, (max (-ξ) 0) ^ 2 ∂gaussianReal 0 1 =
      ∫ ξ : ℝ, (max ξ 0) ^ 2 ∂gaussianReal 0 1 := by
    conv_rhs => rw [← hm]
    exact (integral_map measurable_neg.aemeasurable (hm ▸ hrelu.aestronglyMeasurable)).symm
  have hsum : ∫ ξ : ℝ, ((max ξ 0) ^ 2 + (max (-ξ) 0) ^ 2) ∂gaussianReal 0 1 = 1 := by
    rw [show (fun ξ : ℝ ↦ (max ξ 0) ^ 2 + (max (-ξ) 0) ^ 2) = fun ξ ↦ ξ ^ 2 by
      ext ξ; rcases le_total ξ 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]]
    simpa using integral_sq_gaussianReal 0 1
  rw [integral_add hrelu hrelu_neg, hneg_eq] at hsum; linarith

/-- First moment $\int_{\mathbb{R}} \max(\xi, 0)\,\mathrm{d}\mathcal{N}(0, 1)(\xi) =
(2\pi)^{-1/2}$ of the rectified linear unit under the standard Gaussian distribution. -/
theorem integral_relu_gaussianReal_std :
    ∫ ξ : ℝ, max ξ 0 ∂gaussianReal 0 1 = 1 / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun ξ : ℝ ↦ gaussianPDFReal 0 1 ξ • max ξ 0) =
      Set.indicator (Set.Ioi 0) (fun ξ ↦ ξ * gaussianPDFReal 0 1 ξ) by
      ext ξ; by_cases hξ : 0 < ξ
      · rw [Set.indicator_of_mem hξ, max_eq_left hξ.le, smul_eq_mul, mul_comm]
      · rw [Set.indicator_of_notMem hξ, max_eq_right (not_lt.mp hξ), smul_eq_mul, mul_zero],
    integral_indicator measurableSet_Ioi]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun ξ ↦ -gaussianPDFReal 0 1 ξ) (x * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
    have hd : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      simpa using hasDerivAt_gaussianPDFReal 0 1 x
    exact hd.neg.congr_deriv (by ring)
  have hid := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
  have htend : Tendsto (fun ξ : ℝ ↦ -gaussianPDFReal 0 1 ξ) atTop (nhds 0) := by
    have h0 := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two))).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).neg
    simpa [gaussianPDFReal_zero_one] using h0
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hid.congr (ae_of_all _ fun x ↦ by simp [mul_comm])).integrableOn htend,
    gaussianPDFReal_zero_one]
  simp [one_div]

/-- Cross-moment $\int_{\mathbb{R}} \mathrm{sgn}(z)\,z\,\mathrm{d}\mathcal{N}(0, 1)(z) =
\sqrt{2 / \pi}$ of `Real.sign` under the standard Gaussian distribution. -/
theorem integral_sign_mul_id_gaussianReal_std :
    ∫ z : ℝ, Real.sign z * z ∂gaussianReal 0 1 = Real.sqrt (2 / Real.pi) := by
  rw [show (fun z : ℝ ↦ Real.sign z * z) = fun z ↦ |z| from funext fun z ↦ by
    rcases lt_trichotomy z 0 with hz | rfl | hz <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]]
  simpa using integral_abs_gaussianReal 1

end StandardGaussianNonlinearityMoments

/-! ### Gaussian-smoothed marginal density, envelopes, and second moment -/

section GaussianSmoothedDensityAndBounds

/-- Gaussian-smoothed marginal Lebesgue density
$q_\tau(y) = \int_{\mathbb{R}} \phi_{\tau_+}(y - x)\,\mathrm{d}P_0(x)$ of a Borel measure $P_0$ on
$\mathbb{R}$ at variance parameter $\tau \in \mathbb{R}$ (vanishing when $\tau \le 0$). -/
noncomputable def gaussianSmoothedPDF (P₀ : Measure ℝ) (τ y : ℝ) : ℝ :=
  ∫ x, gaussianPDFReal x τ.toNNReal y ∂P₀

/-- Unfolding equation for `ProbabilityTheory.gaussianSmoothedPDF`. -/
@[grind =] lemma gaussianSmoothedPDF_def (P₀ : Measure ℝ) (τ y : ℝ) :
    gaussianSmoothedPDF P₀ τ y = ∫ x, gaussianPDFReal x τ.toNNReal y ∂P₀ := rfl

/-- The Gaussian-smoothed density vanishes under the zero measure. -/
@[simp, grind =] lemma gaussianSmoothedPDF_zero_measure (τ y : ℝ) :
    gaussianSmoothedPDF 0 τ y = 0 := by simp [gaussianSmoothedPDF_def]

/-- The Gaussian-smoothed density vanishes for nonpositive variance $\tau \le 0$. -/
@[simp, grind =] lemma gaussianSmoothedPDF_of_nonpos (P₀ : Measure ℝ) {τ : ℝ} (hτ : τ ≤ 0) (y : ℝ) :
    gaussianSmoothedPDF P₀ τ y = 0 := by simp [gaussianSmoothedPDF_def, Real.toNNReal_of_nonpos hτ]

/-- Differential negentropy
$E_{P_0}(\tau) = \int_{\mathbb{R}} q_\tau(y) \log q_\tau(y)\,\mathrm{d}y$ of
`ProbabilityTheory.gaussianSmoothedPDF`. -/
noncomputable def gaussianSmoothedNegentropy (P₀ : Measure ℝ) (τ : ℝ) : ℝ :=
  ∫ y, gaussianSmoothedPDF P₀ τ y * Real.log (gaussianSmoothedPDF P₀ τ y)

/-- Unfolding equation for `ProbabilityTheory.gaussianSmoothedNegentropy`. -/
@[grind =] lemma gaussianSmoothedNegentropy_def (P₀ : Measure ℝ) (τ : ℝ) :
    gaussianSmoothedNegentropy P₀ τ =
      ∫ y, gaussianSmoothedPDF P₀ τ y * Real.log (gaussianSmoothedPDF P₀ τ y) := rfl

/-- Differential negentropy vanishes under the zero measure. -/
@[simp, grind =] lemma gaussianSmoothedNegentropy_zero_measure (τ : ℝ) :
    gaussianSmoothedNegentropy 0 τ = 0 := by simp [gaussianSmoothedNegentropy_def]

/-- Fisher information $J_{P_0}(\tau) = \int_{\mathbb{R}} (q_\tau'(y))^2 / q_\tau(y)\,\mathrm{d}y$
of `ProbabilityTheory.gaussianSmoothedPDF` with respect to location. -/
noncomputable def gaussianSmoothedFisherInfo (P₀ : Measure ℝ) (τ : ℝ) : ℝ :=
  ∫ y, (deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y

/-- Unfolding equation for `ProbabilityTheory.gaussianSmoothedFisherInfo`. -/
@[grind =] lemma gaussianSmoothedFisherInfo_def (P₀ : Measure ℝ) (τ : ℝ) :
    gaussianSmoothedFisherInfo P₀ τ =
      ∫ y, (deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y := rfl

/-- Smoothed Fisher information vanishes under the zero measure. -/
@[simp, grind =] lemma gaussianSmoothedFisherInfo_zero_measure (τ : ℝ) :
    gaussianSmoothedFisherInfo 0 τ = 0 := by simp [gaussianSmoothedFisherInfo_def]

/-- Uniform quadratic-growth constant
$C_{\mathrm{log}}(P_0, \tau_1, \tau_2) = |\log((2\pi\tau_1)^{-1/2})| +
|\log((2\pi\tau_2)^{-1/2})| + (1 + \int x^2\,\mathrm{d}P_0(x)) / \tau_1 + 1$ bounding
$|\log q_\tau(y) + 1| / (1 + y^2)$ across $\tau \in [\tau_1, \tau_2]$. -/
noncomputable def smoothedLogDomConst (P₀ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  |Real.log ((Real.sqrt (2 * Real.pi * τ₁))⁻¹)| + |Real.log ((Real.sqrt (2 * Real.pi * τ₂))⁻¹)| +
    (1 + ∫ x, x ^ 2 ∂P₀) / τ₁ + 1

/-- Unfolding equation for `ProbabilityTheory.smoothedLogDomConst`. -/
@[grind =] lemma smoothedLogDomConst_def (P₀ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    smoothedLogDomConst P₀ τ₁ τ₂ = |Real.log ((Real.sqrt (2 * Real.pi * τ₁))⁻¹)| +
      |Real.log ((Real.sqrt (2 * Real.pi * τ₂))⁻¹)| + (1 + ∫ x, x ^ 2 ∂P₀) / τ₁ + 1 := rfl

/-- Explicit real-variance formula for `ProbabilityTheory.gaussianPDFReal` at `τ.toNNReal` when
$\tau > 0$. -/
lemma gaussianPDFReal_toNNReal_of_pos {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    gaussianPDFReal x τ.toNNReal y =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * τ)) := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ hτ.le]

private lemma gaussianPDFReal_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    gaussianPDFReal x τ.toNNReal y ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ := by
  rw [gaussianPDFReal_toNNReal_of_pos hτ]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- For any finite measure $P_0$ on $\mathbb{R}$, $\tau > 0$, and $y \in \mathbb{R}$, the map
$x \mapsto \phi_\tau(y - x)$ is $P_0$-integrable. -/
lemma integrable_gaussianPDFReal_left (P₀ : Measure ℝ) [IsFiniteMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : Integrable (fun x ↦ gaussianPDFReal x τ.toNNReal y) P₀ :=
  (integrable_const ((Real.sqrt (2 * Real.pi * τ))⁻¹)).mono'
    (Continuous.measurable (by simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_inv_sqrt hτ x y)

/-- For every probability measure $P_0$ on $\mathbb{R}$, $\tau > 0$, and $y \in \mathbb{R}$,
`ProbabilityTheory.gaussianSmoothedPDF` satisfies $0 < q_\tau(y)$. -/
theorem gaussianSmoothedPDF_pos (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : 0 < gaussianSmoothedPDF P₀ τ y := by
  rw [gaussianSmoothedPDF_def, integral_pos_iff_support_of_nonneg
    (fun x ↦ gaussianPDFReal_nonneg x τ.toNNReal y) (integrable_gaussianPDFReal_left P₀ hτ y),
    show Function.support (fun x ↦ gaussianPDFReal x τ.toNNReal y) = Set.univ by
      ext x; simp [(gaussianPDFReal_pos x τ.toNNReal y (Real.toNNReal_pos.mpr hτ).ne').ne'],
    measure_univ]
  exact zero_lt_one

/-- For every probability measure $P_0$ on $\mathbb{R}$, $\tau > 0$, and $y \in \mathbb{R}$,
`ProbabilityTheory.gaussianSmoothedPDF` satisfies $q_\tau(y) \le (2\pi\tau)^{-1/2}$. -/
theorem gaussianSmoothedPDF_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ)
    (y : ℝ) : gaussianSmoothedPDF P₀ τ y ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ :=
  (integral_mono (integrable_gaussianPDFReal_left P₀ hτ y) (integrable_const _)
    fun x ↦ gaussianPDFReal_le_inv_sqrt hτ x y).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Uniform Gaussian lower bound $q_\tau(y) \ge (2\pi\tau_2)^{-1/2} \exp(-(y^2 + m_2) / \tau_1)$
across $\tau \in [\tau_1, \tau_2]$ for any probability measure $P_0$ with finite second moment
(`MemLp id 2 P₀`). -/
theorem gaussianSmoothedPDF_ge_exp (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ) (h2 : τ ≤ τ₂) (y : ℝ) :
    (Real.sqrt (2 * Real.pi * τ₂))⁻¹ * Real.exp (-(y ^ 2 + ∫ x, x ^ 2 ∂P₀) / τ₁) ≤
      gaussianSmoothedPDF P₀ τ y := by
  have hτ : 0 < τ := hτ₁.trans_le h1
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) P₀ := hX.integrable_sq
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-(y ^ 2 + x ^ 2) / τ₁)) P₀ :=
    (integrable_const (1 : ℝ)).mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hτ₁.le)
  have hf_int : Integrable (fun x : ℝ ↦ -(y ^ 2 + x ^ 2) / τ₁) P₀ :=
    ((integrable_const (y ^ 2)).add hx2).neg.div_const τ₁
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hf_int (show Integrable (Real.exp ∘ _) P₀ from hexp_int)
  rw [integral_div, integral_neg, integral_add (integrable_const _) hx2, integral_const,
    probReal_univ, one_smul] at hjensen
  refine (mul_le_mul_of_nonneg_left hjensen (by positivity)).trans ?_
  rw [← integral_const_mul, gaussianSmoothedPDF_def]
  refine integral_mono (hexp_int.const_mul _) (integrable_gaussianPDFReal_left P₀ hτ y) fun x ↦ ?_
  rw [gaussianPDFReal_toNNReal_of_pos hτ]
  refine mul_le_mul (inv_anti₀ (by positivity)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by positivity)))) ?_
    (Real.exp_pos _).le (by positivity)
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by linarith : 2 * τ₁ ≤ 2 * τ)).trans
    ((div_le_div_iff₀ (by positivity) hτ₁).mpr (by nlinarith [sq_nonneg (y + x)]))

/-- Uniform quadratic upper bound $|\log q_\tau(y) + 1| \le
C_{\mathrm{log}}(P_0, \tau_1, \tau_2)(1 + y^2)$ across $\tau \in [\tau_1, \tau_2]$ under finite
second moment (`MemLp id 2 P₀`). -/
theorem abs_log_gaussianSmoothedPDF_add_one_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ) (h2 : τ ≤ τ₂) (y : ℝ) :
    |Real.log (gaussianSmoothedPDF P₀ τ y) + 1| ≤
      smoothedLogDomConst P₀ τ₁ τ₂ * (1 + y ^ 2) := by
  have hτ : 0 < τ := hτ₁.trans_le h1
  have hτ₂ : 0 < τ₂ := hτ.trans_le h2
  set u := gaussianSmoothedPDF P₀ τ y with hu_def
  set c₁ := |Real.log ((Real.sqrt (2 * Real.pi * τ₁))⁻¹)|
  set c₂ := |Real.log ((Real.sqrt (2 * Real.pi * τ₂))⁻¹)|
  have hlog_ub : Real.log u ≤ c₁ :=
    (Real.log_le_log (gaussianSmoothedPDF_pos P₀ hτ y) ((gaussianSmoothedPDF_le P₀ hτ y).trans
      (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left h1 (by positivity)))))).trans (le_abs_self _)
  have hge := Real.log_le_log (by positivity) (gaussianSmoothedPDF_ge_exp P₀ hX hτ₁ h1 h2 y)
  rw [← hu_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, neg_div] at hge
  have hm2_nn : 0 ≤ ∫ x, x ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hm2_div : 0 ≤ (y ^ 2 + ∫ x, x ^ 2 ∂P₀) / τ₁ := div_nonneg (by positivity) hτ₁.le
  have habs_log : |Real.log u| ≤ c₁ + c₂ + (y ^ 2 + ∫ x, x ^ 2 ∂P₀) / τ₁ := abs_le.mpr
    ⟨by linarith [neg_le_abs (Real.log ((Real.sqrt (2 * Real.pi * τ₂))⁻¹)),
      abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi * τ₁))⁻¹))],
     by linarith [abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi * τ₂))⁻¹))]⟩
  have hquad : (y ^ 2 + ∫ x, x ^ 2 ∂P₀) / τ₁ ≤ ((1 + ∫ x, x ^ 2 ∂P₀) / τ₁) * (1 + y ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hτ₁]; nlinarith [sq_nonneg y]
  have hc_le := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y] : (1 : ℝ) ≤ 1 + y ^ 2)
    (by positivity : 0 ≤ c₁ + c₂ + 1)
  linarith [(abs_add_le (Real.log u) 1).trans_eq (by simp : |Real.log u| + |(1 : ℝ)| =
    |Real.log u| + 1), show (c₁ + c₂ + 1) * (1 + y ^ 2) +
    ((1 + ∫ x, x ^ 2 ∂P₀) / τ₁) * (1 + y ^ 2) = smoothedLogDomConst P₀ τ₁ τ₂ * (1 + y ^ 2) by
    dsimp [smoothedLogDomConst, c₁, c₂]; ring]

private lemma integrable_prod_gaussianPDFReal (P₀ : Measure ℝ) {τ : ℝ} (hτ : 0 < τ)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_y : ∀ x, Integrable (g x) (gaussianReal x τ.toNNReal))
    (hg_x : Integrable (fun x ↦ ∫ y, ‖g x y‖ ∂gaussianReal x τ.toNNReal) P₀) :
    Integrable (Function.uncurry fun x y ↦ g x y * gaussianPDFReal x τ.toNNReal y)
      (P₀.prod volume) := by
  have hv := (Real.toNNReal_pos.mpr hτ).ne'
  have hm : Measurable (Function.uncurry fun x y ↦ g x y * gaussianPDFReal x τ.toNNReal y) :=
    hg_meas.mul (by simp only [gaussianPDFReal_def]; fun_prop)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦
    ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp (hg_y x)).congr
      (ae_of_all _ fun _ ↦ by simp [mul_comm]), hg_x.congr (ae_of_all _ fun x ↦ ?_)⟩
  dsimp only [Function.uncurry_apply_pair]; rw [integral_gaussianReal_eq_integral_smul hv]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
      mul_comm])

private lemma integral_prod_gaussianPDFReal (P₀ : Measure ℝ) [SFinite P₀] {τ : ℝ} (hτ : 0 < τ)
    {g : ℝ → ℝ → ℝ} (hprod : Integrable
      (Function.uncurry fun x y ↦ g x y * gaussianPDFReal x τ.toNNReal y) (P₀.prod volume)) :
    ∫ y, (∫ x, g x y * gaussianPDFReal x τ.toNNReal y ∂P₀) =
      ∫ x, (∫ y, g x y ∂gaussianReal x τ.toNNReal) ∂P₀ := by
  rw [← integral_integral_swap hprod]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hτ).ne']
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])

private lemma integrable_prod_one_gaussianPDFReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) : Integrable (Function.uncurry fun x y ↦
      1 * gaussianPDFReal x τ.toNNReal y) (P₀.prod volume) :=
  integrable_prod_gaussianPDFReal P₀ hτ measurable_const (fun _ ↦ integrable_const 1) (by simp)

/-- For every probability measure $P_0$ on $\mathbb{R}$ and $\tau > 0$,
`ProbabilityTheory.gaussianSmoothedPDF` belongs to $L^1(\mathbb{R})$. -/
theorem integrable_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) : Integrable (gaussianSmoothedPDF P₀ τ) volume :=
  (integrable_prod_one_gaussianPDFReal P₀ hτ).integral_prod_right.congr
    (ae_of_all _ fun _ ↦ by simp [gaussianSmoothedPDF_def])

/-- For every probability measure $P_0$ on $\mathbb{R}$ and $\tau > 0$,
$\int_{\mathbb{R}} q_\tau(y)\,\mathrm{d}y = 1$. -/
theorem integral_gaussianSmoothedPDF_eq_one (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) : ∫ y, gaussianSmoothedPDF P₀ τ y = 1 := by
  simpa [gaussianSmoothedPDF_def] using integral_prod_gaussianPDFReal P₀ hτ
    (integrable_prod_one_gaussianPDFReal P₀ hτ)

private lemma integrable_prod_sq_gaussianPDFReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (Function.uncurry fun x y ↦ y ^ 2 * gaussianPDFReal x τ.toNNReal y)
      (P₀.prod volume) :=
  integrable_prod_gaussianPDFReal P₀ hτ (measurable_snd.pow_const 2)
    (fun _ ↦ (memLp_id_gaussianReal 2).integrable_sq)
    ((hX.integrable_sq.add (integrable_const τ)).congr (ae_of_all _ fun x ↦ by
      simp [integral_sq_gaussianReal, Real.coe_toNNReal _ hτ.le, add_comm]))

/-- For any probability measure $P_0$ on $\mathbb{R}$ with finite second moment (`MemLp id 2 P₀`)
and $\tau > 0$, $y \mapsto y^2 q_\tau(y)$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_sq_mul_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y ↦ y ^ 2 * gaussianSmoothedPDF P₀ τ y) volume :=
  (integrable_prod_sq_gaussianPDFReal P₀ hX hτ).integral_prod_right.congr (ae_of_all _ fun y ↦ by
    dsimp [gaussianSmoothedPDF_def]; rw [integral_const_mul])

/-- Smoothed second-moment identity $\int_{\mathbb{R}} y^2 q_\tau(y)\,\mathrm{d}y =
\int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x) + \tau$ under finite second moment (`MemLp id 2 P₀`). -/
theorem integral_sq_mul_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, y ^ 2 * gaussianSmoothedPDF P₀ τ y = (∫ x, x ^ 2 ∂P₀) + τ := by
  rw [show (fun y : ℝ ↦ y ^ 2 * gaussianSmoothedPDF P₀ τ y) =
      fun y ↦ ∫ x, y ^ 2 * gaussianPDFReal x τ.toNNReal y ∂P₀ from
      funext fun y ↦ by rw [gaussianSmoothedPDF_def, integral_const_mul],
    integral_prod_gaussianPDFReal P₀ hτ (integrable_prod_sq_gaussianPDFReal P₀ hX hτ)]
  simp_rw [integral_sq_gaussianReal, Real.coe_toNNReal _ hτ.le, add_comm τ]
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) P₀ := hX.integrable_sq
  rw [integral_add hx2 (integrable_const τ), integral_const, probReal_univ, one_smul]

/-- For any probability measure $P_0$ on $\mathbb{R}$ with finite second moment (`MemLp id 2 P₀`)
and $\tau > 0$, $y \mapsto (1 + y^2) q_\tau(y)$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_one_add_sq_mul_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y ↦ (1 + y ^ 2) * gaussianSmoothedPDF P₀ τ y) volume :=
  ((integrable_gaussianSmoothedPDF P₀ hτ).add
    (integrable_sq_mul_gaussianSmoothedPDF P₀ hX hτ)).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)

end GaussianSmoothedDensityAndBounds

/-! ### Heat equation, Fisher-score domination, and de Bruijn's identity -/

section HeatEquationAndDeBruijn

private lemma hasDerivAt_gaussianPDFReal_y {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    HasDerivAt (fun u ↦ gaussianPDFReal x τ.toNNReal u)
      ((x - y) / τ * gaussianPDFReal x τ.toNNReal y) y :=
  (hasDerivAt_gaussianPDFReal x τ.toNNReal y).congr_deriv (by rw [Real.coe_toNNReal _ hτ.le]; ring)

private lemma hasDerivAt_score_mul_gaussianPDFReal_y {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    HasDerivAt (fun u ↦ (x - u) / τ * gaussianPDFReal x τ.toNNReal u)
      (((y - x) ^ 2 / τ ^ 2 - 1 / τ) * gaussianPDFReal x τ.toNNReal y) y :=
  (((by exact (((hasDerivAt_id' y).const_sub x).div_const τ).congr_deriv (by ring) :
    HasDerivAt (fun u ↦ (x - u) / τ) (-1 / τ) y).mul
    (hasDerivAt_gaussianPDFReal_y hτ x y)).congr_deriv (by field_simp [hτ.ne']; ring))

private lemma hasDerivAt_gaussianPDFReal_tau {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    HasDerivAt (fun s ↦ gaussianPDFReal x s.toNNReal y)
      (((y - x) ^ 2 / τ ^ 2 - 1 / τ) / 2 * gaussianPDFReal x τ.toNNReal y) τ := by
  have h2πτ : 0 < 2 * Real.pi * τ := by positivity
  have h_pre := ((by simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi) :
    HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) τ).sqrt h2πτ.ne').inv
    (Real.sqrt_pos.mpr h2πτ).ne'
  have h_arg : HasDerivAt (fun s ↦ -(y - x) ^ 2 / (2 * s)) ((y - x) ^ 2 * 2 / (2 * τ) ^ 2) τ :=
    ((hasDerivAt_const τ (-(y - x) ^ 2)).div (by simpa using (hasDerivAt_id τ).const_mul 2)
      (by positivity)).congr_deriv (by ring)
  have h_ev : (fun s ↦ (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * s)))
      =ᶠ[nhds τ] fun s ↦ gaussianPDFReal x s.toNNReal y := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs using (gaussianPDFReal_toNNReal_of_pos hs x y).symm
  refine ((h_pre.mul h_arg.exp).congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  simp only [Pi.inv_apply]; rw [gaussianPDFReal_toNNReal_of_pos hτ x y, Real.sq_sqrt h2πτ.le]
  field_simp [hτ.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr h2πτ).ne']; ring

private noncomputable def smoothedDerivDomConst (τ₁ τ₂ : ℝ) : ℝ :=
  (5 / τ₁ + 1) * Real.sqrt (2 * τ₂ / τ₁)

private lemma mul_exp_neg_le_one {u : ℝ} : u * Real.exp (-u) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u))
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private lemma smoothedDerivDomConst_nonneg {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) :
    0 ≤ smoothedDerivDomConst τ₁ τ₂ := by dsimp only [smoothedDerivDomConst]; positivity

private lemma gaussianPDFReal_deriv_dom_le {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ)
    (h2 : τ ≤ τ₂) (x y : ℝ) :
    ((y - x) ^ 2 / τ ^ 2 + 1 / τ + 1) * gaussianPDFReal x τ.toNNReal y ≤
      smoothedDerivDomConst τ₁ τ₂ * gaussianPDFReal x (2 * τ₂).toNNReal y := by
  have hτ := hτ₁.trans_le h1; have hτ₂ := hτ.trans_le h2; have h2τ₂ : 0 < 2 * τ₂ := by positivity
  set z := y - x
  have hexp_le : ∀ c : ℝ, 0 < c → c ≤ 4 * τ₂ →
      Real.exp (-z ^ 2 / c) ≤ Real.exp (-z ^ 2 / (4 * τ₂)) := fun c hc hle ↦ Real.exp_le_exp.mpr
    (by rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left (sq_nonneg z) hc hle)
  have h_u : z ^ 2 / (4 * τ) * Real.exp (-z ^ 2 / (4 * τ)) ≤ 1 := by
    simpa [neg_div] using mul_exp_neg_le_one (u := z ^ 2 / (4 * τ))
  have h_sq : z ^ 2 / τ ^ 2 * Real.exp (-z ^ 2 / (2 * τ)) ≤
      (4 / τ₁) * Real.exp (-z ^ 2 / (4 * τ₂)) := by
    rw [show z ^ 2 / τ ^ 2 * Real.exp (-z ^ 2 / (2 * τ)) = (4 / τ) *
      (z ^ 2 / (4 * τ) * Real.exp (-z ^ 2 / (4 * τ))) * Real.exp (-z ^ 2 / (4 * τ)) by
      rw [show -z ^ 2 / (2 * τ) = -z ^ 2 / (4 * τ) + (-z ^ 2 / (4 * τ)) by ring, Real.exp_add]
      field_simp [hτ.ne']]
    exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hτ₁ h1) h_u
      (by positivity) (by positivity)) (hexp_le _ (by positivity) (by linarith)) (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring)
  have h_cst : (1 / τ + 1) * Real.exp (-z ^ 2 / (2 * τ)) ≤
      (1 / τ₁ + 1) * Real.exp (-z ^ 2 / (4 * τ₂)) :=
    mul_le_mul (by gcongr) (hexp_le _ (by positivity) (by linarith)) (Real.exp_pos _).le
      (by positivity)
  have h_sum : (z ^ 2 / τ ^ 2 + 1 / τ + 1) * Real.exp (-z ^ 2 / (2 * τ)) ≤
      (5 / τ₁ + 1) * Real.exp (-z ^ 2 / (4 * τ₂)) := by
    rw [show (z ^ 2 / τ ^ 2 + 1 / τ + 1) * Real.exp (-z ^ 2 / (2 * τ)) =
      z ^ 2 / τ ^ 2 * Real.exp (-z ^ 2 / (2 * τ)) + (1 / τ + 1) * Real.exp (-z ^ 2 / (2 * τ))
      by ring]
    exact (add_le_add h_sq h_cst).trans_eq (by ring)
  have h_sqrt_id : (Real.sqrt (2 * Real.pi * τ₁))⁻¹ =
      Real.sqrt (2 * τ₂ / τ₁) * (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹ := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 * τ₂),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv, mul_inv]
    field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne', (Real.sqrt_pos.mpr hτ₁).ne',
      (Real.sqrt_pos.mpr h2τ₂).ne']
  rw [gaussianPDFReal_toNNReal_of_pos hτ, gaussianPDFReal_toNNReal_of_pos h2τ₂,
    show -(y - x) ^ 2 / (2 * (2 * τ₂)) = -z ^ 2 / (4 * τ₂) by ring, mul_left_comm]
  exact (mul_le_mul (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left h1 (by positivity)))) h_sum (by positivity)
    (by positivity)).trans_eq (by rw [h_sqrt_id, smoothedDerivDomConst]; ring)

private lemma abs_score_mul_gaussianPDFReal_le {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ)
    (h2 : τ ≤ τ₂) (x y : ℝ) :
    |(x - y) / τ * gaussianPDFReal x τ.toNNReal y| ≤
      smoothedDerivDomConst τ₁ τ₂ * gaussianPDFReal x (2 * τ₂).toNNReal y := by
  have hτ : 0 < τ := hτ₁.trans_le h1
  have ha_sq : (|x - y| / τ) ^ 2 = (y - x) ^ 2 / τ ^ 2 := by rw [div_pow, sq_abs]; ring
  rw [abs_mul, abs_div, abs_of_pos hτ, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (|x - y| / τ - 1), show 0 ≤ 1 / τ by positivity])
    (gaussianPDFReal_nonneg _ _ _)).trans (gaussianPDFReal_deriv_dom_le hτ₁ h1 h2 x y)

private lemma abs_hess_mul_gaussianPDFReal_le {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ)
    (h2 : τ ≤ τ₂) (x y : ℝ) :
    |((y - x) ^ 2 / τ ^ 2 - 1 / τ) * gaussianPDFReal x τ.toNNReal y| ≤
      smoothedDerivDomConst τ₁ τ₂ * gaussianPDFReal x (2 * τ₂).toNNReal y := by
  have hτ : 0 < τ := hτ₁.trans_le h1
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_right
    (by linarith [abs_sub ((y - x) ^ 2 / τ ^ 2) (1 / τ),
      abs_of_nonneg (by positivity : 0 ≤ (y - x) ^ 2 / τ ^ 2),
      abs_of_pos (by positivity : 0 < 1 / τ)])
    (gaussianPDFReal_nonneg _ _ _)).trans (gaussianPDFReal_deriv_dom_le hτ₁ h1 h2 x y)

private lemma integrable_of_abs_le_smoothedDerivDom (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ smoothedDerivDomConst τ τ * gaussianPDFReal x (2 * τ).toNNReal y) :
    Integrable g P₀ :=
  ((integrable_gaussianPDFReal_left P₀ (by positivity) y).const_mul
    (smoothedDerivDomConst τ τ)).mono' hg.aestronglyMeasurable
    (ae_of_all P₀ fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))

/-- For any probability measure $P_0$ on $\mathbb{R}$, $\tau > 0$, and $y \in \mathbb{R}$, the
score-weighted Gaussian kernel $x \mapsto \frac{x - y}{\tau} \phi_\tau(y - x)$ is $P_0$-integrable.
-/
lemma integrable_score_mul_gaussianPDFReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    Integrable (fun x ↦ (x - y) / τ * gaussianPDFReal x τ.toNNReal y) P₀ :=
  integrable_of_abs_le_smoothedDerivDom P₀ hτ y (by simp only [gaussianPDFReal_def]; fun_prop)
    fun x ↦ abs_score_mul_gaussianPDFReal_le hτ le_rfl le_rfl x y

private lemma integrable_hess_mul_gaussianPDFReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    Integrable (fun x ↦ ((y - x) ^ 2 / τ ^ 2 - 1 / τ) * gaussianPDFReal x τ.toNNReal y) P₀ :=
  integrable_of_abs_le_smoothedDerivDom P₀ hτ y (by simp only [gaussianPDFReal_def]; fun_prop)
    fun x ↦ abs_hess_mul_gaussianPDFReal_le hτ le_rfl le_rfl x y

private lemma norm_le_smoothedDerivDom_inv_sqrt {τ₁ τ₂ x u val : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hb : |val| ≤ smoothedDerivDomConst τ₁ τ₂ * gaussianPDFReal x (2 * τ₂).toNNReal u) :
    ‖val‖ ≤ smoothedDerivDomConst τ₁ τ₂ * (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹ :=
  (Real.norm_eq_abs _).trans_le (hb.trans (mul_le_mul_of_nonneg_left
    (gaussianPDFReal_le_inv_sqrt (by positivity) x u) (smoothedDerivDomConst_nonneg hτ₁)))

/-- First spatial derivative of `ProbabilityTheory.gaussianSmoothedPDF`: for any probability
measure $P_0$ on $\mathbb{R}$, $\tau > 0$, and $y \in \mathbb{R}$,
$q_\tau'(y) = \int_{\mathbb{R}} \frac{x - y}{\tau} \phi_\tau(y - x)\,\mathrm{d}P_0(x)$. -/
theorem hasDerivAt_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : 0 < τ) (y : ℝ) : HasDerivAt (gaussianSmoothedPDF P₀ τ)
      (∫ x, (x - y) / τ * gaussianPDFReal x τ.toNNReal y ∂P₀) y :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun u ↦ (integrable_gaussianPDFReal_left P₀ hτ u).aestronglyMeasurable)
    (integrable_gaussianPDFReal_left P₀ hτ y)
    (integrable_score_mul_gaussianPDFReal P₀ hτ y).aestronglyMeasurable
    (ae_of_all P₀ fun x u _ ↦ norm_le_smoothedDerivDom_inv_sqrt hτ hτ
      (abs_score_mul_gaussianPDFReal_le hτ le_rfl le_rfl x u))
    (integrable_const _) (ae_of_all P₀ fun x u _ ↦ hasDerivAt_gaussianPDFReal_y hτ x u)).2

/-- Explicit `deriv` formula for the first spatial derivative of
`ProbabilityTheory.gaussianSmoothedPDF` at $\tau > 0$. -/
theorem deriv_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ)
    (y : ℝ) : deriv (gaussianSmoothedPDF P₀ τ) y =
      ∫ x, (x - y) / τ * gaussianPDFReal x τ.toNNReal y ∂P₀ :=
  (hasDerivAt_gaussianSmoothedPDF P₀ hτ y).deriv

/-- Second spatial derivative of `ProbabilityTheory.gaussianSmoothedPDF`: for any probability
measure $P_0$ on $\mathbb{R}$, $\tau > 0$, and $y \in \mathbb{R}$,
$q_\tau''(y) = \int_{\mathbb{R}} (\frac{(y - x)^2}{\tau^2} - \frac{1}{\tau}) \phi_\tau(y - x)\,
\mathrm{d}P_0(x)$. -/
theorem hasDerivAt_deriv_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : 0 < τ) (y : ℝ) : HasDerivAt (deriv (gaussianSmoothedPDF P₀ τ))
      (∫ x, ((y - x) ^ 2 / τ ^ 2 - 1 / τ) * gaussianPDFReal x τ.toNNReal y ∂P₀) y :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun u ↦
      (integrable_score_mul_gaussianPDFReal P₀ hτ u).aestronglyMeasurable)
    (integrable_score_mul_gaussianPDFReal P₀ hτ y)
    (integrable_hess_mul_gaussianPDFReal P₀ hτ y).aestronglyMeasurable
    (ae_of_all P₀ fun x u _ ↦ norm_le_smoothedDerivDom_inv_sqrt hτ hτ
      (abs_hess_mul_gaussianPDFReal_le hτ le_rfl le_rfl x u))
    (integrable_const _) (ae_of_all P₀ fun x u _ ↦ hasDerivAt_score_mul_gaussianPDFReal_y hτ x u)).2
    |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ deriv_gaussianSmoothedPDF P₀ hτ u)

/-- Explicit `deriv` formula for the second spatial derivative of
`ProbabilityTheory.gaussianSmoothedPDF` at $\tau > 0$. -/
theorem deriv_deriv_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : 0 < τ) (y : ℝ) : deriv (deriv (gaussianSmoothedPDF P₀ τ)) y =
      ∫ x, ((y - x) ^ 2 / τ ^ 2 - 1 / τ) * gaussianPDFReal x τ.toNNReal y ∂P₀ :=
  (hasDerivAt_deriv_gaussianSmoothedPDF P₀ hτ y).deriv

/-- Heat equation $\partial_\tau q_\tau(y) = \frac{1}{2} q_\tau''(y)$ for
`ProbabilityTheory.gaussianSmoothedPDF` at every $\tau > 0$ and $y \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianSmoothedPDF_tau (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun s ↦ gaussianSmoothedPDF P₀ s y)
      ((1 / 2 : ℝ) * deriv (deriv (gaussianSmoothedPDF P₀ τ)) y) τ := by
  let τ₁ := τ / 2; let τ₂ := 2 * τ
  have hτ₁ : 0 < τ₁ := by positivity
  have hs_nhds := Icc_mem_nhds (by dsimp [τ₁]; linarith : τ₁ < τ) (by dsimp [τ₂]; linarith : τ < τ₂)
  have hdom : ∀ x s : ℝ, s ∈ Set.Icc τ₁ τ₂ →
      ‖((y - x) ^ 2 / s ^ 2 - 1 / s) / 2 * gaussianPDFReal x s.toNNReal y‖ ≤
        smoothedDerivDomConst τ₁ τ₂ * (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹ / 2 := fun x s hs ↦ by
    rw [show ((y - x) ^ 2 / s ^ 2 - 1 / s) / 2 * gaussianPDFReal x s.toNNReal y =
      (((y - x) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal x s.toNNReal y) / 2 by ring, norm_div,
      Real.norm_of_nonneg zero_le_two]
    exact div_le_div_of_nonneg_right (norm_le_smoothedDerivDom_inv_sqrt hτ₁ (by positivity)
      (abs_hess_mul_gaussianPDFReal_le hτ₁ hs.1 hs.2 x y)) zero_le_two
  have hm_f : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x ↦ gaussianPDFReal x s.toNNReal y) P₀ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
      using (integrable_gaussianPDFReal_left P₀ hs y).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hm_f
    (integrable_gaussianPDFReal_left P₀ hτ y)
    (((integrable_hess_mul_gaussianPDFReal P₀ hτ y).div_const 2).aestronglyMeasurable.congr
      (ae_of_all P₀ fun _ ↦ by dsimp only; ring))
    (ae_of_all P₀ hdom) (integrable_const _)
    (ae_of_all P₀ fun x s hs ↦
      hasDerivAt_gaussianPDFReal_tau (hτ₁.trans_le hs.1) x y)).2.congr_deriv ?_
  rw [deriv_deriv_gaussianSmoothedPDF P₀ hτ y, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all P₀ fun _ ↦ by ring)

/-- Explicit `deriv` form of the heat equation
$\partial_\tau q_\tau(y) = \frac{1}{2} q_\tau''(y)$. -/
theorem deriv_gaussianSmoothedPDF_tau (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : 0 < τ) (y : ℝ) : deriv (fun s ↦ gaussianSmoothedPDF P₀ s y) τ =
      (1 / 2 : ℝ) * deriv (deriv (gaussianSmoothedPDF P₀ τ)) y :=
  (hasDerivAt_gaussianSmoothedPDF_tau P₀ hτ y).deriv

private lemma abs_integral_le_smoothedDerivDom (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ₁ τ₂ : ℝ} (hτ₂ : 0 < τ₂) (y : ℝ) {g : ℝ → ℝ} (hg : Integrable g P₀)
    (hb : ∀ x, |g x| ≤ smoothedDerivDomConst τ₁ τ₂ * gaussianPDFReal x (2 * τ₂).toNNReal y) :
    |∫ x, g x ∂P₀| ≤ smoothedDerivDomConst τ₁ τ₂ * gaussianSmoothedPDF P₀ (2 * τ₂) y :=
  abs_integral_le_integral_abs.trans ((integral_mono hg.abs
    ((integrable_gaussianPDFReal_left P₀ (by positivity) y).const_mul _) hb).trans_eq
    (by rw [integral_const_mul, gaussianSmoothedPDF_def]))

private lemma abs_deriv_gaussianSmoothedPDF_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ) (h2 : τ ≤ τ₂) (y : ℝ) :
    |deriv (gaussianSmoothedPDF P₀ τ) y| ≤
      smoothedDerivDomConst τ₁ τ₂ * gaussianSmoothedPDF P₀ (2 * τ₂) y := by
  rw [deriv_gaussianSmoothedPDF P₀ (hτ₁.trans_le h1) y]
  exact abs_integral_le_smoothedDerivDom P₀ ((hτ₁.trans_le h1).trans_le h2) y
    (integrable_score_mul_gaussianPDFReal P₀ (hτ₁.trans_le h1) y)
    fun x ↦ abs_score_mul_gaussianPDFReal_le hτ₁ h1 h2 x y

private lemma abs_deriv_deriv_gaussianSmoothedPDF_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ) (h2 : τ ≤ τ₂) (y : ℝ) :
    |deriv (deriv (gaussianSmoothedPDF P₀ τ)) y| ≤
      smoothedDerivDomConst τ₁ τ₂ * gaussianSmoothedPDF P₀ (2 * τ₂) y := by
  rw [deriv_deriv_gaussianSmoothedPDF P₀ (hτ₁.trans_le h1) y]
  exact abs_integral_le_smoothedDerivDom P₀ ((hτ₁.trans_le h1).trans_le h2) y
    (integrable_hess_mul_gaussianPDFReal P₀ (hτ₁.trans_le h1) y)
    fun x ↦ abs_hess_mul_gaussianPDFReal_le hτ₁ h1 h2 x y

private lemma one_add_sq_mul_gaussianPDFReal_le {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    (1 + y ^ 2) * gaussianPDFReal x σ.toNNReal y ≤
      (1 + 2 * x ^ 2 + 4 * σ) * (Real.sqrt (2 * Real.pi * σ))⁻¹ := by
  rw [gaussianPDFReal_toNNReal_of_pos hσ, mul_left_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hexp1 : Real.exp (-(y - x) ^ 2 / (2 * σ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have h2z : 2 * (y - x) ^ 2 * Real.exp (-(y - x) ^ 2 / (2 * σ)) ≤ 4 * σ := by
    rw [show 2 * (y - x) ^ 2 * Real.exp (-(y - x) ^ 2 / (2 * σ)) =
      (4 * σ) * ((y - x) ^ 2 / (2 * σ) * Real.exp (-(y - x) ^ 2 / (2 * σ))) by
      field_simp [hσ.ne']; ring]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa [neg_div] using mul_exp_neg_le_one (u := (y - x) ^ 2 / (2 * σ)))
  have h1 := mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (y - 2 * x)] : 1 + y ^ 2 ≤ (1 + 2 * x ^ 2) + 2 * (y - x) ^ 2)
    (Real.exp_pos (-(y - x) ^ 2 / (2 * σ))).le
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 1 + 2 * x ^ 2) hexp1]

private lemma tendsto_one_add_sq_mul_gaussianSmoothedPDF_of_tendsto_sq (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] (hX : MemLp id 2 P₀) {l : Filter ℝ} [l.IsCountablyGenerated]
    {σ : ℝ} (hσ : 0 < σ) (hu : ∀ x : ℝ, Tendsto (fun y ↦ (y - x) ^ 2 / (2 * σ)) l atTop) :
    Tendsto (fun y ↦ (1 + y ^ 2) * gaussianSmoothedPDF P₀ σ y) l (nhds 0) := by
  have hpt_lim : ∀ x : ℝ,
      Tendsto (fun y ↦ (1 + y ^ 2) * gaussianPDFReal x σ.toNNReal y) l (nhds 0) := fun x ↦ by
    refine squeeze_zero (g := fun y ↦ (Real.sqrt (2 * Real.pi * σ))⁻¹ *
        ((1 + 2 * x ^ 2) * Real.exp (-((y - x) ^ 2 / (2 * σ))) +
          4 * σ * (((y - x) ^ 2 / (2 * σ)) * Real.exp (-((y - x) ^ 2 / (2 * σ))))))
      (fun _ ↦ mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)) (fun y ↦ ?_) ?_
    · rw [gaussianPDFReal_toNNReal_of_pos hσ,
        show -(y - x) ^ 2 / (2 * σ) = -((y - x) ^ 2 / (2 * σ)) by ring, mul_left_comm]
      have hy2 : 1 + y ^ 2 ≤ (1 + 2 * x ^ 2) + 4 * σ * ((y - x) ^ 2 / (2 * σ)) := by
        rw [show 4 * σ * ((y - x) ^ 2 / (2 * σ)) = 2 * (y - x) ^ 2 by field_simp [hσ.ne']; ring]
        nlinarith [sq_nonneg (y - 2 * x)]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hy2 (Real.exp_pos _).le) (by positivity)).trans_eq (by ring)
    · have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa [Function.comp_def] using ((((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        (hu x)).const_mul (1 + 2 * x ^ 2)).add ((h1.comp (hu x)).const_mul (4 * σ))).const_mul
        (Real.sqrt (2 * Real.pi * σ))⁻¹
  have hlim : Tendsto (fun y ↦ ∫ x, (1 + y ^ 2) * gaussianPDFReal x σ.toNNReal y ∂P₀) l
      (nhds (∫ _ : ℝ, (0 : ℝ) ∂P₀)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun y ↦
        ((integrable_gaussianPDFReal_left P₀ hσ y).const_mul (1 + y ^ 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ae_of_all P₀ fun x ↦
        (Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))).trans_le
          (one_add_sq_mul_gaussianPDFReal_le hσ x y))
      ((((integrable_const (1 : ℝ)).add (hX.integrable_sq.const_mul 2)).add
        (integrable_const (4 * σ))).mul_const _) (ae_of_all P₀ hpt_lim)
  simp only [integral_zero] at hlim
  exact hlim.congr fun y ↦ by rw [integral_const_mul, gaussianSmoothedPDF_def]

/-- Under finite second moment (`MemLp id 2 P₀`) and $\sigma > 0$,
$(1 + y^2) q_\sigma(y) \to 0$ as $y \to +\infty$. -/
lemma tendsto_one_add_sq_mul_gaussianSmoothedPDF_atTop (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y ↦ (1 + y ^ 2) * gaussianSmoothedPDF P₀ σ y) atTop (nhds 0) :=
  tendsto_one_add_sq_mul_gaussianSmoothedPDF_of_tendsto_sq P₀ hX hσ fun x ↦ (((tendsto_pow_atTop
    (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id)).congr
    fun _ ↦ by dsimp [Function.comp_def]; ring).atTop_div_const (by positivity)

/-- Under finite second moment (`MemLp id 2 P₀`) and $\sigma > 0$,
$(1 + y^2) q_\sigma(y) \to 0$ as $y \to -\infty$. -/
lemma tendsto_one_add_sq_mul_gaussianSmoothedPDF_atBot (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y ↦ (1 + y ^ 2) * gaussianSmoothedPDF P₀ σ y) atBot (nhds 0) :=
  tendsto_one_add_sq_mul_gaussianSmoothedPDF_of_tendsto_sq P₀ hX hσ fun x ↦ (((tendsto_pow_atTop
    (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_add_const_left atBot x
    tendsto_neg_atBot_atTop)).congr fun _ ↦ by dsimp [Function.comp_def]; ring).atTop_div_const
    (by positivity)

private lemma continuous_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) : Continuous (gaussianSmoothedPDF P₀ τ) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_gaussianSmoothedPDF P₀ hτ y).continuousAt

private lemma continuous_deriv_deriv_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) : Continuous (deriv (deriv (gaussianSmoothedPDF P₀ τ))) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ smoothedDerivDomConst τ τ * (Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹)
    (Eventually.of_forall fun u ↦
      (integrable_hess_mul_gaussianPDFReal P₀ hτ u).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ae_of_all P₀ fun x ↦
      norm_le_smoothedDerivDom_inv_sqrt hτ hτ
        (abs_hess_mul_gaussianPDFReal_le hτ le_rfl le_rfl x u))
    (integrable_const _)
    (ae_of_all P₀ fun _ ↦ Continuous.tendsto (by simp only [gaussianPDFReal_def]; fun_prop) y)
  exact (deriv_deriv_gaussianSmoothedPDF P₀ hτ y ▸ hlim).congr'
    (Eventually.of_forall fun u ↦ (deriv_deriv_gaussianSmoothedPDF P₀ hτ u).symm)

private lemma sq_div_mul_gaussianPDFReal_le {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y ≤
      smoothedDerivDomConst τ τ * gaussianPDFReal x (2 * τ).toNNReal y := by
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 1 / τ by positivity])
    (gaussianPDFReal_nonneg _ _ _)).trans (gaussianPDFReal_deriv_dom_le hτ le_rfl le_rfl x y)

/-- Pointwise Fisher-score domination $(q_\tau'(y))^2 / q_\tau(y) \le
\int_{\mathbb{R}} \frac{(x - y)^2}{\tau^2} \phi_\tau(y - x)\,\mathrm{d}P_0(x)$ for every
probability measure $P_0$, $\tau > 0$, and $y \in \mathbb{R}$. -/
theorem deriv_gaussianSmoothedPDF_sq_div_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    (deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y ≤
      ∫ x, (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y ∂P₀ := by
  rw [div_le_iff₀ (gaussianSmoothedPDF_pos P₀ hτ y), mul_comm, deriv_gaussianSmoothedPDF P₀ hτ y]
  set f : ℝ → ℝ := fun x ↦ (x - y) / τ * Real.sqrt (gaussianPDFReal x τ.toNNReal y)
  set g : ℝ → ℝ := fun x ↦ Real.sqrt (gaussianPDFReal x τ.toNNReal y)
  have hf_lp : MemLp f 2 P₀ := (memLp_two_iff_integrable_sq
    (Continuous.measurable (by
      dsimp only [f]; simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable).mpr
    (integrable_of_abs_le_smoothedDerivDom P₀ hτ y
      (by dsimp only [f]; simp only [gaussianPDFReal_def]; fun_prop) fun x ↦
      by dsimp only [f]; rw [abs_of_nonneg (sq_nonneg _), mul_pow,
          Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _), div_pow]
         exact sq_div_mul_gaussianPDFReal_le hτ x y)
  have hg_lp : MemLp g 2 P₀ := (memLp_two_iff_integrable_sq
    (Continuous.measurable (by
      dsimp only [g]; simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable).mpr
    ((integrable_gaussianPDFReal_left P₀ hτ y).congr
      (ae_of_all P₀ fun x ↦ (Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)).symm))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp
  rw [show (fun x ↦ f x * g x) = fun x ↦ (x - y) / τ * gaussianPDFReal x τ.toNNReal y from
      funext fun x ↦ by dsimp [f, g]; rw [mul_assoc, ← Real.sqrt_mul (gaussianPDFReal_nonneg _ _ _),
        Real.sqrt_mul_self (gaussianPDFReal_nonneg _ _ _)],
    show (fun x ↦ f x ^ 2) = fun x ↦ (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y from
      funext fun x ↦ by
        dsimp [f]; rw [mul_pow, div_pow, Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)],
    show (fun x ↦ g x ^ 2) = fun x ↦ gaussianPDFReal x τ.toNNReal y from
      funext fun x ↦ Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _), ← gaussianSmoothedPDF_def] at hcs
  linarith

/-- Without any moment assumption on $P_0$, the Fisher-score integrand
$y \mapsto (q_\tau'(y))^2 / q_\tau(y)$ belongs to $L^1(\mathbb{R})$ for every $\tau > 0$. -/
theorem integrable_gaussianSmoothedFisherInfo (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y ↦ (deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y)
      volume := by
  have hd_cont : Continuous (deriv (gaussianSmoothedPDF P₀ τ)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_gaussianSmoothedPDF P₀ hτ y).continuousAt
  refine ((integrable_gaussianSmoothedPDF P₀ (by positivity : 0 < 2 * τ)).const_mul
    (smoothedDerivDomConst τ τ)).mono'
    (((hd_cont.pow 2).div (continuous_gaussianSmoothedPDF P₀ hτ) fun y ↦
      (gaussianSmoothedPDF_pos P₀ hτ y).ne').measurable.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos P₀ hτ y).le)]
  exact (deriv_gaussianSmoothedPDF_sq_div_le P₀ hτ y).trans (by
    have hint : Integrable (fun x ↦ (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y) P₀ :=
      integrable_of_abs_le_smoothedDerivDom P₀ hτ y
        (by simp only [gaussianPDFReal_def]; fun_prop) fun x ↦
        (abs_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))).trans_le
          (sq_div_mul_gaussianPDFReal_le hτ x y)
    exact (integral_mono hint
      ((integrable_gaussianPDFReal_left P₀ (by positivity : 0 < 2 * τ) y).const_mul _)
      fun x ↦ sq_div_mul_gaussianPDFReal_le hτ x y).trans_eq
      (by rw [integral_const_mul, gaussianSmoothedPDF_def]))

/-- Under finite second moment (`MemLp id 2 P₀`), the differential-negentropy integrand
$y \mapsto q_\tau(y) \log q_\tau(y)$ belongs to $L^1(\mathbb{R})$ for every $\tau > 0$. -/
theorem integrable_gaussianSmoothedNegentropy (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y ↦ gaussianSmoothedPDF P₀ τ y * Real.log (gaussianSmoothedPDF P₀ τ y))
      volume := by
  have hq_cont := continuous_gaussianSmoothedPDF P₀ hτ
  refine ((integrable_one_add_sq_mul_gaussianSmoothedPDF P₀ hX hτ).const_mul
    (smoothedLogDomConst P₀ τ τ + 1)).mono'
    ((hq_cont.mul (hq_cont.log fun y ↦
      (gaussianSmoothedPDF_pos P₀ hτ y).ne')).measurable.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  have hq_nn := (gaussianSmoothedPDF_pos P₀ hτ y).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_nn]
  exact (mul_le_mul_of_nonneg_left (show |Real.log (gaussianSmoothedPDF P₀ τ y)| ≤
      (smoothedLogDomConst P₀ τ τ + 1) * (1 + y ^ 2) by
    nlinarith [abs_log_gaussianSmoothedPDF_add_one_le P₀ hX hτ le_rfl le_rfl y, sq_nonneg y,
      show |Real.log (gaussianSmoothedPDF P₀ τ y)| ≤
        |Real.log (gaussianSmoothedPDF P₀ τ y) + 1| + 1 by
        simpa using abs_sub (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) 1])
    hq_nn).trans_eq (by ring)

private lemma continuous_log_add_one_mul_deriv_deriv (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) : Continuous (fun y ↦
      (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) * deriv (deriv (gaussianSmoothedPDF P₀ τ)) y) :=
  (((continuous_gaussianSmoothedPDF P₀ hτ).log fun y ↦
    (gaussianSmoothedPDF_pos P₀ hτ y).ne').add continuous_const).mul
    (continuous_deriv_deriv_gaussianSmoothedPDF P₀ hτ)

/-- Spatial integration-by-parts identity
$\int_{\mathbb{R}} (\log q_\tau(y) + 1) q_\tau''(y)\,\mathrm{d}y = -J_{P_0}(\tau)$ under finite
second moment (`MemLp id 2 P₀`). -/
theorem integral_log_add_one_mul_deriv_deriv_gaussianSmoothedPDF (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) *
      deriv (deriv (gaussianSmoothedPDF P₀ τ)) y = -gaussianSmoothedFisherInfo P₀ τ := by
  have h2τ : 0 < 2 * τ := by positivity
  set B : ℝ → ℝ := fun y ↦
    (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) * deriv (gaussianSmoothedPDF P₀ τ) y
  have hB_deriv : ∀ y : ℝ, HasDerivAt B
      ((deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y +
        (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) *
          deriv (deriv (gaussianSmoothedPDF P₀ τ)) y) y := fun y ↦
    (((((hasDerivAt_gaussianSmoothedPDF P₀ hτ y).congr_deriv
      (deriv_gaussianSmoothedPDF P₀ hτ y).symm).log
        (gaussianSmoothedPDF_pos P₀ hτ y).ne').add_const 1).mul
      ((hasDerivAt_deriv_gaussianSmoothedPDF P₀ hτ y).congr_deriv
        (deriv_deriv_gaussianSmoothedPDF P₀ hτ y).symm)).congr_deriv (by ring)
  have h_dom_mul : ∀ {g : ℝ → ℝ} (y : ℝ),
      |g y| ≤ smoothedDerivDomConst τ τ * gaussianSmoothedPDF P₀ (2 * τ) y →
      |(Real.log (gaussianSmoothedPDF P₀ τ y) + 1) * g y| ≤
        (smoothedLogDomConst P₀ τ τ * smoothedDerivDomConst τ τ) *
          ((1 + y ^ 2) * gaussianSmoothedPDF P₀ (2 * τ) y) := fun y hg ↦
    (abs_mul _ _).trans_le ((mul_le_mul
      (abs_log_gaussianSmoothedPDF_add_one_le P₀ hX hτ le_rfl le_rfl y) hg (abs_nonneg _)
      (by dsimp only [smoothedLogDomConst]; positivity)).trans_eq (by ring))
  have h_t2 : Integrable (fun y ↦ (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) *
      deriv (deriv (gaussianSmoothedPDF P₀ τ)) y) volume :=
    ((integrable_one_add_sq_mul_gaussianSmoothedPDF P₀ hX h2τ).const_mul _).mono'
      (continuous_log_add_one_mul_deriv_deriv P₀ hτ).measurable.aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
        (h_dom_mul y (abs_deriv_deriv_gaussianSmoothedPDF_le P₀ hτ le_rfl le_rfl y)))
  have hB_lim : ∀ {l : Filter ℝ},
      Tendsto (fun y ↦ (1 + y ^ 2) * gaussianSmoothedPDF P₀ (2 * τ) y) l (nhds 0) →
      Tendsto B l (nhds 0) := fun hl ↦ squeeze_zero_norm
    (fun y ↦ (Real.norm_eq_abs _).trans_le
      (h_dom_mul y (abs_deriv_gaussianSmoothedPDF_le P₀ hτ le_rfl le_rfl y)))
    (by simpa using hl.const_mul (smoothedLogDomConst P₀ τ τ * smoothedDerivDomConst τ τ))
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hB_deriv
    ((integrable_gaussianSmoothedFisherInfo P₀ hτ).add h_t2)
    (hB_lim (tendsto_one_add_sq_mul_gaussianSmoothedPDF_atBot P₀ hX h2τ))
    (hB_lim (tendsto_one_add_sq_mul_gaussianSmoothedPDF_atTop P₀ hX h2τ))
  rw [integral_add (integrable_gaussianSmoothedFisherInfo P₀ hτ) h_t2, sub_zero,
    ← gaussianSmoothedFisherInfo_def] at hibp; linarith

/-- De Bruijn's differential negentropy identity: for any probability measure $P_0$ on
$\mathbb{R}$ with finite second moment (`MemLp id 2 P₀`) and every $\tau > 0$,
$E_{P_0}'(\tau) = -\frac{1}{2} J_{P_0}(\tau)$. -/
theorem hasDerivAt_gaussianSmoothedNegentropy (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (gaussianSmoothedNegentropy P₀)
      (-(1 / 2 : ℝ) * gaussianSmoothedFisherInfo P₀ τ) τ := by
  let τ₁ := τ / 2; let τ₂ := 2 * τ
  have hτ₁ : 0 < τ₁ := by positivity
  set F : ℝ → ℝ → ℝ := fun s y ↦
    gaussianSmoothedPDF P₀ s y * Real.log (gaussianSmoothedPDF P₀ s y)
  set F' : ℝ → ℝ → ℝ := fun s y ↦ (Real.log (gaussianSmoothedPDF P₀ s y) + 1) *
    ((1 / 2 : ℝ) * deriv (deriv (gaussianSmoothedPDF P₀ s)) y)
  set C := smoothedLogDomConst P₀ τ₁ τ₂ * smoothedDerivDomConst τ₁ τ₂ / 2
  have hm_F : ∀ᶠ s in nhds τ, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
      using (integrable_gaussianSmoothedNegentropy P₀ hX hs).aestronglyMeasurable
  have hm_F' : AEStronglyMeasurable (F' τ) volume :=
    ((continuous_log_add_one_mul_deriv_deriv P₀ hτ).const_mul (1 / 2)).measurable
      |>.aestronglyMeasurable.congr (ae_of_all _ fun _ ↦ by dsimp [F']; ring)
  have hdom : ∀ y s : ℝ, s ∈ Set.Icc τ₁ τ₂ →
      ‖F' s y‖ ≤ C * ((1 + y ^ 2) * gaussianSmoothedPDF P₀ (2 * τ₂) y) := fun y s hs ↦ by
    dsimp only [F', C]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul (abs_log_gaussianSmoothedPDF_add_one_le P₀ hX hτ₁ hs.1 hs.2 y)
      (mul_le_mul_of_nonneg_left (abs_deriv_deriv_gaussianSmoothedPDF_le P₀ hτ₁ hs.1 hs.2 y)
        one_half_pos.le) (by positivity)
      (by dsimp only [smoothedLogDomConst]; positivity)).trans_eq (by ring)
  have hderiv : ∀ y s : ℝ, s ∈ Set.Icc τ₁ τ₂ → HasDerivAt (fun r ↦ F r y) (F' s y) s :=
    fun y s hs ↦ by
      have hs_pos := hτ₁.trans_le hs.1
      have hq_pos := gaussianSmoothedPDF_pos P₀ hs_pos y
      exact ((hasDerivAt_gaussianSmoothedPDF_tau P₀ hs_pos y).mul
        ((hasDerivAt_gaussianSmoothedPDF_tau P₀ hs_pos y).log hq_pos.ne')).congr_deriv
        (by dsimp only [F']; field_simp [hq_pos.ne'])
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by dsimp [τ₁]; linarith) (by dsimp [τ₂]; linarith)) hm_F
    (integrable_gaussianSmoothedNegentropy P₀ hX hτ) hm_F' (ae_of_all _ hdom)
    ((integrable_one_add_sq_mul_gaussianSmoothedPDF P₀ hX (by positivity : 0 < 2 * τ₂)).const_mul C)
    (ae_of_all _ hderiv)).2.congr_deriv ?_
  rw [show ∫ y, F' τ y = (1 / 2 : ℝ) * ∫ y, (Real.log (gaussianSmoothedPDF P₀ τ y) + 1) *
      deriv (deriv (gaussianSmoothedPDF P₀ τ)) y by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [F']; ring),
    integral_log_add_one_mul_deriv_deriv_gaussianSmoothedPDF P₀ hX hτ]; ring

/-- Explicit `deriv` form of de Bruijn's identity
$E_{P_0}'(\tau) = -\frac{1}{2} J_{P_0}(\tau)$ at every $\tau > 0$. -/
theorem deriv_gaussianSmoothedNegentropy (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) : deriv (gaussianSmoothedNegentropy P₀) τ =
      -(1 / 2 : ℝ) * gaussianSmoothedFisherInfo P₀ τ :=
  (hasDerivAt_gaussianSmoothedNegentropy P₀ hX hτ).deriv

end HeatEquationAndDeBruijn

end ProbabilityTheory
