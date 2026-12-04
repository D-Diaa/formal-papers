module

public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import PaperLib.Statistics.Bayesian.TiltedChannel

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Tweedie's Score Formula, Free-Energy Negentropy Identity, and Small-SNR Remainder

This module establishes the duality between the additive Gaussian smoothing channel at variance
$\tau = t^{-1} > 0$ and the scalar Gaussian-tilted channel at signal-to-noise parameter $t \ge 0$
for a Borel probability prior $P_0$ on $\mathbb{R}$. It proves the density factorization
$q_\tau(y) = \phi_\tau(y)\mathcal{Z}_{P_0}(\tau^{-1}, y / \tau)$, Tweedie's score formula
$q_\tau'(y) / q_\tau(y) = (f_{P_0}(\tau^{-1}, y / \tau) - y) / \tau$, spatial integration by parts
$\int y q_\tau'(y)\,\mathrm{d}y = -1$, and the Fisher–overlap identity
$J_{P_0}(\tau) = (\Lambda_{P_0}(\tau^{-1}) - m_2 + \tau) / \tau^2$; deduces unconditional
nonnegativity $\Psi_{P_0}(t) \ge 0$, the differential-negentropy representation of $\Psi_{P_0}(t)$,
and the mutual-information–overlap derivative $2\Psi_{P_0}'(t) = \Lambda_{P_0}(t)$ via de Bruijn's
identity; and proves the quantitative $O(t^{3/2})$ small-SNR Taylor remainder for $\Lambda_{P_0}(t)$
under sub-Gaussian moment generating function control together with an explicit centered Gaussian
witness.

## Main declarations

- `ProbabilityTheory.gaussianSmoothedPDF_eq_mul_tiltedPartitionZ`,
  `ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq`,
  `ProbabilityTheory.integrable_mul_deriv_gaussianSmoothedPDF`,
  `ProbabilityTheory.integral_mul_deriv_gaussianSmoothedPDF_eq_neg_one`,
  `ProbabilityTheory.gaussianSmoothedFisherInfo_eq`: Gaussian-tilted marginal factorization,
  Tweedie's posterior-mean score formula, integration by parts, and Fisher–overlap bridge.
- `ProbabilityTheory.scalarPotentialPsi_nonneg`,
  `ProbabilityTheory.integrable_tiltedPartitionZ_mul_log_gaussianReal`,
  `ProbabilityTheory.scalarPotentialPsi_eq_negentropy`,
  `ProbabilityTheory.hasDerivAt_scalarPotentialPsi`,
  `ProbabilityTheory.two_mul_deriv_scalarPotentialPsi`: free-energy nonnegativity, random
  entropic integrability, negentropy representation, and I–MMSE derivative identity.
- `ProbabilityTheory.exists_abs_scalarOverlapLambda_sub_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.exists_gaussianReal_pos_and_abs_scalarOverlapLambda_sub_le`: quantitative
  $O(t^{3/2})$ small-SNR Taylor remainder under sub-Gaussian MGF bounds and nontrivial centered
  Gaussian witness.
-/

@[expose] public section

open MeasureTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Tweedie's score formula and Fisher–overlap bridge -/

section TweedieScoreAndFisherBridge

private lemma gaussianPDFReal_eq_mul_exp_tilted {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    gaussianPDFReal x τ.toNNReal y =
      gaussianPDFReal 0 τ.toNNReal y * Real.exp ((y / τ) * x - τ⁻¹ * x ^ 2 / 2) := by
  rw [gaussianPDFReal_toNNReal_of_pos hτ x y, gaussianPDFReal_toNNReal_of_pos hτ 0 y, sub_zero]
  have hexp : Real.exp (-(y - x) ^ 2 / (2 * τ)) =
      Real.exp (-y ^ 2 / (2 * τ)) * Real.exp ((y / τ) * x - τ⁻¹ * x ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hτ.ne']; ring
  rw [hexp, ← mul_assoc]

/-- Marginal density factorization relating the Gaussian-smoothed density $q_\tau(y)$ to the
centered Gaussian kernel $\phi_\tau(y)$ and the tilted partition function
$\mathcal{Z}_{P_0}(\tau^{-1}, y / \tau)$ for $\tau > 0$. -/
theorem gaussianSmoothedPDF_eq_mul_tiltedPartitionZ (P₀ : Measure ℝ) {τ : ℝ} (hτ : 0 < τ)
    (y : ℝ) :
    gaussianSmoothedPDF P₀ τ y =
      gaussianPDFReal 0 τ.toNNReal y * tiltedPartitionZ P₀ τ⁻¹ (y / τ) := by
  rw [gaussianSmoothedPDF_def, tiltedPartitionZ_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all P₀ fun x ↦ gaussianPDFReal_eq_mul_exp_tilted hτ x y)

/-- **Tweedie's posterior-mean score formula**: for any probability measure $P_0$ on $\mathbb{R}$,
variance $\tau > 0$, and observation $y \in \mathbb{R}$,
$q_\tau'(y) / q_\tau(y) = (f_{P_0}(\tau^{-1}, y / \tau) - y) / \tau$. -/
theorem deriv_gaussianSmoothedPDF_div_eq (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : 0 < τ) (y : ℝ) :
    deriv (gaussianSmoothedPDF P₀ τ) y / gaussianSmoothedPDF P₀ τ y =
      (tiltedPosteriorMean P₀ τ⁻¹ (y / τ) - y) / τ := by
  have hτ_inv : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hφ_pos := gaussianPDFReal_pos 0 τ.toNNReal y (Real.toNNReal_pos.mpr hτ).ne'
  have hZ_pos := tiltedPartitionZ_pos_of_pos P₀ hτ_inv (y / τ)
  have h_int0 := integrable_exp_tilted P₀ hτ_inv (y / τ)
  have h_int1 := integrable_mul_exp_tilted P₀ hτ_inv (y / τ)
  have h_deriv : deriv (gaussianSmoothedPDF P₀ τ) y =
      (gaussianPDFReal 0 τ.toNNReal y / τ) *
        ((∫ x, x * Real.exp ((y / τ) * x - τ⁻¹ * x ^ 2 / 2) ∂P₀) -
          y * tiltedPartitionZ P₀ τ⁻¹ (y / τ)) := by
    rw [deriv_gaussianSmoothedPDF P₀ hτ y,
      show (fun x ↦ (x - y) / τ * gaussianPDFReal x τ.toNNReal y) =
        fun x ↦ (gaussianPDFReal 0 τ.toNNReal y / τ) *
          (x * Real.exp ((y / τ) * x - τ⁻¹ * x ^ 2 / 2) -
            y * Real.exp ((y / τ) * x - τ⁻¹ * x ^ 2 / 2)) from
        funext fun x ↦ by rw [gaussianPDFReal_eq_mul_exp_tilted hτ x y]; ring,
      integral_const_mul, integral_sub h_int1 (h_int0.const_mul y), integral_const_mul,
      ← tiltedPartitionZ_def]
  rw [h_deriv, gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P₀ hτ y, tiltedPosteriorMean_def]
  field_simp [hφ_pos.ne', hZ_pos.ne', hτ.ne']

private lemma gaussianReal_map_sqrt_mul {τ : ℝ} (hτ : 0 < τ) :
    (gaussianReal 0 1).map (fun ξ ↦ Real.sqrt τ * ξ) = gaussianReal 0 τ.toNNReal := by
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt τ)
  simp only [mul_zero, mul_one] at hm
  exact hm.trans (congrArg _ (NNReal.eq (by simp [Real.sq_sqrt hτ.le, Real.coe_toNNReal _ hτ.le])))

private lemma gaussian_pushforward_integrable_iff {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) :
    Integrable (fun ξ ↦ g (Real.sqrt τ * ξ)) (gaussianReal 0 1) ↔
      Integrable (fun y ↦ gaussianPDFReal 0 τ.toNNReal y * g y) volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (Real.sqrt τ) (Real.sqrt_pos.mpr hτ).ne').toMeasurableEquiv
  have he_mp : MeasurePreserving e (gaussianReal 0 1) (gaussianReal 0 τ.toNNReal) :=
    ⟨e.measurable, gaussianReal_map_sqrt_mul hτ⟩
  have h1 : Integrable (g ∘ e) (gaussianReal 0 1) ↔ Integrable g (gaussianReal 0 τ.toNNReal) :=
    he_mp.integrable_comp_emb e.measurableEmbedding
  have h2 : Integrable g (gaussianReal 0 τ.toNNReal) ↔
      Integrable (fun y ↦ gaussianPDFReal 0 τ.toNNReal y • g y) volume :=
    integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (Real.toNNReal_pos.mpr hτ).ne'
  have he_eq : (g ∘ e) = fun ξ ↦ g (Real.sqrt τ * ξ) := rfl
  have hsmul : (fun y ↦ gaussianPDFReal 0 τ.toNNReal y • g y) =
      fun y ↦ gaussianPDFReal 0 τ.toNNReal y * g y := funext fun _ ↦ smul_eq_mul _ _
  rw [← he_eq, ← hsmul]
  exact h1.trans h2

private lemma integral_gaussianReal_std_eq_integral_gaussianPDFReal {τ : ℝ} (hτ : 0 < τ)
    (g : ℝ → ℝ) :
    ∫ ξ, g (Real.sqrt τ * ξ) ∂gaussianReal 0 1 =
      ∫ y, gaussianPDFReal 0 τ.toNNReal y * g y := by
  by_cases hg : Integrable (fun ξ ↦ g (Real.sqrt τ * ξ)) (gaussianReal 0 1)
  · have h_map := gaussianReal_map_sqrt_mul hτ
    let e : ℝ ≃ᵐ ℝ :=
      (Homeomorph.mulLeft₀ (Real.sqrt τ) (Real.sqrt_pos.mpr hτ).ne').toMeasurableEquiv
    have hg_tau : Integrable g (gaussianReal 0 τ.toNNReal) :=
      ((MeasurePreserving.integrable_comp_emb ⟨e.measurable, h_map⟩ e.measurableEmbedding)).mp hg
    calc ∫ ξ, g (Real.sqrt τ * ξ) ∂gaussianReal 0 1
        = ∫ y, g y ∂(gaussianReal 0 1).map (fun ξ ↦ Real.sqrt τ * ξ) := by
          rw [integral_map (by fun_prop) (h_map.symm ▸ hg_tau.aestronglyMeasurable)]
      _ = ∫ y, gaussianPDFReal 0 τ.toNNReal y * g y := by
          rw [h_map]
          simpa only [smul_eq_mul] using
            integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hτ).ne' (f := g)
  · rw [integral_undef hg,
      integral_undef fun h ↦ hg ((gaussian_pushforward_integrable_iff hτ g).mpr h)]

private lemma sqrt_inv_mul_eq {τ : ℝ} (hτ : 0 < τ) (ξ : ℝ) :
    Real.sqrt τ⁻¹ * ξ = (Real.sqrt τ * ξ) / τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  rw [Real.sqrt_inv]
  calc (Real.sqrt τ)⁻¹ * ξ = (Real.sqrt τ * ξ) / (Real.sqrt τ * Real.sqrt τ) := by
        field_simp [hs.ne']
    _ = (Real.sqrt τ * ξ) / τ := by rw [hsq]

private lemma scalarOverlapLambda_inv_eq_integral (P₀ : Measure ℝ) {τ : ℝ} (hτ : 0 < τ) :
    scalarOverlapLambda P₀ τ⁻¹ =
      ∫ y, gaussianSmoothedPDF P₀ τ y * tiltedPosteriorMean P₀ τ⁻¹ (y / τ) ^ 2 := by
  rw [scalarOverlapLambda_def, show (fun ξ ↦ tiltedPartitionZ P₀ τ⁻¹ (Real.sqrt τ⁻¹ * ξ) *
        tiltedPosteriorMean P₀ τ⁻¹ (Real.sqrt τ⁻¹ * ξ) ^ 2) =
      fun ξ ↦ tiltedPartitionZ P₀ τ⁻¹ ((Real.sqrt τ * ξ) / τ) *
        tiltedPosteriorMean P₀ τ⁻¹ ((Real.sqrt τ * ξ) / τ) ^ 2 by
      ext ξ; rw [sqrt_inv_mul_eq hτ ξ],
    integral_gaussianReal_std_eq_integral_gaussianPDFReal hτ
      (fun y ↦ tiltedPartitionZ P₀ τ⁻¹ (y / τ) * tiltedPosteriorMean P₀ τ⁻¹ (y / τ) ^ 2)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P₀ hτ y, mul_assoc])

/-- Under finite second moment (`MemLp id 2 P₀`), the spatial moment-score product
$y \mapsto y q_\tau'(y)$ belongs to $L^1(\mathbb{R})$ for every $\tau > 0$. -/
theorem integrable_mul_deriv_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y ↦ y * deriv (gaussianSmoothedPDF P₀ τ) y) volume := by
  have hd_cont : Continuous (deriv (gaussianSmoothedPDF P₀ τ)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_gaussianSmoothedPDF P₀ hτ y).continuousAt
  refine (((integrable_sq_mul_gaussianSmoothedPDF P₀ hX hτ).add
      (integrable_gaussianSmoothedFisherInfo P₀ hτ)).div_const 2).mono'
    (continuous_id.mul hd_cont).measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hq : 0 < gaussianSmoothedPDF P₀ τ y := gaussianSmoothedPDF_pos P₀ hτ y
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  have hdiv := div_nonneg (sq_nonneg (|y| * gaussianSmoothedPDF P₀ τ y -
      |deriv (gaussianSmoothedPDF P₀ τ) y|)) (mul_nonneg zero_le_two hq.le)
  have h_expand : (y ^ 2 * gaussianSmoothedPDF P₀ τ y +
      (deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y) / 2 -
      |y| * |deriv (gaussianSmoothedPDF P₀ τ) y| =
      (|y| * gaussianSmoothedPDF P₀ τ y - |deriv (gaussianSmoothedPDF P₀ τ) y|) ^ 2 /
        (2 * gaussianSmoothedPDF P₀ τ y) := by
    field_simp [hq.ne']; nlinarith [sq_abs y, sq_abs (deriv (gaussianSmoothedPDF P₀ τ) y)]
  linarith

/-- Spatial integration-by-parts identity $\int_{\mathbb{R}} y q_\tau'(y)\,\mathrm{d}y = -1$ for
the Gaussian-smoothed marginal density under finite second moment (`MemLp id 2 P₀`). -/
theorem integral_mul_deriv_gaussianSmoothedPDF_eq_neg_one (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, y * deriv (gaussianSmoothedPDF P₀ τ) y = -1 := by
  have hB_deriv : ∀ y : ℝ, HasDerivAt (fun u ↦ u * gaussianSmoothedPDF P₀ τ u)
      (gaussianSmoothedPDF P₀ τ y + y * deriv (gaussianSmoothedPDF P₀ τ) y) y := fun y ↦
    ((hasDerivAt_id y).mul ((hasDerivAt_gaussianSmoothedPDF P₀ hτ y).congr_deriv
      (deriv_gaussianSmoothedPDF P₀ hτ y).symm)).congr_deriv (by simp)
  have h_bound : ∀ y : ℝ, ‖y * gaussianSmoothedPDF P₀ τ y‖ ≤
      (1 + y ^ 2) * gaussianSmoothedPDF P₀ τ y := fun y ↦ by
    have hq := (gaussianSmoothedPDF_pos P₀ hτ y).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|y| - 1), sq_abs y]) hq
  have h_int_q := integrable_gaussianSmoothedPDF P₀ hτ
  have h_int_yd := integrable_mul_deriv_gaussianSmoothedPDF P₀ hX hτ
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hB_deriv (h_int_q.add h_int_yd)
    (squeeze_zero_norm h_bound (tendsto_one_add_sq_mul_gaussianSmoothedPDF_atBot P₀ hX hτ))
    (squeeze_zero_norm h_bound (tendsto_one_add_sq_mul_gaussianSmoothedPDF_atTop P₀ hX hτ))
  rw [integral_add h_int_q h_int_yd, integral_gaussianSmoothedPDF_eq_one P₀ hτ, sub_zero] at hibp
  linarith

/-- **Fisher–overlap identity**: for any probability measure $P_0$ on $\mathbb{R}$ with finite
second moment (`MemLp id 2 P₀`) and variance $\tau > 0$,
$J_{P_0}(\tau) = (\Lambda_{P_0}(\tau^{-1}) - \int x^2\,\mathrm{d}P_0(x) + \tau) / \tau^2$. -/
theorem gaussianSmoothedFisherInfo_eq (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {τ : ℝ} (hτ : 0 < τ) :
    gaussianSmoothedFisherInfo P₀ τ =
      (scalarOverlapLambda P₀ τ⁻¹ - (∫ x, x ^ 2 ∂P₀) + τ) / τ ^ 2 := by
  have h_sq := integrable_sq_mul_gaussianSmoothedPDF P₀ hX hτ
  have h_yd' : Integrable (fun y ↦ 2 * τ * (y * deriv (gaussianSmoothedPDF P₀ τ) y)) volume :=
    (integrable_mul_deriv_gaussianSmoothedPDF P₀ hX hτ).const_mul (2 * τ)
  have h_fish' : Integrable
      (fun y ↦ τ ^ 2 * ((deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y))
      volume := (integrable_gaussianSmoothedFisherInfo P₀ hτ).const_mul (τ ^ 2)
  have h_pt : (fun y ↦ gaussianSmoothedPDF P₀ τ y * tiltedPosteriorMean P₀ τ⁻¹ (y / τ) ^ 2) =
      fun y ↦ (y ^ 2 * gaussianSmoothedPDF P₀ τ y +
        2 * τ * (y * deriv (gaussianSmoothedPDF P₀ τ) y)) +
        τ ^ 2 * ((deriv (gaussianSmoothedPDF P₀ τ) y) ^ 2 / gaussianSmoothedPDF P₀ τ y) := by
    ext y
    have hq := (gaussianSmoothedPDF_pos P₀ hτ y).ne'
    have h1 : τ * (deriv (gaussianSmoothedPDF P₀ τ) y / gaussianSmoothedPDF P₀ τ y) =
        tiltedPosteriorMean P₀ τ⁻¹ (y / τ) - y := by
      rw [deriv_gaussianSmoothedPDF_div_eq P₀ hτ y]; exact mul_div_cancel₀ _ hτ.ne'
    rw [show tiltedPosteriorMean P₀ τ⁻¹ (y / τ) =
      y + τ * (deriv (gaussianSmoothedPDF P₀ τ) y / gaussianSmoothedPDF P₀ τ y) by linarith]
    field_simp [hq]; ring
  have h12 : Integrable (fun y ↦ y ^ 2 * gaussianSmoothedPDF P₀ τ y +
      2 * τ * (y * deriv (gaussianSmoothedPDF P₀ τ) y)) volume := h_sq.add h_yd'
  rw [scalarOverlapLambda_inv_eq_integral P₀ hτ, h_pt, integral_add h12 h_fish',
    integral_add h_sq h_yd', integral_const_mul, integral_const_mul,
    integral_sq_mul_gaussianSmoothedPDF P₀ hX hτ,
    integral_mul_deriv_gaussianSmoothedPDF_eq_neg_one P₀ hX hτ, ← gaussianSmoothedFisherInfo_def]
  field_simp [hτ.ne']; ring

end TweedieScoreAndFisherBridge

/-! ### 2. Free-energy negentropy representation and I–MMSE derivative -/

section FreeEnergyAndIMMSE

private lemma sub_one_le_mul_log {u : ℝ} (hu : 0 ≤ u) : u - 1 ≤ u * Real.log u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have h := Real.add_one_le_exp (-Real.log u)
    rw [Real.exp_neg, Real.exp_log hu_pos] at h
    have hmul := mul_le_mul_of_nonneg_left h hu_pos.le
    rw [mul_inv_cancel₀ hu_pos.ne'] at hmul
    linarith

/-- Unconditional nonnegativity of the scalar log-partition potential: for every probability
measure $P_0$ on $\mathbb{R}$ and every $t \ge 0$, $\Psi_{P_0}(t) \ge 0$. -/
theorem scalarPotentialPsi_nonneg (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ scalarPotentialPsi P₀ t := by
  rw [scalarPotentialPsi_def]
  by_cases hint : Integrable (fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
      Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ))) (gaussianReal 0 1)
  · have hZ_int := integrable_tiltedPartitionZ_gaussianReal P₀ ht
    have hsub : Integrable (fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) - 1)
        (gaussianReal 0 1) := hZ_int.sub (integrable_const 1)
    have hmono := integral_mono hsub hint fun ξ ↦
      sub_one_le_mul_log (tiltedPartitionZ_nonneg P₀ t _)
    rw [integral_sub hZ_int (integrable_const 1), integral_tiltedPartitionZ_gaussianReal P₀ ht,
      integral_const, probReal_univ, one_smul, sub_self] at hmono
    exact hmono
  · rw [integral_undef hint]

private lemma gaussianSmoothedPDF_log_decomp (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    gaussianPDFReal 0 t⁻¹.toNNReal y *
      (tiltedPartitionZ P₀ t (t * y) * Real.log (tiltedPartitionZ P₀ t (t * y))) =
      gaussianSmoothedPDF P₀ t⁻¹ y * Real.log (gaussianSmoothedPDF P₀ t⁻¹ y) +
        (1 / 2 * Real.log (2 * Real.pi * t⁻¹)) * gaussianSmoothedPDF P₀ t⁻¹ y +
        (t / 2) * (y ^ 2 * gaussianSmoothedPDF P₀ t⁻¹ y) := by
  have hτ : 0 < t⁻¹ := inv_pos.mpr ht
  have hφ_pos := gaussianPDFReal_pos 0 t⁻¹.toNNReal y (Real.toNNReal_pos.mpr hτ).ne'
  have hZ_pos := tiltedPartitionZ_pos_of_pos P₀ ht (t * y)
  have hq_eq : gaussianSmoothedPDF P₀ t⁻¹ y =
      gaussianPDFReal 0 t⁻¹.toNNReal y * tiltedPartitionZ P₀ t (t * y) := by
    simpa [inv_inv, div_inv_eq_mul, mul_comm] using
      gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P₀ hτ y
  have h2πτ : 0 < 2 * Real.pi * t⁻¹ := by positivity
  have hlog_φ : Real.log (gaussianPDFReal 0 t⁻¹.toNNReal y) =
      -(1 / 2) * Real.log (2 * Real.pi * t⁻¹) - (t / 2) * y ^ 2 := by
    rw [gaussianPDFReal_toNNReal_of_pos hτ 0 y, sub_zero,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2πτ).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt h2πτ.le, Real.log_exp]
    field_simp [ht.ne']; ring
  rw [hq_eq, Real.log_mul hφ_pos.ne' hZ_pos.ne', hlog_φ]; ring

private lemma sqrt_mul_eq_mul_sqrt_inv {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    Real.sqrt t * ξ = t * (Real.sqrt t⁻¹ * ξ) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  rw [Real.sqrt_inv, ← mul_assoc]
  congr 1
  calc Real.sqrt t = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by field_simp [hs.ne']
    _ = t * (Real.sqrt t)⁻¹ := by rw [hsq]

/-- Under finite second moment (`MemLp id 2 P₀`), the random entropic partition integrand
$\xi \mapsto \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi) \log \mathcal{Z}_{P_0}(t, \sqrt{t}\,\xi)$ belongs
to $L^1(\mathcal{N}(0, 1))$ for every $t \ge 0$. -/
theorem integrable_tiltedPartitionZ_mul_log_gaussianReal (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
      Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ))) (gaussianReal 0 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hτ : 0 < t⁻¹ := inv_pos.mpr ht_pos
    let g : ℝ → ℝ := fun y ↦ tiltedPartitionZ P₀ t (t * y) *
      Real.log (tiltedPartitionZ P₀ t (t * y))
    rw [show (fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
        Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ))) = fun ξ ↦ g (Real.sqrt t⁻¹ * ξ) by
        ext ξ; dsimp [g]; rw [sqrt_mul_eq_mul_sqrt_inv ht_pos ξ],
      gaussian_pushforward_integrable_iff hτ g]
    exact (((integrable_gaussianSmoothedNegentropy P₀ hX hτ).add
      ((integrable_gaussianSmoothedPDF P₀ hτ).const_mul
        (1 / 2 * Real.log (2 * Real.pi * t⁻¹)))).add
      ((integrable_sq_mul_gaussianSmoothedPDF P₀ hX hτ).const_mul (t / 2))).congr
      (ae_of_all _ fun y ↦ (gaussianSmoothedPDF_log_decomp P₀ ht_pos y).symm)

/-- **Free-energy negentropy representation**: for any probability measure $P_0$ on $\mathbb{R}$
with finite second moment (`MemLp id 2 P₀`) and every $t > 0$,
$\Psi_{P_0}(t) = E_{P_0}(t^{-1}) + \frac{1}{2}\log(2\pi t^{-1}) + \frac{1}{2} +
\frac{\int x^2\,\mathrm{d}P_0(x)}{2} t$. -/
theorem scalarPotentialPsi_eq_negentropy (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {t : ℝ} (ht : 0 < t) :
    scalarPotentialPsi P₀ t =
      gaussianSmoothedNegentropy P₀ t⁻¹ + (1 / 2) * Real.log (2 * Real.pi * t⁻¹) + 1 / 2 +
        ((∫ x, x ^ 2 ∂P₀) / 2) * t := by
  have hτ : 0 < t⁻¹ := inv_pos.mpr ht
  have h1 := integrable_gaussianSmoothedNegentropy P₀ hX hτ
  have h2 : Integrable
      (fun y ↦ (1 / 2 * Real.log (2 * Real.pi * t⁻¹)) * gaussianSmoothedPDF P₀ t⁻¹ y) volume :=
    (integrable_gaussianSmoothedPDF P₀ hτ).const_mul (1 / 2 * Real.log (2 * Real.pi * t⁻¹))
  have h3 : Integrable (fun y ↦ (t / 2) * (y ^ 2 * gaussianSmoothedPDF P₀ t⁻¹ y)) volume :=
    (integrable_sq_mul_gaussianSmoothedPDF P₀ hX hτ).const_mul (t / 2)
  rw [scalarPotentialPsi_def, show (fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
      Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ))) =
    fun ξ ↦ tiltedPartitionZ P₀ t (t * (Real.sqrt t⁻¹ * ξ)) *
      Real.log (tiltedPartitionZ P₀ t (t * (Real.sqrt t⁻¹ * ξ))) by
      ext ξ; rw [sqrt_mul_eq_mul_sqrt_inv ht ξ],
    integral_gaussianReal_std_eq_integral_gaussianPDFReal hτ
      (fun y ↦ tiltedPartitionZ P₀ t (t * y) * Real.log (tiltedPartitionZ P₀ t (t * y))),
    show (fun y ↦ gaussianPDFReal 0 t⁻¹.toNNReal y *
      (tiltedPartitionZ P₀ t (t * y) * Real.log (tiltedPartitionZ P₀ t (t * y)))) =
      fun y ↦ (gaussianSmoothedPDF P₀ t⁻¹ y * Real.log (gaussianSmoothedPDF P₀ t⁻¹ y) +
        (1 / 2 * Real.log (2 * Real.pi * t⁻¹)) * gaussianSmoothedPDF P₀ t⁻¹ y) +
        (t / 2) * (y ^ 2 * gaussianSmoothedPDF P₀ t⁻¹ y) by
      ext y; rw [gaussianSmoothedPDF_log_decomp P₀ ht y],
    integral_add (show Integrable (fun y ↦
      gaussianSmoothedPDF P₀ t⁻¹ y * Real.log (gaussianSmoothedPDF P₀ t⁻¹ y) +
        (1 / 2 * Real.log (2 * Real.pi * t⁻¹)) * gaussianSmoothedPDF P₀ t⁻¹ y) volume from
      h1.add h2) h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    ← gaussianSmoothedNegentropy_def, integral_gaussianSmoothedPDF_eq_one P₀ hτ,
    integral_sq_mul_gaussianSmoothedPDF P₀ hX hτ]
  field_simp [ht.ne']; ring

/-- **Mutual-information–overlap (I–MMSE) derivative**: for any probability measure $P_0$ on
$\mathbb{R}$ with finite second moment (`MemLp id 2 P₀`) and every $t > 0$,
$\Psi_{P_0}'(t) = \frac{1}{2}\Lambda_{P_0}(t)$. -/
theorem hasDerivAt_scalarPotentialPsi (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scalarPotentialPsi P₀) ((1 / 2) * scalarOverlapLambda P₀ t) t := by
  have hτ : 0 < t⁻¹ := inv_pos.mpr ht
  have h_inv : HasDerivAt Inv.inv (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
  have h_neg := (hasDerivAt_gaussianSmoothedNegentropy P₀ hX hτ).comp t h_inv
  have h_2pi : 0 < 2 * Real.pi * t⁻¹ := by positivity
  have h_log := ((h_inv.const_mul (2 * Real.pi)).log h_2pi.ne').const_mul (1 / 2 : ℝ)
  have h_lin : HasDerivAt (fun s : ℝ ↦ 1 / 2 + ((∫ x, x ^ 2 ∂P₀) / 2) * s)
      ((∫ x, x ^ 2 ∂P₀) / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul ((∫ x, x ^ 2 ∂P₀) / 2)).const_add (1 / 2 : ℝ)
  have h_sum : HasDerivAt
      (fun s : ℝ ↦ gaussianSmoothedNegentropy P₀ s⁻¹ +
        (1 / 2) * Real.log (2 * Real.pi * s⁻¹) + 1 / 2 + ((∫ x, x ^ 2 ∂P₀) / 2) * s)
      ((1 / 2) * scalarOverlapLambda P₀ t) t := by
    refine (((h_neg.add h_log).add h_lin).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply, Function.comp_apply]; ring)).congr_deriv ?_
    rw [gaussianSmoothedFisherInfo_eq P₀ hX hτ, inv_inv]
    field_simp [ht.ne', Real.pi_ne_zero]; ring
  refine h_sum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using scalarPotentialPsi_eq_negentropy P₀ hX hs

/-- Explicit `deriv` formula $\Psi_{P_0}'(t) = \frac{1}{2}\Lambda_{P_0}(t)$ at $t > 0$ under finite
second moment (`MemLp id 2 P₀`). -/
theorem deriv_scalarPotentialPsi (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {t : ℝ} (ht : 0 < t) :
    deriv (scalarPotentialPsi P₀) t = (1 / 2) * scalarOverlapLambda P₀ t :=
  (hasDerivAt_scalarPotentialPsi P₀ hX ht).deriv

/-- Scaled derivative identity $2\Psi_{P_0}'(t) = \Lambda_{P_0}(t)$ at $t > 0$ under finite second
moment (`MemLp id 2 P₀`). -/
theorem two_mul_deriv_scalarPotentialPsi (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {t : ℝ} (ht : 0 < t) :
    2 * deriv (scalarPotentialPsi P₀) t = scalarOverlapLambda P₀ t := by
  rw [deriv_scalarPotentialPsi P₀ hX ht]; ring

end FreeEnergyAndIMMSE

/-! ### 3. Quantitative small-SNR Taylor remainder under sub-Gaussian priors -/

section SmallSNRTaylorRemainder

private lemma abs_exp_sub_one_sub_le_half_sq_mul_exp_max (u : ℝ) :
    |Real.exp u - 1 - u| ≤ u ^ 2 / 2 * Real.exp (max u 0) := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp u])]
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_left hu]
    let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 * Real.exp s - (Real.exp s - 1 - s)
    have hg_diff : Differentiable ℝ g := by dsimp only [g]; fun_prop
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn fun s hs ↦ ?_
      have hs0 : 0 ≤ s := interior_subset hs
      have hd : HasDerivAt g ((s * Real.exp s + s ^ 2 / 2 * Real.exp s) - (Real.exp s - 1)) s :=
        ((((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).mul
          (Real.hasDerivAt_exp s)).sub
          ((((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)).congr_deriv (by ring))
      rw [hd.deriv]
      have hexp : Real.exp s - 1 ≤ s * Real.exp s := by
        have h := abs_exp_sub_one_le_mul_exp_max s
        rwa [abs_of_nonneg (by linarith [Real.add_one_le_exp s]), abs_of_nonneg hs0,
          max_eq_left hs0] at h
      linarith [show 0 ≤ s ^ 2 / 2 * Real.exp s by positivity]
    have hg0 : g 0 = 0 := by simp [g]
    have hgle := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    dsimp only [g] at hgle hg0; linarith
  · rw [max_eq_right hu.le, Real.exp_zero, mul_one]
    let g : ℝ → ℝ := fun s ↦ (Real.exp s - 1 - s) - s ^ 2 / 2
    have hg_diff : Differentiable ℝ g := by dsimp only [g]; fun_prop
    have hg_mono : MonotoneOn g (Set.Iic 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn fun s _ ↦ ?_
      have hd : HasDerivAt g ((Real.exp s - 1) - s) s :=
        ((((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)).congr_deriv (by ring)).sub
          (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      rw [hd.deriv]; linarith [Real.add_one_le_exp s]
    have hg0 : g 0 = 0 := by simp [g]
    have hgle := hg_mono (Set.mem_Iic.mpr hu.le) (Set.mem_Iic.mpr le_rfl) hu.le
    dsimp only [g] at hgle hg0; linarith

private lemma integrable_pow_even_subg {P₀ : Measure ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF id c P₀) {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun x ↦ x ^ (2 * k)) P₀ :=
  ((memLp_two_iff_integrable_sq (by fun_prop)).mp (hX.memLp_two_abs_pow hk)).congr
    (ae_of_all P₀ fun x ↦ by
      dsimp only [id_eq]; rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul])

private lemma exp_le_subg_envelope {P₀ : Measure ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF id c P₀) {t : ℝ} (ht0 : 0 < t)
    (ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1))) (ξ : ℝ) :
    ∫ x, Real.exp (Real.sqrt t * |ξ| * |x|) ^ 2 ∂P₀ ≤ 2 * Real.exp (ξ ^ 2 / 4) := by
  rw [show (fun x ↦ Real.exp (Real.sqrt t * |ξ| * |x|) ^ 2) =
    fun x ↦ Real.exp ((2 * Real.sqrt t * |ξ|) * |x|) by
    ext x; rw [sq, ← Real.exp_add]; congr 1; ring]
  refine (hX.integral_exp_mul_abs_le _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, sq_abs]
  have hc1 : 0 < 8 * ((c : ℝ) + 1) := by positivity
  have hc_le : (c : ℝ) * t ≤ 1 / 8 := ((mul_le_mul (by linarith : (c : ℝ) ≤ (c : ℝ) + 1)
    ht_c ht0.le (by positivity)).trans_eq (by field_simp [hc1.ne']))
  nlinarith [sq_nonneg ξ]

private lemma abs_tilted_numerator_taylor_pointwise {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ξ x : ℝ) :
    |x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t - ξ * x)| ≤
      Real.sqrt t * ((1 + ξ ^ 2) * (1 + |x| ^ 5)) * Real.exp (Real.sqrt t * |ξ| * |x|) := by
  set u := Real.sqrt t * ξ * x - t * x ^ 2 / 2 with hu_def
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hu_max : max u 0 ≤ Real.sqrt t * |ξ| * |x| := max_le (by
    have h1 := (le_abs_self (Real.sqrt t * ξ * x)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_pos hst_pos])
    rw [hu_def]; linarith [show 0 ≤ t * x ^ 2 / 2 by positivity]) (by positivity)
  have h_decomp : (Real.exp u - 1) / Real.sqrt t - ξ * x =
      (Real.exp u - 1 - u) / Real.sqrt t - Real.sqrt t * (x ^ 2 / 2) := by
    rw [hu_def, show t * x ^ 2 / 2 = Real.sqrt t ^ 2 * (x ^ 2 / 2) by
      rw [Real.sq_sqrt ht0.le]; ring]
    field_simp [hst_pos.ne']; ring
  have h_u_sq : u ^ 2 / (2 * Real.sqrt t) ≤ Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) := by
    have hid : 2 * (Real.sqrt t ^ 2 * ξ ^ 2 * x ^ 2 + t ^ 2 * x ^ 4 / 4) -
        (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ^ 2 =
        (Real.sqrt t * ξ * x + t * x ^ 2 / 2) ^ 2 := by ring
    rw [Real.sq_sqrt ht0.le] at hid
    have ht_sq : t ^ 2 ≤ t := by nlinarith
    have hu2 : u ^ 2 ≤ 2 * t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) := by
      rw [hu_def]
      nlinarith [sq_nonneg (Real.sqrt t * ξ * x + t * x ^ 2 / 2), sq_nonneg (x ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    calc u ^ 2 ≤ 2 * t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) := hu2
      _ = 2 * (Real.sqrt t * Real.sqrt t) * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) := by rw [hsq]
      _ = Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) * (2 * Real.sqrt t) := by ring
  have h_abs_inner : |(Real.exp u - 1) / Real.sqrt t - ξ * x| ≤
      Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4 + x ^ 2 / 2) *
        Real.exp (Real.sqrt t * |ξ| * |x|) := by
    rw [h_decomp]; refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hst_pos, abs_mul, abs_of_pos hst_pos,
      abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    have h1 : |Real.exp u - 1 - u| / Real.sqrt t ≤
        Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) * Real.exp (Real.sqrt t * |ξ| * |x|) :=
      calc |Real.exp u - 1 - u| / Real.sqrt t
          ≤ (u ^ 2 / 2 * Real.exp (max u 0)) / Real.sqrt t := by
            gcongr; exact abs_exp_sub_one_sub_le_half_sq_mul_exp_max u
        _ = (u ^ 2 / (2 * Real.sqrt t)) * Real.exp (max u 0) := by ring
        _ ≤ (Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4)) *
              Real.exp (Real.sqrt t * |ξ| * |x|) := by gcongr
        _ = Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4) *
              Real.exp (Real.sqrt t * |ξ| * |x|) := by ring
    have h2 : Real.sqrt t * (x ^ 2 / 2) ≤
        Real.sqrt t * (x ^ 2 / 2) * Real.exp (Real.sqrt t * |ξ| * |x|) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    linarith
  have h_poly : |x| * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4 + x ^ 2 / 2) ≤ (1 + ξ ^ 2) * (1 + |x| ^ 5) := by
    have hx3 : |x| ^ 3 ≤ 1 + |x| ^ 5 := by
      rcases le_or_gt |x| 1 with hx | hx
      · linarith [pow_le_one₀ (n := 3) (abs_nonneg x) hx, pow_nonneg (abs_nonneg x) 5]
      · linarith [pow_le_pow_right₀ hx.le (by norm_num : 3 ≤ 5)]
    have hx5_eq : |x| * x ^ 4 = |x| ^ 5 := by
      rw [show x ^ 4 = |x| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        ← pow_succ']
    have hx3_eq : |x| * x ^ 2 = |x| ^ 3 := by rw [← sq_abs, ← pow_succ']
    calc |x| * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4 + x ^ 2 / 2)
        = ξ ^ 2 * (|x| * x ^ 2) + (|x| * x ^ 4) / 4 + (|x| * x ^ 2) / 2 := by ring
      _ = ξ ^ 2 * |x| ^ 3 + |x| ^ 5 / 4 + |x| ^ 3 / 2 := by rw [hx3_eq, hx5_eq]
      _ ≤ (1 + ξ ^ 2) * (1 + |x| ^ 5) := by nlinarith [pow_nonneg (abs_nonneg x) 5]
  rw [abs_mul]
  calc |x| * |(Real.exp u - 1) / Real.sqrt t - ξ * x|
      ≤ |x| * (Real.sqrt t * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4 + x ^ 2 / 2) *
          Real.exp (Real.sqrt t * |ξ| * |x|)) :=
        mul_le_mul_of_nonneg_left h_abs_inner (abs_nonneg x)
    _ = Real.sqrt t * (|x| * (ξ ^ 2 * x ^ 2 + x ^ 4 / 4 + x ^ 2 / 2)) *
          Real.exp (Real.sqrt t * |ξ| * |x|) := by ring
    _ ≤ Real.sqrt t * ((1 + ξ ^ 2) * (1 + |x| ^ 5)) *
          Real.exp (Real.sqrt t * |ξ| * |x|) := by gcongr

private lemma abs_partition_sub_one_pointwise {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ξ x : ℝ) :
    |Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1| ≤
      Real.sqrt t * ((1 + |ξ|) * (1 + x ^ 2)) * Real.exp (Real.sqrt t * |ξ| * |x|) := by
  set u := Real.sqrt t * ξ * x - t * x ^ 2 / 2 with hu_def
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hst_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hu_max : max u 0 ≤ Real.sqrt t * |ξ| * |x| := max_le (by
    have h1 := (le_abs_self (Real.sqrt t * ξ * x)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_pos hst_pos])
    rw [hu_def]; linarith [show 0 ≤ t * x ^ 2 / 2 by positivity]) (by positivity)
  have hu_abs : |u| ≤ Real.sqrt t * ((1 + |ξ|) * (1 + x ^ 2)) := by
    have h1 : |u| ≤ Real.sqrt t * |ξ| * |x| + t * x ^ 2 / 2 := by
      rw [hu_def]; refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hst_pos, abs_of_nonneg (by positivity : 0 ≤ t * x ^ 2 / 2)]
    have ht_sqrt : t ≤ Real.sqrt t := by
      have hsq := Real.mul_self_sqrt ht0.le; nlinarith
    have hx1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc |u| ≤ Real.sqrt t * (|ξ| * |x| + x ^ 2 / 2) := by nlinarith [sq_nonneg x]
      _ ≤ Real.sqrt t * ((1 + |ξ|) * (1 + x ^ 2)) := by
          gcongr; nlinarith [abs_nonneg ξ, sq_nonneg x]
  exact (abs_exp_sub_one_le_mul_exp_max u).trans
    ((mul_le_mul hu_abs (Real.exp_le_exp.mpr hu_max) (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring))

private noncomputable def smallSNRDomConst (P₀ : Measure ℝ) : ℝ :=
  let m₂ := ∫ x, x ^ 2 ∂P₀
  let m₄ := ∫ x, x ^ 4 ∂P₀
  let m₁₀ := ∫ x, x ^ 10 ∂P₀
  Real.exp (m₂ / 2) * (2 * (4 * (1 + m₁₀) ^ 2 + 4 * m₂ * (1 + m₁₀) + 2 * m₂ ^ 2 * (1 + m₄)))

private lemma smallSNRDomConst_nonneg (P₀ : Measure ℝ) : 0 ≤ smallSNRDomConst P₀ := by
  dsimp [smallSNRDomConst]
  have hm2 : 0 ≤ ∫ x, x ^ 2 ∂P₀ := integral_nonneg fun x ↦ sq_nonneg x
  have hm4 : 0 ≤ ∫ x, x ^ 4 ∂P₀ := integral_nonneg fun x ↦ by positivity
  have hm10 : 0 ≤ ∫ x, x ^ 10 ∂P₀ := integral_nonneg fun x ↦ by positivity
  positivity

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a + b)]

private lemma integral_poly_mul_exp_le {P₀ : Measure ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF id c P₀) {t : ℝ} (ht0 : 0 < t)
    (ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1))) (ξ : ℝ) {p : ℝ → ℝ}
    (hp_lp : MemLp p 2 P₀) {K : ℝ} (hK1 : 1 ≤ K) (hp_sq : ∫ x, p x ^ 2 ∂P₀ ≤ 2 * K) :
    ∫ x, p x * Real.exp (Real.sqrt t * |ξ| * |x|) ∂P₀ ≤ 2 * K * Real.exp (ξ ^ 2 / 8) ∧
      Integrable (fun x ↦ p x * Real.exp (Real.sqrt t * |ξ| * |x|)) P₀ := by
  have h_exp_lp : MemLp (fun x ↦ Real.exp (Real.sqrt t * |ξ| * |x|)) 2 P₀ := by
    simpa only [id_eq, mul_assoc] using hX.memLp_two_exp_mul_abs (Real.sqrt t * |ξ|)
  refine ⟨le_of_sq_le_sq_of_nonneg (by positivity) ?_,
    (hp_lp.integrable_mul h_exp_lp).congr (ae_of_all P₀ fun _ ↦ rfl)⟩
  have h1 := (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hp_lp h_exp_lp).trans
    (mul_le_mul hp_sq (exp_le_subg_envelope hX ht0 ht_c ξ)
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  have h3 : Real.exp (ξ ^ 2 / 8) ^ 2 = Real.exp (ξ ^ 2 / 4) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← h3] at h1
  nlinarith [sq_nonneg (Real.exp (ξ ^ 2 / 8)), sq_nonneg (K - 1)]

private lemma abs_tilted_numerator_sub_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {c : ℝ≥0}
    (hX : HasSubgaussianMGF id c P₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1))) (ξ : ℝ) :
    |(∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t -
      (∫ x, x ^ 2 ∂P₀) * ξ| ≤
      Real.sqrt t * (1 + ξ ^ 2) * (2 * (1 + ∫ x, x ^ 10 ∂P₀)) * Real.exp (ξ ^ 2 / 8) := by
  have h0 : ∫ x, x ∂P₀ = 0 := hX.integral_eq_zero
  have h_id_int : Integrable (fun x ↦ x) P₀ := hX.integrable
  have h_int2 : Integrable (fun x ↦ x ^ 2) P₀ := (hX.memLp 2).integrable_sq
  have h_int10 : Integrable (fun x ↦ x ^ 10) P₀ :=
    (integrable_pow_even_subg hX (k := 5) (by norm_num)).congr (ae_of_all P₀ fun _ ↦ rfl)
  have hA_eq : (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t =
      ∫ x, x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t) ∂P₀ := by
    rw [← sub_zero (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀), ← h0,
      ← integral_sub (integrable_mul_exp_tilted P₀ ht0 (Real.sqrt t * ξ)) h_id_int,
      ← integral_div]
    exact integral_congr_ae (ae_of_all P₀ fun _ ↦ by ring)
  have h_diff_int1 : Integrable
      (fun x ↦ x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t)) P₀ :=
    (((integrable_mul_exp_tilted P₀ ht0 (Real.sqrt t * ξ)).sub h_id_int).div_const
      (Real.sqrt t)).congr (ae_of_all P₀ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have h_diff_int2 : Integrable (fun x ↦ x * (ξ * x)) P₀ :=
    (h_int2.const_mul ξ).congr (ae_of_all P₀ fun _ ↦ by dsimp only; ring)
  have hA_sub_eq : (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t -
      (∫ x, x ^ 2 ∂P₀) * ξ =
      ∫ x, x * ((Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) / Real.sqrt t - ξ * x)
        ∂P₀ := by
    rw [hA_eq, show (∫ x, x ^ 2 ∂P₀) * ξ = ∫ x, x * (ξ * x) ∂P₀ by
      rw [mul_comm, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all P₀ fun _ ↦ by ring),
      ← integral_sub h_diff_int1 h_diff_int2]
    exact integral_congr_ae (ae_of_all P₀ fun _ ↦ by ring)
  rw [hA_sub_eq]
  have h_p5_lp : MemLp (fun x ↦ 1 + |x| ^ 5) 2 P₀ :=
    (memLp_const (1 : ℝ)).add (hX.memLp_two_abs_pow (k := 5) (by norm_num))
  have h_p5_sq : ∫ x, (1 + |x| ^ 5) ^ 2 ∂P₀ ≤ 2 * (1 + ∫ x, x ^ 10 ∂P₀) := by
    have h_rhs : Integrable (fun x : ℝ ↦ 2 + 2 * x ^ 10) P₀ :=
      (integrable_const (2 : ℝ)).add (h_int10.const_mul 2)
    refine (integral_mono ((memLp_two_iff_integrable_sq h_p5_lp.aestronglyMeasurable).mp h_p5_lp)
      h_rhs fun x ↦ ?_).trans_eq ?_
    · have hx10 : (|x| ^ 5) ^ 2 = x ^ 10 := by
        rw [← pow_mul, mul_comm 5 2, pow_mul, sq_abs, ← pow_mul]
      nlinarith [sq_nonneg (1 - |x| ^ 5), hx10]
    · rw [integral_add (integrable_const 2) (h_int10.const_mul 2), integral_const, probReal_univ,
        one_smul, integral_const_mul]; ring
  have hm10_nn : 0 ≤ ∫ x, x ^ 10 ∂P₀ := integral_nonneg fun _ ↦ by positivity
  obtain ⟨h_prod, h_dom_int⟩ :=
    integral_poly_mul_exp_le hX ht0 ht_c ξ h_p5_lp (by linarith) h_p5_sq
  refine (abs_integral_le_integral_abs.trans ((integral_mono
    ((h_dom_int.const_mul (Real.sqrt t * (1 + ξ ^ 2))).mono'
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable (ae_of_all P₀ fun x ↦
        (Real.norm_of_nonneg (abs_nonneg _)).trans_le
          ((abs_tilted_numerator_taylor_pointwise ht0 ht1 ξ x).trans_eq (by ring))))
    (h_dom_int.const_mul (Real.sqrt t * (1 + ξ ^ 2)))
    fun x ↦ (abs_tilted_numerator_taylor_pointwise ht0 ht1 ξ x).trans_eq (by ring)).trans_eq
    (integral_const_mul _ _))).trans
    ((mul_le_mul_of_nonneg_left h_prod (by positivity)).trans_eq (by ring))

private lemma abs_tiltedPartitionZ_sub_one_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {c : ℝ≥0}
    (hX : HasSubgaussianMGF id c P₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1))) (ξ : ℝ) :
    |tiltedPartitionZ P₀ t (Real.sqrt t * ξ) - 1| ≤
      Real.sqrt t * (1 + |ξ|) * (2 * (1 + ∫ x, x ^ 4 ∂P₀)) * Real.exp (ξ ^ 2 / 8) := by
  have h_int4 : Integrable (fun x ↦ x ^ 4) P₀ :=
    (integrable_pow_even_subg hX (k := 2) (by norm_num)).congr (ae_of_all P₀ fun _ ↦ rfl)
  have h_p2_lp : MemLp (fun x ↦ 1 + x ^ 2) 2 P₀ :=
    (memLp_const (1 : ℝ)).add
      ((hX.memLp_two_abs_pow (k := 2) (by norm_num)).congr_norm (by fun_prop)
        (ae_of_all P₀ fun x ↦ by simp [sq_abs]))
  have h_p2_sq : ∫ x, (1 + x ^ 2) ^ 2 ∂P₀ ≤ 2 * (1 + ∫ x, x ^ 4 ∂P₀) := by
    have h_rhs : Integrable (fun x : ℝ ↦ 2 + 2 * x ^ 4) P₀ :=
      (integrable_const (2 : ℝ)).add (h_int4.const_mul 2)
    refine (integral_mono ((memLp_two_iff_integrable_sq h_p2_lp.aestronglyMeasurable).mp h_p2_lp)
      h_rhs fun x ↦ by nlinarith [sq_nonneg (1 - x ^ 2)]).trans_eq ?_
    rw [integral_add (integrable_const 2) (h_int4.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul]; ring
  have hm4_nn : 0 ≤ ∫ x, x ^ 4 ∂P₀ := integral_nonneg fun _ ↦ by positivity
  obtain ⟨h_prod, h_dom_int⟩ :=
    integral_poly_mul_exp_le hX ht0 ht_c ξ h_p2_lp (by linarith) h_p2_sq
  rw [show tiltedPartitionZ P₀ t (Real.sqrt t * ξ) - 1 =
      ∫ x, (Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) - 1) ∂P₀ by
    rw [integral_sub (integrable_exp_tilted P₀ ht0 (Real.sqrt t * ξ)) (integrable_const (1 : ℝ)),
      ← tiltedPartitionZ_def, integral_const, probReal_univ, one_smul]]
  refine (abs_integral_le_integral_abs.trans ((integral_mono
    ((h_dom_int.const_mul (Real.sqrt t * (1 + |ξ|))).mono'
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable (ae_of_all P₀ fun x ↦
        (Real.norm_of_nonneg (abs_nonneg _)).trans_le
          ((abs_partition_sub_one_pointwise ht0 ht1 ξ x).trans_eq (by ring))))
    (h_dom_int.const_mul (Real.sqrt t * (1 + |ξ|)))
    fun x ↦ (abs_partition_sub_one_pointwise ht0 ht1 ξ x).trans_eq (by ring)).trans_eq
    (integral_const_mul _ _))).trans
    ((mul_le_mul_of_nonneg_left h_prod (by positivity)).trans_eq (by ring))

private lemma small_snr_pointwise_integrand_bound (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {c : ℝ≥0} (hX : HasSubgaussianMGF id c P₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1))) (ξ : ℝ) :
    |((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t) ^ 2 /
        tiltedPartitionZ P₀ t (Real.sqrt t * ξ) - (∫ x, x ^ 2 ∂P₀) ^ 2 * ξ ^ 2| ≤
      Real.sqrt t * (smallSNRDomConst P₀ * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) := by
  set m₂ := ∫ x, x ^ 2 ∂P₀; set m₄ := ∫ x, x ^ 4 ∂P₀; set m₁₀ := ∫ x, x ^ 10 ∂P₀
  set A := (∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t
  set Z := tiltedPartitionZ P₀ t (Real.sqrt t * ξ)
  have hm2_nn : 0 ≤ m₂ := integral_nonneg fun x ↦ sq_nonneg x
  have hm4_nn : 0 ≤ m₄ := integral_nonneg fun x ↦ by positivity
  have hm10_nn : 0 ≤ m₁₀ := integral_nonneg fun x ↦ by positivity
  have hA_diff := abs_tilted_numerator_sub_le P₀ hX ht0 ht1 ht_c ξ
  have hZ_diff := abs_tiltedPartitionZ_sub_one_le P₀ hX ht0 ht1 ht_c ξ
  have hZ_pos : 0 < Z := tiltedPartitionZ_pos_of_pos P₀ ht0 _
  have hZ_ge : Real.exp (-m₂ / 2) ≤ Z :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans
      (tiltedPartitionZ_ge_exp_neg_mul_of_integral_zero P₀ (hX.memLp 2) hX.integral_eq_zero ht0 _)
  rw [show A ^ 2 / Z - m₂ ^ 2 * ξ ^ 2 =
      ((A - m₂ * ξ) ^ 2 + 2 * m₂ * ξ * (A - m₂ * ξ) - m₂ ^ 2 * ξ ^ 2 * (Z - 1)) / Z by
      field_simp [hZ_pos.ne']; ring, abs_div, abs_of_pos hZ_pos]
  have hst_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hexp_18_le : Real.exp (ξ ^ 2 / 8) ≤ Real.exp (ξ ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ])
  have h4_eq : |ξ| ^ 4 = ξ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hp1 : (1 + ξ ^ 2) ^ 2 ≤ 2 * (1 + ξ ^ 4) := by nlinarith [sq_nonneg (1 - ξ ^ 2)]
  have hp_pow : ∀ k ∈ ({1, 2, 3} : Finset ℕ), |ξ| ^ k ≤ 1 + ξ ^ 4 := fun k hk ↦ by
    rcases le_or_gt |ξ| 1 with hξ | hξ
    · linarith [pow_le_one₀ (n := k) (abs_nonneg ξ) hξ, sq_nonneg (ξ ^ 2)]
    · rw [← h4_eq]; linarith [pow_le_pow_right₀ hξ.le (by fin_cases hk <;> norm_num : k ≤ 4),
        (zero_lt_one : (0 : ℝ) < 1)]
  have hp2 : |ξ| * (1 + ξ ^ 2) ≤ 2 * (1 + ξ ^ 4) := by
    have h1 := hp_pow 1 (by simp); have h3 := hp_pow 3 (by simp)
    rw [pow_one] at h1; linarith [show |ξ| * (1 + ξ ^ 2) = |ξ| + |ξ| ^ 3 by rw [← sq_abs]; ring]
  have hp3 : ξ ^ 2 * (1 + |ξ|) ≤ 2 * (1 + ξ ^ 4) := by
    have h2 := hp_pow 2 (by simp); have h3 := hp_pow 3 (by simp)
    linarith [show ξ ^ 2 * (1 + |ξ|) = |ξ| ^ 2 + |ξ| ^ 3 by rw [← sq_abs]; ring]
  have hA_sq : (A - m₂ * ξ) ^ 2 ≤
      Real.sqrt t * (2 * (4 * (1 + m₁₀) ^ 2) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hA_diff 2
    rw [sq_abs, show (Real.sqrt t * (1 + ξ ^ 2) * (2 * (1 + m₁₀)) * Real.exp (ξ ^ 2 / 8)) ^ 2 =
      Real.sqrt t ^ 2 * ((1 + ξ ^ 2) ^ 2 * (4 * (1 + m₁₀) ^ 2) * (Real.exp (ξ ^ 2 / 8) ^ 2))
      by ring, show Real.exp (ξ ^ 2 / 8) ^ 2 = Real.exp (ξ ^ 2 / 4) by
      rw [sq, ← Real.exp_add]; congr 1; ring] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sqrt_pos.mpr ht0] : Real.sqrt t ^ 2 ≤ Real.sqrt t)
      (by positivity))).trans ((by gcongr : _ ≤ Real.sqrt t *
        ((2 * (1 + ξ ^ 4)) * (4 * (1 + m₁₀) ^ 2) * Real.exp (ξ ^ 2 / 4))).trans_eq (by ring))
  have h_mid : |2 * m₂ * ξ * (A - m₂ * ξ)| ≤
      Real.sqrt t * (2 * (4 * m₂ * (1 + m₁₀)) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hm2_nn]
    calc 2 * m₂ * |ξ| * |A - m₂ * ξ|
        ≤ 2 * m₂ * |ξ| * (Real.sqrt t * (1 + ξ ^ 2) * (2 * (1 + m₁₀)) * Real.exp (ξ ^ 2 / 4)) :=
          (mul_le_mul_of_nonneg_left hA_diff (by positivity)).trans (by gcongr)
      _ = Real.sqrt t * (4 * m₂ * (1 + m₁₀) * (|ξ| * (1 + ξ ^ 2)) * Real.exp (ξ ^ 2 / 4)) := by
          ring
      _ ≤ Real.sqrt t * (2 * (4 * m₂ * (1 + m₁₀)) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) :=
          (by gcongr : _ ≤ Real.sqrt t * (4 * m₂ * (1 + m₁₀) * (2 * (1 + ξ ^ 4)) *
            Real.exp (ξ ^ 2 / 4))).trans_eq (by ring)
  have h_end : |m₂ ^ 2 * ξ ^ 2 * (Z - 1)| ≤
      Real.sqrt t * (2 * (2 * m₂ ^ 2 * (1 + m₄)) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m₂ ^ 2 * ξ ^ 2)]
    calc m₂ ^ 2 * ξ ^ 2 * |Z - 1|
        ≤ m₂ ^ 2 * ξ ^ 2 * (Real.sqrt t * (1 + |ξ|) * (2 * (1 + m₄)) * Real.exp (ξ ^ 2 / 4)) :=
          (mul_le_mul_of_nonneg_left hZ_diff (by positivity)).trans (by gcongr)
      _ = Real.sqrt t * (2 * m₂ ^ 2 * (1 + m₄) * (ξ ^ 2 * (1 + |ξ|)) * Real.exp (ξ ^ 2 / 4)) := by
          ring
      _ ≤ Real.sqrt t * (2 * (2 * m₂ ^ 2 * (1 + m₄)) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) :=
          (by gcongr : _ ≤ Real.sqrt t * (2 * m₂ ^ 2 * (1 + m₄) * (2 * (1 + ξ ^ 4)) *
            Real.exp (ξ ^ 2 / 4))).trans_eq (by ring)
  have htri1 := abs_sub ((A - m₂ * ξ) ^ 2 + 2 * m₂ * ξ * (A - m₂ * ξ))
    (m₂ ^ 2 * ξ ^ 2 * (Z - 1))
  have htri2 := abs_add_le ((A - m₂ * ξ) ^ 2) (2 * m₂ * ξ * (A - m₂ * ξ))
  rw [abs_of_nonneg (sq_nonneg (A - m₂ * ξ))] at htri2
  have h_num : |(A - m₂ * ξ) ^ 2 + 2 * m₂ * ξ * (A - m₂ * ξ) - m₂ ^ 2 * ξ ^ 2 * (Z - 1)| ≤
      Real.sqrt t *
        ((2 * (4 * (1 + m₁₀) ^ 2 + 4 * m₂ * (1 + m₁₀) + 2 * m₂ ^ 2 * (1 + m₄))) *
          ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) := by
    have hsum_eq :
        Real.sqrt t * (2 * (4 * (1 + m₁₀) ^ 2) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) +
        Real.sqrt t * (2 * (4 * m₂ * (1 + m₁₀)) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) +
        Real.sqrt t * (2 * (2 * m₂ ^ 2 * (1 + m₄)) * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) =
        Real.sqrt t *
          ((2 * (4 * (1 + m₁₀) ^ 2 + 4 * m₂ * (1 + m₁₀) + 2 * m₂ ^ 2 * (1 + m₄))) *
            ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))) := by ring
    linarith
  refine (div_le_div₀ (by positivity) h_num (Real.exp_pos _) hZ_ge).trans_eq ?_
  dsimp [smallSNRDomConst, m₂, m₄, m₁₀]
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg]; ring

private lemma integrable_small_snr_envelope (P₀ : Measure ℝ) :
    Integrable (fun ξ ↦ smallSNRDomConst P₀ * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4)))
      (gaussianReal 0 1) := by
  have h0 := integrable_abs_pow_mul_exp_sq_gaussianReal_std (c := 1 / 4) (by norm_num) 0
  have h4 := integrable_abs_pow_mul_exp_sq_gaussianReal_std (c := 1 / 4) (by norm_num) 4
  refine ((h0.add h4).const_mul (smallSNRDomConst P₀)).congr (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.add_apply, pow_zero]
  rw [show |ξ| ^ 4 = ξ ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul],
    show 1 / 4 * ξ ^ 2 = ξ ^ 2 / 4 by ring]
  ring

/-- **Quantitative small-SNR Taylor remainder**: for any probability measure $P_0$ on $\mathbb{R}$
satisfying `ProbabilityTheory.HasSubgaussianMGF` with parameter $c \ge 0$, there exist $C \ge 0$
and $\delta > 0$ such that for all $t \in [0, \delta)$,
$|\Lambda_{P_0}(t) - \Lambda_{P_0}(0) - (\int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x))^2 t| \le
C t^{3/2}$. -/
theorem exists_abs_scalarOverlapLambda_sub_le_of_hasSubgaussianMGF (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] {c : ℝ≥0} (hX : HasSubgaussianMGF id c P₀) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ t ∈ Set.Ico 0 δ,
      |scalarOverlapLambda P₀ t - scalarOverlapLambda P₀ 0 - (∫ x, x ^ 2 ∂P₀) ^ 2 * t| ≤
        C * t ^ (3 / 2 : ℝ) := by
  let G : ℝ → ℝ := fun ξ ↦ smallSNRDomConst P₀ * ((1 + ξ ^ 4) * Real.exp (ξ ^ 2 / 4))
  have hG_int : Integrable G (gaussianReal 0 1) := integrable_small_snr_envelope P₀
  refine ⟨∫ ξ, G ξ ∂gaussianReal 0 1,
    integral_nonneg fun ξ ↦ mul_nonneg (smallSNRDomConst_nonneg P₀) (by positivity),
    min (1 : ℝ) (1 / (8 * ((c : ℝ) + 1))), by positivity, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [sub_self, mul_zero, sub_zero, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
  · have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have ht_c : t ≤ 1 / (8 * ((c : ℝ) + 1)) := ht.2.le.trans (min_le_right _ _)
    have h0 : ∫ x, x ∂P₀ = 0 := hX.integral_eq_zero
    have hLam0 : scalarOverlapLambda P₀ 0 = 0 := by rw [scalarOverlapLambda_zero, h0, sq, mul_zero]
    set m₂ := ∫ x, x ^ 2 ∂P₀
    let f : ℝ → ℝ := fun ξ ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
      tiltedPosteriorMean P₀ t (Real.sqrt t * ξ) ^ 2
    have hf_eq : ∀ ξ, f ξ = t *
        (((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) / Real.sqrt t) ^ 2 /
          tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) := fun ξ ↦ by
      dsimp only [f]
      set N := ∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀ with hN_def
      set Z := tiltedPartitionZ P₀ t (Real.sqrt t * ξ) with hZ_def
      have hZ : Z ≠ 0 := (tiltedPartitionZ_pos_of_pos P₀ ht_pos _).ne'
      rw [tiltedPartitionZ_mul_tiltedPosteriorMean_sq P₀ ht_pos _, ← hN_def, ← hZ_def, div_pow,
        Real.sq_sqrt ht_pos.le]; field_simp [ht_pos.ne', hZ]
    have h_sq_std : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have hf_meas : AEStronglyMeasurable f (gaussianReal 0 1) := by
      have hN_meas : AEStronglyMeasurable
          (fun ξ ↦ ∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀)
          (gaussianReal 0 1) := by
        simpa only [Function.comp_def, Prod.swap_prod_mk, id_eq] using
          (integrable_prod_mul_exp_tilted_gaussianReal P₀ ht_pos.le hX.integrable).swap
            |>.integral_prod_left.aestronglyMeasurable
      have hZ_inv := (measurable_inv.comp_aemeasurable
        (integrable_tiltedPartitionZ_gaussianReal P₀ ht_pos.le).aestronglyMeasurable.aemeasurable
        ).aestronglyMeasurable
      exact (hN_meas.pow 2).mul hZ_inv |>.congr
        (ae_of_all _ fun ξ ↦ (tiltedPartitionZ_mul_tiltedPosteriorMean_sq P₀ ht_pos _).symm)
    have hf_int : Integrable f (gaussianReal 0 1) := by
      refine ((h_sq_std.const_mul (t * m₂ ^ 2)).add (hG_int.const_mul (t * Real.sqrt t))).mono'
        hf_meas (ae_of_all _ fun ξ ↦ ?_)
      have hf_nn : 0 ≤ f ξ := mul_nonneg (tiltedPartitionZ_nonneg P₀ t _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hf_nn, Pi.add_apply, hf_eq ξ]
      have hpt := small_snr_pointwise_integrand_bound P₀ hX ht_pos ht1 ht_c ξ
      have hle : ((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) /
          Real.sqrt t) ^ 2 / tiltedPartitionZ P₀ t (Real.sqrt t * ξ) ≤
          m₂ ^ 2 * ξ ^ 2 + Real.sqrt t * G ξ := by
        dsimp [G]; linarith [(le_abs_self _).trans hpt]
      exact (mul_le_mul_of_nonneg_left hle ht_pos.le).trans_eq (by ring)
    have hm2_int_eq : m₂ ^ 2 * t = ∫ ξ, (t * m₂ ^ 2) * ξ ^ 2 ∂gaussianReal 0 1 := by
      rw [integral_const_mul, show ∫ ξ : ℝ, ξ ^ 2 ∂gaussianReal 0 1 = 1 by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1, mul_one, mul_comm]
    rw [hLam0, sub_zero, scalarOverlapLambda_def, hm2_int_eq,
      ← integral_sub hf_int (h_sq_std.const_mul (t * m₂ ^ 2))]
    have h_diff_bound : ∀ ξ : ℝ,
        |f ξ - (t * m₂ ^ 2) * ξ ^ 2| ≤ (t * Real.sqrt t) * G ξ := fun ξ ↦ by
      rw [hf_eq ξ, show t * (((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) /
            Real.sqrt t) ^ 2 / tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) - (t * m₂ ^ 2) * ξ ^ 2 =
          t * (((∫ x, x * Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀) /
            Real.sqrt t) ^ 2 / tiltedPartitionZ P₀ t (Real.sqrt t * ξ) - m₂ ^ 2 * ξ ^ 2) by ring,
        abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left
        (small_snr_pointwise_integrand_bound P₀ hX ht_pos ht1 ht_c ξ) ht_pos.le).trans_eq
        (by dsimp [G]; ring)
    calc |∫ ξ, (f ξ - (t * m₂ ^ 2) * ξ ^ 2) ∂gaussianReal 0 1|
        ≤ ∫ ξ, (t * Real.sqrt t) * G ξ ∂gaussianReal 0 1 :=
          abs_integral_le_integral_abs.trans
            (integral_mono (hf_int.sub (h_sq_std.const_mul _)).abs (hG_int.const_mul _)
              h_diff_bound)
      _ = (∫ ξ, G ξ ∂gaussianReal 0 1) * t ^ (3 / 2 : ℝ) := by
          rw [integral_const_mul, Real.sqrt_eq_rpow,
            show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one,
            mul_comm]

/-- Specialization of the quantitative $O(t^{3/2})$ small-SNR Taylor remainder to centered Gaussian
priors $\mathcal{N}(0, v)$ via `ProbabilityTheory.hasSubgaussianMGF_id_gaussianReal`. -/
theorem exists_abs_scalarOverlapLambda_gaussianReal_sub_le (v : ℝ≥0) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ t ∈ Set.Ico 0 δ,
      |scalarOverlapLambda (gaussianReal 0 v) t - scalarOverlapLambda (gaussianReal 0 v) 0 -
        (∫ x, x ^ 2 ∂gaussianReal 0 v) ^ 2 * t| ≤ C * t ^ (3 / 2 : ℝ) :=
  exists_abs_scalarOverlapLambda_sub_le_of_hasSubgaussianMGF (gaussianReal 0 v)
    (hasSubgaussianMGF_id_gaussianReal v)

/-- Non-vacuous centered Gaussian witness ($P_0 = \mathcal{N}(0, 1)$) simultaneously satisfying
`HasSubgaussianMGF`, strictly positive prior second moment, and the quantitative $O(t^{3/2})$
small-SNR overlap remainder bound. -/
theorem exists_gaussianReal_pos_and_abs_scalarOverlapLambda_sub_le :
    ∃ v : ℝ≥0, v ≠ 0 ∧ HasSubgaussianMGF id v (gaussianReal 0 v) ∧
      0 < (∫ x, x ^ 2 ∂gaussianReal 0 v) ∧
      ∃ C ≥ 0, ∃ δ > 0, ∀ t ∈ Set.Ico 0 δ,
        |scalarOverlapLambda (gaussianReal 0 v) t - scalarOverlapLambda (gaussianReal 0 v) 0 -
          (∫ x, x ^ 2 ∂gaussianReal 0 v) ^ 2 * t| ≤ C * t ^ (3 / 2 : ℝ) := by
  refine ⟨1, one_ne_zero, hasSubgaussianMGF_id_gaussianReal 1, ?_,
    exists_abs_scalarOverlapLambda_gaussianReal_sub_le 1⟩
  have h1 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  linarith

end SmallSNRTaylorRemainder

end ProbabilityTheory
