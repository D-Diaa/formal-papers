/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.KLevy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.MeasureTheory.OptimalTransport.DynamicPlan
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.DistortionCoefficient
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineRatio
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Cdf.Density

/-!
# Negative-Dimension Distortion Coefficients and Curvature-Dimension Conditions

Ohta's (2016) negative-dimension distortion coefficients and curvature-dimension conditions
$\mathrm{CD}(K, N)$ and $\mathrm{CD}^*(K, N)$ for $N < 0$ on `TauCeti.MetricMeasureSpace` and
`TauCeti.WassersteinSpace 2 X`: negative-dimension `TauCeti.distortionSigma`,
`TauCeti.negDistortionTau` (with Ohta's comparison `negDistortionTau_le_distortionSigma`),
`NegDistortedCurvatureDimension`, `NegCurvatureDimension`, `NegReducedCurvatureDimension`,
metric scaling (`MeasureTheory.RescaledSpace`, `MetricMeasureSpace.scale`), Brunn–Minkowski,
impossibility on finite nontrivial supports, and non-vacuity witnesses (one-point Dirac and
`(ℝ, |·|, volume)`).

## Source correspondence
* `\label{sec:neg-curvature-dimension}`, `\label{def:neg-distortion-coefficients}`,
  `\label{prop:neg-distortion-properties}`: `distortionSigma_*`, `negDistortionTau*`,
  `negDistortionTau_le_distortionSigma`, `continuousOn_toReal_*`.
* `\label{def:neg-curvature-dimension}`, `\label{prop:neg-cd-monotonicity}`:
  `negDistortedRenyiEntropy`, `NegDistortedCurvatureDimension`, `NegCurvatureDimension`,
  `NegReducedCurvatureDimension`, `mono_curv`, `mono_dim`, `to_negReducedCurvatureDimension`.
* `\label{prop:neg-cd-scale}`: `MetricMeasureSpace.scale`, `*.scale`.
* `\label{thm:neg-cd-brunn-minkowski}`, `\label{prop:neg-cd-no-finite-nontrivial}`:
  `geodesicMidpoints`, `brunn_minkowski`, `not_neg*CurvatureDimension_of_finite_nontrivial`,
  `negCurvatureDimension_dirac_unit`, `negCurvatureDimension_volume_real`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal Real Topology Uniformity unitInterval

namespace TauCeti
section DistortionSigmaNeg
variable {K K' N t θ c : ℝ}

private lemma pi_mul_sqrt_le_sq_iff {K N θ : ℝ} (hK : K < 0) (hN : N < 0) (hθ : 0 ≤ θ) :
    π * √(N / K) ≤ θ ↔ π ^ 2 ≤ K * θ ^ 2 / N := by
  rw [← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_mul (sq_nonneg π), Real.sqrt_le_iff,
    Real.sq_sqrt (sq_nonneg π), le_div_iff_of_neg hN]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hθ, ?_⟩⟩
  · have := mul_le_mul_of_nonpos_left h hK.le
    rw [show K * (π ^ 2 * (N / K)) = π ^ 2 * N by field_simp [hK.ne]] at this; linarith
  · have := mul_le_mul_of_nonpos_right (by linarith : K * θ ^ 2 ≤ π ^ 2 * N) (inv_nonpos.2 hK.le)
    rwa [show (π ^ 2 * N) * K⁻¹ = π ^ 2 * (N / K) by ring,
      show (K * θ ^ 2) * K⁻¹ = θ ^ 2 by field_simp [hK.ne]] at this

private lemma lt_pi_mul_sqrt_iff {K N θ : ℝ} (hK : K < 0) (hN : N < 0) (hθ : 0 ≤ θ) :
    θ < π * √(N / K) ↔ K * θ ^ 2 / N < π ^ 2 := by
  rw [← not_le, ← not_le, pi_mul_sqrt_le_sq_iff hK hN hθ]

private lemma distortionSigma_eq_neg (K N t θ : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    distortionSigma (-K) (-N) t θ = distortionSigma K N t θ :=
  le_antisymm (distortionSigma_mono ht.1 ht.2 (by rw [neg_mul, neg_div_neg_eq]))
    (distortionSigma_mono ht.1 ht.2 (by rw [neg_mul, neg_div_neg_eq]))

/-- For `K < 0`, `N < 0`, `t ∈ [0, 1]`, and `π √(N / K) ≤ θ`, `σ_{K,N}^{(t)}(θ) = ⊤`. -/
@[simp] theorem distortionSigma_eq_top_of_neg_dim (hK : K < 0) (hN : N < 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (hθ : π * √(N / K) ≤ θ) : distortionSigma K N t θ = ⊤ := by
  have hπ := (pi_mul_sqrt_le_sq_iff hK hN ((by positivity : 0 ≤ π * √(N / K)).trans hθ)).1 hθ
  rw [le_div_iff_of_neg hN] at hπ; rw [← distortionSigma_eq_neg K N t θ ht]
  exact distortionSigma_eq_top_of_le (neg_pos.2 hN) (by linarith)

/-- For `K < 0`, `N < 0`, `t ∈ [0, 1]`, and `0 ≤ θ < π √(N / K)`, `σ_{K,N}^{(t)}(θ) ≠ ⊤`. -/
theorem distortionSigma_ne_top_of_lt (hK : K < 0) (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hθ₀ : 0 ≤ θ) (hθ : θ < π * √(N / K)) : distortionSigma K N t θ ≠ ⊤ := by
  have hlt := (lt_pi_mul_sqrt_iff hK hN hθ₀).1 hθ
  rw [div_lt_iff_of_neg hN] at hlt; rw [← distortionSigma_eq_neg K N t θ ht]
  exact mt (distortionSigma_eq_top_iff (neg_pos.2 hN)).1 (not_le.2 (by linarith))

/-- Hyperbolic formula for `σ_{K,N}^{(t)}(θ)` when `K > 0`, `N < 0`, `t ∈ [0, 1]`, `θ > 0`. -/
theorem distortionSigma_of_neg_dim_of_pos (hK : 0 < K) (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hθ : 0 < θ) : distortionSigma K N t θ =
      ENNReal.ofReal (Real.sinh (t * θ * √(K / (-N))) / Real.sinh (θ * √(K / (-N)))) := by
  rw [← distortionSigma_eq_neg K N t θ ht, distortionSigma_of_neg (neg_pos.2 hN)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hK) (sq_pos_of_pos hθ)),
    show √(-((-K) * θ ^ 2 / (-N))) = θ * √(K / (-N)) by
      rw [show -((-K) * θ ^ 2 / (-N)) = θ ^ 2 * (K / (-N)) by ring, Real.sqrt_mul (sq_nonneg θ),
        Real.sqrt_sq hθ.le], mul_assoc]

/-- Trigonometric formula for `σ_{K,N}^{(t)}(θ)` when `K < 0`, `N < 0`, `0 < θ < π √(N / K)`. -/
theorem distortionSigma_of_neg_dim_of_neg (hK : K < 0) (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hθ₀ : 0 < θ) (hθ : θ < π * √(N / K)) : distortionSigma K N t θ =
      ENNReal.ofReal (Real.sin (t * θ * √(K / N)) / Real.sin (θ * √(K / N))) := by
  have hlt := (lt_pi_mul_sqrt_iff hK hN hθ₀.le).1 hθ; rw [div_lt_iff_of_neg hN] at hlt
  rw [← distortionSigma_eq_neg K N t θ ht,
    distortionSigma_of_pos (mul_pos (neg_pos.2 hK) (sq_pos_of_pos hθ₀)) (by linarith),
    show √((-K) * θ ^ 2 / (-N)) = θ * √(K / N) by
      rw [show (-K) * θ ^ 2 / (-N) = θ ^ 2 * (K / N) by ring, Real.sqrt_mul (sq_nonneg θ),
        Real.sqrt_sq hθ₀.le], mul_assoc]

/-- Midpoint formula for `K > 0`, `N < 0`, `θ ≥ 0`. -/
theorem distortionSigma_half_of_pos_of_neg_dim (hK : 0 < K) (hN : N < 0) (hθ : 0 ≤ θ) :
    distortionSigma K N (1 / 2) θ =
      ENNReal.ofReal (2 * Real.cosh (θ / 2 * √(K / (-N))))⁻¹ := by
  rcases hθ.eq_or_lt with rfl | hθ₀; · simp [distortionSigma_zero_right]
  rw [distortionSigma_of_neg_dim_of_pos hK hN ⟨by norm_num, by norm_num⟩ hθ₀]
  congr 1; set a := θ / 2 * √(K / (-N))
  have ha : 0 < a := mul_pos (half_pos hθ₀) (Real.sqrt_pos.2 (div_pos hK (neg_pos.2 hN)))
  rw [show 1 / 2 * θ * √(K / (-N)) = a by simp only [a]; ring,
    show θ * √(K / (-N)) = 2 * a by simp only [a]; ring, Real.sinh_two_mul, mul_assoc]
  field_simp [(Real.sinh_pos_iff.2 ha).ne', (Real.cosh_pos a).ne']

/-- For `t ∈ [0, 1]` and `N < 0`, `K ↦ σ_{K,N}^{(t)}(θ)` is antitone. -/
theorem distortionSigma_left_antitone_of_neg_dim (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hN : N < 0) :
    Antitone fun K ↦ distortionSigma K N t θ := fun _ _ hK ↦
  distortionSigma_mono ht₀ ht₁ <|
    (div_le_div_right_of_neg hN).2 (mul_le_mul_of_nonneg_right hK (sq_nonneg θ))

/-- For `K ≥ 0`, `N < 0`, and `t ∈ [0, 1]`, `σ_{K,N}^{(t)}(θ) ≤ ENNReal.ofReal t`. -/
theorem distortionSigma_le_ofReal_of_nonneg_of_neg_dim (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hK : 0 ≤ K) (hN : N < 0) : distortionSigma K N t θ ≤ ENNReal.ofReal t := by
  simpa only [distortionSigma_zero_left] using
    distortionSigma_left_antitone_of_neg_dim ht₀ ht₁ hN hK

/-- For `K > 0`, `N < 0`, `t ∈ [0, 1]`, `θ ↦ σ_{K,N}^{(t)}(θ)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_distortionSigma_dist_of_pos_of_neg_dim (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : 0 < K) (hN : N < 0) : AntitoneOn (fun θ ↦ distortionSigma K N t θ) (Ici 0) :=
  fun _ hθ₁ _ _ h12 ↦ distortionSigma_mono ht.1 ht.2 <| (div_le_div_right_of_neg hN).2
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₁ h12 2) hK.le)

/-- For `K < 0`, `N < 0`, `t ∈ [0, 1]`, `θ ↦ σ_{K,N}^{(t)}(θ)` is monotone on `[0, ∞)`. -/
theorem monotoneOn_distortionSigma_dist_of_neg_of_neg_dim (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : K < 0) (hN : N < 0) : MonotoneOn (fun θ ↦ distortionSigma K N t θ) (Ici 0) :=
  fun _ hθ₁ _ _ h12 ↦ distortionSigma_mono ht.1 ht.2 <| (div_le_div_right_of_neg hN).2
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hθ₁ h12 2) hK.le)

private lemma tendsto_sinh_mul_div_sinh_atTop {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (fun x : ℝ ↦ Real.sinh (t * x) / Real.sinh x) atTop (𝓝 0) := by
  have hexp : ∀ᶠ x : ℝ in atTop, 0 ≤ Real.sinh (t * x) / Real.sinh x ∧
      Real.sinh (t * x) / Real.sinh x ≤ 2 * Real.exp ((t - 1) * x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.2 (by linarith)
    refine ⟨div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) hsh.le,
      (div_le_iff₀ hsh).2 ?_⟩
    have h1 : Real.sinh (t * x) ≤ Real.exp (t * x) / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(t * x))]
    have h2 : Real.exp x / 4 ≤ Real.sinh x := by
      rw [Real.sinh_eq]; linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_neg_one_lt_half,
        Real.exp_le_exp.2 (show -x ≤ -1 by linarith), Real.exp_le_exp.2 hx]
    calc Real.sinh (t * x) ≤ Real.exp (t * x) / 2 := h1
      _ = 2 * Real.exp ((t - 1) * x) * (Real.exp x / 4) := by
          rw [show (t - 1) * x = t * x - x by ring, Real.exp_sub]; field_simp; ring
      _ ≤ 2 * Real.exp ((t - 1) * x) * Real.sinh x := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (sub_neg.2 ht₁) tendsto_id)).const_mul 2)
    (hexp.mono fun _ h ↦ h.1) (hexp.mono fun _ h ↦ h.2)

/-- For `t ∈ (0, 1)`, `N < 0`, and `θ > 0`, `σ_{K,N}^{(t)}(θ) → 0` as `K → ∞`. -/
theorem tendsto_distortionSigma_atTop_zero_of_pos_of_neg_dim (ht : t ∈ Ioo (0 : ℝ) 1)
    (hN : N < 0) (hθ : 0 < θ) : Tendsto (fun K ↦ distortionSigma K N t θ) atTop (𝓝 0) :=
  (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
    ((tendsto_sinh_mul_div_sinh_atTop ht.1 ht.2).comp (Tendsto.const_mul_atTop hθ
      (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (neg_pos.2 hN)))))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hK ↦ by
      simpa only [Function.comp_def, id_eq, mul_assoc] using
        (distortionSigma_of_neg_dim_of_pos hK hN (Ioo_subset_Icc_self ht) hθ).symm)

/-- For `t ∈ (0, 1)`, `K > 0`, and `N < 0`, `σ_{K,N}^{(t)}(θ) → 0` as `θ → ∞`. -/
theorem tendsto_distortionSigma_dist_atTop_zero_of_pos_of_neg_dim (ht : t ∈ Ioo (0 : ℝ) 1)
    (hK : 0 < K) (hN : N < 0) : Tendsto (fun θ ↦ distortionSigma K N t θ) atTop (𝓝 0) :=
  (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
    ((tendsto_sinh_mul_div_sinh_atTop ht.1 ht.2).comp
      (tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (div_pos hK (neg_pos.2 hN)))))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hθ ↦ by
      simpa only [Function.comp_def, id_eq, mul_assoc] using
        (distortionSigma_of_neg_dim_of_pos hK hN (Ioo_subset_Icc_self ht) hθ).symm)

/-- Metric scaling invariance: `σ_{c⁻² K, N}^{(t)}(c θ) = σ_{K, N}^{(t)}(θ)`. -/
@[simp] theorem distortionSigma_scale (ht : t ∈ Icc (0 : ℝ) 1) (hc : c ≠ 0) :
    distortionSigma ((c ^ 2)⁻¹ * K) N t (c * θ) = distortionSigma K N t θ := by
  have hD : ((c ^ 2)⁻¹ * K) * (c * θ) ^ 2 / N = K * θ ^ 2 / N := by field_simp
  exact le_antisymm (distortionSigma_mono ht.1 ht.2 hD.le) (distortionSigma_mono ht.1 ht.2 hD.ge)

private noncomputable def realSinhc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x / x

private lemma continuous_realSinhc : Continuous realSinhc := by
  rw [show realSinhc = dslope Real.sinh 0 from funext fun x ↦ by
      by_cases hx : x = 0 <;> simp [realSinhc, hx, dslope_of_ne, slope_def_field],
    continuous_iff_continuousAt]
  intro x; by_cases hx : x = 0
  · rw [hx, continuousAt_dslope_same]; exact (Real.hasDerivAt_sinh 0).differentiableAt
  · rw [continuousAt_dslope_of_ne hx]; exact Real.continuous_sinh.continuousAt

private lemma realSinhc_pos (x : ℝ) : 0 < realSinhc x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSinhc, hx.ne, div_pos_of_neg_of_neg (Real.sinh_neg_iff.2 hx) hx]
  · simp [realSinhc]
  · simp [realSinhc, hx.ne', div_pos (Real.sinh_pos_iff.2 hx) hx]

private noncomputable def sRealOf (t D : ℝ) : ℝ :=
  if D ≤ 0 then realSinhc (t * √(-D)) / realSinhc √(-D)
  else Real.sinc (t * √D) / Real.sinc √D

private lemma sRealOf_pos {t D : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hD : D < π ^ 2) :
    0 < sRealOf t D := by
  by_cases hD0 : D ≤ 0
  · rw [sRealOf, ite_eq_left hD0]; exact div_pos (realSinhc_pos _) (realSinhc_pos _)
  · rw [sRealOf, ite_eq_right hD0]; have hsq : √D < π := (Real.sqrt_lt' Real.pi_pos).2 hD
    have htsq : |t * √D| < π := by
      rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (Real.sqrt_nonneg D)]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg D) ht.2).trans_lt hsq
    exact div_pos (Real.sinc_pos htsq)
      (Real.sinc_pos (abs_lt.2 ⟨by linarith [Real.sqrt_nonneg D, Real.pi_pos], hsq⟩))

private lemma continuousOn_sRealOf :
    ContinuousOn (fun p : ℝ × ℝ ↦ sRealOf p.1 p.2) {p : ℝ × ℝ | p.2 < π ^ 2} := by
  have hcl₁ : ContinuousOn (fun p : ℝ × ℝ ↦ sRealOf p.1 p.2)
      {p : ℝ × ℝ | p.2 ≤ 0} :=
    (ContinuousOn.div (continuous_realSinhc.comp_continuousOn
        (continuousOn_fst.mul continuous_snd.neg.sqrt.continuousOn))
      (continuous_realSinhc.comp_continuousOn continuous_snd.neg.sqrt.continuousOn)
      fun _ _ ↦ (realSinhc_pos _).ne').congr fun _ (hp : _ ≤ 0) ↦ by simp [sRealOf, hp]
  have hcl₂ (r : ℝ) (hr : r < π ^ 2) : ContinuousOn (fun p : ℝ × ℝ ↦ sRealOf p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ r} :=
    (ContinuousOn.div (Real.continuous_sinc.comp_continuousOn
        (continuousOn_fst.mul continuous_snd.sqrt.continuousOn))
      (Real.continuous_sinc.comp_continuousOn continuous_snd.sqrt.continuousOn)
      fun p (hp : 0 ≤ p.2 ∧ p.2 ≤ r) ↦ (Real.sinc_pos (abs_lt.2
        ⟨by linarith [Real.sqrt_nonneg p.2, Real.pi_pos],
          (Real.sqrt_lt' Real.pi_pos).2 (hp.2.trans_lt hr)⟩)).ne').congr
      fun p (hp : 0 ≤ p.2 ∧ p.2 ≤ r) ↦ by
        rcases hp.1.eq_or_lt with h0 | hposD
        · simp [sRealOf, ← h0, realSinhc, Real.sinc_zero]
        · simp [sRealOf, hposD.not_ge]
  intro p (hp : p.2 < π ^ 2); let r : ℝ := (max p.2 0 + π ^ 2) / 2
  have hmax : max p.2 0 < π ^ 2 := max_lt hp (sq_pos_of_pos Real.pi_pos)
  have hpr : p.2 < r := by
    have := le_max_left p.2 0; change p.2 < (max p.2 0 + π ^ 2) / 2; linarith
  have hrπ : r < π ^ 2 := by change (max p.2 0 + π ^ 2) / 2 < π ^ 2; linarith
  exact (hcl₁.union_of_isClosed (hcl₂ r hrπ) (isClosed_le continuous_snd continuous_const)
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)) p
      ((le_total p.2 0).imp id fun h0 ↦ ⟨h0, hpr.le⟩)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (Filter.mem_of_superset
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hpr) fun q (hq : q.2 < r) ↦
        (le_total q.2 0).imp id fun hq0 ↦ ⟨hq0, hq.le⟩))

private lemma distortionSigma_eq_ofReal_sRealOf {K N t θ : ℝ} (hN : N < 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (hD : K * θ ^ 2 / N < π ^ 2) :
    distortionSigma K N t θ = ENNReal.ofReal (t * sRealOf t (K * θ ^ 2 / N)) := by
  rw [← distortionSigma_eq_neg K N t θ ht]
  have hD' : (-K) * θ ^ 2 / (-N) = K * θ ^ 2 / N := by ring
  rcases lt_trichotomy (K * θ ^ 2) 0 with hKθ | hKθ | hKθ
  · have hD0 : 0 < K * θ ^ 2 / N := div_pos_of_neg_of_neg hKθ hN
    have hs : √(K * θ ^ 2 / N) ≠ 0 := (Real.sqrt_pos.2 hD0).ne'
    rw [distortionSigma_of_pos (by linarith) (by rw [div_lt_iff_of_neg hN] at hD; linarith), hD']
    simp only [sRealOf, ite_eq_right hD0.not_ge]
    by_cases ht0 : t = 0 <;> simp [ht0, Real.sinc_of_ne_zero, hs]; field_simp [ht0, hs]
  · simp only [hKθ, zero_div, sRealOf, ite_eq_left le_rfl, neg_zero, Real.sqrt_zero, mul_zero,
      realSinhc, ↓reduceIte, div_one, mul_one]
    rcases (mul_eq_zero.1 hKθ).imp id (fun h ↦ sq_eq_zero_iff.mp h) with rfl | rfl <;>
      simp [distortionSigma_zero_left, distortionSigma_zero_right]
  · have hD0 : K * θ ^ 2 / N < 0 := div_neg_of_pos_of_neg hKθ hN
    have hs : √(-(K * θ ^ 2 / N)) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hD0)).ne'
    rw [distortionSigma_of_neg (neg_pos.2 hN) (by linarith), hD']
    simp only [sRealOf, ite_eq_left hD0.le]
    by_cases ht0 : t = 0 <;> simp [ht0, realSinhc, hs]; field_simp [ht0, hs]

/-- Continuity of `(t, θ) ↦ (distortionSigma K N t θ).toReal` on the subcritical region. -/
theorem continuousOn_toReal_distortionSigma (K N : ℝ) (hN : N < 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (distortionSigma K N p.1 p.2).toReal)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ K * p.2 ^ 2 / N < π ^ 2} := by
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, K * p.2 ^ 2 / N))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ K * p.2 ^ 2 / N < π ^ 2} :=
    continuousOn_fst.prodMk (((continuousOn_const.mul (continuousOn_snd.pow 2))).div_const N)
  refine (continuousOn_fst.mul
      (continuousOn_sRealOf.comp hg fun _ hp ↦ hp.2)).congr fun p hp ↦ ?_
  rw [distortionSigma_eq_ofReal_sRealOf hN hp.1 hp.2,
    ENNReal.toReal_ofReal (mul_nonneg hp.1.1 (sRealOf_pos hp.1 hp.2).le)]; rfl

end DistortionSigmaNeg

section NegDistortionTau
variable {K K' N t θ c : ℝ}

/-- The **negative-dimension distortion coefficient** `τ_{K,N}^{(t)}(θ)` of Ohta (2016). -/
noncomputable def negDistortionTau (K N t θ : ℝ) : ℝ≥0∞ :=
  if π ^ 2 ≤ K * θ ^ 2 / (N - 1) then ⊤ else if t ≤ 0 then 0
  else ENNReal.ofReal t ^ N⁻¹ * distortionSigma K (N - 1) t θ ^ (1 - N⁻¹)

/-- Definitional unfolding of `negDistortionTau`. -/
theorem negDistortionTau_def (K N t θ : ℝ) :
    negDistortionTau K N t θ = if π ^ 2 ≤ K * θ ^ 2 / (N - 1) then ⊤ else if t ≤ 0 then 0
      else ENNReal.ofReal t ^ N⁻¹ * distortionSigma K (N - 1) t θ ^ (1 - N⁻¹) := (rfl)

/-- For `K < 0`, `N < 0`, and `π √((N - 1) / K) ≤ θ`, `τ_{K,N}^{(t)}(θ) = ⊤`. -/
@[simp] theorem negDistortionTau_eq_top_of_le (hK : K < 0) (hN : N < 0)
    (hθ : π * √((N - 1) / K) ≤ θ) : negDistortionTau K N t θ = ⊤ :=
  ite_eq_left ((pi_mul_sqrt_le_sq_iff hK (by linarith)
    ((by positivity : 0 ≤ π * √((N - 1) / K)).trans hθ)).1 hθ)

/-- For `K < 0`, `N < 0`, `t ∈ [0, 1]`, and `0 ≤ θ < π √((N - 1) / K)`, `τ_{K,N}^{(t)}(θ) < ⊤`. -/
theorem negDistortionTau_lt_top_of_lt (hK : K < 0) (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hθ₀ : 0 ≤ θ) (hθ : θ < π * √((N - 1) / K)) : negDistortionTau K N t θ < ⊤ := by
  have hlt := (lt_pi_mul_sqrt_iff hK (by linarith) hθ₀).1 hθ
  rw [negDistortionTau_def, ite_eq_right hlt.not_ge]
  by_cases ht0 : t ≤ 0; · simp [ht0]
  rw [ite_eq_right ht0, ENNReal.ofReal_rpow_of_pos (lt_of_not_ge ht0)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.2 ((inv_nonpos.2 hN.le).trans zero_le_one))
    (distortionSigma_ne_top_of_lt hK (by linarith) ht hθ₀ hθ))

private lemma negDistortionTau_eq_ofReal_sRealOf {K N t θ : ℝ} (hN : N < 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (hD : K * θ ^ 2 / (N - 1) < π ^ 2) :
    negDistortionTau K N t θ =
      ENNReal.ofReal (t * sRealOf t (K * θ ^ 2 / (N - 1)) ^ (1 - N⁻¹)) := by
  rw [negDistortionTau_def, ite_eq_right hD.not_ge]
  rcases ht.1.eq_or_lt with rfl | ht0; · simp
  have hs := sRealOf_pos ht hD
  rw [ite_eq_right ht0.not_ge, distortionSigma_eq_ofReal_sRealOf (by linarith) ht hD,
    ENNReal.ofReal_rpow_of_pos ht0, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ht0.le hs.le)
      (sub_nonneg.2 ((inv_nonpos.2 hN.le).trans zero_le_one)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), Real.mul_rpow ht0.le hs.le, ← mul_assoc,
    ← Real.rpow_add ht0, add_sub_cancel, Real.rpow_one]

/-- Flat value: for `N < 0` and `t ∈ [0, 1]`, `τ_{0,N}^{(t)}(θ) = ENNReal.ofReal t`. -/
@[simp] theorem negDistortionTau_zero_left (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    negDistortionTau 0 N t θ = ENNReal.ofReal t := by
  rw [negDistortionTau_eq_ofReal_sRealOf hN ht (by simp only [zero_mul, zero_div]; positivity)]
  simp [sRealOf, realSinhc]

/-- Zero-distance value: for `N < 0` and `t ∈ [0, 1]`, `τ_{K,N}^{(t)}(0) = ENNReal.ofReal t`. -/
@[simp] theorem negDistortionTau_zero_right (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    negDistortionTau K N t 0 = ENNReal.ofReal t := by
  rw [negDistortionTau_eq_ofReal_sRealOf hN ht (by norm_num; positivity)]; simp [sRealOf, realSinhc]

/-- Below the critical threshold, `τ_{K,N}^{(0)}(θ) = 0`. -/
@[simp] theorem negDistortionTau_time_zero (hD : K * θ ^ 2 / (N - 1) < π ^ 2) :
    negDistortionTau K N 0 θ = 0 := by
  rw [negDistortionTau_def, ite_eq_right hD.not_ge, ite_eq_left le_rfl]

/-- Below the critical threshold for `N < 0`, `τ_{K,N}^{(1)}(θ) = 1`. -/
@[simp] theorem negDistortionTau_time_one (hN : N < 0) (hD : K * θ ^ 2 / (N - 1) < π ^ 2) :
    negDistortionTau K N 1 θ = 1 := by
  rw [negDistortionTau_def, ite_eq_right hD.not_ge, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0),
    ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
    ← distortionSigma_eq_neg K (N - 1) 1 θ ⟨zero_le_one, le_rfl⟩,
    distortionSigma_time_one (by linarith)
      ((div_lt_iff_of_neg (by linarith : N - 1 < 0)).1 hD |> fun h ↦ by linarith),
    ENNReal.one_rpow]

/-- Midpoint formula for `τ_{K,N}^{(1/2)}(θ)` when `K > 0`, `N < 0`, and `θ ≥ 0`. -/
theorem negDistortionTau_half_of_pos (hK : 0 < K) (hN : N < 0) (hθ : 0 ≤ θ) :
    negDistortionTau K N (1 / 2) θ =
      ENNReal.ofReal (1 / 2 * Real.cosh (θ / 2 * √(K / (1 - N))) ^ (N⁻¹ - 1)) := by
  have hD : K * θ ^ 2 / (N - 1) < π ^ 2 :=
    (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le (sq_nonneg θ)) (by linarith)).trans_lt
      (pow_pos Real.pi_pos 2)
  have hch := Real.cosh_pos (θ / 2 * √(K / (1 - N)))
  rw [negDistortionTau_def, ite_eq_right hD.not_ge,
    ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0),
    distortionSigma_half_of_pos_of_neg_dim hK (by linarith) hθ, show -(N - 1) = 1 - N by ring,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (sub_nonneg.2 ((inv_nonpos.2 hN.le).trans zero_le_one)),
    ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow (by positivity),
    Real.mul_rpow (by norm_num) hch.le, mul_inv, ← Real.rpow_neg hch.le, ← mul_assoc, one_div,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
    ← Real.rpow_add (by norm_num), show -N⁻¹ + -(1 - N⁻¹) = -1 by ring, Real.rpow_neg_one,
    show -(1 - N⁻¹) = N⁻¹ - 1 by ring]

private lemma negDistortionTau_mono_of_le {K₁ K₂ N t θ₁ θ₂ : ℝ} (hN : N < 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (hD : K₁ * θ₁ ^ 2 / (N - 1) ≤ K₂ * θ₂ ^ 2 / (N - 1)) :
    negDistortionTau K₁ N t θ₁ ≤ negDistortionTau K₂ N t θ₂ := by
  by_cases hD₂ : π ^ 2 ≤ K₂ * θ₂ ^ 2 / (N - 1)
  · rw [negDistortionTau_def K₂, ite_eq_left hD₂]; exact le_top
  rw [not_le] at hD₂; rw [negDistortionTau_def K₁, ite_eq_right (hD.trans_lt hD₂).not_ge,
    negDistortionTau_def K₂, ite_eq_right hD₂.not_ge]
  split_ifs; · rfl
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (distortionSigma_mono ht.1 ht.2 hD)
    (sub_nonneg.2 ((inv_nonpos.2 hN.le).trans zero_le_one))) _

/-- For `N < 0` and `t ∈ [0, 1]`, `K ↦ τ_{K,N}^{(t)}(θ)` is antitone. -/
theorem negDistortionTau_anti_curv (ht : t ∈ Icc (0 : ℝ) 1) (hN : N < 0) (hK : K' ≤ K) :
    negDistortionTau K N t θ ≤ negDistortionTau K' N t θ :=
  negDistortionTau_mono_of_le hN ht <|
    (div_le_div_right_of_neg (by linarith)).2 (mul_le_mul_of_nonneg_right hK (sq_nonneg θ))

/-- For `K > 0`, `N < 0`, and `t ∈ [0, 1]`, `θ ↦ τ_{K,N}^{(t)}(θ)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_negDistortionTau_dist_of_pos (ht : t ∈ Icc (0 : ℝ) 1) (hK : 0 < K)
    (hN : N < 0) : AntitoneOn (fun θ ↦ negDistortionTau K N t θ) (Ici 0) :=
  fun _ hθ₁ _ _ h12 ↦ negDistortionTau_mono_of_le hN ht <|
    (div_le_div_right_of_neg (by linarith)).2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₁ h12 2) hK.le)

/-- For `K < 0`, `N < 0`, and `t ∈ [0, 1]`, `θ ↦ τ_{K,N}^{(t)}(θ)` is monotone on `[0, ∞)`. -/
theorem monotoneOn_negDistortionTau_dist_of_neg (ht : t ∈ Icc (0 : ℝ) 1) (hK : K < 0)
    (hN : N < 0) : MonotoneOn (fun θ ↦ negDistortionTau K N t θ) (Ici 0) :=
  fun _ hθ₁ _ _ h12 ↦ negDistortionTau_mono_of_le hN ht <|
    (div_le_div_right_of_neg (by linarith)).2
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hθ₁ h12 2) hK.le)

/-- For `K ≥ 0`, `N < 0`, and `t ∈ [0, 1]`, `τ_{K,N}^{(t)}(θ) ≤ ENNReal.ofReal t`. -/
theorem negDistortionTau_le_ofReal_of_nonneg (ht : t ∈ Icc (0 : ℝ) 1) (hK : 0 ≤ K)
    (hN : N < 0) : negDistortionTau K N t θ ≤ ENNReal.ofReal t :=
  (negDistortionTau_anti_curv ht hN hK).trans_eq (negDistortionTau_zero_left hN ht)

/-- Metric scaling invariance: `τ_{c⁻² K, N}^{(t)}(c θ) = τ_{K, N}^{(t)}(θ)`. -/
@[simp] theorem negDistortionTau_scale (hc : c ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    negDistortionTau ((c ^ 2)⁻¹ * K) N t (c * θ) = negDistortionTau K N t θ := by
  have hD : ((c ^ 2)⁻¹ * K) * (c * θ) ^ 2 / (N - 1) = K * θ ^ 2 / (N - 1) := by field_simp
  simp only [negDistortionTau_def, hD, distortionSigma_scale ht hc]

private lemma euler_factor_rpow_le {t a u lam : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hu : u < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (1 - t ^ 2 * a * (lam * u)) / (1 - a * (lam * u)) ≤
      ((1 - t ^ 2 * a * u) / (1 - a * u)) ^ lam := by
  have ht2 : t ^ 2 < 1 := sq_lt_one_iff₀ ht0.le |>.2 ht1
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
  have ht2a_pos : 0 < t ^ 2 * a := mul_pos ht2_pos ha0
  have ht2a_le : t ^ 2 * a ≤ 1 := by nlinarith
  have hden {x : ℝ} (hx : x < 1) : 0 < 1 - a * x ∧ 0 < 1 - t ^ 2 * a * x := by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  let f (x : ℝ) : ℝ := Real.log ((1 - t ^ 2 * a * x) / (1 - a * x))
  have hf_deriv {x : ℝ} (hx : x < 1) :
      HasDerivAt f (a * (1 - t ^ 2) / ((1 - a * x) * (1 - t ^ 2 * a * x))) x := by
    have ⟨hd1, hd2⟩ := hden hx
    have hnum : HasDerivAt (fun y : ℝ ↦ 1 - t ^ 2 * a * y) (-(t ^ 2 * a)) x := by
      simpa using ((hasDerivAt_id x).const_mul (t ^ 2 * a)).const_sub (1 : ℝ)
    have hden' : HasDerivAt (fun y : ℝ ↦ 1 - a * y) (-a) x := by
      simpa using ((hasDerivAt_id x).const_mul a).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun y ↦ (1 - t ^ 2 * a * y) / (1 - a * y))
        ((-(t ^ 2 * a) * (1 - a * x) - (1 - t ^ 2 * a * x) * (-a)) / (1 - a * x) ^ 2) x :=
      hnum.div hden' hd1.ne'
    exact (hq.log (div_pos hd2 hd1).ne').congr_deriv (by field_simp [hd1.ne', hd2.ne']; ring)
  have hconv : ConvexOn ℝ (Iio 1) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Iio 1)
      (fun x (hx : x < 1) ↦ (hf_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv (by rwa [interior_Iio] at hx)).differentiableAt.differentiableWithinAt)
      ?_
    rw [interior_Iio]; intro x (hx : x < 1) y (hy : y < 1) hxy
    rw [(hf_deriv hx).deriv, (hf_deriv hy).deriv]
    exact div_le_div_of_nonneg_left (by nlinarith) (mul_pos (hden hy).1 (hden hy).2)
      (mul_le_mul (by nlinarith) (by nlinarith) (hden hy).2.le (hden hx).1.le)
  have hle := hconv.2 (show (0 : ℝ) ∈ Iio 1 by norm_num) hu (sub_pos.2 hlam1).le hlam0.le
    (sub_add_cancel 1 lam)
  simp only [f, smul_eq_mul, mul_zero, zero_add, sub_zero, div_one, Real.log_one] at hle
  have ⟨hd1, hd2⟩ := hden hu
  have ⟨hdl1, hdl2⟩ := hden (show lam * u < 1 by
    rcases le_or_gt u 0 with hu0 | hu0 <;> nlinarith)
  rwa [← Real.log_rpow (div_pos hd2 hd1),
    Real.log_le_log_iff (div_pos hdl2 hdl1) (Real.rpow_pos_of_pos (div_pos hd2 hd1) _)] at hle

private lemma tendsto_euler_sRealOf {t D : ℝ} (ht0 : 0 < t) (hD : D < π ^ 2)
    (hD0 : D ≠ 0) : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n,
      (1 - t ^ 2 * ((j : ℝ) + 1)⁻¹ ^ 2 * (D / π ^ 2)) /
        (1 - ((j : ℝ) + 1)⁻¹ ^ 2 * (D / π ^ 2))) atTop (𝓝 (sRealOf t D)) := by
  let u := D / π ^ 2
  let z : ℂ := if 0 < D then (√u : ℂ) else Complex.I * (√(-u) : ℂ)
  have hu_ne : u ≠ 0 := div_ne_zero hD0 (pow_ne_zero 2 Real.pi_ne_zero)
  have hz_sq : z ^ 2 = (u : ℂ) := by
    simp only [z]; split_ifs with hpos
    · rw [← Complex.ofReal_pow, Real.sq_sqrt (div_pos hpos (pow_pos Real.pi_pos 2)).le]
    · have hneg : D < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hD0
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (neg_nonneg.2 (div_neg_of_neg_of_pos hneg (pow_pos Real.pi_pos 2)).le),
        Complex.ofReal_neg]; ring
  have hz_ne : z ≠ 0 := fun h0 ↦ hu_ne (by simpa [h0] using (congrArg Complex.re hz_sq).symm)
  have hpi_z : (π : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hz_ne
  have hs_val : Complex.sin (π * ((t : ℂ) * z)) / Complex.sin (π * z) =
      (t * sRealOf t D : ℝ) ∧ Complex.sin (π * z) ≠ 0 := by
    simp only [z]; split_ifs with hpos
    · have hsq : √D < π := (Real.sqrt_lt' Real.pi_pos).2 hD
      have harg : π * √u = √D := by
        rw [show u = D / π ^ 2 from rfl, Real.sqrt_div hpos.le, Real.sqrt_sq Real.pi_pos.le,
          mul_div_cancel₀ _ Real.pi_ne_zero]
      have htsin : Complex.sin (π * ((t : ℂ) * ↑√u)) = (Real.sin (t * √D) : ℂ) := by
        rw [show (π : ℂ) * ((t : ℂ) * ↑√u) = ((t * (π * √u) : ℝ) : ℂ) by push_cast; ring,
          harg, Complex.ofReal_sin]
      have hsin : Complex.sin (π * ↑√u) = (Real.sin √D : ℂ) := by
        rw [show (π : ℂ) * ↑√u = ((π * √u : ℝ) : ℂ) by push_cast; rfl, harg, Complex.ofReal_sin]
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.2 hpos) hsq
      have hrD : √D ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      refine ⟨?_, hsin ▸ Complex.ofReal_ne_zero.2 hsin_pos.ne'⟩
      rw [htsin, hsin, ← Complex.ofReal_div]; congr 1
      simp only [sRealOf, ite_eq_right hpos.not_ge, Real.sinc_of_ne_zero (mul_ne_zero ht0.ne' hrD),
        Real.sinc_of_ne_zero hrD]
      field_simp [ht0.ne', hrD]
    · have hneg : D < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hD0
      have harg : π * √(-u) = √(-D) := by
        rw [show -u = (-D) / π ^ 2 by simp only [u]; ring, Real.sqrt_div (neg_pos.2 hneg).le,
          Real.sqrt_sq Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_ne_zero]
      have htsinh : Complex.sin (π * ((t : ℂ) * (Complex.I * ↑√(-u)))) =
          (Real.sinh (t * √(-D)) : ℂ) * Complex.I := by
        rw [show (π : ℂ) * ((t : ℂ) * (Complex.I * ↑√(-u))) =
            ↑(t * (π * √(-u))) * Complex.I by push_cast; ring,
          Complex.sin_mul_I, harg, Complex.ofReal_sinh]
      have hsinh : Complex.sin (π * (Complex.I * ↑√(-u))) =
          (Real.sinh √(-D) : ℂ) * Complex.I := by
        rw [show (π : ℂ) * (Complex.I * ↑√(-u)) = ↑(π * √(-u)) * Complex.I by push_cast; ring,
          Complex.sin_mul_I, harg, Complex.ofReal_sinh]
      have hrD : √(-D) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hneg)).ne'
      have hsh_ne : (Real.sinh √(-D) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (Real.sqrt_pos.2
          (neg_pos.2 hneg))).ne') Complex.I_ne_zero
      refine ⟨?_, hsinh ▸ hsh_ne⟩
      rw [htsinh, hsinh, mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_div]; congr 1
      simp only [sRealOf, ite_eq_left hneg.le, realSinhc, ite_eq_right (mul_ne_zero ht0.ne' hrD),
        ite_eq_right hrD]
      field_simp [ht0.ne', hrD]
  have hdiv := (Complex.tendsto_euler_sin_prod ((t : ℂ) * z)).div
    (Complex.tendsto_euler_sin_prod z) hs_val.2
  rw [hs_val.1] at hdiv
  have hre := (Complex.continuous_re.tendsto _).comp (hdiv.div_const (t : ℂ))
  rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht0.ne'),
    Complex.ofReal_re] at hre
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Pi.div_apply]
  have hprod_eq : (π * ((t : ℂ) * z) *
        ∏ j ∈ Finset.range n, ((1 : ℂ) - ((t : ℂ) * z) ^ 2 / ((j : ℂ) + 1) ^ 2)) /
      (π * z * ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2)) / (t : ℂ) =
      ((∏ j ∈ Finset.range n, (1 - t ^ 2 * ((j : ℝ) + 1)⁻¹ ^ 2 * u) /
        (1 - ((j : ℝ) + 1)⁻¹ ^ 2 * u) : ℝ) : ℂ) := by
    have hnum_eq : (π : ℂ) * ((t : ℂ) * z) *
          ∏ j ∈ Finset.range n, ((1 : ℂ) - ((t : ℂ) * z) ^ 2 / ((j : ℂ) + 1) ^ 2) =
        (t : ℂ) * ((π * z) *
          ∏ j ∈ Finset.range n, ((1 : ℂ) - ((t : ℂ) * z) ^ 2 / ((j : ℂ) + 1) ^ 2)) := by ring
    rw [hnum_eq, mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht0.ne'),
      mul_div_mul_left _ _ hpi_z, ← Finset.prod_div_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, hz_sq]; push_cast; rw [inv_pow]; ring
  rw [hprod_eq, Complex.ofReal_re]

/-- **Ohta's distortion comparison**: for `N < 0`, `t ∈ [0, 1]`, and `θ ≥ 0`,
`τ_{K,N}^{(t)}(θ) ≤ σ_{K,N}^{(t)}(θ)`. -/
theorem negDistortionTau_le_distortionSigma (hN : N < 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hθ : 0 ≤ θ) : negDistortionTau K N t θ ≤ distortionSigma K N t θ := by
  by_cases hD1 : π ^ 2 ≤ K * θ ^ 2 / N
  · rw [← distortionSigma_eq_neg K N t θ ht,
      distortionSigma_eq_top_of_le (neg_pos.2 hN) (by rw [le_div_iff_of_neg hN] at hD1; linarith)]
    exact le_top
  rw [not_le] at hD1
  have hD : K * θ ^ 2 / (N - 1) < π ^ 2 := by
    rcases le_or_gt 0 K with hK | hK
    · exact (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hK (sq_nonneg θ)) (by linarith)).trans_lt
        (pow_pos Real.pi_pos 2)
    · exact ((neg_div_neg_eq _ _).symm.le.trans (div_le_div_of_nonneg_left
        (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hK.le (sq_nonneg θ)))
        (neg_pos.2 hN) (by linarith))).trans_lt (by rwa [neg_div_neg_eq])
  rcases hθ.eq_or_lt with rfl | hθpos; · simp [negDistortionTau_zero_right hN ht]
  rcases eq_or_ne K 0 with rfl | hK0; · simp [negDistortionTau_zero_left hN ht]
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [negDistortionTau_time_zero hD, ← distortionSigma_eq_neg K N 0 θ ht,
      distortionSigma_time_zero (neg_pos.2 hN) (by rw [div_lt_iff_of_neg hN] at hD1; linarith)]
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [negDistortionTau_time_one hN hD, ← distortionSigma_eq_neg K N 1 θ ht,
      distortionSigma_time_one (neg_pos.2 hN) (by rw [div_lt_iff_of_neg hN] at hD1; linarith)]
  let u := K * θ ^ 2 / N / π ^ 2
  let lam := -N / (1 - N)
  have hlam0 : 0 < lam := div_pos (neg_pos.2 hN) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith : 0 < 1 - N)).2 (by linarith)
  have hu1 : u < 1 := (div_lt_one (pow_pos Real.pi_pos 2)).2 hD1
  have hlam_u : K * θ ^ 2 / (N - 1) / π ^ 2 = lam * u := by
    have : N ≠ 0 := hN.ne; have : 1 - N ≠ 0 := by linarith
    simp only [u, lam]; rw [show N - 1 = -(1 - N) by ring]; field_simp
  have hD1_ne : K * θ ^ 2 / N ≠ 0 := div_ne_zero (mul_ne_zero hK0 (pow_ne_zero 2 hθpos.ne')) hN.ne
  have hD_ne : K * θ ^ 2 / (N - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero hK0 (pow_ne_zero 2 hθpos.ne')) (by linarith)
  have hs_le : sRealOf t (K * θ ^ 2 / (N - 1)) ≤ sRealOf t (K * θ ^ 2 / N) ^ lam := by
    have hlim1 := tendsto_euler_sRealOf ht0 hD hD_ne
    rw [hlam_u] at hlim1
    have hlim2 := ((tendsto_euler_sRealOf ht0 hD1 hD1_ne).rpow_const
      (p := lam) (Or.inl (sRealOf_pos ht hD1).ne'))
    refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have ht2 : t ^ 2 < 1 := (sq_lt_one_iff₀ ht0.le).2 ht1
    have hpos_j {v : ℝ} (hv1 : v < 1) (j : ℕ) :
        0 ≤ (1 - t ^ 2 * ((j : ℝ) + 1)⁻¹ ^ 2 * v) / (1 - ((j : ℝ) + 1)⁻¹ ^ 2 * v) := by
      have ha0 : 0 ≤ ((j : ℝ) + 1)⁻¹ ^ 2 := by positivity
      have ha1 : ((j : ℝ) + 1)⁻¹ ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [j.cast_nonneg (α := ℝ)]))
      have ht2a0 : 0 ≤ t ^ 2 * ((j : ℝ) + 1)⁻¹ ^ 2 := by positivity
      have ht2a1 : t ^ 2 * ((j : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by nlinarith
      rcases le_or_gt v 0 with hv0 | hv0
      · exact div_nonneg (by nlinarith) (by nlinarith)
      · exact div_nonneg (by nlinarith) (by nlinarith)
    have hlu1 : lam * u < 1 := by rcases le_or_gt u 0 with hu0 | hu0 <;> nlinarith
    change ∏ j ∈ Finset.range n, _ ≤ (∏ j ∈ Finset.range n,
      (1 - t ^ 2 * ((j : ℝ) + 1)⁻¹ ^ 2 * u) / (1 - ((j : ℝ) + 1)⁻¹ ^ 2 * u)) ^ lam
    rw [← Real.finsetProd_rpow _ _ (fun j _ ↦ hpos_j hu1 j)]
    refine Finset.prod_le_prod₀ (fun j _ ↦ hpos_j hlu1 j) (fun j _ ↦
      euler_factor_rpow_le ht0 ht1 (by positivity) (pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [j.cast_nonneg (α := ℝ)]))) hu1 hlam0 hlam1)
  rw [negDistortionTau_eq_ofReal_sRealOf hN ht hD, distortionSigma_eq_ofReal_sRealOf hN ht hD1]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ht0.le)
  have hexp : 0 ≤ 1 - N⁻¹ := sub_nonneg.2 ((inv_nonpos.2 hN.le).trans zero_le_one)
  calc sRealOf t (K * θ ^ 2 / (N - 1)) ^ (1 - N⁻¹)
      ≤ (sRealOf t (K * θ ^ 2 / N) ^ lam) ^ (1 - N⁻¹) :=
        Real.rpow_le_rpow (sRealOf_pos ht hD).le hs_le hexp
    _ = sRealOf t (K * θ ^ 2 / N) := by
        have : N ≠ 0 := hN.ne; have : 1 - N ≠ 0 := by linarith
        rw [← Real.rpow_mul (sRealOf_pos ht hD1).le,
          show lam * (1 - N⁻¹) = 1 by simp only [lam]; field_simp; ring, Real.rpow_one]

/-- For `t ∈ (0, 1)`, `N < 0`, and `θ > 0`, `τ_{K,N}^{(t)}(θ) → 0` as `K → ∞`. -/
theorem tendsto_negDistortionTau_atTop_zero_of_pos (ht : t ∈ Ioo (0 : ℝ) 1)
    (hN : N < 0) (hθ : 0 < θ) : Tendsto (fun K ↦ negDistortionTau K N t θ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_distortionSigma_atTop_zero_of_pos_of_neg_dim ht hN hθ)
    (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun _ ↦
      negDistortionTau_le_distortionSigma hN (Ioo_subset_Icc_self ht) hθ.le)

/-- For `t ∈ (0, 1)`, `K > 0`, and `N < 0`, `τ_{K,N}^{(t)}(θ) → 0` as `θ → ∞`. -/
theorem tendsto_negDistortionTau_dist_atTop_zero_of_pos (ht : t ∈ Ioo (0 : ℝ) 1)
    (hK : 0 < K) (hN : N < 0) : Tendsto (fun θ ↦ negDistortionTau K N t θ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_distortionSigma_dist_atTop_zero_of_pos_of_neg_dim ht hK hN)
    (Eventually.of_forall fun _ ↦ zero_le)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hθ ↦
      negDistortionTau_le_distortionSigma hN (Ioo_subset_Icc_self ht) hθ)

/-- Continuity of `(t, θ) ↦ (negDistortionTau K N t θ).toReal` on the subcritical region. -/
theorem continuousOn_toReal_negDistortionTau (K N : ℝ) (hN : N < 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (negDistortionTau K N p.1 p.2).toReal)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ K * p.2 ^ 2 / (N - 1) < π ^ 2} := by
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, K * p.2 ^ 2 / (N - 1)))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ K * p.2 ^ 2 / (N - 1) < π ^ 2} :=
    continuousOn_fst.prodMk
      (((continuousOn_const.mul (continuousOn_snd.pow 2))).div_const (N - 1))
  refine (continuousOn_fst.mul ((continuousOn_sRealOf.comp hg fun _ hp ↦ hp.2).rpow_const
    (p := 1 - N⁻¹) fun p hp ↦ Or.inl (sRealOf_pos hp.1 hp.2).ne')).congr fun p hp ↦ ?_
  rw [negDistortionTau_eq_ofReal_sRealOf hN hp.1 hp.2, ENNReal.toReal_ofReal
    (mul_nonneg hp.1.1 (Real.rpow_nonneg (sRealOf_pos hp.1 hp.2).le _))]; rfl

end NegDistortionTau

section Conditions

/-- The distorted negative Rényi entropy `T_β^{(t)}(q | m)` for `N < 0`. -/
def negDistortedRenyiEntropy {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (β : ℝ → ℝ → ℝ≥0∞) (N : ℝ) (m : Measure X) (q : Measure (X × X)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, (β (1 - t) (dist z.1 z.2) * q.fst.rnDeriv m z.1 ^ (-N⁻¹) +
    β t (dist z.1 z.2) * q.snd.rnDeriv m z.2 ^ (-N⁻¹)) ∂q

/-- Definitional unfolding of `negDistortedRenyiEntropy`. -/
theorem negDistortedRenyiEntropy_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (β : ℝ → ℝ → ℝ≥0∞) (N : ℝ) (m : Measure X) (q : Measure (X × X)) (t : ℝ) :
    negDistortedRenyiEntropy β N m q t =
      ∫⁻ z, (β (1 - t) (dist z.1 z.2) * q.fst.rnDeriv m z.1 ^ (-N⁻¹) +
        β t (dist z.1 z.2) * q.snd.rnDeriv m z.2 ^ (-N⁻¹)) ∂q := (rfl)

/-- Pointwise monotonicity of `negDistortedRenyiEntropy` in the distortion weights `β`. -/
theorem negDistortedRenyiEntropy_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {β β' : ℝ → ℝ → ℝ≥0∞} {N : ℝ} {m : Measure X} {q : Measure (X × X)} {t : ℝ}
    (h₁ : ∀ θ, 0 ≤ θ → β (1 - t) θ ≤ β' (1 - t) θ)
    (h₂ : ∀ θ, 0 ≤ θ → β t θ ≤ β' t θ) :
    negDistortedRenyiEntropy β N m q t ≤ negDistortedRenyiEntropy β' N m q t :=
  lintegral_mono fun _ ↦ add_le_add (mul_le_mul_left (h₁ _ dist_nonneg) _)
    (mul_le_mul_left (h₂ _ dist_nonneg) _)

namespace MetricMeasureSpace

private lemma hellingerIntegral_ne_top_of_le {X : Type*} [MeasurableSpace X]
    {μ m : Measure X} [IsProbabilityMeasure μ] [SigmaFinite m] {N N' : ℝ} (hN : N ≤ N')
    (hN' : N' < 0) (h : InformationTheory.hellingerIntegral (1 - N'⁻¹) μ m ≠ ⊤) :
    InformationTheory.hellingerIntegral (1 - N⁻¹) μ m ≠ ⊤ := by
  have hp1 : 1 < 1 - N⁻¹ := lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 (hN.trans_lt hN')))
  have hp2 : 1 < 1 - N'⁻¹ := lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 hN'))
  have hp12 : 1 - N⁻¹ ≤ 1 - N'⁻¹ := by
    have := (inv_le_inv_of_neg hN' (hN.trans_lt hN')).2 hN; linarith
  have hac : μ ≪ m := by
    by_contra hnot; exact h (InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hp2 hnot)
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hp1 hac]
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hp2 hac] at h
  have hle : (∫⁻ x, μ.rnDeriv m x ^ (1 - N⁻¹) ∂m) ≤
      (∫⁻ x, μ.rnDeriv m x ∂m) + ∫⁻ x, μ.rnDeriv m x ^ (1 - N'⁻¹) ∂m := by
    refine (lintegral_mono fun x ↦ ?_).trans_eq
      (lintegral_add_left (Measure.measurable_rnDeriv μ m) _)
    rcases le_or_gt (μ.rnDeriv m x) 1 with hx1 | hx1
    · exact le_add_of_le_of_nonneg (ENNReal.rpow_le_self_of_le_one hx1 hp1.le) zero_le
    · exact le_add_of_nonneg_of_le zero_le (ENNReal.rpow_le_rpow_of_exponent_le hx1.le hp12)
  have h1 : ∫⁻ x, μ.rnDeriv m x ∂m = 1 := by rw [Measure.lintegral_rnDeriv hac, measure_univ]
  exact (hle.trans_lt (ENNReal.add_lt_top.2 ⟨h1.symm ▸ ENNReal.one_lt_top, h.lt_top⟩)).ne

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X] {M : MetricMeasureSpace X}
  {β β' : ℝ → ℝ → ℝ → ℝ≥0∞} {K K' N N' : ℝ}

/-- The **negative-dimension curvature-dimension condition** for a family `β` (`N < 0`). -/
structure NegDistortedCurvatureDimension (M : MetricMeasureSpace X)
    (β : ℝ → ℝ → ℝ → ℝ≥0∞) (N : ℝ) : Prop where
  /-- The reference measure has full support. -/
  support_eq_univ : M.support = univ
  /-- Optimal coupling and `W₂`-geodesic satisfying the distorted Rényi inequality. -/
  exists_isOptimalCoupling_isGeodesicSegment : ∀ ⦃μ₀ μ₁ : WassersteinSpace 2 X⦄,
    InformationTheory.hellingerIntegral (1 - N⁻¹) ((μ₀ : ProbabilityMeasure X) : Measure X)
      M.reference ≠ ⊤ →
    InformationTheory.hellingerIntegral (1 - N⁻¹) ((μ₁ : ProbabilityMeasure X) : Measure X)
      M.reference ≠ ⊤ →
    ∃ q : Measure (X × X),
      IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∃ γ : ℝ → WassersteinSpace 2 X, IsGeodesicSegment γ μ₀ μ₁ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ N' ∈ Ico N 0,
          InformationTheory.hellingerIntegral (1 - N'⁻¹)
            ((μ₀ : ProbabilityMeasure X) : Measure X) M.reference ≠ ⊤ →
          InformationTheory.hellingerIntegral (1 - N'⁻¹)
            ((μ₁ : ProbabilityMeasure X) : Measure X) M.reference ≠ ⊤ →
          InformationTheory.hellingerIntegral (1 - N'⁻¹)
            ((γ t : ProbabilityMeasure X) : Measure X) M.reference ≤
              negDistortedRenyiEntropy (β N') N' M.reference q t

/-- Ohta's **negative-dimension curvature-dimension condition** `CD(K, N)` (`N < 0`). -/
def NegCurvatureDimension (M : MetricMeasureSpace X) (K N : ℝ) : Prop :=
  M.NegDistortedCurvatureDimension (negDistortionTau K) N

/-- Ohta's **reduced negative-dimension curvature-dimension condition** `CD*(K, N)` (`N < 0`). -/
def NegReducedCurvatureDimension (M : MetricMeasureSpace X) (K N : ℝ) : Prop :=
  M.NegDistortedCurvatureDimension (distortionSigma K) N

/-- Unfolding characterization of `NegCurvatureDimension`. -/
theorem negCurvatureDimension_iff : M.NegCurvatureDimension K N ↔
    M.NegDistortedCurvatureDimension (negDistortionTau K) N := Iff.rfl

/-- Unfolding characterization of `NegReducedCurvatureDimension`. -/
theorem negReducedCurvatureDimension_iff : M.NegReducedCurvatureDimension K N ↔
    M.NegDistortedCurvatureDimension (distortionSigma K) N := Iff.rfl

/-- Monotonicity of `NegDistortedCurvatureDimension` with respect to the distortion weights `β`. -/
theorem NegDistortedCurvatureDimension.mono_coeff (h : M.NegDistortedCurvatureDimension β N)
    (hβ : ∀ N'' ∈ Ico N 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, 0 ≤ θ →
      β N'' s θ ≤ β' N'' s θ) :
    M.NegDistortedCurvatureDimension β' N := by
  refine ⟨h.support_eq_univ, fun μ₀ μ₁ h₀ h₁ ↦ ?_⟩
  obtain ⟨q, hq, γ, hγ, hle⟩ := h.exists_isOptimalCoupling_isGeodesicSegment h₀ h₁
  exact ⟨q, hq, γ, hγ, fun t ht N'' hN'' h0' h1' ↦ (hle t ht N'' hN'' h0' h1').trans <|
    negDistortedRenyiEntropy_mono (hβ N'' hN'' _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩)
      (hβ N'' hN'' t ht)⟩

/-- Dimension monotonicity of `NegDistortedCurvatureDimension`: `N ≤ N' < 0` weakens the bound. -/
theorem NegDistortedCurvatureDimension.mono_dim (h : M.NegDistortedCurvatureDimension β N)
    (hN : N ≤ N') (hN' : N' < 0) : M.NegDistortedCurvatureDimension β N' := by
  refine ⟨h.support_eq_univ, fun μ₀ μ₁ h₀ h₁ ↦ ?_⟩
  obtain ⟨q, hq, γ, hγ, hle⟩ := h.exists_isOptimalCoupling_isGeodesicSegment
    (hellingerIntegral_ne_top_of_le hN hN' h₀) (hellingerIntegral_ne_top_of_le hN hN' h₁)
  exact ⟨q, hq, γ, hγ, fun t ht N'' hN'' ↦ hle t ht N'' ⟨hN.trans hN''.1, hN''.2⟩⟩

/-- Curvature monotonicity of `CD(K, N)` (`N < 0`): `K' ≤ K` weakens the condition. -/
theorem NegCurvatureDimension.mono_curv (h : M.NegCurvatureDimension K N) (hK : K' ≤ K) :
    M.NegCurvatureDimension K' N :=
  NegDistortedCurvatureDimension.mono_coeff h fun _ hN'' _ hs _ _ ↦
    negDistortionTau_anti_curv hs hN''.2 hK

/-- Curvature monotonicity of `CD*(K, N)` (`N < 0`): `K' ≤ K` weakens the condition. -/
theorem NegReducedCurvatureDimension.mono_curv (h : M.NegReducedCurvatureDimension K N)
    (hK : K' ≤ K) : M.NegReducedCurvatureDimension K' N :=
  NegDistortedCurvatureDimension.mono_coeff h fun _ hN'' _ hs _ _ ↦
    distortionSigma_left_antitone_of_neg_dim hs.1 hs.2 hN''.2 hK

/-- Dimension monotonicity of `CD(K, N)`: `N ≤ N' < 0` implies `CD(K, N) → CD(K, N')`. -/
theorem NegCurvatureDimension.mono_dim (h : M.NegCurvatureDimension K N) (hN : N ≤ N')
    (hN' : N' < 0) : M.NegCurvatureDimension K N' :=
  NegDistortedCurvatureDimension.mono_dim h hN hN'

/-- Dimension monotonicity of `CD*(K, N)`: `N ≤ N' < 0` implies `CD*(K, N) → CD*(K, N')`. -/
theorem NegReducedCurvatureDimension.mono_dim (h : M.NegReducedCurvatureDimension K N)
    (hN : N ≤ N') (hN' : N' < 0) : M.NegReducedCurvatureDimension K N' :=
  NegDistortedCurvatureDimension.mono_dim h hN hN'

/-- At zero curvature, `CD(0, N)` and `CD*(0, N)` are equivalent. -/
theorem negCurvatureDimension_zero_iff_negReducedCurvatureDimension_zero :
    M.NegCurvatureDimension 0 N ↔ M.NegReducedCurvatureDimension 0 N :=
  ⟨fun h ↦ NegDistortedCurvatureDimension.mono_coeff h fun _ hN' _ hs _ _ ↦
      by rw [negDistortionTau_zero_left hN'.2 hs, distortionSigma_zero_left],
   fun h ↦ NegDistortedCurvatureDimension.mono_coeff h fun _ hN' _ hs _ _ ↦
      by rw [negDistortionTau_zero_left hN'.2 hs, distortionSigma_zero_left]⟩

/-- Ohta's implication: `CD(K, N)` implies `CD*(K, N)` for `N < 0`. -/
theorem NegCurvatureDimension.to_negReducedCurvatureDimension
    (h : M.NegCurvatureDimension K N) : M.NegReducedCurvatureDimension K N :=
  NegDistortedCurvatureDimension.mono_coeff h fun _ hN' _ hs _ hθ ↦
    negDistortionTau_le_distortionSigma hN'.2 hs hθ

end MetricMeasureSpace
end Conditions

section MetricScaling

namespace MetricMeasureSpace

private lemma hellingerIntegral_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (α : ℝ) (hα : 1 < α) (μ m : Measure X) [SigmaFinite μ] [SigmaFinite m] :
    InformationTheory.hellingerIntegral α (μ.map e) (m.map e) =
      InformationTheory.hellingerIntegral α μ m := by
  by_cases hac : μ ≪ m
  · rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα
        (e.measurableEmbedding.absolutelyContinuous_map hac),
      InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hac,
      lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const α) e.measurable]
    exact lintegral_congr_ae ((e.measurableEmbedding.rnDeriv_map μ m).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx])
  · have hnot : ¬ μ.map e ≪ m.map e := fun h ↦ hac <| by
      simpa only [MeasurableEquiv.map_symm_map] using
        e.symm.measurableEmbedding.absolutelyContinuous_map h
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hnot,
      InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hac]

private lemma wassersteinEDist_map_dilation {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] (e : X ≃ᵐ Y) {c : ℝ}
    (hc : 0 < c) (hed : ∀ x y, edist (e x) (e y) = ENNReal.ofReal c * edist x y)
    (μ ν : Measure X) :
    wassersteinEDist 2 (μ.map e) (ν.map e) = ENNReal.ofReal c * wassersteinEDist 2 μ ν := by
  let c_nn : ℝ≥0 := ⟨c, hc.le⟩
  have hnn : ENNReal.ofReal c = (c_nn : ℝ≥0∞) := (ENNReal.ofReal_eq_coe_nnreal hc.le).symm ▸ rfl
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have heLp (q : Measure (X × X)) :
      eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) 2 (q.map (Prod.map e e)) =
        ENNReal.ofReal c * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 q := by
    rw [show (Prod.map e e : X × X → Y × Y) = e.prodCongr e from rfl,
      (e.prodCongr e).measurableEmbedding.eLpNorm_map_measure,
      show ((fun z : Y × Y ↦ edist z.1 z.2) ∘ (e.prodCongr e)) =
        fun z : X × X ↦ edist (e z.1) (e z.2) from rfl,
      show (fun z : X × X ↦ edist (e z.1) (e z.2)) = (c_nn • fun z : X × X ↦ edist z.1 z.2) from
        funext fun z ↦ by simp [hed, hnn, ENNReal.smul_def], eLpNorm_const_smul_nnreal, hnn]; rfl
  refine le_antisymm ?_ (le_wassersteinEDist fun q' hq' ↦ ?_)
  · rw [← ENNReal.mul_inv_cancel_left (b := wassersteinEDist 2 (μ.map _) (ν.map _))
      hc0 ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (le_wassersteinEDist fun q hq ↦ ?_) _
    rw [ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top, ← heLp q]
    exact wassersteinEDist_le (hq.map e.measurable e.measurable) 2
  · have hmap : (q'.map (Prod.map e.symm e.symm)).map (Prod.map e e) = q' :=
      MeasurableEquiv.map_map_symm (ν := q') (e.prodCongr e)
    exact (mul_le_mul_right (wassersteinEDist_le
      ((isCoupling_map_prodMap_iff e e).1 (hmap.symm ▸ hq')) 2) _).trans_eq (by rw [← heLp, hmap])

private def mapWassersteinDilation {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c)
    (hed : ∀ x y, edist (e x) (e y) = ENNReal.ofReal c * edist x y)
    (μ : WassersteinSpace 2 X) : WassersteinSpace 2 Y :=
  let ν : ProbabilityMeasure Y := ⟨((μ : ProbabilityMeasure X) : Measure X).map e,
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance⟩
  WassersteinSpace.mk ν <| by
    obtain ⟨x₀, hx₀⟩ := hasFiniteMoment_def.1 (WassersteinSpace.hasFiniteMoment μ)
    refine hasFiniteMoment_def.2 ⟨e x₀,
      (memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist _ _).2 ?_⟩
    change wassersteinEDist 2 (Measure.dirac (e x₀))
      (((μ : ProbabilityMeasure X) : Measure X).map e) ≠ ⊤
    rw [← Measure.map_dirac' e.measurable x₀, wassersteinEDist_map_dilation e hc hed]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ _).1 hx₀)

private lemma coe_mapWassersteinDilation {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c)
    (hed : ∀ x y, edist (e x) (e y) = ENNReal.ofReal c * edist x y)
    (μ : WassersteinSpace 2 X) :
    ((mapWassersteinDilation e hc hed μ : ProbabilityMeasure Y) : Measure Y) =
      ((μ : ProbabilityMeasure X) : Measure X).map e :=
  (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X] {M : MetricMeasureSpace X}

/-- Rescale a metric-measure space `M` by `c > 0`. -/
def scale (M : MetricMeasureSpace X) (c : ℝ) (hc : 0 < c) :
    MetricMeasureSpace (RescaledSpace c hc X) where
  reference := M.reference.map RescaledSpace.toRescaled
  finite_bounded s hs := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩; · simp
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x₀).1 hs
    refine (measure_mono hr).trans_lt ?_
    rw [← RescaledSpace.coe_measurableEquiv (c := c) (hc := hc),
      Measure.map_apply RescaledSpace.measurableEquiv.measurable measurableSet_closedBall]
    exact M.finite_bounded _ <| (Metric.isBounded_iff_subset_closedBall x₀.ofRescaled).2
      ⟨r / c, fun y (hy : dist (RescaledSpace.toRescaled y) x₀ ≤ r) ↦ by
        simpa [RescaledSpace.dist_def, le_div_iff₀' hc] using hy⟩

private lemma support_scale_eq_univ (M : MetricMeasureSpace X) (c : ℝ) (hc : 0 < c)
    (hsupp : M.support = univ) : (M.scale c hc).support = univ := by
  rw [eq_univ_iff_forall]; intro ⟨x⟩; rw [MetricMeasureSpace.mem_support_iff]; intro U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.1 hU
  refine lt_of_lt_of_le ?_ (measure_mono hVU)
  change 0 < (M.reference.map (RescaledSpace.toRescaled (c := c) (hc := hc))) V
  rw [← RescaledSpace.coe_measurableEquiv (c := c) (hc := hc),
    Measure.map_apply RescaledSpace.measurableEquiv.measurable hVopen.measurableSet]
  exact (M.mem_support_iff x).1 (hsupp ▸ mem_univ x) _
    ((hVopen.preimage RescaledSpace.homeomorph.symm.continuous).mem_nhds hxV)

/-- Metric scaling of a distorted negative curvature-dimension condition. -/
theorem NegDistortedCurvatureDimension.scale {β β' : ℝ → ℝ → ℝ → ℝ≥0∞} {N c : ℝ}
    (hc : 0 < c) (hN : N < 0) (h : M.NegDistortedCurvatureDimension β N)
    (hβ : ∀ N' ∈ Ico N 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, 0 ≤ θ →
      β N' s θ ≤ β' N' s (c * θ)) :
    (M.scale c hc).NegDistortedCurvatureDimension β' N := by
  let e : X ≃ᵐ RescaledSpace c hc X := RescaledSpace.measurableEquiv
  have hed (x y : X) : edist (e x) (e y) = ENNReal.ofReal c * edist x y := rfl
  have hed' (x y : RescaledSpace c hc X) :
      edist (e.symm x) (e.symm y) = ENNReal.ofReal c⁻¹ * edist x y := by
    change edist x.ofRescaled y.ofRescaled =
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * edist x.ofRescaled y.ofRescaled)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  let fwd := mapWassersteinDilation e hc hed
  let bwd := mapWassersteinDilation e.symm (inv_pos.2 hc) hed'
  have hdist_fwd (μ ν : WassersteinSpace 2 X) : dist (fwd μ) (fwd ν) = c * dist μ ν := by
    rw [WassersteinSpace.dist_def, WassersteinSpace.dist_def,
      coe_mapWassersteinDilation, coe_mapWassersteinDilation,
      wassersteinEDist_map_dilation e hc hed, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have hfwd_bwd (μ : WassersteinSpace 2 (RescaledSpace c hc X)) : fwd (bwd μ) = μ :=
    WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      rw [coe_mapWassersteinDilation, coe_mapWassersteinDilation]
      exact MeasurableEquiv.map_map_symm e
  refine ⟨support_scale_eq_univ M c hc h.support_eq_univ, fun μ₀ μ₁ h₀ h₁ ↦ ?_⟩
  have hhell_bwd (μ : WassersteinSpace 2 (RescaledSpace c hc X)) {N' : ℝ} (hN' : N' < 0) :
      InformationTheory.hellingerIntegral (1 - N'⁻¹)
        ((bwd μ : ProbabilityMeasure X) : Measure X) M.reference =
      InformationTheory.hellingerIntegral (1 - N'⁻¹)
        ((μ : ProbabilityMeasure (RescaledSpace c hc X)) : Measure (RescaledSpace c hc X))
        (M.scale c hc).reference := by
    have hEq := hellingerIntegral_map_equiv e (1 - N'⁻¹)
      (lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 hN')))
      ((bwd μ : ProbabilityMeasure X) : Measure X) M.reference
    rw [coe_mapWassersteinDilation] at hEq ⊢
    change _ = InformationTheory.hellingerIntegral (1 - N'⁻¹) _ (Measure.map (⇑e) M.reference)
    rw [← hEq, MeasurableEquiv.map_map_symm e]
  obtain ⟨q, hq, γ, hγ, hle⟩ := h.exists_isOptimalCoupling_isGeodesicSegment
    ((hhell_bwd μ₀ hN).symm ▸ h₀) ((hhell_bwd μ₁ hN).symm ▸ h₁)
  have hq_map : IsOptimalCoupling
      (fun z : RescaledSpace c hc X × RescaledSpace c hc X ↦ edist z.1 z.2 ^ (2 : ℝ))
      (q.map (Prod.map e e))
      ((μ₀ : ProbabilityMeasure (RescaledSpace c hc X)) : Measure (RescaledSpace c hc X))
      ((μ₁ : ProbabilityMeasure (RescaledSpace c hc X)) : Measure (RescaledSpace c hc X)) := by
    have hm (μ : WassersteinSpace 2 (RescaledSpace c hc X)) :
        ((bwd μ : ProbabilityMeasure X) : Measure X).map e =
        ((μ : ProbabilityMeasure (RescaledSpace c hc X)) : Measure (RescaledSpace c hc X)) := by
      rw [coe_mapWassersteinDilation]; exact MeasurableEquiv.map_map_symm e
    have hcost : (fun z : X × X ↦ ENNReal.ofReal c ^ (2 : ℝ) * edist z.1 z.2 ^ (2 : ℝ)) =
        fun z : X × X ↦ edist (e z.1) (e z.2) ^ (2 : ℝ) := funext fun z ↦ by
      simp [e, RescaledSpace.edist_def, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    have hopt := IsOptimalCoupling.map
      (c := fun w : RescaledSpace c hc X × RescaledSpace c hc X ↦ edist w.1 w.2 ^ (2 : ℝ)) e e
      (hcost ▸ hq.const_mul (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top))
    rwa [hm μ₀, hm μ₁] at hopt
  refine ⟨q.map (Prod.map e e), hq_map, fun t ↦ fwd (γ t),
    ⟨by rw [hγ.source, hfwd_bwd], by rw [hγ.target, hfwd_bwd], fun s hs t ht ↦ by
      rw [hdist_fwd, ← hfwd_bwd μ₀, ← hfwd_bwd μ₁, hdist_fwd, hγ.dist_eq s hs t ht]; ring⟩,
    fun t ht N' hN' h0' h1' ↦ ?_⟩
  have h0'' := (hhell_bwd μ₀ hN'.2).symm ▸ h0'
  have h1'' := (hhell_bwd μ₁ hN'.2).symm ▸ h1'
  have hp : 1 < 1 - N'⁻¹ := lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 hN'.2))
  rw [show InformationTheory.hellingerIntegral (1 - N'⁻¹)
      ((fwd (γ t) : ProbabilityMeasure (RescaledSpace c hc X)) : Measure (RescaledSpace c hc X))
      (M.scale c hc).reference = InformationTheory.hellingerIntegral (1 - N'⁻¹)
      ((γ t : ProbabilityMeasure X) : Measure X) M.reference from by
      rw [coe_mapWassersteinDilation]; exact hellingerIntegral_map_equiv e (1 - N'⁻¹) hp _ _]
  refine (hle t ht N' hN' h0'' h1'').trans ?_
  rw [negDistortedRenyiEntropy_def, negDistortedRenyiEntropy_def,
    show Measure.map (Prod.map (⇑e) (⇑e)) q = Measure.map (⇑(e.prodCongr e)) q from rfl,
    lintegral_map_equiv _ (e.prodCongr e)]
  have : IsProbabilityMeasure q := hq.toIsCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure q.fst := by rw [hq.fst_eq]; infer_instance
  have : IsProbabilityMeasure q.snd := by rw [hq.snd_eq]; infer_instance
  have hrn_proj (p : X × X → X) (ν : Measure X) [IsProbabilityMeasure ν]
      (hmp : MeasurePreserving p q ν)
      (hfin : InformationTheory.hellingerIntegral (1 - N'⁻¹) ν M.reference ≠ ⊤) :
      ∀ᵐ z ∂q, (ν.map e).rnDeriv (M.scale c hc).reference (e (p z)) =
        ν.rnDeriv M.reference (p z) :=
    hmp.quasiMeasurePreserving.ae ((by
      by_contra hnot
      exact hfin (InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hp hnot) :
        ν ≪ M.reference).ae_le (e.measurableEmbedding.rnDeriv_map ν M.reference))
  have hfst : (q.map (Prod.map e e)).fst = q.fst.map e := by
    rw [Measure.fst, Measure.map_map measurable_fst (e.measurable.prodMap e.measurable),
      show Prod.fst ∘ Prod.map e e = e ∘ Prod.fst from rfl,
      ← Measure.map_map e.measurable measurable_fst]; rfl
  have hsnd : (q.map (Prod.map e e)).snd = q.snd.map e := by
    rw [Measure.snd, Measure.map_map measurable_snd (e.measurable.prodMap e.measurable),
      show Prod.snd ∘ Prod.map e e = e ∘ Prod.snd from rfl,
      ← Measure.map_map e.measurable measurable_snd]; rfl
  refine lintegral_mono_ae ?_
  filter_upwards [hrn_proj Prod.fst q.fst (hq.fst_eq ▸ hq.toIsCoupling.measurePreserving_fst)
      (hq.fst_eq.symm ▸ h0''),
    hrn_proj Prod.snd q.snd (hq.snd_eq ▸ hq.toIsCoupling.measurePreserving_snd)
      (hq.snd_eq.symm ▸ h1'')] with z hz0 hz1
  let m' := (M.scale c hc).reference; let q' := Measure.map (Prod.map (⇑e) (⇑e)) q
  change _ ≤ β' N' (1 - t) (dist (e z.1) (e z.2)) * q'.fst.rnDeriv m' (e z.1) ^ (-N'⁻¹) +
    β' N' t (dist (e z.1) (e z.2)) * q'.snd.rnDeriv m' (e z.2) ^ (-N'⁻¹)
  rw [show q'.fst = q.fst.map e from hfst, show q'.snd = q.snd.map e from hsnd, hz0, hz1,
    show dist (e z.1) (e z.2) = c * dist z.1 z.2 from rfl]
  exact add_le_add
    (mul_le_mul_left (hβ N' hN' _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ _ dist_nonneg) _)
    (mul_le_mul_left (hβ N' hN' t ht _ dist_nonneg) _)

/-- Metric scaling of `CD(K, N)` (`N < 0`). -/
theorem NegCurvatureDimension.scale {K N c : ℝ} (hc : 0 < c) (hN : N < 0)
    (h : M.NegCurvatureDimension K N) :
    (M.scale c hc).NegCurvatureDimension (c⁻¹ ^ 2 * K) N :=
  NegDistortedCurvatureDimension.scale hc hN h fun _ _ _ hs _ _ ↦ by
    rw [inv_pow]; exact (negDistortionTau_scale hc.ne' hs).ge

/-- Metric scaling of `CD*(K, N)` (`N < 0`). -/
theorem NegReducedCurvatureDimension.scale {K N c : ℝ} (hc : 0 < c) (hN : N < 0)
    (h : M.NegReducedCurvatureDimension K N) :
    (M.scale c hc).NegReducedCurvatureDimension (c⁻¹ ^ 2 * K) N :=
  NegDistortedCurvatureDimension.scale hc hN h fun _ _ _ hs _ _ ↦ by
    rw [inv_pow]; exact (distortionSigma_scale hs hc.ne').ge

end MetricMeasureSpace
end MetricScaling

section GeometryAndWitnesses
variable {X : Type*} [MetricSpace X]

/-- The set `Z_t(A₀, A₁)` of time-`t` points along geodesic segments from `A₀` to `A₁`. -/
def geodesicMidpoints (A₀ A₁ : Set X) (t : ℝ) : Set X :=
  {x | ∃ γ : ℝ → X,
    IsGeodesicSegment γ (γ 0) (γ 1) ∧ γ 0 ∈ A₀ ∧ γ 1 ∈ A₁ ∧ γ t = x}

/-- Membership characterization of `geodesicMidpoints`. -/
theorem mem_geodesicMidpoints {A₀ A₁ : Set X} {t : ℝ} {x : X} :
    x ∈ geodesicMidpoints A₀ A₁ t ↔
      ∃ γ : ℝ → X, IsGeodesicSegment γ (γ 0) (γ 1) ∧ γ 0 ∈ A₀ ∧ γ 1 ∈ A₁ ∧ γ t = x :=
  Iff.rfl

namespace MetricMeasureSpace
variable [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
  {M : MetricMeasureSpace X}

/-- **Brunn–Minkowski inequality under `CD*(K, N)` (`N < 0`)**. -/
theorem NegReducedCurvatureDimension.brunn_minkowski {K N t : ℝ} (hN : N < 0)
    (h : M.NegReducedCurvatureDimension K N) {A₀ A₁ : Set X}
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁)
    (hpos₀ : 0 < M.reference A₀) (hfin₀ : M.reference A₀ ≠ ∞)
    (hpos₁ : 0 < M.reference A₁) (hfin₁ : M.reference A₁ ≠ ∞)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    M.reference (toMeasurable M.reference (geodesicMidpoints A₀ A₁ t)) ^ N⁻¹ ≤
      (⨆ x ∈ A₀, ⨆ y ∈ A₁, distortionSigma K N (1 - t) (dist x y)) *
        M.reference A₀ ^ N⁻¹ +
      (⨆ x ∈ A₀, ⨆ y ∈ A₁, distortionSigma K N t (dist x y)) *
        M.reference A₁ ^ N⁻¹ := by
  set m := M.reference; set B := toMeasurable m (geodesicMidpoints A₀ A₁ t)
  set S₀ := ⨆ x ∈ A₀, ⨆ y ∈ A₁, distortionSigma K N (1 - t) (dist x y)
  set S₁ := ⨆ x ∈ A₀, ⨆ y ∈ A₁, distortionSigma K N t (dist x y)
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable m _
  have hp : 1 < 1 - N⁻¹ := lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 hN))
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero hpos₀.ne'
  have hstep (R : ℕ) (hR0 : 0 < m (A₀ ∩ ball x₀ R))
      (hR1 : 0 < m (A₁ ∩ ball x₀ R)) :
      m B ^ N⁻¹ ≤ S₀ * m (A₀ ∩ ball x₀ R) ^ N⁻¹ + S₁ * m (A₁ ∩ ball x₀ R) ^ N⁻¹ := by
    set E₀ := A₀ ∩ ball x₀ R; set E₁ := A₁ ∩ ball x₀ R
    have hE₀m : MeasurableSet E₀ := hA₀.inter measurableSet_ball
    have hE₁m : MeasurableSet E₁ := hA₁.inter measurableSet_ball
    have hEfin {A : Set X} : m (A ∩ ball x₀ R) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (M.finite_bounded _ isBounded_ball)).ne
    obtain ⟨μ₀, hμ₀, -, -⟩ := WassersteinSpace.exists_coe_eq_cond (p := 2) hE₀m
      (isBounded_ball.subset inter_subset_right) hR0.ne' hEfin
    obtain ⟨μ₁, hμ₁, -, -⟩ := WassersteinSpace.exists_coe_eq_cond (p := 2) hE₁m
      (isBounded_ball.subset inter_subset_right) hR1.ne' hEfin
    have hdens (E : Set X) (hEm : MeasurableSet E) :
        m[|E] = m.withDensity (E.indicator fun _ ↦ (m E)⁻¹) := by
      rw [withDensity_indicator hEm, withDensity_const, ProbabilityTheory.cond]
    have hhell (E : Set X) (hEm : MeasurableSet E) (hEp : 0 < m E) (hEf : m E ≠ ∞)
        (μ : WassersteinSpace 2 X) (hμ : ((μ : ProbabilityMeasure X) : Measure X) = m[|E]) :
        InformationTheory.hellingerIntegral (1 - N⁻¹)
          ((μ : ProbabilityMeasure X) : Measure X) m ≠ ⊤ := by
      rw [hμ, hdens E hEm, InformationTheory.hellingerIntegral_withDensity
          (measurable_const.indicator hEm).aemeasurable (zero_lt_one.trans hp),
        lintegral_congr (g := E.indicator fun _ ↦ (m E)⁻¹ ^ (1 - N⁻¹)) fun x ↦ by
          by_cases hx : x ∈ E <;> simp [hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)],
        lintegral_indicator_const hEm, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      nth_rw 2 [← ENNReal.rpow_one (m E)]
      rw [← ENNReal.rpow_add _ _ hEp.ne' hEf, show -(1 - N⁻¹) + 1 = N⁻¹ by ring]
      exact ENNReal.rpow_ne_top_of_nonneg' hEp hEf
    have h0_ne := hhell E₀ hE₀m hR0 hEfin μ₀ hμ₀
    have h1_ne := hhell E₁ hE₁m hR1 hEfin μ₁ hμ₁
    obtain ⟨q, hq, γ, hγ, hle⟩ := h.exists_isOptimalCoupling_isGeodesicSegment h0_ne h1_ne
    have hlow : m B ^ N⁻¹ ≤ InformationTheory.hellingerIntegral (1 - N⁻¹)
        ((γ t : ProbabilityMeasure X) : Measure X) m := by
      obtain ⟨η, -, hηgeo, hηmarg, -⟩ :=
        WassersteinSpace.exists_ae_mem_geodesicPaths_of_isGeodesicSegment
          (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hγ
      have hB_ae : ∀ᵐ x ∂((γ t : ProbabilityMeasure X) : Measure X), x ∈ B := by
        rw [← hηmarg ⟨t, ht⟩, Measure.timeMarginal_def]
        refine (ae_map_iff
          (ContinuousMap.measurable_eval (⟨t, ht⟩ : I)).aemeasurable hB_meas).2 ?_
        have hae (s : I) (E : Set X) (hEm : MeasurableSet E)
            (hgs : ((γ s : ProbabilityMeasure X) : Measure X) = m[|E]) : ∀ᵐ c ∂η, c s ∈ E :=
          (ae_map_iff (ContinuousMap.measurable_eval s).aemeasurable hEm).1 <| by
            rw [← Measure.timeMarginal_def, hηmarg s, hgs]; exact ae_cond_mem hEm
        filter_upwards [hηgeo, hae 0 E₀ hE₀m (by rw [Icc.coe_zero, hγ.source, hμ₀]),
          hae 1 E₁ hE₁m (by rw [Icc.coe_one, hγ.target, hμ₁])] with c hc hc0 hc1
        exact subset_toMeasurable m _ ⟨IccExtend zero_le_one c,
          by simpa [IccExtend_left, IccExtend_right] using
            mem_geodesicPaths_iff_isGeodesicSegment.1 hc,
          by simpa [IccExtend_left] using hc0.1,
          by simpa [IccExtend_right] using hc1.1, IccExtend_of_mem zero_le_one c ht⟩
      have hrev := InformationTheory.rpow_mul_rpow_le_hellingerIntegral
        (μ := ((γ t : ProbabilityMeasure X) : Measure X)) (ν := m.restrict B) hp
      rw [measure_univ, ENNReal.one_rpow, one_mul, Measure.restrict_apply_univ,
        show 1 - (1 - N⁻¹) = N⁻¹ by ring] at hrev
      refine hrev.trans ?_
      by_cases hac : ((γ t : ProbabilityMeasure X) : Measure X) ≪ m
      · have hacB : ((γ t : ProbabilityMeasure X) : Measure X) ≪ m.restrict B := by
          rw [← Measure.restrict_eq_self_of_ae_mem hB_ae]; exact hac.restrict B
        rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hp hacB,
          InformationTheory.hellingerIntegral_of_one_lt_of_ac hp hac]
        have hrnB : ((γ t : ProbabilityMeasure X) : Measure X).rnDeriv (m.restrict B)
            =ᵐ[m.restrict B] ((γ t : ProbabilityMeasure X) : Measure X).rnDeriv m :=
          ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
            (Measure.measurable_rnDeriv _ _) fun s hs _ ↦ by
              rw [Measure.setLIntegral_rnDeriv' hacB hs, Measure.restrict_restrict hs,
                Measure.setLIntegral_rnDeriv' hac (hs.inter hB_meas),
                ← Measure.restrict_apply' hB_meas, Measure.restrict_eq_self_of_ae_mem hB_ae]
        exact (lintegral_congr_ae (hrnB.mono fun _ hx ↦ by rw [hx])).le.trans
          (setLIntegral_le_lintegral B _)
      · rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hp hac]; exact le_top
    have : IsProbabilityMeasure q := hq.toIsCoupling.isProbabilityMeasure
    have hq_end (E : Set X) (hEm : MeasurableSet E) (μ : WassersteinSpace 2 X)
        (hμ : ((μ : ProbabilityMeasure X) : Measure X) = m[|E]) :
        ∀ᵐ x ∂((μ : ProbabilityMeasure X) : Measure X),
          x ∈ E ∧ ((μ : ProbabilityMeasure X) : Measure X).rnDeriv m x = (m E)⁻¹ := by
      rw [hμ]
      filter_upwards [ae_cond_mem hEm, cond_absolutelyContinuous.ae_le (hdens E hEm ▸
        Measure.rnDeriv_withDensity₀ m (measurable_const.indicator hEm).aemeasurable)] with
        x hx hrx
      exact ⟨hx, by rw [hrx, indicator_of_mem hx]⟩
    refine (hlow.trans (hle t ht N ⟨le_rfl, hN⟩ h0_ne h1_ne)).trans ?_
    rw [negDistortedRenyiEntropy_def]
    calc _ ≤ ∫⁻ _, (S₀ * m E₀ ^ N⁻¹ + S₁ * m E₁ ^ N⁻¹) ∂q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hq.fst_eq.symm ▸
              hq.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
                (hq_end E₀ hE₀m μ₀ hμ₀),
            hq.snd_eq.symm ▸ hq.toIsCoupling.measurePreserving_snd.quasiMeasurePreserving.ae
              (hq_end E₁ hE₁m μ₁ hμ₁)] with z ⟨hz0, hr0⟩ ⟨hz1, hr1⟩
          rw [hr0, hr1, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg,
            ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
          have hleS (s : ℝ) : distortionSigma K N s (dist z.1 z.2) ≤
              ⨆ x ∈ A₀, ⨆ y ∈ A₁, distortionSigma K N s (dist x y) :=
            le_iSup₂_of_le z.1 hz0.1 (le_iSup₂_of_le (f := fun y _ ↦
              distortionSigma K N s (dist z.1 y)) z.2 hz1.1 le_rfl)
          exact add_le_add (mul_le_mul_left (hleS (1 - t)) _) (mul_le_mul_left (hleS t) _)
      _ = S₀ * m E₀ ^ N⁻¹ + S₁ * m E₁ ^ N⁻¹ := by simp
  have hlim (A : Set X) : Tendsto (fun R : ℕ ↦ m (A ∩ ball x₀ R)) atTop (𝓝 (m A)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := m) (s := fun R : ℕ ↦ A ∩ ball x₀ R)
      (fun _ _ hij ↦ inter_subset_inter_right A (ball_subset_ball (Nat.cast_le.2 hij)))
    rwa [show ⋃ R : ℕ, (A ∩ ball x₀ R) = A by
      rw [← inter_iUnion]; exact inter_eq_left.2 fun x _ ↦ mem_iUnion.2
        ((exists_nat_gt (dist x x₀)).imp fun _ hR ↦ mem_ball.2 hR)] at ht
  by_cases hS0 : S₀ = ⊤
  · rw [hS0, ENNReal.top_mul (ENNReal.rpow_pos hpos₀ hfin₀).ne', top_add]; exact le_top
  · by_cases hS1 : S₁ = ⊤
    · rw [hS1, ENNReal.top_mul (ENNReal.rpow_pos hpos₁ hfin₁).ne', add_top]; exact le_top
    · refine ge_of_tendsto ((ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const
          (y := N⁻¹).tendsto (m A₀)).comp (hlim A₀)) (Or.inr hS0)).add
        (ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const
          (y := N⁻¹).tendsto (m A₁)).comp (hlim A₁)) (Or.inr hS1))) ?_
      filter_upwards [(hlim A₀).eventually (Ioi_mem_nhds hpos₀),
        (hlim A₁).eventually (Ioi_mem_nhds hpos₁)] with R hR0 hR1
      exact hstep R hR0 hR1

/-- **Impossibility on finite nontrivial spaces under `CD*(K, N)` (`N < 0`)**. -/
theorem not_negReducedCurvatureDimension_of_finite_nontrivial [Nontrivial X]
    (hfin : M.support.Finite) {K N : ℝ} (hN : N < 0) :
    ¬ M.NegReducedCurvatureDimension K N := by
  classical
  intro h; have : Finite X := finite_univ_iff.1 (h.support_eq_univ ▸ hfin)
  let : Fintype X := Fintype.ofFinite X; have : DiscreteTopology X := inferInstance
  have hpos (x : X) : 0 < M.reference {x} := (M.mem_support_iff x).1
    (h.support_eq_univ ▸ mem_univ x) {x} ((isOpen_discrete _).mem_nhds rfl)
  have hlt (x : X) : M.reference {x} < ∞ := M.finite_bounded {x} Bornology.isBounded_singleton
  let P : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
  have hPne : P.Nonempty := let ⟨a, b, hab⟩ := exists_pair_ne X
    ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩⟩
  obtain ⟨⟨x₀, x₁⟩, hmem, hmin⟩ :=
    P.exists_min_image (fun p : X × X ↦ dist p.1 p.2) hPne
  have hd : 0 < dist x₀ x₁ := dist_pos.2 (Finset.mem_filter.1 hmem).2
  let mkDirac (x : X) : WassersteinSpace 2 X := WassersteinSpace.mk (diracProba x)
    ((hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x _).2
      (by rw [show (diracProba x : Measure X) = Measure.dirac x from rfl,
        wassersteinEDist_self]; exact ENNReal.zero_ne_top))
  have hcoeDirac (x : X) : ((mkDirac x : ProbabilityMeasure X) : Measure X) = Measure.dirac x :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  have hhell_dirac (x : X) : InformationTheory.hellingerIntegral (1 - N⁻¹)
      ((mkDirac x : ProbabilityMeasure X) : Measure X) M.reference ≠ ⊤ := by
    have hp : 1 < 1 - N⁻¹ := lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 hN))
    have hac : (Measure.dirac x : Measure X) ≪ M.reference :=
      Measure.AbsolutelyContinuous.mk fun s hs hm0 ↦ by
        rw [Measure.dirac_apply' x hs]; by_cases hx : x ∈ s
        · exact absurd (le_antisymm ((measure_mono (singleton_subset_iff.2 hx)).trans_eq hm0)
            zero_le) (hpos x).ne'
        · simp [hx]
    rw [hcoeDirac x, InformationTheory.hellingerIntegral_of_one_lt_of_ac hp hac,
      lintegral_fintype]
    refine (ENNReal.sum_lt_top.2 fun y _ ↦ ENNReal.mul_lt_top ?_ (hlt y)).ne
    rw [Measure.rnDeriv_eq_measure_singleton_div (hpos y).ne' (hlt y).ne]
    exact ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le
      (ENNReal.div_ne_top (measure_ne_top _ _) (hpos y).ne')
  obtain ⟨-, -, γ, hγ, -⟩ := h.exists_isOptimalCoupling_isGeodesicSegment
    (hhell_dirac x₀) (hhell_dirac x₁)
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist01 : dist (mkDirac x₀) (mkDirac x₁) = dist x₀ x₁ := by
    rw [WassersteinSpace.dist_def, hcoeDirac, hcoeDirac,
      wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  obtain ⟨z, -, hz⟩ := exists_notMem_dist_sq_add_dist_sq_le_of_wassersteinEDist_le
    measurable_edist ((γ (1 / 2) : ProbabilityMeasure X) : Measure X) measure_empty
    (by positivity)
    (show wassersteinEDist 2 (Measure.dirac x₀) _ ≤ ENNReal.ofReal (dist x₀ x₁ / 2) by
      rw [← hcoeDirac x₀, ← WassersteinSpace.edist_def, edist_dist, hγ.dist_source_apply ht,
        hdist01]; ring_nf; rfl)
    (show wassersteinEDist 2 (Measure.dirac x₁) _ ≤ ENNReal.ofReal (dist x₀ x₁ / 2) by
      rw [← hcoeDirac x₁, ← WassersteinSpace.edist_def, edist_dist, dist_comm,
        hγ.dist_apply_target ht, hdist01]; ring_nf; rfl)
  by_cases hz0 : z = x₀
  · subst hz0; simp at hz; nlinarith
  · by_cases hz1 : z = x₁
    · subst hz1; simp at hz; nlinarith
    · have := hmin (x₀, z) (Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hz0⟩)
      have := hmin (z, x₁) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz1⟩); nlinarith

/-- **Impossibility on finite nontrivial spaces under `CD(K, N)` (`N < 0`)**. -/
theorem not_negCurvatureDimension_of_finite_nontrivial [Nontrivial X]
    (hfin : M.support.Finite) {K N : ℝ} (hN : N < 0) : ¬ M.NegCurvatureDimension K N :=
  fun h ↦ not_negReducedCurvatureDimension_of_finite_nontrivial hfin hN
    h.to_negReducedCurvatureDimension

/-- **Non-vacuity witness**: the one-point Dirac space satisfies `CD(K, N)` for all `K, N`. -/
theorem negCurvatureDimension_dirac_unit (K N : ℝ) :
    (MetricMeasureSpace.ofFinite
      (Measure.dirac () : Measure Unit)).NegCurvatureDimension K N := by
  have hsupp :
      (MetricMeasureSpace.ofFinite (Measure.dirac () : Measure Unit)).support = univ := by
    rw [eq_univ_iff_forall]; intro ⟨⟩; rw [MetricMeasureSpace.mem_support_iff]; intro U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.1 hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [MetricMeasureSpace.reference_ofFinite, Measure.dirac_apply' () hVopen.measurableSet,
      indicator_of_mem hxV]; exact zero_lt_one
  refine ⟨hsupp, fun μ₀ μ₁ _ _ ↦ ?_⟩
  have hEqUnit (μ : WassersteinSpace 2 Unit) :
      ((μ : ProbabilityMeasure Unit) : Measure Unit) = Measure.dirac () := by
    ext s hs; rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨⟩, hx⟩; · simp
    have hs_univ : s = univ := eq_univ_iff_forall.2 fun ⟨⟩ ↦ hx
    rw [hs_univ, measure_univ, Measure.dirac_apply' () MeasurableSet.univ, indicator_univ,
      Pi.one_apply]
  have hopt : IsOptimalCoupling (fun z : Unit × Unit ↦ edist z.1 z.2 ^ (2 : ℝ))
      (Measure.dirac ((), ())) ((μ₀ : ProbabilityMeasure Unit) : Measure Unit)
      ((μ₁ : ProbabilityMeasure Unit) : Measure Unit) := by
    rw [hEqUnit μ₀, hEqUnit μ₁]
    exact IsCoupling.isOptimalCoupling_dirac_left ⟨by simp [Measure.fst], by simp [Measure.snd]⟩
  have h01 : μ₀ = μ₁ := WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <|
    (hEqUnit μ₀).trans (hEqUnit μ₁).symm
  refine ⟨Measure.dirac ((), ()), hopt, fun _ ↦ μ₀,
    ⟨rfl, h01, fun _ _ _ _ ↦ by rw [h01]; simp⟩, fun t ht N' hN' _ _ ↦ ?_⟩
  have hα : 0 ≤ 1 - N'⁻¹ := by linarith [inv_neg''.2 hN'.2]
  have hrn : (Measure.dirac () : Measure Unit).rnDeriv (Measure.dirac ()) () = 1 := by
    have h := Measure.rnDeriv_self (Measure.dirac () : Measure Unit)
    rw [ae_dirac_eq] at h; exact h
  rw [MetricMeasureSpace.reference_ofFinite, hEqUnit μ₀,
    InformationTheory.hellingerIntegral_self (Measure.dirac () : Measure Unit) hα,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    negDistortedRenyiEntropy_def, lintegral_dirac' _ (by fun_prop),
    show (Measure.dirac ((), ()) : Measure (Unit × Unit)).fst = .dirac () by simp [Measure.fst],
    show (Measure.dirac ((), ()) : Measure (Unit × Unit)).snd = .dirac () by simp [Measure.snd],
    hrn, ENNReal.one_rpow, mul_one, mul_one, dist_self,
    negDistortionTau_zero_right hN'.2 ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩,
    negDistortionTau_zero_right hN'.2 ht, ← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1,
    sub_add_cancel, ENNReal.ofReal_one]

private lemma ae_quantile_deriv_mul_rnDeriv (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      HasDerivAt μ.quantile (deriv μ.quantile u) u ∧ 0 < deriv μ.quantile u ∧
      ENNReal.ofReal (deriv μ.quantile u) * μ.rnDeriv volume (μ.quantile u) = 1 := by
  have : NullSingletonClass μ := ⟨fun _ ↦ hμ Real.volume_singleton⟩
  let r (x : ℝ) : ℝ := (μ.rnDeriv volume x).toReal
  have hμ_eq : μ = volume.withDensity fun x ↦ ENNReal.ofReal (r x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμ]
    exact withDensity_congr_ae <| (Measure.rnDeriv_lt_top μ volume).mono fun _ hx ↦
      (ENNReal.ofReal_toReal hx.ne).symm
  have hmp := Measure.measurePreserving_quantile μ
  filter_upwards [(Measure.monotoneOn_quantile μ).ae_differentiableWithinAt measurableSet_Ioo,
    hmp.quasiMeasurePreserving.ae <| hμ.ae_le <|
      Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ_eq
        (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
    hmp.quasiMeasurePreserving.ae ((Measure.rnDeriv_pos hμ).mono fun _ h ↦ h.ne'),
    hmp.quasiMeasurePreserving.ae (hμ.ae_le (Measure.rnDeriv_lt_top μ volume)),
    ae_restrict_mem measurableSet_Ioo] with u hu_diff hcdf_u hpos_u htop_u hu_mem
  have hq_has := (hu_diff.differentiableAt (Ioo_mem_nhds hu_mem.1 hu_mem.2)).hasDerivAt
  have hprod : r (μ.quantile u) * deriv μ.quantile u = 1 := (hcdf_u.comp u hq_has).unique
    ((hasDerivAt_id u).congr_of_eventuallyEq <| Filter.eventually_of_mem
      (Ioo_mem_nhds hu_mem.1 hu_mem.2) fun _ hs ↦ Measure.cdf_quantile_of_noAtoms μ hs.1 hs.2)
  have hq'_pos : 0 < deriv μ.quantile u := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_pos hpos_u htop_u.ne).le hle]
  refine ⟨hq_has, hq'_pos, ?_⟩
  rw [← ENNReal.ofReal_toReal htop_u.ne, ← ENNReal.ofReal_mul hq'_pos.le, mul_comm, hprod,
    ENNReal.ofReal_one]

private lemma ac_and_jacobian_interp (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (hμ₀ : μ₀ ≪ volume) (hμ₁ : μ₁ ≪ volume)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    let Q_t : ℝ → ℝ := fun u ↦ (1 - t) * μ₀.quantile u + t * μ₁.quantile u
    let μ_t : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).map Q_t
    μ_t ≪ volume ∧ ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      ENNReal.ofReal ((1 - t) * deriv μ₀.quantile u + t * deriv μ₁.quantile u) *
        μ_t.rnDeriv volume (Q_t u) = 1 := by
  intro Q_t μ_t
  have : NullSingletonClass μ₀ := ⟨fun _ ↦ hμ₀ Real.volume_singleton⟩
  have : NullSingletonClass μ₁ := ⟨fun _ ↦ hμ₁ Real.volume_singleton⟩
  have hQt_strict : StrictMonoOn Q_t (Ioo 0 1) := fun a ha b hb hab ↦ by
    have := Measure.strictMonoOn_quantile_of_noAtoms μ₀ ha hb hab
    have := Measure.strictMonoOn_quantile_of_noAtoms μ₁ ha hb hab; dsimp [Q_t]; nlinarith
  have hQt_meas : Measurable Q_t := (measurable_const.mul (Measure.measurable_quantile μ₀)).add
    (measurable_const.mul (Measure.measurable_quantile μ₁))
  obtain ⟨Nset, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null <| ae_iff.1 <| show
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
        HasDerivAt μ₀.quantile (deriv μ₀.quantile u) u ∧ 0 < deriv μ₀.quantile u ∧
        HasDerivAt μ₁.quantile (deriv μ₁.quantile u) u ∧ 0 < deriv μ₁.quantile u from by
    filter_upwards [ae_quantile_deriv_mul_rnDeriv μ₀ hμ₀,
      ae_quantile_deriv_mul_rnDeriv μ₁ hμ₁] with u h₀ h₁; exact ⟨h₀.1, h₀.2.1, h₁.1, h₁.2.1⟩
  set S : Set ℝ := Ioo (0 : ℝ) 1 \ Nset
  have hSm : MeasurableSet S := measurableSet_Ioo.diff hNmeas
  have hS_full : volume.restrict S = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ∈ S from
      by filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_iff.2 (by simpa using hNzero :
          (volume.restrict (Ioo (0 : ℝ) 1)) {u | ¬ u ∉ Nset} = 0)] with u hu hnu
         exact ⟨hu, hnu⟩), Measure.restrict_restrict hSm, inter_eq_left.2 sdiff_subset]
  let J_real (u : ℝ) : ℝ := (1 - t) * deriv μ₀.quantile u + t * deriv μ₁.quantile u
  let J (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (J_real u)
  have hJm : Measurable J := ENNReal.measurable_ofReal.comp <|
    (measurable_const.mul (measurable_deriv μ₀.quantile)).add
      (measurable_const.mul (measurable_deriv μ₁.quantile))
  have hS_deriv : ∀ u ∈ S, HasDerivAt Q_t (J_real u) u ∧ 0 < J_real u := fun u hu ↦ by
    have hnot : u ∉ {u | ¬ (HasDerivAt μ₀.quantile (deriv μ₀.quantile u) u ∧
        0 < deriv μ₀.quantile u ∧ HasDerivAt μ₁.quantile (deriv μ₁.quantile u) u ∧
        0 < deriv μ₁.quantile u)} := fun h ↦ hu.2 (hNsub h)
    simp only [mem_ofPred_eq, not_not] at hnot
    exact ⟨(hnot.1.const_mul (1 - t)).add (hnot.2.2.1.const_mul t),
      by nlinarith [hnot.2.1, hnot.2.2.2]⟩
  have hcov : ∀ s, MeasurableSet s → s ⊆ S → ∀ g : ℝ → ℝ≥0∞,
      volume.withDensity g (Q_t '' s) = ∫⁻ u in s, J u * g (Q_t u) ∂volume := fun s hs hsS g ↦ by
    rw [withDensity_apply' _ (Q_t '' s), lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun u hu ↦ (hS_deriv u (hsS hu)).1.hasDerivWithinAt)
      ((hQt_strict.injOn.mono sdiff_subset).mono hsS) g]
    exact setLIntegral_congr_fun hs fun u hu ↦ by rw [abs_of_pos (hS_deriv u (hsS hu)).2]
  have hμt_eq : μ_t = (volume.restrict S).map Q_t := by dsimp [μ_t]; rw [hS_full]
  have hac : μ_t ≪ volume := hμt_eq ▸ map_restrict_absolutelyContinuous_of_withDensity_image_eq
    volume hQt_meas hSm hJm (fun u hu ↦ (ENNReal.ofReal_pos.2 (hS_deriv u hu).2).ne') hcov
    Measure.AbsolutelyContinuous.rfl
  refine ⟨hac, ?_⟩
  have hres := restrict_eq_withDensity_indicator_rnDeriv_map_restrict volume hQt_meas hSm
    (hQt_strict.injOn.mono sdiff_subset)
    (fun s hs hsS ↦ hs.image_of_monotoneOn (hQt_strict.monotoneOn.mono (hsS.trans sdiff_subset)))
    hcov (μ := volume) (hμt_eq ▸ hac)
  rw [← hμt_eq] at hres
  rw [← hS_full]
  filter_upwards [ae_restrict_of_ae (show S.indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume]
      S.indicator (fun u ↦ J u * μ_t.rnDeriv volume (Q_t u)) from by
    filter_upwards [Measure.rnDeriv_restrict_self volume hSm, hres ▸ Measure.rnDeriv_withDensity
      volume ((hJm.mul ((Measure.measurable_rnDeriv μ_t volume).comp hQt_meas)).indicator hSm)] with
      u h1 h2; exact h1.symm.trans h2), ae_restrict_mem hSm] with u hu huS
  simpa only [indicator_of_mem huS] using hu.symm

/-- **Nontrivial non-vacuity witness**: the real line `(ℝ, |·|, volume)` satisfies `CD(0, N)` for
every `N : ℝ` (and in particular every `N < 0`). -/
theorem negCurvatureDimension_volume_real (N : ℝ) :
    (⟨volume, fun _ hs ↦ hs.measure_lt_top⟩ : MetricMeasureSpace ℝ).NegCurvatureDimension 0 N := by
  refine ⟨by rw [MetricMeasureSpace.support_def]; exact Measure.support_eq_univ, fun μ₀ μ₁ _ _ ↦ ?_⟩
  set m₀ : Measure ℝ := ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ)
  set m₁ : Measure ℝ := ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  set q : Measure (ℝ × ℝ) := m₀.quantileCoupling m₁
  obtain ⟨γ, hγ_geod, hγ_bar⟩ := exists_isGeodesicSegment_quantileBarycenter μ₀ μ₁
  refine ⟨q, Measure.isOptimalCoupling_quantileCoupling m₀ m₁ (by norm_num), γ, hγ_geod,
    fun t ht N' hN' h0' h1' ↦ ?_⟩
  have hN'_neg : N' < 0 := hN'.2
  have hp : 1 < 1 - N'⁻¹ := lt_add_of_pos_right 1 (neg_pos.2 (inv_neg''.2 hN'_neg))
  have hm₀ : m₀ ≪ volume :=
    by_contra fun hnot ↦ h0' (InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hp hnot)
  have hm₁ : m₁ ≪ volume :=
    by_contra fun hnot ↦ h1' (InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hp hnot)
  have hhell_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
      InformationTheory.hellingerIntegral (1 - N'⁻¹) μ volume =
        ∫⁻ x, μ.rnDeriv volume x ^ (-N'⁻¹) ∂μ := by
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hp hμ,
      ← MeasureTheory.lintegral_rnDeriv_mul hμ
        ((Measure.measurable_rnDeriv μ volume).pow_const _).aemeasurable]
    refine lintegral_congr_ae <| (Measure.rnDeriv_lt_top μ volume).mono fun x hx ↦ ?_
    dsimp only; rcases eq_or_ne (μ.rnDeriv volume x) 0 with h0 | hpos
    · simp [h0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
    · rw [show (1 : ℝ) - N'⁻¹ = 1 + (-N'⁻¹) by ring,
        ENNReal.rpow_add 1 (-N'⁻¹) hpos hx.ne, ENNReal.rpow_one]
  have hq_coup : IsCoupling q m₀ m₁ := m₀.isCoupling_quantileCoupling m₁
  rw [show negDistortedRenyiEntropy (negDistortionTau 0 N') N' volume q t =
      ∫⁻ z, (ENNReal.ofReal (1 - t) * m₀.rnDeriv volume z.1 ^ (-N'⁻¹) +
        ENNReal.ofReal t * m₁.rnDeriv volume z.2 ^ (-N'⁻¹)) ∂q from by
      rw [negDistortedRenyiEntropy_def, hq_coup.fst_eq, hq_coup.snd_eq]
      exact lintegral_congr fun z ↦ by
        rw [negDistortionTau_zero_left hN'_neg ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩,
          negDistortionTau_zero_left hN'_neg ht]]
  rcases ht.1.eq_or_lt with rfl | ht₀
  · rw [show ((γ 0 : ProbabilityMeasure ℝ) : Measure ℝ) = m₀ by rw [hγ_geod.source],
      hhell_eq hm₀, ← (MeasurePreserving.mk measurable_fst hq_coup.fst_eq).lintegral_comp
        ((Measure.measurable_rnDeriv m₀ volume).pow_const _)]
    exact lintegral_mono fun z ↦ by simp
  rcases ht.2.eq_or_lt with rfl | ht₁
  · rw [show ((γ 1 : ProbabilityMeasure ℝ) : Measure ℝ) = m₁ by rw [hγ_geod.target],
      hhell_eq hm₁, ← (MeasurePreserving.mk measurable_snd hq_coup.snd_eq).lintegral_comp
        ((Measure.measurable_rnDeriv m₁ volume).pow_const _)]
    exact lintegral_mono fun z ↦ by simp
  let Q_t (u : ℝ) : ℝ := (1 - t) * m₀.quantile u + t * m₁.quantile u
  have hγt_eq : ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map Q_t := by
    rw [hγ_bar t ht, quantileBarycenter_def]; congr 1; funext u; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.coe_toNNReal _ (sub_nonneg.2 ht.2),
      Real.coe_toNNReal _ ht.1, Q_t, m₀, m₁]
  set μ_t : Measure ℝ := ((γ t : ProbabilityMeasure ℝ) : Measure ℝ)
  obtain ⟨hμt_vol, hJac_t⟩ := ac_and_jacobian_interp m₀ m₁ hm₀ hm₁ ht₀ ht₁
  rw [← hγt_eq] at hμt_vol hJac_t
  rw [hhell_eq hμt_vol, ← (MeasurePreserving.mk ((measurable_const.mul
      (Measure.measurable_quantile m₀)).add (measurable_const.mul
      (Measure.measurable_quantile m₁))) hγt_eq.symm).lintegral_comp
      ((Measure.measurable_rnDeriv μ_t volume).pow_const _),
    show q = (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ (m₀.quantile u, m₁.quantile u)) from
      Measure.quantileCoupling_def m₀ m₁,
    lintegral_map (by fun_prop)
      ((Measure.measurable_quantile m₀).prodMk (Measure.measurable_quantile m₁))]
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ N'⁻¹) :=
    MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
      (fun x (hx : 0 < x) ↦
        (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).continuousAt.continuousWithinAt)
      (fun x hx ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (by rwa [interior_Ioi] at hx : 0 < x).ne')).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ioi]; intro x (hx : 0 < x) y (hy : 0 < y) hxy
          rw [(Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv,
            (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv]
          exact mul_le_mul_of_nonpos_left
            (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [inv_neg''.2 hN'_neg]))
            (inv_neg''.2 hN'_neg).le)
  have hrpow_of_mul {a : ℝ} {b : ℝ≥0∞} (ha : 0 < a) (hab : ENNReal.ofReal a * b = 1) :
      b ^ (-N'⁻¹) = ENNReal.ofReal (a ^ N'⁻¹) := by
    have hb : b = (ENNReal.ofReal a)⁻¹ := by
      have h := congrArg ((ENNReal.ofReal a)⁻¹ * ·) hab
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top,
        one_mul, mul_one] at h
    rw [hb, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, neg_neg,
      ENNReal.ofReal_rpow_of_pos ha]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_quantile_deriv_mul_rnDeriv m₀ hm₀,
    ae_quantile_deriv_mul_rnDeriv m₁ hm₁, hJac_t] with u ⟨_, hq0, hJ0⟩ ⟨_, hq1, hJ1⟩ hJt
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [hrpow_of_mul (by nlinarith : 0 < (1 - t) * deriv m₀.quantile u + t * deriv m₁.quantile u) hJt,
    hrpow_of_mul hq0 hJ0, hrpow_of_mul hq1 hJ1, ← ENNReal.ofReal_mul (sub_nonneg.2 ht.2),
    ← ENNReal.ofReal_mul ht.1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hconv.2 hq0 hq1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))

end MetricMeasureSpace
end GeometryAndWitnesses
end TauCeti
