/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.Bayesian.TiltedChannel

import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar AWGN Mutual Information, MMSE, and the I–MMSE Theorem

This module develops the scalar additive white Gaussian noise (AWGN) channel
$Y = \sqrt{r}\,X + Z$ ($X \sim P_0$ independent of $Z \sim \mathcal{N}(0, 1)$, signal-to-noise
ratio $r \ge 0$) on top of the Gaussian-tilted channel API in
`PaperLib.Statistics.Bayesian.TiltedChannel` and
`PaperLib.Statistics.Bayesian.TweedieFreeEnergy`. It defines the scalar AWGN mutual information
$I_{P_0}(r) = \frac{1}{2} r \int x^2\,\mathrm{d}P_0(x) - \Psi_{P_0}(r)$ and minimum mean-square
error $\mathrm{mmse}_{P_0}(r) = \int x^2\,\mathrm{d}P_0(x) - \Lambda_{P_0}(r)$, establishes their
zero-SNR boundary values and global bounds, proves the exact Guo–Shamai–Verdú I–MMSE derivative
identity $I_{P_0}'(r) = \frac{1}{2}\,\mathrm{mmse}_{P_0}(r)$ for all $r > 0$, derives
monotonicity, nonnegativity, right-continuity at $r = 0$, and Lipschitz continuity for boundedly
supported priors, evaluates exact centered Gaussian closed forms, and proves the posterior MSE
representation $\mathrm{mmse}_{P_0}(r) = \mathbb{E}[(X - \mathbb{E}[X \mid \sqrt{r}\,X + Z])^2]$.

## Main definitions

- `ProbabilityTheory.scalarAWGNMutualInfo`: scalar AWGN mutual information
  $I_{P_0}(r) = \frac{1}{2} r \int x^2\,\mathrm{d}P_0(x) - \Psi_{P_0}(r)$.
- `ProbabilityTheory.scalarAWGNMMSE`: scalar AWGN minimum mean-square error
  $\mathrm{mmse}_{P_0}(r) = \int x^2\,\mathrm{d}P_0(x) - \Lambda_{P_0}(r)$.

## Main results

- `ProbabilityTheory.scalarAWGNMutualInfo_zero`, `ProbabilityTheory.scalarAWGNMMSE_zero`,
  `ProbabilityTheory.scalarAWGNMMSE_zero_eq_variance`,
  `ProbabilityTheory.scalarAWGNMMSE_nonneg`,
  `ProbabilityTheory.scalarAWGNMMSE_le_secondMoment`,
  `ProbabilityTheory.scalarAWGNMutualInfo_le_half_mul_secondMoment`: zero-SNR boundary values,
  variance identity, and second-moment bounds.
- `ProbabilityTheory.hasDerivAt_scalarAWGNMutualInfo`,
  `ProbabilityTheory.deriv_scalarAWGNMutualInfo`: exact Guo–Shamai–Verdú I–MMSE derivative
  identity on $(0, \infty)$.
- `ProbabilityTheory.monotoneOn_scalarAWGNMutualInfo_Ioi`,
  `ProbabilityTheory.abs_scalarAWGNMutualInfo_sub_le_Ioi`,
  `ProbabilityTheory.tendsto_scalarPotentialPsi_zero_right_of_bdd`,
  `ProbabilityTheory.continuousOn_scalarAWGNMutualInfo_Ici_of_bdd`,
  `ProbabilityTheory.monotoneOn_scalarAWGNMutualInfo_Ici_of_bdd`,
  `ProbabilityTheory.scalarAWGNMutualInfo_nonneg_of_bdd`,
  `ProbabilityTheory.abs_scalarAWGNMutualInfo_sub_le_of_bdd`,
  `ProbabilityTheory.lipschitzOnWith_scalarAWGNMutualInfo_Ici_of_bdd`: monotonicity, continuity
  at zero SNR, nonnegativity, and Lipschitz bounds.
- `ProbabilityTheory.scalarAWGNMutualInfo_gaussianReal`,
  `ProbabilityTheory.scalarAWGNMMSE_gaussianReal`: centered Gaussian closed forms.
- `ProbabilityTheory.scalarAWGNMMSE_eq_integral_sq_sub_posteriorMean`: exact posterior mean-square
  error characterization of `ProbabilityTheory.scalarAWGNMMSE`.

## References

- D. Guo, S. Shamai, and S. Verdú, "Mutual Information and Minimum Mean-Square Error in Gaussian
  Channels", *IEEE Trans. Inform. Theory* **51** (2005), no. 4, 1261–1282,
  `doi:10.1109/tit.2005.844072`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., John Wiley & Sons,
  2006, `ISBN 978-0-471-24195-9`.
- H. Nishimori, *Statistical Physics of Spin Glasses and Information Processing: An Introduction*,
  Oxford University Press, 2001, `ISBN 978-0-19-850941-7`.
-/

public section

open MeasureTheory Filter
open scoped NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Definitions, boundary values, and global bounds -/

section DefsAndBounds

/-- Mutual information $I_{P_0}(r) = \frac{1}{2} r \int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x) -
\Psi_{P_0}(r)$ of the scalar AWGN channel $Y = \sqrt{r}\,X + Z$ with prior $P_0$ and
signal-to-noise ratio $r \in \mathbb{R}$. -/
@[expose] noncomputable def scalarAWGNMutualInfo (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * r * (∫ x, x ^ 2 ∂P₀) - scalarPotentialPsi P₀ r

/-- Unfolding equation for `ProbabilityTheory.scalarAWGNMutualInfo`. -/
lemma scalarAWGNMutualInfo_def (P₀ : Measure ℝ) (r : ℝ) :
    scalarAWGNMutualInfo P₀ r =
      (1 / 2 : ℝ) * r * (∫ x, x ^ 2 ∂P₀) - scalarPotentialPsi P₀ r := rfl

/-- Minimum mean-square error
$\mathrm{mmse}_{P_0}(r) = \int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x) - \Lambda_{P_0}(r)$ of the
scalar AWGN channel $Y = \sqrt{r}\,X + Z$ with prior $P_0$ and signal-to-noise ratio
$r \in \mathbb{R}$. -/
@[expose] noncomputable def scalarAWGNMMSE (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  (∫ x, x ^ 2 ∂P₀) - scalarOverlapLambda P₀ r

/-- Unfolding equation for `ProbabilityTheory.scalarAWGNMMSE`. -/
lemma scalarAWGNMMSE_def (P₀ : Measure ℝ) (r : ℝ) :
    scalarAWGNMMSE P₀ r = (∫ x, x ^ 2 ∂P₀) - scalarOverlapLambda P₀ r := rfl

/-- The scalar AWGN mutual information vanishes under the zero measure. -/
@[simp, grind =] lemma scalarAWGNMutualInfo_zero_measure (r : ℝ) :
    scalarAWGNMutualInfo (0 : Measure ℝ) r = 0 := by
  simp [scalarAWGNMutualInfo_def]

/-- The scalar AWGN MMSE vanishes under the zero measure. -/
@[simp, grind =] lemma scalarAWGNMMSE_zero_measure (r : ℝ) :
    scalarAWGNMMSE (0 : Measure ℝ) r = 0 := by
  simp [scalarAWGNMMSE_def]

/-- At zero signal-to-noise ratio $r = 0$, the scalar AWGN mutual information vanishes for every
probability measure $P_0$ on $\mathbb{R}$. -/
@[simp, grind =] theorem scalarAWGNMutualInfo_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    scalarAWGNMutualInfo P₀ 0 = 0 := by
  simp [scalarAWGNMutualInfo_def]

/-- At zero signal-to-noise ratio $r = 0$, the scalar AWGN MMSE equals the difference between the
second moment and the squared first moment of $P_0$. -/
@[simp, grind =] theorem scalarAWGNMMSE_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    scalarAWGNMMSE P₀ 0 = (∫ x, x ^ 2 ∂P₀) - (∫ x, x ∂P₀) ^ 2 := by
  simp [scalarAWGNMMSE_def]

/-- Under finite second moment (`MemLp id 2 P₀`), the zero-SNR scalar AWGN MMSE equals the prior
variance $\mathrm{Var}_{P_0}(\mathrm{id})$. -/
theorem scalarAWGNMMSE_zero_eq_variance (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) : scalarAWGNMMSE P₀ 0 = Var[id; P₀] := by
  rw [scalarAWGNMMSE_zero, variance_eq_sub hX]
  rfl

/-- For any probability measure $P_0$ with finite second moment (`MemLp id 2 P₀`) and any
$r \ge 0$, the scalar AWGN MMSE is nonnegative. -/
theorem scalarAWGNMMSE_nonneg (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (hX : MemLp id 2 P₀)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ scalarAWGNMMSE P₀ r := by
  rw [scalarAWGNMMSE_def]
  exact sub_nonneg.mpr (scalarOverlapLambda_le_integral_sq P₀ hX hr)

/-- For every Borel measure $P_0$ on $\mathbb{R}$ and every $r \in \mathbb{R}$, the scalar AWGN
MMSE is bounded above by the prior second moment $\int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x)$. -/
theorem scalarAWGNMMSE_le_secondMoment (P₀ : Measure ℝ) (r : ℝ) :
    scalarAWGNMMSE P₀ r ≤ ∫ x, x ^ 2 ∂P₀ := by
  rw [scalarAWGNMMSE_def]
  linarith [scalarOverlapLambda_nonneg P₀ r]

/-- For every probability measure $P_0$ on $\mathbb{R}$ and every $r \ge 0$, the scalar AWGN
mutual information satisfies
$I_{P_0}(r) \le \frac{1}{2} r \int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x)$. -/
theorem scalarAWGNMutualInfo_le_half_mul_secondMoment (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 0 ≤ r) : scalarAWGNMutualInfo P₀ r ≤ (1 / 2 : ℝ) * r * ∫ x, x ^ 2 ∂P₀ := by
  rw [scalarAWGNMutualInfo_def]
  linarith [scalarPotentialPsi_nonneg P₀ hr]

end DefsAndBounds

/-! ### 2. Exact I–MMSE theorem (Guo–Shamai–Verdú) -/

section IMMSE

/-- **Guo–Shamai–Verdú I–MMSE theorem**: for any probability measure $P_0$ on $\mathbb{R}$ with
finite second moment (`MemLp id 2 P₀`) and any signal-to-noise ratio $r > 0$,
$I_{P_0}'(r) = \frac{1}{2}\,\mathrm{mmse}_{P_0}(r)$. -/
theorem hasDerivAt_scalarAWGNMutualInfo (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scalarAWGNMutualInfo P₀) ((1 / 2 : ℝ) * scalarAWGNMMSE P₀ r) r := by
  have h_lin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (∫ x, x ^ 2 ∂P₀))
      ((1 / 2 : ℝ) * (∫ x, x ^ 2 ∂P₀)) r := by
    have h1 := ((hasDerivAt_id r).const_mul (1 / 2 : ℝ)).mul_const (∫ x, x ^ 2 ∂P₀)
    simpa [mul_one] using h1
  have h_psi := hasDerivAt_scalarPotentialPsi P₀ hX hr
  have h_eq : scalarAWGNMutualInfo P₀ =
      fun s : ℝ ↦ (1 / 2 : ℝ) * s * (∫ x, x ^ 2 ∂P₀) - scalarPotentialPsi P₀ s :=
    funext fun s ↦ scalarAWGNMutualInfo_def P₀ s
  rw [h_eq]
  exact (h_lin.sub h_psi).congr_deriv (by rw [scalarAWGNMMSE_def]; ring)

/-- Explicit `deriv` form of the Guo–Shamai–Verdú I–MMSE identity on $(0, \infty)$. -/
theorem deriv_scalarAWGNMutualInfo (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {r : ℝ} (hr : 0 < r) :
    deriv (scalarAWGNMutualInfo P₀) r = (1 / 2 : ℝ) * scalarAWGNMMSE P₀ r :=
  (hasDerivAt_scalarAWGNMutualInfo P₀ hX hr).deriv

end IMMSE

/-! ### 3. Monotonicity, zero-SNR continuity, nonnegativity, and Lipschitz bounds -/

section MonotonicityAndLipschitz

/-- Under finite second moment (`MemLp id 2 P₀`), the scalar AWGN mutual information is monotone
nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_scalarAWGNMutualInfo_Ioi (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) : MonotoneOn (scalarAWGNMutualInfo P₀) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (scalarAWGNMutualInfo P₀) (Set.Ioi 0) := fun r hr ↦
    (hasDerivAt_scalarAWGNMutualInfo P₀ hX hr).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff.continuousOn
    (hdiff.mono interior_subset) fun r hr ↦ ?_
  have hr_pos : 0 < r := interior_subset hr
  rw [deriv_scalarAWGNMutualInfo P₀ hX hr_pos]
  exact mul_nonneg (by positivity) (scalarAWGNMMSE_nonneg P₀ hX hr_pos.le)

/-- Under finite second moment (`MemLp id 2 P₀`), the scalar AWGN mutual information is globally
Lipschitz on $(0, \infty)$ with constant $\frac{1}{2} \int_{\mathbb{R}} x^2\,\mathrm{d}P_0(x)$. -/
theorem abs_scalarAWGNMutualInfo_sub_le_Ioi (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    |scalarAWGNMutualInfo P₀ r₁ - scalarAWGNMutualInfo P₀ r₂| ≤
      (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂P₀) * |r₁ - r₂| := by
  have h_bound := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := scalarAWGNMutualInfo P₀)
    (f' := fun r ↦ (1 / 2 : ℝ) * scalarAWGNMMSE P₀ r)
    (C := (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂P₀))
    (fun r hr ↦ (hasDerivAt_scalarAWGNMutualInfo P₀ hX hr).hasDerivWithinAt)
    (fun r hr ↦ by
      have hnn : 0 ≤ scalarAWGNMMSE P₀ r := scalarAWGNMMSE_nonneg P₀ hX (Set.mem_Ioi.mp hr).le
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_mul_of_nonneg_left (scalarAWGNMMSE_le_secondMoment P₀ r) (by positivity))
    hr₂ hr₁
  simpa only [Real.norm_eq_abs] using h_bound

private lemma memLp_id_two_of_bdd (P₀ : Measure ℝ) [IsFiniteMeasure P₀] {M : ℝ}
    (hM : ∀ᵐ x ∂P₀, |x| ≤ M) : MemLp id 2 P₀ :=
  MemLp.of_bound aestronglyMeasurable_id M (hM.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)

private lemma abs_sqrt_mul_mul_le_of_le_one {t M : ℝ} (ht1 : t ≤ 1)
    {x : ℝ} (hx : |x| ≤ M) (ξ : ℝ) : |Real.sqrt t * ξ * x| ≤ M * |ξ| := by
  have hst0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hst1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  calc |Real.sqrt t * ξ * x|
      = Real.sqrt t * |ξ| * |x| := by rw [abs_mul, abs_mul, abs_of_nonneg hst0]
    _ ≤ 1 * |ξ| * M := by gcongr
    _ = M * |ξ| := by ring

private lemma tiltedPartitionZ_bounds_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {M : ℝ}
    (hM : ∀ᵐ x ∂P₀, |x| ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ξ : ℝ) :
    Real.exp (-M * |ξ| - M ^ 2 / 2) ≤ tiltedPartitionZ P₀ t (Real.sqrt t * ξ) ∧
      tiltedPartitionZ P₀ t (Real.sqrt t * ξ) ≤ Real.exp (M * |ξ|) := by
  have h_ae_up : ∀ᵐ x ∂P₀, Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ≤ Real.exp (M * |ξ|) := by
    filter_upwards [hM] with x hx
    apply Real.exp_le_exp.mpr
    have h1 : Real.sqrt t * ξ * x ≤ M * |ξ| :=
      (le_abs_self _).trans (abs_sqrt_mul_mul_le_of_le_one ht1 hx ξ)
    have h2 : 0 ≤ t * x ^ 2 / 2 := by positivity
    linarith
  have h_ae_lo : ∀ᵐ x ∂P₀,
      Real.exp (-M * |ξ| - M ^ 2 / 2) ≤ Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) := by
    filter_upwards [hM] with x hx
    apply Real.exp_le_exp.mpr
    have h1 : -(M * |ξ|) ≤ Real.sqrt t * ξ * x := by
      linarith [neg_abs_le (Real.sqrt t * ξ * x), abs_sqrt_mul_mul_le_of_le_one ht1 hx ξ]
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h2 : t * x ^ 2 / 2 ≤ M ^ 2 / 2 := by nlinarith
    linarith
  have h_int : Integrable (fun x ↦ Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2)) P₀ :=
    (integrable_const (Real.exp (M * |ξ|))).mono'
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      (h_ae_up.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  rw [tiltedPartitionZ_def]
  constructor
  · have h := integral_mono_ae (integrable_const _) h_int h_ae_lo
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono_ae h_int (integrable_const _) h_ae_up
    simpa [integral_const, probReal_univ] using h

private lemma tendsto_tiltedPartitionZ_zero_right_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) (ξ : ℝ) :
    Tendsto (fun t ↦ tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) (𝓝[≥] 0) (𝓝 1) := by
  have h_lim : Tendsto (fun t ↦ ∫ x, Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2) ∂P₀)
      (𝓝[≥] 0) (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂P₀)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp (M * |ξ|))
      (Eventually.of_forall fun t ↦ (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
      filter_upwards [hM] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h1 : Real.sqrt t * ξ * x ≤ M * |ξ| :=
        (le_abs_self _).trans (abs_sqrt_mul_mul_le_of_le_one ht.2 hx ξ)
      have h2 : 0 ≤ t * x ^ 2 / 2 := by have := ht.1; positivity
      linarith
    · refine ae_of_all P₀ fun x ↦ ?_
      have h_cont : Continuous (fun t : ℝ ↦ Real.exp (Real.sqrt t * ξ * x - t * x ^ 2 / 2)) := by
        fun_prop
      simpa using
        (h_cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
  simpa [tiltedPartitionZ_def] using h_lim

/-- For any boundedly supported Borel probability measure $P_0$ on $\mathbb{R}$, the scalar
log-partition potential converges to $0$ as the signal-to-noise ratio approaches $0^+$. -/
theorem tendsto_scalarPotentialPsi_zero_right_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) :
    Tendsto (scalarPotentialPsi P₀) (𝓝[≥] 0) (𝓝 0) := by
  have hX : MemLp id 2 P₀ := memLp_id_two_of_bdd P₀ hM
  let bound : ℝ → ℝ := fun ξ ↦
    Real.exp (2 * M * |ξ|) + (M ^ 2 / 2) * Real.exp (M * |ξ|)
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    ((hasSubgaussianMGF_id_gaussianReal 1).integrable_exp_mul_abs (2 * M)).add
      (((hasSubgaussianMGF_id_gaussianReal 1).integrable_exp_mul_abs M).const_mul (M ^ 2 / 2))
  have h_lim : Tendsto (fun t ↦ ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
      Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) ∂gaussianReal 0 1)
      (𝓝[≥] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂gaussianReal 0 1)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (integrable_tiltedPartitionZ_mul_log_gaussianReal P₀ hX ht).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
      refine ae_of_all _ fun ξ ↦ ?_
      obtain ⟨hlo, hup⟩ := tiltedPartitionZ_bounds_of_bdd P₀ hM ht.1 ht.2 ξ
      set Z := tiltedPartitionZ P₀ t (Real.sqrt t * ξ)
      have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hlo
      have hlog_up : Real.log Z ≤ M * |ξ| := by
        have := Real.log_le_log hZ_pos hup
        rwa [Real.log_exp] at this
      have hlog_lo : -M * |ξ| - M ^ 2 / 2 ≤ Real.log Z := by
        have := Real.log_le_log (Real.exp_pos _) hlo
        rwa [Real.log_exp] at this
      have hlog_abs : |Real.log Z| ≤ M * |ξ| + M ^ 2 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith [sq_nonneg M]⟩
      have hexp_lin : M * |ξ| ≤ Real.exp (M * |ξ|) := by
        linarith [Real.add_one_le_exp (M * |ξ|)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hZ_pos]
      calc Z * |Real.log Z|
          ≤ Real.exp (M * |ξ|) * (M * |ξ| + M ^ 2 / 2) := by gcongr
        _ ≤ Real.exp (M * |ξ|) * (Real.exp (M * |ξ|) + M ^ 2 / 2) := by gcongr
        _ = Real.exp (2 * M * |ξ|) + (M ^ 2 / 2) * Real.exp (M * |ξ|) := by
            rw [mul_add, ← Real.exp_add]; congr 1; · congr 1; ring
            · ring
    · refine ae_of_all _ fun ξ ↦ ?_
      have hZ := tendsto_tiltedPartitionZ_zero_right_of_bdd P₀ hM ξ
      have hlog : Tendsto (fun t ↦ Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ)))
          (𝓝[≥] 0) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hZ
      simpa [Real.log_one] using hZ.mul hlog
  rw [show scalarPotentialPsi P₀ = fun t ↦ ∫ ξ, tiltedPartitionZ P₀ t (Real.sqrt t * ξ) *
      Real.log (tiltedPartitionZ P₀ t (Real.sqrt t * ξ)) ∂gaussianReal 0 1 from
    funext (scalarPotentialPsi_def P₀)]
  simpa using h_lim

/-- For any boundedly supported Borel probability measure $P_0$ on $\mathbb{R}$, the scalar AWGN
mutual information is continuous on $[0, \infty)$. -/
theorem continuousOn_scalarAWGNMutualInfo_Ici_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) : ContinuousOn (scalarAWGNMutualInfo P₀) (Set.Ici 0) := by
  have hX : MemLp id 2 P₀ := memLp_id_two_of_bdd P₀ hM
  intro r hr
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hr_pos
  · rw [ContinuousWithinAt, scalarAWGNMutualInfo_zero]
    have h_lin : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (∫ x, x ^ 2 ∂P₀)) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (∫ x, x ^ 2 ∂P₀)) := by fun_prop
      simpa using
        (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
    have h_sub := h_lin.sub (tendsto_scalarPotentialPsi_zero_right_of_bdd P₀ hM)
    rw [show scalarAWGNMutualInfo P₀ =
      fun s : ℝ ↦ (1 / 2 : ℝ) * s * (∫ x, x ^ 2 ∂P₀) - scalarPotentialPsi P₀ s from
      funext (scalarAWGNMutualInfo_def P₀)]
    simpa using h_sub
  · exact (hasDerivAt_scalarAWGNMutualInfo P₀ hX hr_pos).continuousAt.continuousWithinAt

/-- For any boundedly supported Borel probability measure $P_0$ on $\mathbb{R}$, the scalar AWGN
mutual information is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_scalarAWGNMutualInfo_Ici_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) : MonotoneOn (scalarAWGNMutualInfo P₀) (Set.Ici 0) := by
  have hX : MemLp id 2 P₀ := memLp_id_two_of_bdd P₀ hM
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuousOn_scalarAWGNMutualInfo_Ici_of_bdd P₀ hM) ?_ ?_
  · intro r hr
    rw [interior_Ici] at hr
    exact (hasDerivAt_scalarAWGNMutualInfo P₀ hX hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [deriv_scalarAWGNMutualInfo P₀ hX hr]
    exact mul_nonneg (by positivity) (scalarAWGNMMSE_nonneg P₀ hX hr.le)

/-- For any boundedly supported Borel probability measure $P_0$ on $\mathbb{R}$ and any $r \ge 0$,
the scalar AWGN mutual information is nonnegative. -/
theorem scalarAWGNMutualInfo_nonneg_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ scalarAWGNMutualInfo P₀ r := by
  calc (0 : ℝ) = scalarAWGNMutualInfo P₀ 0 := (scalarAWGNMutualInfo_zero P₀).symm
    _ ≤ scalarAWGNMutualInfo P₀ r :=
      monotoneOn_scalarAWGNMutualInfo_Ici_of_bdd P₀ hM Set.self_mem_Ici hr hr

/-- For any boundedly supported Borel probability measure $P_0$ on $\mathbb{R}$, the scalar AWGN
mutual information satisfies the global Lipschitz bound
$|I_{P_0}(r_1) - I_{P_0}(r_2)| \le \frac{1}{2} (\int x^2\,\mathrm{d}P_0(x)) |r_1 - r_2|$ for all
$r_1, r_2 \ge 0$. -/
theorem abs_scalarAWGNMutualInfo_sub_le_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |scalarAWGNMutualInfo P₀ r₁ - scalarAWGNMutualInfo P₀ r₂| ≤
      (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂P₀) * |r₁ - r₂| := by
  have hX : MemLp id 2 P₀ := memLp_id_two_of_bdd P₀ hM
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · rw [scalarAWGNMutualInfo_zero, zero_sub, abs_neg, zero_sub, abs_neg,
      abs_of_nonneg (scalarAWGNMutualInfo_nonneg_of_bdd P₀ hM hr₂), abs_of_nonneg hr₂]
    exact (scalarAWGNMutualInfo_le_half_mul_secondMoment P₀ hr₂).trans_eq (by ring)
  · rcases eq_or_lt_of_le hr₂ with rfl | hr₂_pos
    · rw [scalarAWGNMutualInfo_zero, sub_zero, sub_zero,
        abs_of_nonneg (scalarAWGNMutualInfo_nonneg_of_bdd P₀ hM hr₁), abs_of_nonneg hr₁]
      exact (scalarAWGNMutualInfo_le_half_mul_secondMoment P₀ hr₁).trans_eq (by ring)
    · exact abs_scalarAWGNMutualInfo_sub_le_Ioi P₀ hX hr₁_pos hr₂_pos

/-- `LipschitzOnWith` form of `ProbabilityTheory.abs_scalarAWGNMutualInfo_sub_le_of_bdd` on
$[0, \infty)$. -/
theorem lipschitzOnWith_scalarAWGNMutualInfo_Ici_of_bdd (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {M : ℝ} (hM : ∀ᵐ x ∂P₀, |x| ≤ M) :
    LipschitzOnWith (((1 / 2 : ℝ) * (∫ x, x ^ 2 ∂P₀)).toNNReal)
      (scalarAWGNMutualInfo P₀) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro r₁ hr₁ r₂ hr₂
  have hnn : 0 ≤ (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂P₀) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [Real.coe_toNNReal _ hnn]
  simpa [Real.dist_eq] using abs_scalarAWGNMutualInfo_sub_le_of_bdd P₀ hM hr₁ hr₂

end MonotonicityAndLipschitz

/-! ### 4. Exact centered Gaussian closed forms -/

section GaussianClosedForms

private lemma integral_sq_gaussianReal_zero' (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v

/-- Closed form of the scalar AWGN mutual information for a centered Gaussian prior
$\mathcal{N}(0, v)$: for all $r \ge 0$,
$I_{\mathcal{N}(0, v)}(r) = \frac{1}{2} \log(1 + v r)$. -/
theorem scalarAWGNMutualInfo_gaussianReal (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    scalarAWGNMutualInfo (gaussianReal 0 v) r = (1 / 2 : ℝ) * Real.log (1 + (v : ℝ) * r) := by
  rw [scalarAWGNMutualInfo_def, integral_sq_gaussianReal_zero' v,
    scalarPotentialPsi_gaussianReal v hr]
  ring

/-- Closed form of the scalar AWGN MMSE for a centered Gaussian prior $\mathcal{N}(0, v)$: for all
$r \ge 0$, $\mathrm{mmse}_{\mathcal{N}(0, v)}(r) = v / (1 + v r)$. -/
theorem scalarAWGNMMSE_gaussianReal (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    scalarAWGNMMSE (gaussianReal 0 v) r = (v : ℝ) / (1 + (v : ℝ) * r) := by
  have hr1 : 0 < 1 + (v : ℝ) * r := by positivity
  rw [scalarAWGNMMSE_def, integral_sq_gaussianReal_zero' v, scalarOverlapLambda_gaussianReal v hr]
  field_simp [hr1.ne']
  ring

end GaussianClosedForms

/-! ### 5. Posterior mean-square error characterization -/

section PosteriorMSE

private lemma gaussianPDFReal_std_sub_eq {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    gaussianPDFReal 0 1 (y - Real.sqrt r * x) =
      gaussianPDFReal 0 1 y * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) := by
  rw [gaussianPDFReal, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  nlinarith [hsq]

private lemma gaussianPDFReal_std_shift_sq_eq {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) (x y : ℝ) :
    gaussianPDFReal 0 1 (y - Real.sqrt r * x) •
        (x - g (Real.sqrt r * x + (y - Real.sqrt r * x))) ^ 2 =
      gaussianPDFReal 0 1 y •
        ((x - g y) ^ 2 * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2)) := by
  rw [smul_eq_mul, smul_eq_mul,
    show Real.sqrt r * x + (y - Real.sqrt r * x) = y by ring,
    gaussianPDFReal_std_sub_eq hr x y]
  ring

private lemma measurable_tiltedPosteriorMean_sqrt (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (r : ℝ) : Measurable (fun y : ℝ ↦ tiltedPosteriorMean P₀ r (Real.sqrt r * y)) := by
  have hm_num : Measurable (fun y : ℝ ↦
      ∫ x, x * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀) :=
    ((Continuous.measurable (by fun_prop) : Measurable (fun p : ℝ × ℝ ↦
      p.2 * Real.exp (Real.sqrt r * p.1 * p.2 - r * p.2 ^ 2 / 2))).stronglyMeasurable
      |>.integral_prod_right).measurable
  have hm_den : Measurable (fun y : ℝ ↦
      ∫ x, Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀) :=
    ((Continuous.measurable (by fun_prop) : Measurable (fun p : ℝ × ℝ ↦
      Real.exp (Real.sqrt r * p.1 * p.2 - r * p.2 ^ 2 / 2))).stronglyMeasurable
      |>.integral_prod_right).measurable
  exact hm_num.div hm_den

private lemma integral_sq_sub_posteriorMean_tilted (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ∫ x, (x - tiltedPosteriorMean P₀ r (Real.sqrt r * y)) ^ 2 *
        Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀ =
      (∫ x, x ^ 2 * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀) -
        tiltedPartitionZ P₀ r (Real.sqrt r * y) *
          tiltedPosteriorMean P₀ r (Real.sqrt r * y) ^ 2 := by
  set b := Real.sqrt r * y
  set m := tiltedPosteriorMean P₀ r b with hm_def
  set Z := tiltedPartitionZ P₀ r b with hZ_def
  have hZ_pos : 0 < Z := tiltedPartitionZ_pos_of_pos P₀ hr b
  have h0 := integrable_exp_tilted P₀ hr b
  have h1 := integrable_mul_exp_tilted P₀ hr b
  have h2 := integrable_pow_mul_exp_tilted P₀ hr b 2
  have h_num : ∫ x, x * Real.exp (b * x - r * x ^ 2 / 2) ∂P₀ = m * Z := by
    rw [hm_def, tiltedPosteriorMean_def, ← hZ_def, div_mul_cancel₀ _ hZ_pos.ne']
  have h12 : Integrable (fun x ↦ x ^ 2 * Real.exp (b * x - r * x ^ 2 / 2) -
      2 * m * (x * Real.exp (b * x - r * x ^ 2 / 2))) P₀ := h2.sub (h1.const_mul (2 * m))
  have h_expand : (fun x ↦ (x - m) ^ 2 * Real.exp (b * x - r * x ^ 2 / 2)) =
      fun x ↦ (x ^ 2 * Real.exp (b * x - r * x ^ 2 / 2) -
        2 * m * (x * Real.exp (b * x - r * x ^ 2 / 2))) +
        m ^ 2 * Real.exp (b * x - r * x ^ 2 / 2) := by
    ext x; ring
  rw [h_expand, integral_add h12 (h0.const_mul (m ^ 2)),
    integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const_mul,
    ← tiltedPartitionZ_def, ← hZ_def, h_num]
  ring

/-- **Posterior MSE characterization**: for any probability measure $P_0$ on $\mathbb{R}$ with
finite second moment (`MemLp id 2 P₀`) and any $r > 0$, `ProbabilityTheory.scalarAWGNMMSE` equals
the expected squared estimation error $\mathbb{E}[(X - \mathbb{E}[X \mid \sqrt{r}\,X + Z])^2]$
under $(X, Z) \sim P_0 \otimes \mathcal{N}(0, 1)$. -/
theorem scalarAWGNMMSE_eq_integral_sq_sub_posteriorMean (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hX : MemLp id 2 P₀) {r : ℝ} (hr : 0 < r) :
    scalarAWGNMMSE P₀ r =
      ∫ p : ℝ × ℝ,
        (p.1 - tiltedPosteriorMean P₀ r (Real.sqrt r * (Real.sqrt r * p.1 + p.2))) ^ 2
        ∂(P₀.prod (gaussianReal 0 1)) := by
  -- Step 1: Set up the tilted residual F(x, y) and verify joint integrability on P₀ ⊗ N(0, 1).
  let g : ℝ → ℝ := fun y ↦ tiltedPosteriorMean P₀ r (Real.sqrt r * y)
  have hg_meas : Measurable g := measurable_tiltedPosteriorMean_sqrt P₀ r
  let F : ℝ × ℝ → ℝ := fun p ↦
    (p.1 - g p.2) ^ 2 * Real.exp (Real.sqrt r * p.2 * p.1 - r * p.1 ^ 2 / 2)
  have hF_nonneg : ∀ p : ℝ × ℝ, 0 ≤ F p := fun p ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hF_meas : Measurable F :=
    ((measurable_fst.sub (hg_meas.comp measurable_snd)).pow_const 2).mul
      (Continuous.measurable (by fun_prop))
  have h_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) P₀ := hX.integrable_sq
  have h_sq_prod : Integrable
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Real.exp (Real.sqrt r * p.2 * p.1 - r * p.1 ^ 2 / 2))
      (P₀.prod (gaussianReal 0 1)) :=
    integrable_prod_mul_exp_tilted_gaussianReal P₀ hr.le h_sq_int
  have h_maj_y : Integrable
      (fun y : ℝ ↦ ∫ x, x ^ 2 * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀)
      (gaussianReal 0 1) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using h_sq_prod.swap.integral_prod_left
  have h_lam_int : Integrable
      (fun y : ℝ ↦ tiltedPartitionZ P₀ r (Real.sqrt r * y) * g y ^ 2)
      (gaussianReal 0 1) := by
    refine h_maj_y.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have hmZ : Measurable (fun y : ℝ ↦ tiltedPartitionZ P₀ r (Real.sqrt r * y)) :=
        ((Continuous.measurable (by fun_prop) : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (Real.sqrt r * p.1 * p.2 - r * p.2 ^ 2 / 2))).stronglyMeasurable
          |>.integral_prod_right).measurable
      exact (hmZ.mul (hg_meas.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (tiltedPartitionZ_nonneg P₀ r _) (sq_nonneg _))]
      have h_eq := integral_sq_sub_posteriorMean_tilted P₀ hr y
      have h_nn : 0 ≤ ∫ x, (x - g y) ^ 2 *
          Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀ :=
        integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      linarith
  have hF_int_x : ∀ y : ℝ, Integrable (fun x ↦ F (x, y)) P₀ := fun y ↦ by
    have h0 := integrable_exp_tilted P₀ hr (Real.sqrt r * y)
    have h1 := integrable_mul_exp_tilted P₀ hr (Real.sqrt r * y)
    have h2 := integrable_pow_mul_exp_tilted P₀ hr (Real.sqrt r * y) 2
    exact ((h2.sub (h1.const_mul (2 * g y))).add (h0.const_mul (g y ^ 2))).congr
      (ae_of_all P₀ fun x ↦ by dsimp only [F, Pi.add_apply, Pi.sub_apply]; ring)
  have hF_prod : Integrable F (P₀.prod (gaussianReal 0 1)) := by
    rw [MeasureTheory.integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ hF_int_x, ?_⟩
    exact (h_maj_y.sub h_lam_int).congr (ae_of_all _ fun y ↦ by
      dsimp only [Pi.sub_apply]
      rw [← integral_sq_sub_posteriorMean_tilted P₀ hr y]
      exact integral_congr_ae (ae_of_all P₀ fun x ↦
        (Real.norm_of_nonneg (hF_nonneg (x, y))).symm))
  -- Step 2: Relate conditional noise integrals under z ~ N(0, 1) to F(x, y) via translation.
  have h_shift_int : ∀ x : ℝ,
      Integrable (fun z : ℝ ↦ (x - g (Real.sqrt r * x + z)) ^ 2) (gaussianReal 0 1) ↔
        Integrable (fun y : ℝ ↦ F (x, y)) (gaussianReal 0 1) := fun x ↦ by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero,
      TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subRight (Real.sqrt r * x)
    have he : MeasurePreserving e volume volume :=
      MeasureTheory.measurePreserving_sub_right volume (Real.sqrt r * x)
    have h_comp := he.integrable_comp_emb e.measurableEmbedding
      (g := fun z : ℝ ↦ gaussianPDFReal 0 1 z • (x - g (Real.sqrt r * x + z)) ^ 2)
    rw [← h_comp]
    exact integrable_congr (ae_of_all _ fun y ↦
      gaussianPDFReal_std_shift_sq_eq hr.le g x y)
  have h_shift_eq : ∀ x : ℝ,
      ∫ z : ℝ, (x - g (Real.sqrt r * x + z)) ^ 2 ∂gaussianReal 0 1 =
        ∫ y : ℝ, F (x, y) ∂gaussianReal 0 1 := fun x ↦ by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subRight (Real.sqrt r * x)
    have he : MeasurePreserving e volume volume :=
      MeasureTheory.measurePreserving_sub_right volume (Real.sqrt r * x)
    rw [← he.integral_comp'
      (g := fun z : ℝ ↦ gaussianPDFReal 0 1 z • (x - g (Real.sqrt r * x + z)) ^ 2)]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      gaussianPDFReal_std_shift_sq_eq hr.le g x y)
  -- Step 3: Deduce joint integrability of the AWGN posterior estimation error on P₀ ⊗ N(0, 1).
  have hG_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 - g (Real.sqrt r * p.1 + p.2)) ^ 2) :=
    ((measurable_fst.sub (hg_meas.comp
      ((measurable_const.mul measurable_fst).add measurable_snd))).pow_const 2)
  have hG_prod : Integrable (fun p : ℝ × ℝ ↦ (p.1 - g (Real.sqrt r * p.1 + p.2)) ^ 2)
      (P₀.prod (gaussianReal 0 1)) := by
    obtain ⟨hF_ae, hF_int_norm⟩ :=
      (MeasureTheory.integrable_prod_iff hF_meas.aestronglyMeasurable).mp hF_prod
    rw [MeasureTheory.integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨hF_ae.mono fun x hx ↦ (h_shift_int x).mpr hx, ?_⟩
    exact hF_int_norm.congr (ae_of_all P₀ fun x ↦ by
      dsimp only
      have h1 : ∫ y, ‖F (x, y)‖ ∂gaussianReal 0 1 = ∫ y, F (x, y) ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hF_nonneg (x, y)))
      have h2 : ∫ z, ‖(x - g (Real.sqrt r * x + z)) ^ 2‖ ∂gaussianReal 0 1 =
          ∫ z, (x - g (Real.sqrt r * x + z)) ^ 2 ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun z ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [h1, h2, h_shift_eq x])
  -- Step 4: Integrate over y, swap order via Fubini, and apply the translation identity.
  calc scalarAWGNMMSE P₀ r
      = (∫ x, x ^ 2 ∂P₀) - scalarOverlapLambda P₀ r := scalarAWGNMMSE_def P₀ r
    _ = (∫ y, (∫ x, x ^ 2 * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀)
          ∂gaussianReal 0 1) -
        ∫ y, tiltedPartitionZ P₀ r (Real.sqrt r * y) * g y ^ 2 ∂gaussianReal 0 1 := by
        rw [integral_gaussianReal_integral_mul_exp_tilted P₀ hr.le h_sq_int,
          scalarOverlapLambda_def]
    _ = ∫ y, ((∫ x, x ^ 2 * Real.exp (Real.sqrt r * y * x - r * x ^ 2 / 2) ∂P₀) -
          tiltedPartitionZ P₀ r (Real.sqrt r * y) * g y ^ 2) ∂gaussianReal 0 1 :=
        (integral_sub h_maj_y h_lam_int).symm
    _ = ∫ y, (∫ x, F (x, y) ∂P₀) ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun y ↦ (integral_sq_sub_posteriorMean_tilted P₀ hr y).symm)
    _ = ∫ x, (∫ y, F (x, y) ∂gaussianReal 0 1) ∂P₀ :=
        (MeasureTheory.integral_integral_swap (f := fun x y ↦ F (x, y)) hF_prod).symm
    _ = ∫ x, (∫ z, (x - g (Real.sqrt r * x + z)) ^ 2 ∂gaussianReal 0 1) ∂P₀ :=
        integral_congr_ae (ae_of_all P₀ fun x ↦ (h_shift_eq x).symm)
    _ = ∫ p : ℝ × ℝ, (p.1 - g (Real.sqrt r * p.1 + p.2)) ^ 2 ∂(P₀.prod (gaussianReal 0 1)) :=
        (MeasureTheory.integral_prod
          (fun p : ℝ × ℝ ↦ (p.1 - g (Real.sqrt r * p.1 + p.2)) ^ 2) hG_prod).symm

end PosteriorMSE

/-! ### 6. Standard Gaussian specializations -/

section StandardGaussianSpecializations

/-- Mutual information of a standard Gaussian prior at unit SNR:
$I_{\mathcal{N}(0, 1)}(1) = \frac{1}{2} \log 2$. -/
theorem scalarAWGNMutualInfo_gaussianReal_std_one :
    scalarAWGNMutualInfo (gaussianReal 0 1) 1 = (1 / 2 : ℝ) * Real.log 2 := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
    scalarAWGNMutualInfo_gaussianReal 1 (r := 1) zero_le_one

/-- MMSE of a standard Gaussian prior at unit SNR:
$\mathrm{mmse}_{\mathcal{N}(0, 1)}(1) = \frac{1}{2}$. -/
theorem scalarAWGNMMSE_gaussianReal_std_one :
    scalarAWGNMMSE (gaussianReal 0 1) 1 = 1 / 2 := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
    scalarAWGNMMSE_gaussianReal 1 (r := 1) zero_le_one

end StandardGaussianSpecializations

end ProbabilityTheory
