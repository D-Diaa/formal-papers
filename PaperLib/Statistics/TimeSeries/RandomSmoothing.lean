module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# Random-Smoothing Kernel Mean Estimation

This module develops the finite-sample and second-order mean-squared-error theory for
kernel-weighted random-smoothing estimators of the stationary mean $\mu = \mathbb{E}[Z_0]$ of a
discrete-time stationary process $(Z_i)_{i \in \mathbb{N}}$ observed against an i.i.d.\ auxiliary
sequence $(X_i)_{i \in \mathbb{N}}$ with Lebesgue density $f$ near $0$:

- The kernel moment functional `ProbabilityTheory.kernelMomentConst` and the random-smoothing
  estimator `ProbabilityTheory.randomSmoothedMean`, together with measurability, $L^2$ membership,
  and exact finite-sample unbiasedness.
- Kernel moment convergence `ProbabilityTheory.tendsto_inv_mul_integral_kernel_pow_pdf`,
  law-pulled bandwidth moment convergence `ProbabilityTheory.tendsto_inv_bw_integral_kernel_pow`,
  and the second-order Taylor bias limit `ProbabilityTheory.tendsto_second_order_bias_kernel_pdf`.
- Exact finite-sample variance decomposition `ProbabilityTheory.variance_randomSmoothedMean_eq`,
  scaled variance rate `ProbabilityTheory.tendsto_mul_variance_randomSmoothedMean`, and mean
  squared error consistency `ProbabilityTheory.tendsto_integral_sq_sub_randomSmoothedMean_zero`.

The central limit theorem of Longla and Peligrad (2021) for this estimator is established in
`PaperLib.Statistics.TimeSeries.RandomSmoothingCLT`.

## Main declarations

- `ProbabilityTheory.kernelMomentConst`,
  `ProbabilityTheory.kernelMomentConst_pos_of_isDensityKernel_bounded`
- `ProbabilityTheory.randomSmoothedMean`, `ProbabilityTheory.integral_randomSmoothedMean`
- `ProbabilityTheory.tendsto_inv_mul_integral_kernel_pow_pdf`,
  `ProbabilityTheory.tendsto_inv_bw_integral_kernel_pow`,
  `ProbabilityTheory.tendsto_second_order_bias_kernel_pdf`
- `ProbabilityTheory.variance_randomSmoothedMean_eq`,
  `ProbabilityTheory.tendsto_mul_variance_randomSmoothedMean`,
  `ProbabilityTheory.tendsto_integral_sq_sub_randomSmoothedMean_zero`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Kernel Moment Constants and Random-Smoothed Mean Estimator -/

section Definitions

/-- The $q$-th Lebesgue kernel moment constant $\int_{\mathbb{R}} K(u)^q\,\mathrm{d}u$ of a
kernel $K : \mathbb{R} \to \mathbb{R}$ and exponent $q \in \mathbb{N}$. -/
noncomputable def kernelMomentConst (K : ℝ → ℝ) (q : ℕ) : ℝ :=
  ∫ u, K u ^ q

/-- Definitional equality for `ProbabilityTheory.kernelMomentConst`. -/
lemma kernelMomentConst_def (K : ℝ → ℝ) (q : ℕ) :
    kernelMomentConst K q = ∫ u, K u ^ q := (rfl)

/-- Nonnegativity of `ProbabilityTheory.kernelMomentConst` for pointwise nonnegative kernels. -/
lemma kernelMomentConst_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (q : ℕ) :
    0 ≤ kernelMomentConst K q :=
  integral_nonneg fun u ↦ pow_nonneg (hK u) q

/-- Every probability density kernel has first moment constant equal to $1$. -/
lemma kernelMomentConst_one {K : ℝ → ℝ} (hK : IsDensityKernel K) :
    kernelMomentConst K 1 = 1 := by
  simpa [kernelMomentConst_def] using hK.integral_eq_one

private lemma integrable_pow_of_integrable_of_bound {K : ℝ → ℝ}
    (hK_int : Integrable K volume) (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K)
    {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun u ↦ K u ^ q) volume := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  refine (hK_int.norm.const_mul (M_K ^ (q - 1))).mono'
    (hK_int.aestronglyMeasurable.pow q) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, ← Nat.sub_add_cancel hq, pow_succ, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM_K u) (q - 1))
    (abs_nonneg (K u))

/-- For any bounded probability density kernel $K$ and exponent $q \ge 1$, the kernel power $K^q$
is Lebesgue integrable with strictly positive integral `0 < kernelMomentConst K q`. -/
theorem kernelMomentConst_pos_of_isDensityKernel_bounded {K : ℝ → ℝ}
    (hK : IsDensityKernel K) (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K) {q : ℕ} (hq : 1 ≤ q) :
    0 < kernelMomentConst K q := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have habs_bdd : ∃ M, ∀ u, |K u| ≤ M :=
    ⟨M_K, fun u ↦ (abs_of_nonneg (hK.nonneg u)).trans_le (hM_K u)⟩
  have hq_int : Integrable (fun u ↦ K u ^ q) volume :=
    integrable_pow_of_integrable_of_bound hK.integrable habs_bdd hq
  refine lt_of_le_of_ne (kernelMomentConst_nonneg hK.nonneg q) fun h0 ↦ ?_
  have hae : (fun u ↦ K u ^ q) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ pow_nonneg (hK.nonneg u) q) hq_int).mp h0.symm
  have hK0 : K =ᵐ[volume] 0 := hae.mono fun u hu ↦ by
    by_contra hKu
    exact pow_ne_zero q hKu (by simpa using hu)
  have hint0 : ∫ u, K u = 0 := by rw [integral_congr_ae hK0]; simp
  linarith [hK.integral_eq_one]

/-- The kernel-weighted random-smoothing estimator
$\hat{\mu}_{n, h} = (n \mathbb{E}[K(X_0 / h)])^{-1} \sum_{i = 0}^{n - 1} Z_i K(X_i / h)$. -/
noncomputable def randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω]
    (Z X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (h : ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) * ∫ ω', K (X 0 ω' / h) ∂P)⁻¹ *
    ∑ i ∈ Finset.range n, Z i ω * K (X i ω / h)

/-- Function-level definitional equality for `ProbabilityTheory.randomSmoothedMean`. -/
lemma randomSmoothedMean_def {Ω : Type*} [MeasurableSpace Ω]
    (Z X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (h : ℝ) (P : Measure Ω) (n : ℕ) :
    randomSmoothedMean Z X K h P n = fun ω ↦
      ((n : ℝ) * ∫ ω', K (X 0 ω' / h) ∂P)⁻¹ *
        ∑ i ∈ Finset.range n, Z i ω * K (X i ω / h) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.randomSmoothedMean`. -/
@[simp, grind =]
lemma randomSmoothedMean_apply {Ω : Type*} [MeasurableSpace Ω]
    (Z X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (h : ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    randomSmoothedMean Z X K h P n ω =
      ((n : ℝ) * ∫ ω', K (X 0 ω' / h) ∂P)⁻¹ *
        ∑ i ∈ Finset.range n, Z i ω * K (X i ω / h) := (rfl)

/-- At sample size $n = 0$, `ProbabilityTheory.randomSmoothedMean` vanishes identically. -/
lemma randomSmoothedMean_zero {Ω : Type*} [MeasurableSpace Ω]
    (Z X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (h : ℝ) (P : Measure Ω) (ω : Ω) :
    randomSmoothedMean Z X K h P 0 ω = 0 := by
  simp [randomSmoothedMean_apply]

/-- Measurability of `ProbabilityTheory.randomSmoothedMean` when the observations and kernel are
measurable. -/
lemma measurable_randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω]
    {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hX : ∀ i, Measurable (X i)) (hK : Measurable K) (h : ℝ) (P : Measure Ω) (n : ℕ) :
    Measurable (randomSmoothedMean Z X K h P n) := by
  rw [randomSmoothedMean_def]
  exact measurable_const.mul <| Finset.measurable_sum (Finset.range n) fun i _ ↦
    (hZ i).mul (hK.comp ((hX i).div_const h))

/-- Almost-everywhere measurability of `ProbabilityTheory.randomSmoothedMean`. -/
lemma aemeasurable_randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω]
    {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {P : Measure Ω} (hZ : ∀ i, AEMeasurable (Z i) P)
    (hX : ∀ i, AEMeasurable (X i) P) (hK : Measurable K) (h : ℝ) (n : ℕ) :
    AEMeasurable (randomSmoothedMean Z X K h P n) P := by
  rw [randomSmoothedMean_def]
  exact aemeasurable_const.mul <| Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
    (hZ i).mul (hK.comp_aemeasurable ((hX i).div_const h))

/-- Integrability of `ProbabilityTheory.randomSmoothedMean` for integrable $Z$ and bounded
measurable $K$. -/
lemma integrable_randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω]
    {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {P : Measure Ω} (hZ : ∀ i, Integrable (Z i) P)
    (hX : ∀ i, AEMeasurable (X i) P) (hK : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K) (h : ℝ) (n : ℕ) :
    Integrable (randomSmoothedMean Z X K h P n) P := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  rw [randomSmoothedMean_def]
  refine (integrable_finsetSum (Finset.range n) fun i _ ↦ ?_).const_mul _
  have hae : AEStronglyMeasurable (fun ω ↦ Z i ω * K (X i ω / h)) P :=
    ((hZ i).aemeasurable.mul (hK.comp_aemeasurable ((hX i).div_const h))).aestronglyMeasurable
  refine ((hZ i).norm.const_mul M_K).mono' hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm M_K]
  exact mul_le_mul_of_nonneg_left (hM_K _) (abs_nonneg _)

/-- Square-integrability of `ProbabilityTheory.randomSmoothedMean` when $Z_i \in L^2(P)$ and $K$
is bounded and measurable. -/
lemma memLp_randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω]
    {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {P : Measure Ω} (hZ : ∀ i, MemLp (Z i) 2 P)
    (hX : ∀ i, AEMeasurable (X i) P) (hK : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K) (h : ℝ) (n : ℕ) :
    MemLp (randomSmoothedMean Z X K h P n) 2 P := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have hterm : ∀ i ∈ Finset.range n, MemLp (fun ω ↦ Z i ω * K (X i ω / h)) 2 P := by
    intro i _
    have hae : AEStronglyMeasurable (fun ω ↦ Z i ω * K (X i ω / h)) P :=
      ((hZ i).aemeasurable.mul (hK.comp_aemeasurable ((hX i).div_const h))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hae]
    refine ((hZ i).integrable_sq.const_mul (M_K ^ 2)).mono' (hae.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (M_K ^ 2)]
    have hsq : K (X i ω / h) ^ 2 ≤ M_K ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM_K _) 2
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω * K (X i ω / h)) 2 P := by
    simpa only [Finset.sum_apply] using memLp_finsetSum (Finset.range n) hterm
  rw [randomSmoothedMean_def]
  exact hsum.const_mul (((n : ℝ) * ∫ ω', K (X 0 ω' / h) ∂P)⁻¹)

end Definitions

/-! ### Kernel Moment and Second-Order Bias Asymptotics -/

section KernelAsymptotics

private lemma tendsto_inv_mul_integral_kernel_pow_pdf_aux {K f : ℝ → ℝ}
    (hK_int : Integrable K volume) (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K)
    {q : ℕ} (hq : 1 ≤ q)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∃ M_f, ∀ᵐ x ∂volume, |f x| ≤ M_f)
    (hf_cont : ContinuousAt f 0)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (h n)⁻¹ * ∫ x, K (x / h n) ^ q * f x) atTop
      (𝓝 (f 0 * kernelMomentConst K q)) := by
  have hKq : Integrable (fun u ↦ K u ^ q) volume :=
    integrable_pow_of_integrable_of_bound hK_int hK_bdd hq
  obtain ⟨M_f, hM_f⟩ := hf_bdd
  have heq : ∀ n, (h n)⁻¹ * ∫ x, K (x / h n) ^ q * f x =
      ∫ u, K u ^ q * f (h n * u) := fun n ↦ by
    have hhn : h n ≠ 0 := (hh_pos n).ne'
    have hfn : (fun x ↦ K (x / h n) ^ q * f x) =
        fun x ↦ (fun u ↦ K u ^ q * f (h n * u)) (x / h n) := by
      ext x
      dsimp only
      rw [mul_div_cancel₀ _ hhn]
    rw [hfn, Measure.integral_comp_div (fun u ↦ K u ^ q * f (h n * u)) (h n),
      abs_of_pos (hh_pos n), smul_eq_mul, inv_mul_cancel_left₀ hhn]
  simp_rw [heq]
  have hlim : f 0 * kernelMomentConst K q = ∫ u, K u ^ q * f 0 := by
    rw [integral_mul_const, kernelMomentConst_def, mul_comm]
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ M_f * ‖K u ^ q‖)
    (fun n ↦ ?_) (hKq.norm.const_mul M_f) (fun n ↦ ?_) (ae_of_all _ fun u ↦ ?_)
  · have hqmp := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (hh_pos n).ne'
    exact hKq.aestronglyMeasurable.mul (hf_meas.comp_quasiMeasurePreserving hqmp)
  · have hqmp := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (hh_pos n).ne'
    filter_upwards [hqmp.ae hM_f] with u hu
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M_f]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  · have hmul : Tendsto (fun n ↦ h n * u) atTop (𝓝 0) := by
      simpa using hh_zero.mul_const u
    exact tendsto_const_nhds.mul (hf_cont.tendsto.comp hmul)

/-- **Rescaled kernel moment convergence.** For a bounded integrable kernel $K$, exponent
$q \ge 1$, bounded a.e.\ strongly measurable density $f$ continuous at $0$, and positive
bandwidths $h_n \to 0$, $h_n^{-1} \int_{\mathbb{R}} K(x / h_n)^q f(x)\,\mathrm{d}x \to
f(0) \int_{\mathbb{R}} K(u)^q\,\mathrm{d}u$. -/
theorem tendsto_inv_mul_integral_kernel_pow_pdf {K f : ℝ → ℝ}
    (hK_int : Integrable K volume) (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K)
    {q : ℕ} (hq : 1 ≤ q)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∃ M_f, ∀ᵐ x ∂volume, |f x| ≤ M_f)
    (hf_cont : ContinuousAt f 0)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (h n)⁻¹ * ∫ x, K (x / h n) ^ q * f x) atTop
      (𝓝 (f 0 * kernelMomentConst K q)) :=
  tendsto_inv_mul_integral_kernel_pow_pdf_aux hK_int hK_bdd hq hf_meas hf_bdd hf_cont hh_pos hh_zero

private lemma hasDerivAt_taylor_two_bound {f f' : ℝ → ℝ} {f''₀ δ₀ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hderiv : ∀ x, |x| < δ₀ → HasDerivAt f (f' x) x)
    (hf'_deriv : HasDerivAt f' f''₀ 0) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ δ₀ ∧ ∀ y, |y| < δ →
      |f y - f 0 - y * f' 0 - f''₀ / 2 * y ^ 2| ≤ ε * y ^ 2 := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf'_deriv
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope ε hε))
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁_pos, min_le_left _ _, fun y hy ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ f x - f 0 - x * f' 0 - f''₀ / 2 * x ^ 2
  let g' : ℝ → ℝ := fun x ↦ f' x - f' 0 - f''₀ * x
  have hg : ∀ x, |x| < min δ₀ δ₁ → HasDerivAt g (g' x) x := fun x hx ↦ by
    have hfx : HasDerivAt f (f' x) x := hderiv x (hx.trans_le (min_le_left _ _))
    have hlin : HasDerivAt (fun t ↦ f 0 + t * f' 0) (0 + 1 * f' 0) x :=
      (hasDerivAt_const x (f 0)).add ((hasDerivAt_id x).mul_const (f' 0))
    have hsq : HasDerivAt (fun t ↦ f''₀ / 2 * t ^ 2) (f''₀ / 2 * (2 * x ^ 1)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (f''₀ / 2))
    have hsub : HasDerivAt (fun t ↦ f t - (f 0 + t * f' 0) - f''₀ / 2 * t ^ 2)
        (f' x - (0 + 1 * f' 0) - f''₀ / 2 * (2 * x ^ 1)) x :=
      (hfx.sub hlin).sub hsq
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp only [g]; ring
    · dsimp only [g']; ring
  have hg'_bound : ∀ x, |x| < min δ₀ δ₁ → |g' x| ≤ ε * |x| := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [g']
    · have hx1 : dist x 0 < δ₁ := by
        simpa [Real.dist_eq] using hx.trans_le (min_le_right _ _)
      have hdist : dist (x⁻¹ * (f' x - f' 0)) f''₀ < ε := by
        simpa [smul_eq_mul, zero_add] using hδ₁ hx1 hx0
      rw [Real.dist_eq] at hdist
      have hmul : |x| * |x⁻¹ * (f' x - f' 0) - f''₀| < |x| * ε :=
        mul_lt_mul_of_pos_left hdist (abs_pos.mpr hx0)
      rw [← abs_mul] at hmul
      have heq : x * (x⁻¹ * (f' x - f' 0) - f''₀) = g' x := by
        dsimp only [g']; field_simp [hx0]
      rw [heq] at hmul
      linarith [mul_comm |x| ε]
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hcont : ContinuousOn g (Set.Icc y 0) := fun x hx ↦
      (hg x (by
        have hx_abs : |x| ≤ |y| := abs_le.mpr ⟨by linarith [hx.1, abs_of_neg hy_neg],
          by linarith [hx.2, abs_nonneg y]⟩
        exact hx_abs.trans_lt hy)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo y 0, HasDerivAt g (g' x) x := fun x hx ↦
      hg x (by
        have hx_abs : |x| ≤ |y| := abs_le.mpr ⟨by linarith [hx.1, abs_of_neg hy_neg],
          by linarith [hx.2, abs_nonneg y]⟩
        exact hx_abs.trans_lt hy)
    obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hy_neg hcont hdiff
    have hg0 : g 0 = 0 := by simp [g]
    have hgy : g y = y * g' ξ := by
      have hsub : 0 - y ≠ 0 := sub_ne_zero.mpr hy_neg.ne'
      have h1 : g' ξ * (0 - y) = g 0 - g y := (eq_div_iff hsub).mp hslope_eq
      rw [hg0] at h1
      linarith
    have hξ_lt : |ξ| < min δ₀ δ₁ :=
      (abs_lt.mpr ⟨by linarith [(abs_lt.mp hy).1, hξ.1], by linarith [hξ.2, lt_min hδ₀ hδ₁_pos]⟩)
    have hξ_le_y : |ξ| ≤ |y| := by
      rw [abs_of_neg hξ.2, abs_of_neg hy_neg]; linarith [hξ.1]
    calc |g y| = |y| * |g' ξ| := by rw [hgy, abs_mul]
      _ ≤ |y| * (ε * |ξ|) := mul_le_mul_of_nonneg_left (hg'_bound ξ hξ_lt) (abs_nonneg y)
      _ ≤ |y| * (ε * |y|) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hξ_le_y hε.le) (abs_nonneg y)
      _ = ε * y ^ 2 := by rw [← sq_abs y]; ring
  · simp
  · have hcont : ContinuousOn g (Set.Icc 0 y) := fun x hx ↦
      (hg x (by
        have hx_abs : |x| ≤ y := abs_le.mpr ⟨by linarith [hx.1, hy_pos], hx.2⟩
        exact hx_abs.trans_lt
          (by simpa [abs_of_pos hy_pos] using hy))).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 y, HasDerivAt g (g' x) x := fun x hx ↦
      hg x (by
        have hx_abs : |x| ≤ y := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
        exact hx_abs.trans_lt (by simpa [abs_of_pos hy_pos] using hy))
    obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hy_pos hcont hdiff
    have hg0 : g 0 = 0 := by simp [g]
    have hgy : g y = y * g' ξ := by
      have hsub : y - 0 ≠ 0 := sub_ne_zero.mpr hy_pos.ne'
      have h1 : g' ξ * (y - 0) = g y - g 0 := (eq_div_iff hsub).mp hslope_eq
      rw [hg0] at h1
      linarith
    have hξ_lt : |ξ| < min δ₀ δ₁ := by
      rw [abs_of_pos hξ.1]
      exact hξ.2.trans (by simpa [abs_of_pos hy_pos] using hy)
    have hξ_le_y : |ξ| ≤ y := by rw [abs_of_pos hξ.1]; exact hξ.2.le
    calc |g y| = |y| * |g' ξ| := by rw [hgy, abs_mul]
      _ ≤ y * (ε * |ξ|) := by
          rw [abs_of_pos hy_pos]; exact mul_le_mul_of_nonneg_left (hg'_bound ξ hξ_lt) hy_pos.le
      _ ≤ y * (ε * y) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hξ_le_y hε.le) hy_pos.le
      _ = ε * y ^ 2 := by ring

/-- **Second-order kernel bias limit.** For a second-order smoothing kernel $K$, bounded a.e.\
strongly measurable $f$ differentiable on a neighborhood of $0$ with derivative $f'$ differentiable
at $0$ with derivative $f''_0$, and positive bandwidths $h_n \to 0$,
$h_n^{-2} (h_n^{-1} \int_{\mathbb{R}} K(x / h_n) f(x)\,\mathrm{d}x - f(0)) \to
\frac{1}{2} f''_0 \int_{\mathbb{R}} u^2 K(u)\,\mathrm{d}u$. -/
theorem tendsto_second_order_bias_kernel_pdf {K f f' : ℝ → ℝ} {f''₀ : ℝ}
    (hK : IsSecondOrderKernel K) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∃ M_f, ∀ᵐ x ∂volume, |f x| ≤ M_f)
    (hf_deriv : ∀ᶠ x in 𝓝 0, HasDerivAt f (f' x) x)
    (hf'_deriv : HasDerivAt f' f''₀ 0)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (h n)⁻¹ ^ 2 * ((h n)⁻¹ * (∫ x, K (x / h n) * f x) - f 0)) atTop
      (𝓝 (f''₀ * (∫ u, u ^ 2 * K u) / 2)) := by
  obtain ⟨M_f, hM_f⟩ := hf_bdd
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hf_deriv
  have h_diff_on : ∀ x, |x| < δ₀ → HasDerivAt f (f' x) x := fun x hx ↦
    hδ₀ (by simpa [Real.dist_eq] using hx)
  obtain ⟨δ, hδ_pos, hδ_le, h_taylor_one⟩ :=
    hasDerivAt_taylor_two_bound hδ₀_pos h_diff_on hf'_deriv zero_lt_one
  have hcont0 : ContinuousAt f 0 := (h_diff_on 0 (by simpa using hδ₀_pos)).continuousAt
  have hf0 : |f 0| ≤ M_f := by
    by_contra! hlt
    have hnhds : {x : ℝ | M_f < |f x|} ∈ 𝓝 0 :=
      (continuous_abs.continuousAt.comp hcont0).eventually (lt_mem_nhds hlt)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hpos : 0 < volume (Metric.ball (0 : ℝ) r) := by rw [Real.volume_ball]; positivity
    have hzero : volume (Metric.ball (0 : ℝ) r) = 0 :=
      measure_mono_null (fun x hx ↦ not_le.mpr (hsub hx)) (ae_iff.mp hM_f)
    exact hpos.ne' hzero
  let C : ℝ := max (1 + |f''₀| / 2) (2 * M_f / δ ^ 2 + |f' 0| / δ)
  have hM_f0 : 0 ≤ M_f := (abs_nonneg _).trans hf0
  have h_rem_bound : ∀ y, |f y| ≤ M_f → |f y - f 0 - y * f' 0| ≤ C * y ^ 2 := fun y hy ↦ by
    by_cases hy_small : |y| < δ
    · have h1 := h_taylor_one y hy_small
      have htri := abs_add_le (f y - f 0 - y * f' 0 - f''₀ / 2 * y ^ 2) (f''₀ / 2 * y ^ 2)
      rw [sub_add_cancel] at htri
      have h2 : |f''₀ / 2 * y ^ 2| = |f''₀| / 2 * y ^ 2 := by
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg y)]
      have hC1 : 1 + |f''₀| / 2 ≤ C := le_max_left _ _
      nlinarith [sq_nonneg y]
    · have hy_ge : δ ≤ |y| := not_lt.mp hy_small
      have htri : |f y - f 0 - y * f' 0| ≤ |f y| + |f 0| + |y| * |f' 0| := by
        have h1 := abs_sub (f y - f 0) (y * f' 0)
        have h2 := abs_sub (f y) (f 0)
        rw [abs_mul] at h1
        linarith
      have hδ2 : δ ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ hδ_pos.le hy_ge 2
      have h_m : 2 * M_f ≤ (2 * M_f / δ ^ 2) * y ^ 2 := by
        calc 2 * M_f = (2 * M_f / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
          _ ≤ (2 * M_f / δ ^ 2) * y ^ 2 := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h_d : |y| * |f' 0| ≤ (|f' 0| / δ) * y ^ 2 := by
        have hdy : δ * |y| ≤ y ^ 2 := by
          rw [← sq_abs y, sq]
          exact mul_le_mul_of_nonneg_right hy_ge (abs_nonneg y)
        calc |y| * |f' 0| = (|f' 0| / δ) * (δ * |y|) := by field_simp [hδ_pos.ne']
          _ ≤ (|f' 0| / δ) * y ^ 2 := mul_le_mul_of_nonneg_left hdy (by positivity)
      have hC2 : 2 * M_f / δ ^ 2 + |f' 0| / δ ≤ C := le_max_right _ _
      calc |f y - f 0 - y * f' 0| ≤ 2 * M_f + |y| * |f' 0| := by linarith
        _ ≤ (2 * M_f / δ ^ 2 + |f' 0| / δ) * y ^ 2 := by linarith
        _ ≤ C * y ^ 2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg y)
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let F : ℕ → ℝ → ℝ := fun n u ↦
    K u * ((h n)⁻¹ ^ 2 * (f (h n * u) - f 0 - h n * u * f' 0))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hqmp := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (hh_pos n).ne'
    have hf_comp : AEStronglyMeasurable (fun u ↦ f (h n * u)) volume :=
      hf_meas.comp_quasiMeasurePreserving hqmp
    have hlin : AEStronglyMeasurable (fun u ↦ h n * u * f' 0) volume :=
      ((continuous_const.mul continuous_id).mul continuous_const).aestronglyMeasurable
    exact hK.integrable.aestronglyMeasurable.mul
      (((hf_comp.sub aestronglyMeasurable_const).sub hlin).const_mul _)
  have hF_dom : ∀ n, ∀ᵐ u ∂volume, ‖F n u‖ ≤ C * ‖u ^ 2 * K u‖ := fun n ↦ by
    have hqmp := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (hh_pos n).ne'
    filter_upwards [hqmp.ae hM_f] with u hu
    have hhn : h n ≠ 0 := (hh_pos n).ne'
    have hrb := h_rem_bound (h n * u) hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h n)⁻¹),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc |K u| * ((h n)⁻¹ ^ 2 * |f (h n * u) - f 0 - h n * u * f' 0|)
        ≤ |K u| * ((h n)⁻¹ ^ 2 * (C * (h n * u) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrb (sq_nonneg _)) (abs_nonneg _)
      _ = C * (u ^ 2 * |K u|) := by
          rw [mul_pow]
          have hcancel : (h n)⁻¹ ^ 2 * h n ^ 2 = 1 := by field_simp [hhn]
          calc |K u| * ((h n)⁻¹ ^ 2 * (C * (h n ^ 2 * u ^ 2)))
              = C * (u ^ 2 * |K u|) * ((h n)⁻¹ ^ 2 * h n ^ 2) := by ring
            _ = C * (u ^ 2 * |K u|) := by rw [hcancel, mul_one]
  have hF_int : ∀ n, Integrable (F n) volume := fun n ↦
    (hK.integrable_sq_mul.norm.const_mul C).mono' (hF_meas n) (hF_dom n)
  have heq : ∀ n, (h n)⁻¹ ^ 2 * ((h n)⁻¹ * (∫ x, K (x / h n) * f x) - f 0) =
      ∫ u, F n u := fun n ↦ by
    have hhn : h n ≠ 0 := (hh_pos n).ne'
    have hcomp : (h n)⁻¹ * (∫ x, K (x / h n) * f x) = ∫ u, K u * f (h n * u) := by
      have hfn : (fun x ↦ K (x / h n) * f x) =
          fun x ↦ (fun u ↦ K u * f (h n * u)) (x / h n) := by
        ext x; dsimp only; rw [mul_div_cancel₀ _ hhn]
      rw [hfn, Measure.integral_comp_div (fun u ↦ K u * f (h n * u)) (h n),
        abs_of_pos (hh_pos n), smul_eq_mul, inv_mul_cancel_left₀ hhn]
    have h0_int : Integrable (fun u ↦ K u * f 0) volume := hK.integrable.mul_const (f 0)
    have h1_int : Integrable (fun u ↦ K u * (h n * u * f' 0)) volume := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hK.integrable_id_mul.const_mul (h n * f' 0)
    have hrem_int : Integrable (fun u ↦ K u * (f (h n * u) - f 0 - h n * u * f' 0)) volume := by
      have hmul : (fun u ↦ K u * (f (h n * u) - f 0 - h n * u * f' 0)) =
          fun u ↦ h n ^ 2 * F n u := by
        ext u; dsimp only [F]; field_simp [hhn]
      rw [hmul]
      exact (hF_int n).const_mul (h n ^ 2)
    have h01_int : Integrable (fun u ↦ K u * (f (h n * u) - f 0 - h n * u * f' 0) +
        K u * f 0) volume := hrem_int.add h0_int
    have hsum_eq : (fun u ↦ K u * f (h n * u)) = fun u ↦
        K u * (f (h n * u) - f 0 - h n * u * f' 0) + K u * f 0 + K u * (h n * u * f' 0) := by
      ext u; ring
    have h_f0 : ∫ u, K u * f 0 = f 0 := by rw [integral_mul_const, hK.integral_eq_one, one_mul]
    have h_f1 : ∫ u, K u * (h n * u * f' 0) = 0 := by
      have hrew : (fun u ↦ K u * (h n * u * f' 0)) = fun u ↦ (h n * f' 0) * (u * K u) := by
        ext u; ring
      rw [hrew, integral_const_mul, hK.integral_id_mul_eq_zero, mul_zero]
    rw [hcomp, hsum_eq, integral_add h01_int h1_int, integral_add hrem_int h0_int,
      h_f0, h_f1, add_zero, add_sub_cancel_right]
    have hpull : (fun u ↦ F n u) =
        fun u ↦ (h n)⁻¹ ^ 2 * (K u * (f (h n * u) - f 0 - h n * u * f' 0)) := by
      ext u; dsimp only [F]; ring
    rw [hpull, integral_const_mul]
  simp_rw [heq]
  have hlim_eq : f''₀ * (∫ u, u ^ 2 * K u) / 2 = ∫ u, (f''₀ / 2) * (u ^ 2 * K u) := by
    rw [integral_const_mul]; ring
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ C * ‖u ^ 2 * K u‖)
    hF_meas (hK.integrable_sq_mul.norm.const_mul C) hF_dom (ae_of_all _ fun u ↦ ?_)
  by_cases hu0 : u = 0
  · subst hu0; simp [F]
  · rw [Metric.tendsto_nhds]
    intro η hη
    let ε' : ℝ := η / (|K u| * u ^ 2 + 1)
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ', hδ'_pos, _, h_tay⟩ :=
      hasDerivAt_taylor_two_bound hδ₀_pos h_diff_on hf'_deriv hε'
    have hmul0 : Tendsto (fun n ↦ h n * u) atTop (𝓝 0) := by simpa using hh_zero.mul_const u
    filter_upwards [(Metric.tendsto_nhds.mp hmul0) δ' hδ'_pos] with n hn
    have hlt : |h n * u| < δ' := by simpa [Real.dist_eq] using hn
    have hrem := h_tay (h n * u) hlt
    have hhn : h n ≠ 0 := (hh_pos n).ne'
    have hdiff_eq : F n u - f''₀ / 2 * (u ^ 2 * K u) =
        K u * ((h n)⁻¹ ^ 2 * (f (h n * u) - f 0 - h n * u * f' 0 - f''₀ / 2 * (h n * u) ^ 2)) := by
      dsimp only [F]
      field_simp [hhn]
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h n)⁻¹)]
    calc |K u| * ((h n)⁻¹ ^ 2 * |f (h n * u) - f 0 - h n * u * f' 0 - f''₀ / 2 * (h n * u) ^ 2|)
        ≤ |K u| * ((h n)⁻¹ ^ 2 * (ε' * (h n * u) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem (sq_nonneg _)) (abs_nonneg _)
      _ = (|K u| * u ^ 2) * ε' := by
          rw [mul_pow]
          have hcancel : (h n)⁻¹ ^ 2 * h n ^ 2 = 1 := by field_simp [hhn]
          calc |K u| * ((h n)⁻¹ ^ 2 * (ε' * (h n ^ 2 * u ^ 2)))
              = (|K u| * u ^ 2) * ε' * ((h n)⁻¹ ^ 2 * h n ^ 2) := by ring
            _ = (|K u| * u ^ 2) * ε' := by rw [hcancel, mul_one]
      _ < (|K u| * u ^ 2 + 1) * ε' := by
          exact mul_lt_mul_of_pos_right (lt_add_one _) hε'
      _ = η := by dsimp only [ε']; field_simp

end KernelAsymptotics

/-! ### Finite-Sample Expectation, Exact Variance, and Mean Squared Error -/

section VarianceAndMSE

private lemma indepFun_comp_path_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z X : ℕ → Ω → ℝ} (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (φ ψ : (ℕ → ℝ) → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (fun i ↦ Z i ω)) (fun ω ↦ ψ (fun i ↦ X i ω)) P :=
  hind_ZX.comp hφ hψ

private lemma integrable_kernel_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {K : ℝ → ℝ} (hK : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K) (h : ℝ) :
    Integrable (fun ω ↦ K (X ω / h)) P := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  exact Integrable.of_bound (hK.comp_aemeasurable (hX.div_const h)).aestronglyMeasurable M_K
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM_K _)

private lemma memLp_kernel_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {K : ℝ → ℝ} (hK : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K) (h : ℝ) :
    MemLp (fun ω ↦ K (X ω / h)) 2 P := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have hae : AEStronglyMeasurable (fun ω ↦ K (X ω / h)) P :=
    (hK.comp_aemeasurable (hX.div_const h)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hae]
  refine Integrable.of_bound (hae.pow 2) (M_K ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM_K _) 2

private lemma memLp_mul_kernel_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z X : Ω → ℝ} (hZ : MemLp Z 2 P) (hX : AEMeasurable X P) {K : ℝ → ℝ} (hK : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K) (h : ℝ) :
    MemLp (fun ω ↦ Z ω * K (X ω / h)) 2 P := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have hae : AEStronglyMeasurable (fun ω ↦ Z ω * K (X ω / h)) P :=
    (hZ.aemeasurable.mul (hK.comp_aemeasurable (hX.div_const h))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hae]
  refine (hZ.integrable_sq.const_mul (M_K ^ 2)).mono' (hae.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (M_K ^ 2)]
  have hsq : K (X ω / h) ^ 2 ≤ M_K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM_K _) 2
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

/-- Expresses the $q$-th kernel moment $\mathbb{E}[K(X / h)^q]$ as a Lebesgue integral against the
density $f$ of $X$. -/
theorem integral_kernel_pow_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f K : ℝ → ℝ} (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hK_meas : Measurable K) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (q : ℕ) (h : ℝ) :
    ∫ ω, K (X ω / h) ^ q ∂P = ∫ x, K (x / h) ^ q * f x := by
  have hm : Measurable (fun x : ℝ ↦ K (x / h) ^ q) :=
    (hK_meas.comp (measurable_id.div measurable_const)).pow_const q
  rw [← integral_map hX.aemeasurable hm.aestronglyMeasurable, hX.map_eq,
    TauCeti.Probability.integral_withDensity_ofReal hf_int.aemeasurable (ae_of_all _ hf_nonneg)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, mul_comm]

/-- Rescaled bandwidth moment convergence $h_n^{-1} \mathbb{E}[K(X / h_n)^q] \to f(0) \int K^q$
for an auxiliary variable $X$ with bounded integrable density $f$ continuous at $0$. -/
theorem tendsto_inv_bw_integral_kernel_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ}
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K) (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ ↦ (h n)⁻¹ * ∫ ω, K (X ω / h n) ^ q ∂P) atTop
      (𝓝 (f 0 * kernelMomentConst K q)) := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  obtain ⟨M_f, hM_f⟩ := hf_bdd
  have h1 := tendsto_inv_mul_integral_kernel_pow_pdf hK.integrable
    ⟨M_K, fun u ↦ (abs_of_nonneg (hK.nonneg u)).trans_le (hM_K u)⟩ hq
    hf_int.aestronglyMeasurable
    ⟨M_f, ae_of_all _ fun x ↦ (abs_of_nonneg (hf_nonneg x)).trans_le (hM_f x)⟩
    hf_cont hh_pos hh_zero
  exact h1.congr fun n ↦ by rw [integral_kernel_pow_hasLaw hX hK_meas hf_nonneg hf_int q (h n)]

/-- **Finite-sample unbiasedness of `ProbabilityTheory.randomSmoothedMean`.** For $n > 0$, under a
stationary integrable process $Z$, identically distributed auxiliary variables $X$ independent of
$Z$, and a bounded measurable kernel $K$ with $\mathbb{E}[K(X_0 / h)] \ne 0$,
$\mathbb{E}[\hat{\mu}_{n, h}] = \mathbb{E}[Z_0]$. -/
theorem integral_randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {h : ℝ} {n : ℕ}
    (hn : 0 < n) (hZ_stat : IsStationaryProcess Z P) (hZ0 : Integrable (Z 0) P)
    (hX_id : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK : Measurable K) (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K)
    (hden : ∫ ω', K (X 0 ω' / h) ∂P ≠ 0) :
    ∫ ω, randomSmoothedMean Z X K h P n ω ∂P = ∫ ω, Z 0 ω ∂P := by
  have hZ_int : ∀ i, Integrable (Z i) P := fun i ↦ (hZ_stat.integrable_iff i).mpr hZ0
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX_id i).aemeasurable_fst
  have hterm_int : ∀ i ∈ Finset.range n, Integrable (fun ω ↦ Z i ω * K (X i ω / h)) P :=
    fun i _ ↦ by
      have hind_i : (Z i) ⟂ᵢ[P] (fun ω ↦ K (X i ω / h)) :=
        indepFun_comp_path_left hind_ZX (fun z ↦ z i) (fun x ↦ K (x i / h))
          (measurable_pi_apply i) (hK.comp ((measurable_pi_apply i).div measurable_const))
      exact IndepFun.integrable_mul hind_i (hZ_int i)
        (integrable_kernel_coord (hX_aem i) hK hK_bdd h)
  have hterm_eq : ∀ i ∈ Finset.range n,
      ∫ ω, Z i ω * K (X i ω / h) ∂P = (∫ ω, Z 0 ω ∂P) * ∫ ω', K (X 0 ω' / h) ∂P := fun i _ ↦ by
    have hind_i : (Z i) ⟂ᵢ[P] (fun ω ↦ K (X i ω / h)) :=
      indepFun_comp_path_left hind_ZX (fun z ↦ z i) (fun x ↦ K (x i / h))
        (measurable_pi_apply i) (hK.comp ((measurable_pi_apply i).div measurable_const))
    have hK_aem : AEStronglyMeasurable (fun ω ↦ K (X i ω / h)) P :=
      (hK.comp_aemeasurable ((hX_aem i).div_const h)).aestronglyMeasurable
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_i (hZ_int i).aestronglyMeasurable hK_aem,
      hZ_stat.integral_eq i]
    have hid_K : IdentDistrib (fun ω ↦ K (X i ω / h)) (fun ω ↦ K (X 0 ω / h)) P P :=
      (hX_id i).comp (hK.comp (measurable_id.div measurable_const))
    rw [hid_K.integral_eq]
  rw [randomSmoothedMean_def, integral_const_mul, integral_finsetSum (Finset.range n) hterm_int,
    Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne, hden]

/-- **Exact finite-sample variance decomposition** for `ProbabilityTheory.randomSmoothedMean`:
when $Z$ is strictly stationary in $L^2(P)$, $X$ is i.i.d.\ independent of $Z$, and $K$ is
bounded and measurable with $\mathbb{E}[K(X_0 / h)] \ne 0$,
$\mathrm{Var}(\hat{\mu}_{n, h}) = \mathrm{Var}(n^{-1} \sum_{i = 0}^{n - 1} Z_i) +
n^{-1} \mathbb{E}[Z_0^2] \mathrm{Var}(K(X_0 / h)) / \mathbb{E}[K(X_0 / h)]^2$. -/
theorem variance_randomSmoothedMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {h : ℝ} {n : ℕ}
    (hZ_stat : IsStationaryProcess Z P) (hZ0 : MemLp (Z 0) 2 P)
    (hX_indep : iIndepFun X P) (hX_id : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK : Measurable K) (hK_bdd : ∃ M_K, ∀ u, |K u| ≤ M_K)
    (hden : ∫ ω', K (X 0 ω' / h) ∂P ≠ 0) :
    Var[randomSmoothedMean Z X K h P n; P] =
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] +
        (n : ℝ)⁻¹ * (∫ ω, Z 0 ω ^ 2 ∂P) * Var[fun ω ↦ K (X 0 ω / h); P] /
          (∫ ω', K (X 0 ω' / h) ∂P) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [randomSmoothedMean_def]
  have hZ_mem : ∀ i, MemLp (Z i) 2 P := fun i ↦ (hZ_stat.memLp_iff i 2).mpr hZ0
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX_id i).aemeasurable_fst
  let a : ℝ := ∫ ω', K (X 0 ω' / h) ∂P
  let b : ℝ := ∫ ω', K (X 0 ω' / h) ^ 2 ∂P
  let W : ℕ → Ω → ℝ := fun i ω ↦ Z i ω * K (X i ω / h)
  have hW_mem : ∀ i, MemLp (W i) 2 P := fun i ↦
    memLp_mul_kernel_coord (hZ_mem i) (hX_aem i) hK hK_bdd h
  have hK0_mem : MemLp (fun ω ↦ K (X 0 ω / h)) 2 P :=
    memLp_kernel_coord (hX_aem 0) hK hK_bdd h
  have ha_eq : ∀ i, ∫ ω, K (X i ω / h) ∂P = a := fun i ↦
    ((hX_id i).comp (hK.comp (measurable_id.div measurable_const))).integral_eq
  have hb_eq : ∀ i, ∫ ω, K (X i ω / h) ^ 2 ∂P = b := fun i ↦
    ((hX_id i).comp ((continuous_pow 2).measurable.comp
      (hK.comp (measurable_id.div measurable_const)))).integral_eq
  have hEZ_sq : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = ∫ ω, Z 0 ω ^ 2 ∂P := fun i ↦
    ((hZ_stat.identDistrib_coord i).comp (continuous_pow 2).measurable).integral_eq
  have hEW : ∀ i, ∫ ω, W i ω ∂P = (∫ ω, Z 0 ω ∂P) * a := fun i ↦ by
    have hind_i : (Z i) ⟂ᵢ[P] (fun ω ↦ K (X i ω / h)) :=
      indepFun_comp_path_left hind_ZX (fun z ↦ z i) (fun x ↦ K (x i / h))
        (measurable_pi_apply i) (hK.comp ((measurable_pi_apply i).div measurable_const))
    have hK_aem : AEStronglyMeasurable (fun ω ↦ K (X i ω / h)) P :=
      (hK.comp_aemeasurable ((hX_aem i).div_const h)).aestronglyMeasurable
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_i (hZ_mem i).aestronglyMeasurable hK_aem,
      hZ_stat.integral_eq i, ha_eq i]
  have hcov_ne : ∀ i j, i ≠ j → cov[W i, W j; P] = a ^ 2 * cov[Z i, Z j; P] := fun i j hij ↦ by
    have hφ : Measurable (fun z : ℕ → ℝ ↦ z i * z j) :=
      (measurable_pi_apply i).fun_mul (measurable_pi_apply j)
    have hψ : Measurable (fun x : ℕ → ℝ ↦ K (x i / h) * K (x j / h)) :=
      (hK.comp ((measurable_pi_apply i).div measurable_const)).fun_mul
        (hK.comp ((measurable_pi_apply j).div measurable_const))
    have hind_ij : (fun ω ↦ Z i ω * Z j ω) ⟂ᵢ[P]
        (fun ω ↦ K (X i ω / h) * K (X j ω / h)) :=
      indepFun_comp_path_left hind_ZX _ _ hφ hψ
    have hZ_aesm : AEStronglyMeasurable (fun ω ↦ Z i ω * Z j ω) P :=
      ((hZ_mem i).aemeasurable.mul (hZ_mem j).aemeasurable).aestronglyMeasurable
    have hK_aesm : AEStronglyMeasurable (fun ω ↦ K (X i ω / h) * K (X j ω / h)) P :=
      ((hK.comp_aemeasurable ((hX_aem i).div_const h)).mul
        (hK.comp_aemeasurable ((hX_aem j).div_const h))).aestronglyMeasurable
    have hK_ind : (fun ω ↦ K (X i ω / h)) ⟂ᵢ[P] (fun ω ↦ K (X j ω / h)) :=
      (hX_indep.indepFun hij).comp (hK.comp (measurable_id.div measurable_const))
        (hK.comp (measurable_id.div measurable_const))
    have hEK_prod : ∫ ω, K (X i ω / h) * K (X j ω / h) ∂P = a ^ 2 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hK_ind
        (hK.comp_aemeasurable ((hX_aem i).div_const h)).aestronglyMeasurable
        (hK.comp_aemeasurable ((hX_aem j).div_const h)).aestronglyMeasurable,
        ha_eq i, ha_eq j, sq]
    have hEWW : ∫ ω, W i ω * W j ω ∂P = (∫ ω, Z i ω * Z j ω ∂P) * a ^ 2 := by
      have hrew : (fun ω ↦ W i ω * W j ω) =
          fun ω ↦ (Z i ω * Z j ω) * (K (X i ω / h) * K (X j ω / h)) := funext fun ω ↦ by
        dsimp only [W]; ring
      rw [hrew, IndepFun.integral_fun_mul_eq_mul_integral hind_ij hZ_aesm hK_aesm, hEK_prod]
    rw [covariance_eq_sub (hW_mem i) (hW_mem j), covariance_eq_sub (hZ_mem i) (hZ_mem j)]
    simp only [Pi.mul_apply]
    rw [hEWW, hEW i, hEW j, hZ_stat.integral_eq i, hZ_stat.integral_eq j]
    ring
  have hcov_eq : ∀ i, cov[W i, W i; P] =
      a ^ 2 * cov[Z i, Z i; P] + (∫ ω, Z 0 ω ^ 2 ∂P) * (b - a ^ 2) := fun i ↦ by
    have hφ : Measurable (fun z : ℕ → ℝ ↦ z i ^ 2) :=
      (measurable_pi_apply i).pow_const 2
    have hψ : Measurable (fun x : ℕ → ℝ ↦ K (x i / h) ^ 2) :=
      (hK.comp ((measurable_pi_apply i).div measurable_const)).pow_const 2
    have hind_sq : (fun ω ↦ Z i ω ^ 2) ⟂ᵢ[P] (fun ω ↦ K (X i ω / h) ^ 2) :=
      indepFun_comp_path_left hind_ZX _ _ hφ hψ
    have hZ2_aesm : AEStronglyMeasurable (fun ω ↦ Z i ω ^ 2) P :=
      ((hZ_mem i).aemeasurable.pow_const 2).aestronglyMeasurable
    have hK2_aesm : AEStronglyMeasurable (fun ω ↦ K (X i ω / h) ^ 2) P :=
      ((hK.comp_aemeasurable ((hX_aem i).div_const h)).pow_const 2).aestronglyMeasurable
    have hEW2 : ∫ ω, W i ω ^ 2 ∂P = (∫ ω, Z 0 ω ^ 2 ∂P) * b := by
      have hrew : (fun ω ↦ W i ω ^ 2) = fun ω ↦ Z i ω ^ 2 * K (X i ω / h) ^ 2 :=
        funext fun ω ↦ by dsimp only [W]; ring
      rw [hrew, IndepFun.integral_fun_mul_eq_mul_integral hind_sq hZ2_aesm hK2_aesm, hEZ_sq i,
        hb_eq i]
    rw [covariance_eq_sub (hW_mem i) (hW_mem i), covariance_eq_sub (hZ_mem i) (hZ_mem i)]
    simp only [Pi.mul_apply, ← sq]
    rw [hEW2, hEW i, hEZ_sq i, hZ_stat.integral_eq i]
    ring
  have hvar_W_sum : Var[fun ω ↦ ∑ i ∈ Finset.range n, W i ω; P] =
      a ^ 2 * Var[fun ω ↦ ∑ i ∈ Finset.range n, Z i ω; P] +
        (n : ℝ) * (∫ ω, Z 0 ω ^ 2 ∂P) * (b - a ^ 2) := by
    rw [variance_fun_sum' (fun i _ ↦ hW_mem i), variance_fun_sum' (fun i _ ↦ hZ_mem i)]
    have hrow : ∀ i ∈ Finset.range n,
        ∑ j ∈ Finset.range n, cov[W i, W j; P] =
          a ^ 2 * ∑ j ∈ Finset.range n, cov[Z i, Z j; P] +
            (∫ ω, Z 0 ω ^ 2 ∂P) * (b - a ^ 2) := fun i hi ↦ by
      have hsplit_W : ∑ j ∈ Finset.range n, cov[W i, W j; P] =
          ∑ j ∈ Finset.range n, (a ^ 2 * cov[Z i, Z j; P] +
            if j = i then (∫ ω, Z 0 ω ^ 2 ∂P) * (b - a ^ 2) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [hcov_eq j]
        · simp [hji, hcov_ne i j (Ne.symm hji)]
      rw [hsplit_W, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp [hi]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hvar_K0 : Var[fun ω ↦ K (X 0 ω / h); P] = b - a ^ 2 := by
    rw [variance_eq_sub hK0_mem]; rfl
  have hLHS : Var[randomSmoothedMean Z X K h P n; P] =
      ((n : ℝ) * a)⁻¹ ^ 2 * Var[fun ω ↦ ∑ i ∈ Finset.range n, W i ω; P] := by
    have hrew : randomSmoothedMean Z X K h P n =
        fun ω ↦ ((n : ℝ) * a)⁻¹ * ∑ i ∈ Finset.range n, W i ω := by
      ext ω; simp [randomSmoothedMean_apply, a, W]
    rw [hrew, variance_const_mul]
  have hRHS1 : Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] =
      (n : ℝ)⁻¹ ^ 2 * Var[fun ω ↦ ∑ i ∈ Finset.range n, Z i ω; P] :=
    variance_const_mul _ _ _
  rw [hLHS, hvar_W_sum, hRHS1, hvar_K0]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have ha_ne : a ≠ 0 := hden
  change ((n : ℝ) * a)⁻¹ ^ 2 *
      (a ^ 2 * Var[fun ω ↦ ∑ i ∈ Finset.range n, Z i ω; P] +
        (n : ℝ) * (∫ ω, Z 0 ω ^ 2 ∂P) * (b - a ^ 2)) =
    (n : ℝ)⁻¹ ^ 2 * Var[fun ω ↦ ∑ i ∈ Finset.range n, Z i ω; P] +
      (n : ℝ)⁻¹ * (∫ ω, Z 0 ω ^ 2 ∂P) * (b - a ^ 2) / a ^ 2
  simp only [inv_pow]
  field_simp [hn_ne, ha_ne]

/-- **Asymptotic variance rate of `ProbabilityTheory.randomSmoothedMean`.** Under stationary
$L^2(P)$ observations $Z$ with $n h_n \mathrm{Var}(n^{-1} \sum_{i = 0}^{n - 1} Z_i) \to 0$ and
independent i.i.d.\ $X_i$ with bounded density $f$ continuous and positive at $0$,
$n h_n \mathrm{Var}(\hat{\mu}_{n, h_n}) \to \frac{\int K^2}{f(0)} \mathbb{E}[Z_0^2]$. -/
theorem tendsto_mul_variance_randomSmoothedMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ}
    (hZ_stat : IsStationaryProcess Z P) (hZ0 : MemLp (Z 0) 2 P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0)
    (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hZ_var : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n *
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P]) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * h n * Var[randomSmoothedMean Z X K (h n) P n; P]) atTop
      (𝓝 (kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P)) := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have hK_abs : ∃ M, ∀ u, |K u| ≤ M :=
    ⟨M_K, fun u ↦ (abs_of_nonneg (hK.nonneg u)).trans_le (hM_K u)⟩
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_law i).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law i).map_eq.trans (hX_law 0).map_eq.symm⟩
  let a : ℕ → ℝ := fun n ↦ ∫ ω', K (X 0 ω' / h n) ∂P
  let b : ℕ → ℝ := fun n ↦ ∫ ω', K (X 0 ω' / h n) ^ 2 ∂P
  have ha_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * a n) atTop (𝓝 (f 0)) := by
    have h1 := tendsto_inv_bw_integral_kernel_pow (hX_law 0) hK hK_meas ⟨M_K, hM_K⟩
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero le_rfl
    simpa [a, kernelMomentConst_one hK] using h1
  have hb_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * b n) atTop
      (𝓝 (f 0 * kernelMomentConst K 2)) :=
    tendsto_inv_bw_integral_kernel_pow (hX_law 0) hK hK_meas ⟨M_K, hM_K⟩
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero (by decide : 1 ≤ 2)
  have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < (h n)⁻¹ * a n := ha_lim.eventually (lt_mem_nhds hf0_pos)
  have hK0_mem : ∀ n, MemLp (fun ω ↦ K (X 0 ω / h n)) 2 P := fun n ↦
    memLp_kernel_coord (hX_law 0).aemeasurable hK_meas hK_abs (h n)
  have hvar_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * h n * Var[randomSmoothedMean Z X K (h n) P n; P] =
        (n : ℝ) * h n * Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] +
          (∫ ω, Z 0 ω ^ 2 ∂P) *
            (((h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) / ((h n)⁻¹ * a n) ^ 2) := by
    filter_upwards [ha_pos, eventually_gt_atTop (0 : ℕ)] with n hn_ha hn_pos
    have ha_ne : a n ≠ 0 := by
      have ha_pos' : 0 < a n := by
        have h1 : 0 < h n * ((h n)⁻¹ * a n) := mul_pos (hh_pos n) hn_ha
        rwa [← mul_assoc, mul_inv_cancel₀ (hh_pos n).ne', one_mul] at h1
      exact ha_pos'.ne'
    have hve := variance_randomSmoothedMean_eq hZ_stat hZ0 hX_indep hX_id hind_ZX
      hK_meas hK_abs ha_ne (n := n)
    have hvk : Var[fun ω ↦ K (X 0 ω / h n); P] = b n - a n ^ 2 := by
      rw [variance_eq_sub (hK0_mem n)]; rfl
    rw [hve, hvk]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hhn_ne : h n ≠ 0 := (hh_pos n).ne'
    change (n : ℝ) * h n *
        (Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] +
          (n : ℝ)⁻¹ * (∫ ω, Z 0 ω ^ 2 ∂P) * (b n - a n ^ 2) / a n ^ 2) =
      (n : ℝ) * h n * Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] +
        (∫ ω, Z 0 ω ^ 2 ∂P) *
          (((h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) / ((h n)⁻¹ * a n) ^ 2)
    field_simp [hn_ne, hhn_ne, ha_ne]
  have hfrac_lim : Tendsto (fun n : ℕ ↦
      (∫ ω, Z 0 ω ^ 2 ∂P) *
        (((h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) / ((h n)⁻¹ * a n) ^ 2)) atTop
      (𝓝 (kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P)) := by
    have hnum : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) atTop
        (𝓝 (f 0 * kernelMomentConst K 2 - 0 * f 0 ^ 2)) :=
      hb_lim.sub (hh_zero.mul (ha_lim.pow 2))
    have hdiv := hnum.div (ha_lim.pow 2) (pow_ne_zero 2 hf0_pos.ne')
    have hlim_val : (∫ ω, Z 0 ω ^ 2 ∂P) * ((f 0 * kernelMomentConst K 2 - 0 * f 0 ^ 2) / f 0 ^ 2) =
        kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P := by
      field_simp [hf0_pos.ne']; ring
    rw [← hlim_val]
    exact tendsto_const_nhds.mul hdiv
  have hsum_lim := hZ_var.add hfrac_lim
  rw [zero_add] at hsum_lim
  exact hsum_lim.congr' (hvar_eq.mono fun _ h ↦ h.symm)

/-- **Mean squared error consistency** of `ProbabilityTheory.randomSmoothedMean`: when
$n h_n \to \infty$ alongside the variance-rate hypotheses,
$\mathbb{E}[(\hat{\mu}_{n, h_n} - \mathbb{E}[Z_0])^2] \to 0$. -/
theorem tendsto_integral_sq_sub_randomSmoothedMean_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z X : ℕ → Ω → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ}
    (hZ_stat : IsStationaryProcess Z P) (hZ0 : MemLp (Z 0) 2 P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0)
    (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hZ_var : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n *
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P]) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (randomSmoothedMean Z X K (h n) P n ω - ∫ ω', Z 0 ω' ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have hK_abs : ∃ M, ∀ u, |K u| ≤ M :=
    ⟨M_K, fun u ↦ (abs_of_nonneg (hK.nonneg u)).trans_le (hM_K u)⟩
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_law i).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law i).map_eq.trans (hX_law 0).map_eq.symm⟩
  have ha_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * ∫ ω', K (X 0 ω' / h n) ∂P) atTop (𝓝 (f 0)) := by
    have h1 := tendsto_inv_bw_integral_kernel_pow (hX_law 0) hK hK_meas ⟨M_K, hM_K⟩
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero le_rfl
    simpa [kernelMomentConst_one hK] using h1
  have hvar_lim := tendsto_mul_variance_randomSmoothedMean hZ_stat hZ0 hX_indep hX_law hind_ZX
    hK hK_meas ⟨M_K, hM_K⟩ hf_nonneg hf_int hf_cont hf0_pos hf_bdd hh_pos hh_zero hZ_var
  have hprod : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * h n)⁻¹ * ((n : ℝ) * h n * Var[randomSmoothedMean Z X K (h n) P n; P]))
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hnh_top).mul hvar_lim
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), ha_lim.eventually (lt_mem_nhds hf0_pos)]
    with n hn_pos hha
  have hden_pos : 0 < ∫ ω', K (X 0 ω' / h n) ∂P := by
    have h1 : 0 < h n * ((h n)⁻¹ * ∫ ω', K (X 0 ω' / h n) ∂P) := mul_pos (hh_pos n) hha
    rwa [← mul_assoc, mul_inv_cancel₀ (hh_pos n).ne', one_mul] at h1
  have hmean : ∫ ω, randomSmoothedMean Z X K (h n) P n ω ∂P = ∫ ω', Z 0 ω' ∂P :=
    integral_randomSmoothedMean hn_pos hZ_stat (hZ0.integrable one_le_two) hX_id hind_ZX
      hK_meas hK_abs hden_pos.ne'
  have hae : AEMeasurable (randomSmoothedMean Z X K (h n) P n) P :=
    aemeasurable_randomSmoothedMean hZ_stat.aemeasurable (fun i ↦ (hX_law i).aemeasurable)
      hK_meas (h n) n
  have hnh_ne : (n : ℝ) * h n ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hn_pos) (hh_pos n)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnh_ne, one_mul, variance_eq_integral hae, hmean]

end VarianceAndMSE

end ProbabilityTheory
