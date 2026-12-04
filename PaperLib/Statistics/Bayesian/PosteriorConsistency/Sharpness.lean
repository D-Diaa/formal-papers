module

public import PaperLib.Statistics.Bayesian.PosteriorConsistency.Disintegration

/-!
# Necessity of Identifiability in Doob's Posterior Consistency Theorem

Sharpness of the identifiability hypothesis in Doob's posterior consistency theorem via two-point
mixture priors and non-identifiable Markov kernels on standard Borel parameter spaces:

1. **Two-point mixture priors and Dirac non-degeneracy**:
   the convex-combination prior `PaperLib.ProbabilityTheory.twoPointMixturePrior θ₀ θ₁ α`
   ($Q = (1 - \alpha)\delta_{\theta_0} + \alpha\delta_{\theta_1}$), its finite- and
   probability-measure structure, event and singleton real-measure evaluations, singleton upper
   bound $Q(\{\vartheta\}) \le \max(\alpha, 1 - \alpha) < 1$ for $\theta_0 \neq \theta_1$ and
   $\alpha \in (0, 1)$, non-equality with every Dirac measure, and closed-form Bochner integration
   and kernel-mixture identities.
2. **Product-measure invariance and constant Bayesian posterior disintegration**:
   for any Markov kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ satisfying
   $P_{\theta_0} = P_{\theta_1} = P_\star$ ($\theta_0 \neq \theta_1$), non-injectivity of $P$,
   product invariance $P^{(n)}_{\theta_i} = P_\star^{\otimes n}$ and
   $P^{\mathbb{N}}_{\theta_i} = P_\star^{\otimes \mathbb{N}}$, marginal invariance
   $P^{(n)} \circ Q = P_\star^{\otimes n}$ and $P^{\mathbb{N}} \circ Q = P_\star^{\otimes
   \mathbb{N}}$, and almost-everywhere equality of both `infinitePosteriorKernel P Q` and
   `samplePosteriorKernel P Q n` with the constant prior kernel $Q$ via
   `PaperLib.ProbabilityTheory.ae_eq_posterior_of_forall_prod_eq`.
3. **Failure of Dirac collapse, set consistency, and posterior mean consistency**:
   almost-everywhere non-Dirac behavior of `infinitePosteriorKernel P Q`, pathwise convergence of
   finite-sample posterior masses $((P^{(n)})^{\dagger} Q)_{\pi_n(\omega)}(\{\theta_1\})$ and
   posterior means of $\mathbf{1}_{\{\theta_1\}}$ to $\alpha \neq \mathbf{1}_{\{\theta_1\}}(\theta)$
   for all $\theta \in \{\theta_0, \theta_1\}$ (a set of $Q$-measure $1 > 0$), exact constant $L^1$
   posterior mean risk $2\alpha(1 - \alpha) > 0$ for every sample size $n \in \mathbb{N}$, and the
   concrete fair-Bernoulli counterexample on `Bool`.

## Main declarations

- `PaperLib.ProbabilityTheory.twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.measureReal_twoPointMixturePrior_singleton_le_max`,
  `PaperLib.ProbabilityTheory.twoPointMixturePrior_ne_dirac`,
  `PaperLib.ProbabilityTheory.integral_twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.comp_twoPointMixturePrior_eq_of_eq`: two-point mixture prior API,
  singleton bounds, Dirac non-degeneracy, integration, and marginal mixture invariance.
- `PaperLib.ProbabilityTheory.not_injective_kernel_of_eq`,
  `PaperLib.ProbabilityTheory.iidSampleKernel_eq_pi_of_eq`,
  `PaperLib.ProbabilityTheory.infiniteSampleKernel_eq_infinitePi_of_eq`,
  `PaperLib.ProbabilityTheory.iidSampleKernel_comp_twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.infiniteSampleKernel_comp_twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.infinitePosteriorKernel_twoPointMixturePrior_ae_eq_const`,
  `PaperLib.ProbabilityTheory.samplePosteriorKernel_twoPointMixturePrior_ae_eq_const`,
  `PaperLib.ProbabilityTheory.ae_forall_samplePosteriorKernel_samplePrefix_eq`: product/marginal
  invariance and constant finite- and infinite-sample Bayesian posterior disintegration.
- `PaperLib.ProbabilityTheory.infinitePosteriorKernel_ne_dirac_ae_of_eq`,
  `PaperLib.ProbabilityTheory.not_posteriorSetConsistent_of_twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.integrable_abs_samplePosteriorKernel_sub`,
  `PaperLib.ProbabilityTheory.integral_abs_samplePosteriorKernel_sub_eq_two_mul`,
  `PaperLib.ProbabilityTheory.not_posteriorMeanConsistent_of_twoPointMixturePrior`,
  `PaperLib.ProbabilityTheory.bool_bernoulli_identifiability_counterexample`: failure of
  infinite-sample Dirac collapse, posterior set consistency, and posterior mean consistency without
  identifiability, together with the `Bool` Bernoulli specialization.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Two-point mixture priors and Dirac non-degeneracy -/

section TwoPointMixturePrior

/-- Two-point convex-combination prior $(1 - \alpha)\delta_{\theta_0} + \alpha\delta_{\theta_1}$
on a measurable parameter space $\Theta$. -/
noncomputable def twoPointMixturePrior {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) (α : ℝ) : Measure Θ :=
  ENNReal.ofReal (1 - α) • Measure.dirac θ₀ + ENNReal.ofReal α • Measure.dirac θ₁

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.twoPointMixturePrior`. -/
theorem twoPointMixturePrior_def {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) (α : ℝ) :
    twoPointMixturePrior θ₀ θ₁ α =
      ENNReal.ofReal (1 - α) • Measure.dirac θ₀ + ENNReal.ofReal α • Measure.dirac θ₁ := by
  rfl

@[simp, grind =]
theorem twoPointMixturePrior_apply {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) (α : ℝ) {s : Set Θ} (hs : MeasurableSet s) :
    twoPointMixturePrior θ₀ θ₁ α s =
      ENNReal.ofReal (1 - α) * s.indicator 1 θ₀ + ENNReal.ofReal α * s.indicator 1 θ₁ := by
  rw [twoPointMixturePrior_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' θ₀ hs, Measure.dirac_apply' θ₁ hs, smul_eq_mul, smul_eq_mul]

/-- `twoPointMixturePrior θ₀ θ₁ α` is a finite measure for every $\alpha \in \mathbb{R}$. -/
instance instIsFiniteMeasureTwoPointMixturePrior {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) (α : ℝ) : IsFiniteMeasure (twoPointMixturePrior θ₀ θ₁ α) :=
  ⟨by
    rw [twoPointMixturePrior_apply θ₀ θ₁ α MeasurableSet.univ]
    simp [ENNReal.add_lt_top]⟩

@[simp, grind =]
theorem measureReal_twoPointMixturePrior_apply {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {s : Set Θ} (hs : MeasurableSet s) :
    (twoPointMixturePrior θ₀ θ₁ α).real s =
      (1 - α) * s.indicator (1 : Θ → ℝ) θ₀ + α * s.indicator (1 : Θ → ℝ) θ₁ := by
  have hind_ne_top : ∀ θ : Θ, s.indicator (1 : Θ → ℝ≥0∞) θ ≠ ∞ := fun θ ↦ by
    by_cases hθ : θ ∈ s <;> simp [hθ]
  have hind_toReal : ∀ θ : Θ, (s.indicator (1 : Θ → ℝ≥0∞) θ).toReal =
      s.indicator (1 : Θ → ℝ) θ := fun θ ↦ by
    by_cases hθ : θ ∈ s <;> simp [hθ]
  rw [measureReal_def, twoPointMixturePrior_apply θ₀ θ₁ α hs,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top θ₀))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top θ₁)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁), ENNReal.toReal_ofReal hα₀,
    hind_toReal θ₀, hind_toReal θ₁]

@[simp, grind =]
theorem twoPointMixturePrior_zero {Θ : Type*} [MeasurableSpace Θ] (θ₀ θ₁ : Θ) :
    twoPointMixturePrior θ₀ θ₁ 0 = Measure.dirac θ₀ := by
  simp [twoPointMixturePrior_def]

@[simp, grind =]
theorem twoPointMixturePrior_one {Θ : Type*} [MeasurableSpace Θ] (θ₀ θ₁ : Θ) :
    twoPointMixturePrior θ₀ θ₁ 1 = Measure.dirac θ₁ := by
  simp [twoPointMixturePrior_def]

/-- When $\theta_0 = \theta_1 = \theta$ and $0 \le \alpha \le 1$, `twoPointMixturePrior θ θ α`
collapses to $\delta_\theta$. -/
theorem twoPointMixturePrior_self {Θ : Type*} [MeasurableSpace Θ]
    (θ : Θ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    twoPointMixturePrior θ θ α = Measure.dirac θ := by
  rw [twoPointMixturePrior_def, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hα₁) hα₀,
    sub_add_cancel, ENNReal.ofReal_one, one_smul]

/-- For $0 \le \alpha \le 1$, `twoPointMixturePrior θ₀ θ₁ α` is a probability measure on
$\Theta$. -/
theorem isProbabilityMeasure_twoPointMixturePrior {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α) := by
  refine ⟨?_⟩
  rw [twoPointMixturePrior_apply θ₀ θ₁ α MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα₁) hα₀, sub_add_cancel, ENNReal.ofReal_one]

/-- Under $0 \le \alpha \le 1$ on a measurable singleton space, the two-point support
$\{\theta_0, \theta_1\}$ has real prior mass $1$ under `twoPointMixturePrior θ₀ θ₁ α`. -/
theorem measureReal_twoPointMixturePrior_pair {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (θ₀ θ₁ : Θ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (twoPointMixturePrior θ₀ θ₁ α).real {θ₀, θ₁} = 1 := by
  have hs : MeasurableSet ({θ₀, θ₁} : Set Θ) :=
    (MeasurableSet.singleton θ₁).insert θ₀
  rw [measureReal_twoPointMixturePrior_apply θ₀ θ₁ hα₀ hα₁ hs,
    indicator_of_mem (mem_insert θ₀ {θ₁}),
    indicator_of_mem (mem_insert_of_mem θ₀ (mem_singleton θ₁))]
  simp

/-- For distinct $\theta_0 \neq \theta_1$ and $0 \le \alpha \le 1$, the singleton $\{\theta_0\}$
has real prior mass $1 - \alpha$ under `twoPointMixturePrior θ₀ θ₁ α`. -/
theorem measureReal_twoPointMixturePrior_singleton_left {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (twoPointMixturePrior θ₀ θ₁ α).real {θ₀} = 1 - α := by
  rw [measureReal_twoPointMixturePrior_apply θ₀ θ₁ hα₀ hα₁ (MeasurableSet.singleton θ₀),
    indicator_of_mem (mem_singleton θ₀), indicator_of_notMem (by simpa using hθ.symm)]
  simp

/-- For distinct $\theta_0 \neq \theta_1$ and $0 \le \alpha \le 1$, the singleton $\{\theta_1\}$
has real prior mass $\alpha$ under `twoPointMixturePrior θ₀ θ₁ α`. -/
theorem measureReal_twoPointMixturePrior_singleton_right {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (twoPointMixturePrior θ₀ θ₁ α).real {θ₁} = α := by
  rw [measureReal_twoPointMixturePrior_apply θ₀ θ₁ hα₀ hα₁ (MeasurableSet.singleton θ₁),
    indicator_of_notMem (by simpa using hθ), indicator_of_mem (mem_singleton θ₁)]
  simp

/-- For distinct $\theta_0 \neq \theta_1$ and $0 \le \alpha \le 1$, every singleton $\{\vartheta\}$
has real mass at most $\max(\alpha, 1 - \alpha)$ under `twoPointMixturePrior θ₀ θ₁ α`. -/
theorem measureReal_twoPointMixturePrior_singleton_le_max {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (ϑ : Θ) :
    (twoPointMixturePrior θ₀ θ₁ α).real {ϑ} ≤ max α (1 - α) := by
  by_cases h₀ : ϑ = θ₀
  · subst h₀
    rw [measureReal_twoPointMixturePrior_singleton_left hθ hα₀ hα₁]
    exact le_max_right α (1 - α)
  · by_cases h₁ : ϑ = θ₁
    · subst h₁
      rw [measureReal_twoPointMixturePrior_singleton_right hθ hα₀ hα₁]
      exact le_max_left α (1 - α)
    · rw [measureReal_twoPointMixturePrior_apply θ₀ θ₁ hα₀ hα₁ (MeasurableSet.singleton ϑ),
        indicator_of_notMem (by simpa [eq_comm] using h₀),
        indicator_of_notMem (by simpa [eq_comm] using h₁)]
      simp only [mul_zero, add_zero]
      exact hα₀.trans (le_max_left α (1 - α))

/-- For distinct $\theta_0 \neq \theta_1$ and non-degenerate weight $\alpha \in (0, 1)$,
`twoPointMixturePrior θ₀ θ₁ α` is never equal to a Dirac measure $\delta_\vartheta$. -/
theorem twoPointMixturePrior_ne_dirac {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ϑ : Θ) :
    twoPointMixturePrior θ₀ θ₁ α ≠ Measure.dirac ϑ := by
  intro heq
  have hle := measureReal_twoPointMixturePrior_singleton_le_max hθ hα₀.le hα₁.le ϑ
  have hlt : max α (1 - α) < 1 := max_lt hα₁ (sub_lt_self 1 hα₀)
  have hdirac : (Measure.dirac ϑ).real {ϑ} = 1 := by
    rw [measureReal_def, Measure.dirac_apply' ϑ (MeasurableSet.singleton ϑ)]
    simp
  rw [heq, hdirac] at hle
  exact (hle.trans_lt hlt).false

/-- Every real-valued function on a measurable singleton space $\Theta$ is integrable with respect
to `twoPointMixturePrior θ₀ θ₁ α`. -/
theorem integrable_twoPointMixturePrior {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (θ₀ θ₁ : Θ) (α : ℝ) (f : Θ → ℝ) :
    Integrable f (twoPointMixturePrior θ₀ θ₁ α) := by
  rw [twoPointMixturePrior_def]
  exact (integrable_dirac (a := θ₀) (by simp)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
    ((integrable_dirac (a := θ₁) (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Closed-form Bochner integral against `twoPointMixturePrior θ₀ θ₁ α` for $0 \le \alpha \le 1$
on a measurable singleton space. -/
theorem integral_twoPointMixturePrior {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (θ₀ θ₁ : Θ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : Θ → ℝ) :
    ∫ θ, f θ ∂(twoPointMixturePrior θ₀ θ₁ α) = (1 - α) * f θ₀ + α * f θ₁ := by
  have hi₀ : Integrable f (ENNReal.ofReal (1 - α) • Measure.dirac θ₀) :=
    (integrable_dirac (a := θ₀) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable f (ENNReal.ofReal α • Measure.dirac θ₁) :=
    (integrable_dirac (a := θ₁) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointMixturePrior_def, integral_add_measure hi₀ hi₁, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁), ENNReal.toReal_ofReal hα₀]

/-- Lower Lebesgue integral of a measurable nonnegative function against
`twoPointMixturePrior θ₀ θ₁ α`. -/
private lemma lintegral_twoPointMixturePrior {Θ : Type*} [MeasurableSpace Θ]
    (θ₀ θ₁ : Θ) (α : ℝ) {f : Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f θ ∂(twoPointMixturePrior θ₀ θ₁ α) =
      ENNReal.ofReal (1 - α) * f θ₀ + ENNReal.ofReal α * f θ₁ := by
  rw [twoPointMixturePrior_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' θ₀ hf, lintegral_dirac' θ₁ hf,
    smul_eq_mul, smul_eq_mul]

/-- Composing any kernel $K : \mathrm{Kernel}\,\Theta\,Y$ with `twoPointMixturePrior θ₀ θ₁ α`
produces the convex combination $(1 - \alpha) K_{\theta_0} + \alpha K_{\theta_1}$. -/
theorem comp_twoPointMixturePrior {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (K : Kernel Θ Y) (θ₀ θ₁ : Θ) (α : ℝ) :
    K ∘ₘ twoPointMixturePrior θ₀ θ₁ α =
      ENNReal.ofReal (1 - α) • K θ₀ + ENNReal.ofReal α • K θ₁ := by
  ext B hB
  rw [Measure.bind_apply hB K.aemeasurable,
    lintegral_twoPointMixturePrior θ₀ θ₁ α (K.measurable_coe hB),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- If a kernel $K : \mathrm{Kernel}\,\Theta\,Y$ satisfies $K_{\theta_0} = K_{\theta_1} = \nu$ and
$0 \le \alpha \le 1$, then `K ∘ₘ twoPointMixturePrior θ₀ θ₁ α = ν`. -/
theorem comp_twoPointMixturePrior_eq_of_eq {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {K : Kernel Θ Y} {θ₀ θ₁ : Θ} {ν : Measure Y}
    (hK₀ : K θ₀ = ν) (hK₁ : K θ₁ = ν) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    K ∘ₘ twoPointMixturePrior θ₀ θ₁ α = ν := by
  rw [comp_twoPointMixturePrior, hK₀, hK₁, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hα₁) hα₀, sub_add_cancel, ENNReal.ofReal_one, one_smul]

end TwoPointMixturePrior

/-! ### Product-measure invariance and constant posterior disintegration -/

section ProductAndPosteriorInvariance

/-- Any kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ assigning the same measure $P_\star$ to two
distinct parameters $\theta_0 \neq \theta_1$ is not injective (not identifiable). -/
theorem not_injective_kernel_of_eq {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁) {P_star : Measure Ω} {P : Kernel Θ Ω}
    (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star) :
    ¬ Function.Injective P :=
  fun h_inj ↦ hθ (h_inj (hP₀.trans hP₁.symm))

/-- If a Markov kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ satisfies $P_\theta = P_\star$, then
its $n$-sample i.i.d. kernel at $\theta$ equals the $n$-fold product measure
$P_\star^{\otimes n}$. -/
theorem iidSampleKernel_eq_pi_of_eq {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsMarkovKernel P] {θ : Θ} {P_star : Measure Ω}
    (hP : P θ = P_star) (n : ℕ) :
    iidSampleKernel P n θ = Measure.pi fun _ : Fin n ↦ P_star := by
  rw [iidSampleKernel_apply, hP]

/-- If a Markov kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ satisfies $P_\theta = P_\star$, then
its countable i.i.d. sample kernel at $\theta$ equals the countable product measure
$P_\star^{\otimes \mathbb{N}}$. -/
theorem infiniteSampleKernel_eq_infinitePi_of_eq {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] {P : Kernel Θ Ω} [IsMarkovKernel P]
    {θ : Θ} {P_star : Measure Ω} (hP : P θ = P_star) :
    infiniteSampleKernel P θ = Measure.infinitePi fun _ : ℕ ↦ P_star := by
  rw [infiniteSampleKernel_apply, hP]

/-- Under $P_{\theta_0} = P_{\theta_1} = P_\star$ and $0 \le \alpha \le 1$, the $n$-sample
marginal mixture `iidSampleKernel P n ∘ₘ twoPointMixturePrior θ₀ θ₁ α` equals
$P_\star^{\otimes n}$. -/
theorem iidSampleKernel_comp_twoPointMixturePrior {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] {θ₀ θ₁ : Θ} {P_star : Measure Ω}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star)
    (n : ℕ) :
    iidSampleKernel P n ∘ₘ twoPointMixturePrior θ₀ θ₁ α =
      Measure.pi fun _ : Fin n ↦ P_star :=
  comp_twoPointMixturePrior_eq_of_eq (iidSampleKernel_eq_pi_of_eq hP₀ n)
    (iidSampleKernel_eq_pi_of_eq hP₁ n) hα₀ hα₁

/-- Under $P_{\theta_0} = P_{\theta_1} = P_\star$ and $0 \le \alpha \le 1$, the infinite-sample
marginal mixture `infiniteSampleKernel P ∘ₘ twoPointMixturePrior θ₀ θ₁ α` equals
$P_\star^{\otimes \mathbb{N}}$. -/
theorem infiniteSampleKernel_comp_twoPointMixturePrior {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] {θ₀ θ₁ : Θ} {P_star : Measure Ω}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star) :
    infiniteSampleKernel P ∘ₘ twoPointMixturePrior θ₀ θ₁ α =
      Measure.infinitePi fun _ : ℕ ↦ P_star :=
  comp_twoPointMixturePrior_eq_of_eq (infiniteSampleKernel_eq_infinitePi_of_eq hP₀)
    (infiniteSampleKernel_eq_infinitePi_of_eq hP₁) hα₀ hα₁

/-- Rectangle factorization $(Q \otimes K)(T \times B) = Q(T)\,\nu(B)$ for any finite kernel $K$
agreeing with $\nu$ at $\theta_0$ and $\theta_1$. -/
private lemma compProd_twoPointMixturePrior_apply_prod {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {θ₀ θ₁ : Θ} {α : ℝ}
    {K : Kernel Θ Y} [IsFiniteKernel K] {ν : Measure Y}
    (hK₀ : K θ₀ = ν) (hK₁ : K θ₁ = ν)
    {T : Set Θ} {B : Set Y} (hT : MeasurableSet T) (hB : MeasurableSet B) :
    (twoPointMixturePrior θ₀ θ₁ α ⊗ₘ K) (T ×ˢ B) =
      twoPointMixturePrior θ₀ θ₁ α T * ν B := by
  have hind₀ : T.indicator (fun θ ↦ K θ B) θ₀ = T.indicator 1 θ₀ * ν B := by
    by_cases h₀ : θ₀ ∈ T <;> simp [h₀, hK₀]
  have hind₁ : T.indicator (fun θ ↦ K θ B) θ₁ = T.indicator 1 θ₁ * ν B := by
    by_cases h₁ : θ₁ ∈ T <;> simp [h₁, hK₁]
  rw [Measure.compProd_apply_prod hT hB, ← lintegral_indicator hT,
    lintegral_twoPointMixturePrior θ₀ θ₁ α ((K.measurable_coe hB).indicator hT),
    hind₀, hind₁, twoPointMixturePrior_apply θ₀ θ₁ α hT]
  ring

/-- General constant Bayesian posterior disintegration for a finite kernel $K$ agreeing with $\nu$
at $\theta_0$ and $\theta_1$ under `twoPointMixturePrior θ₀ θ₁ α`. -/
private lemma posterior_twoPointMixturePrior_ae_eq_const {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {K : Kernel Θ Y} [IsFiniteKernel K] {ν : Measure Y}
    (hK₀ : K θ₀ = ν) (hK₁ : K θ₁ = ν) :
    (let _ := isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁
      let _ := nonempty_of_isProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α)
      K†(twoPointMixturePrior θ₀ θ₁ α)) =ᵐ[ν]
      Kernel.const Y (twoPointMixturePrior θ₀ θ₁ α) := by
  let _ : IsProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α) :=
    isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁
  let _ : Nonempty Θ := nonempty_of_isProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α)
  have hcomp : K ∘ₘ twoPointMixturePrior θ₀ θ₁ α = ν :=
    comp_twoPointMixturePrior_eq_of_eq hK₀ hK₁ hα₀ hα₁
  have hae := ae_eq_posterior_of_forall_prod_eq
    (Q := twoPointMixturePrior θ₀ θ₁ α) (K := K)
    (κ := Kernel.const Y (twoPointMixturePrior θ₀ θ₁ α)) fun T B hT hB ↦ by
      rw [hcomp, compProd_twoPointMixturePrior_apply_prod hK₀ hK₁ hT hB]
      simp [Kernel.const_apply]
  rw [hcomp] at hae
  exact hae.symm

/-- **Constant infinite-sample posterior disintegration without identifiability**: when
$P_{\theta_0} = P_{\theta_1} = P_\star$ and $0 \le \alpha \le 1$, the infinite-sample Bayesian
posterior kernel `infinitePosteriorKernel P (twoPointMixturePrior θ₀ θ₁ α)` agrees
$P_\star^{\otimes \mathbb{N}}$-almost everywhere with the constant kernel returning
`twoPointMixturePrior θ₀ θ₁ α`. -/
theorem infinitePosteriorKernel_twoPointMixturePrior_ae_eq_const {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} {P_star : Measure Ω} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star) :
    @infinitePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
      (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ =ᵐ[
        Measure.infinitePi fun _ : ℕ ↦ P_star]
      Kernel.const (ℕ → Ω) (twoPointMixturePrior θ₀ θ₁ α) := by
  let _ : IsProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α) :=
    isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁
  rw [infinitePosteriorKernel_def]
  exact posterior_twoPointMixturePrior_ae_eq_const hα₀ hα₁
    (infiniteSampleKernel_eq_infinitePi_of_eq hP₀)
    (infiniteSampleKernel_eq_infinitePi_of_eq hP₁)

/-- **Constant finite-sample posterior disintegration without identifiability**: when
$P_{\theta_0} = P_{\theta_1} = P_\star$ and $0 \le \alpha \le 1$, for every sample size
$n \in \mathbb{N}$ the $n$-sample Bayesian posterior kernel
`samplePosteriorKernel P (twoPointMixturePrior θ₀ θ₁ α) n` agrees $P_\star^{\otimes n}$-almost
everywhere with the constant kernel returning `twoPointMixturePrior θ₀ θ₁ α`. -/
theorem samplePosteriorKernel_twoPointMixturePrior_ae_eq_const {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} {P_star : Measure Ω} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star)
    (n : ℕ) :
    @samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
      (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n =ᵐ[
        Measure.pi fun _ : Fin n ↦ P_star]
      Kernel.const (Fin n → Ω) (twoPointMixturePrior θ₀ θ₁ α) := by
  let _ : IsProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α) :=
    isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁
  rw [samplePosteriorKernel_def]
  exact posterior_twoPointMixturePrior_ae_eq_const hα₀ hα₁
    (iidSampleKernel_eq_pi_of_eq hP₀ n)
    (iidSampleKernel_eq_pi_of_eq hP₁ n)

/-- **Simultaneous pathwise invariance of all finite-sample posteriors**: under
$P_{\theta_0} = P_{\theta_1} = P_\star$ and $0 \le \alpha \le 1$, for every
$\theta \in \{\theta_0, \theta_1\}$ and $(P_\theta)^{\otimes \mathbb{N}}$-almost every sample path
$\omega \in \mathbb{N} \to \Omega$, every finite-prefix posterior
`samplePosteriorKernel P (twoPointMixturePrior θ₀ θ₁ α) n (samplePrefix n ω)` equals the prior
`twoPointMixturePrior θ₀ θ₁ α` simultaneously for all $n \in \mathbb{N}$. -/
theorem ae_forall_samplePosteriorKernel_samplePrefix_eq {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} {P_star : Measure Ω} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star)
    {θ : Θ} (hθ_mem : θ ∈ ({θ₀, θ₁} : Set Θ)) :
    ∀ᵐ ω ∂(infiniteSampleKernel P θ), ∀ n : ℕ,
      @samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
        (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n (samplePrefix n ω) =
        twoPointMixturePrior θ₀ θ₁ α := by
  have hPθ : P θ = P_star := by
    rcases hθ_mem with rfl | h₁
    · exact hP₀
    · rw [mem_singleton_iff.mp h₁]
      exact hP₁
  rw [ae_all_iff]
  intro n
  have hmap : (infiniteSampleKernel P θ).map (samplePrefix n) =
      Measure.pi fun _ : Fin n ↦ P_star := by
    rw [← Kernel.map_apply (infiniteSampleKernel P) (measurable_samplePrefix n),
      map_samplePrefix_infiniteSampleKernel, iidSampleKernel_eq_pi_of_eq hPθ n]
  have hmp : MeasurePreserving (samplePrefix n) (infiniteSampleKernel P θ)
      (Measure.pi fun _ : Fin n ↦ P_star) :=
    ⟨measurable_samplePrefix n, hmap⟩
  exact hmp.quasiMeasurePreserving.ae_eq_comp
    (samplePosteriorKernel_twoPointMixturePrior_ae_eq_const hα₀ hα₁ hP₀ hP₁ n)

end ProductAndPosteriorInvariance

/-! ### Sharpness of identifiability in Doob's theorem -/

section DoobIdentifiabilitySharpness

/-- **Failure of infinite-sample Dirac collapse without identifiability**: for distinct parameters
$\theta_0 \neq \theta_1$ in a standard Borel space $\Theta$, weight $\alpha \in (0, 1)$, and any
Markov kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ with $P_{\theta_0} = P_{\theta_1} = P_\star$,
the marginal mixture $P^{\mathbb{N}} \circ Q$ equals $P_\star^{\otimes \mathbb{N}}$, and for
$(P^{\mathbb{N}} \circ Q)$-almost every $\omega \in \mathbb{N} \to \Omega$, the infinite-sample
posterior `infinitePosteriorKernel P Q ω` equals the non-degenerate prior
$Q = \mathrm{twoPointMixturePrior}\,\theta_0\,\theta_1\,\alpha$ and is never a Dirac measure. -/
theorem infinitePosteriorKernel_ne_dirac_ae_of_eq {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁) {P_star : Measure Ω}
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star) :
    infiniteSampleKernel P ∘ₘ twoPointMixturePrior θ₀ θ₁ α =
        (Measure.infinitePi fun _ : ℕ ↦ P_star) ∧
      ∀ᵐ ω ∂(infiniteSampleKernel P ∘ₘ twoPointMixturePrior θ₀ θ₁ α),
        @infinitePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
          (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ ω =
            twoPointMixturePrior θ₀ θ₁ α ∧
          ∀ ϑ : Θ,
            @infinitePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
              (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ ω ≠
                Measure.dirac ϑ := by
  have hcomp := infiniteSampleKernel_comp_twoPointMixturePrior hα₀.le hα₁.le hP₀ hP₁
  refine ⟨hcomp, ?_⟩
  rw [hcomp]
  filter_upwards [infinitePosteriorKernel_twoPointMixturePrior_ae_eq_const
    hα₀.le hα₁.le hP₀ hP₁] with ω hω
  rw [Kernel.const_apply] at hω
  refine ⟨hω, fun ϑ ↦ ?_⟩
  rw [hω]
  exact twoPointMixturePrior_ne_dirac hθ hα₀ hα₁ ϑ

private lemma ne_indicator_singleton_right_of_mem_pair {Θ : Type*}
    {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θ : Θ} (hθ_mem : θ ∈ ({θ₀, θ₁} : Set Θ)) :
    α ≠ ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) θ := by
  rcases hθ_mem with rfl | h₁
  · rw [indicator_of_notMem (by simpa using hθ)]
    exact hα₀.ne'
  · rw [mem_singleton_iff.mp h₁, indicator_of_mem (mem_singleton θ₁), Pi.one_apply]
    exact hα₁.ne

/-- **Failure of posterior set consistency without identifiability**: for distinct parameters
$\theta_0 \neq \theta_1$ in a standard Borel space $\Theta$, weight $\alpha \in (0, 1)$, prior
$Q = \mathrm{twoPointMixturePrior}\,\theta_0\,\theta_1\,\alpha$, and any Markov kernel
$P : \mathrm{Kernel}\,\Theta\,\Omega$ with $P_{\theta_0} = P_{\theta_1} = P_\star$, the measurable
set $S = \{\theta_0, \theta_1\}$ has $Q$-mass $1 > 0$, yet for every $\theta \in S$ and
$(P_\theta)^{\otimes \mathbb{N}}$-almost every $\omega \in \mathbb{N} \to \Omega$, the posterior
mass of $\{\theta_1\}$ converges to $\alpha \neq \mathbf{1}_{\{\theta_1\}}(\theta)$ and hence fails
to converge to $\mathbf{1}_{\{\theta_1\}}(\theta)$. -/
theorem not_posteriorSetConsistent_of_twoPointMixturePrior {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁) {P_star : Measure Ω}
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star) :
    MeasurableSet ({θ₁} : Set Θ) ∧
      MeasurableSet ({θ₀, θ₁} : Set Θ) ∧
      (twoPointMixturePrior θ₀ θ₁ α).real {θ₀, θ₁} = 1 ∧
      0 < (twoPointMixturePrior θ₀ θ₁ α).real {θ₀, θ₁} ∧
      ∀ θ ∈ ({θ₀, θ₁} : Set Θ), ∀ᵐ ω ∂(infiniteSampleKernel P θ),
        Tendsto
          (fun n ↦
            (@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
              (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
              (samplePrefix n ω)).real {θ₁})
          atTop (𝓝 α) ∧
        α ≠ ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) θ ∧
        ¬ Tendsto
          (fun n ↦
            (@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
              (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
              (samplePrefix n ω)).real {θ₁})
          atTop (𝓝 (({θ₁} : Set Θ).indicator (1 : Θ → ℝ) θ)) := by
  have hpair_eq := measureReal_twoPointMixturePrior_pair θ₀ θ₁ hα₀.le hα₁.le
  refine ⟨MeasurableSet.singleton θ₁, (MeasurableSet.singleton θ₁).insert θ₀, hpair_eq,
    hpair_eq.symm ▸ zero_lt_one, fun θ hθ_mem ↦ ?_⟩
  have hne := ne_indicator_singleton_right_of_mem_pair hθ hα₀ hα₁ hθ_mem
  filter_upwards [ae_forall_samplePosteriorKernel_samplePrefix_eq hα₀.le hα₁.le hP₀ hP₁ hθ_mem]
    with ω hω
  have htend : Tendsto
      (fun n ↦
        (@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
          (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
          (samplePrefix n ω)).real {θ₁})
      atTop (𝓝 α) := by
    have hconst : (fun n ↦
        (@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
          (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
          (samplePrefix n ω)).real {θ₁}) = fun _ ↦ α := by
      ext n
      rw [hω n, measureReal_twoPointMixturePrior_singleton_right hθ hα₀.le hα₁.le]
    rw [hconst]
    exact tendsto_const_nhds
  exact ⟨htend, hne, fun htend' ↦ hne (tendsto_nhds_unique htend htend')⟩

/-- Joint integrability of the absolute $n$-sample posterior-mean error of
$\mathbf{1}_{\{\theta_1\}}$ under `twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P`. -/
theorem integrable_abs_samplePosteriorKernel_sub {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    (θ₀ θ₁ : Θ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (P : Kernel Θ Ω) [IsMarkovKernel P] (n : ℕ) :
    Integrable
      (fun p : Θ × (ℕ → Ω) ↦
        |(∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
            ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
              (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n
              (samplePrefix n p.2))) -
          ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) p.1|)
      (twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P) := by
  let _ : IsProbabilityMeasure (twoPointMixturePrior θ₀ θ₁ α) :=
    isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁
  let f : Θ → ℝ := ({θ₁} : Set Θ).indicator 1
  have hf_meas : Measurable f := measurable_const.indicator (MeasurableSet.singleton θ₁)
  have hf_norm : ∀ ϑ : Θ, ‖f ϑ‖ ≤ 1 := fun ϑ ↦ by
    by_cases hϑ : ϑ ∈ ({θ₁} : Set Θ) <;> simp [f, hϑ]
  let κ : Kernel (Fin n → Ω) Θ := samplePosteriorKernel P (twoPointMixturePrior θ₀ θ₁ α) n
  have hpost_meas : Measurable fun x : Fin n → Ω ↦ ∫ ϑ, f ϑ ∂(κ x) :=
    (hf_meas.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hg_meas : Measurable fun p : Θ × (ℕ → Ω) ↦
      |(∫ ϑ, f ϑ ∂(κ (samplePrefix n p.2))) - f p.1| :=
    continuous_abs.measurable.comp
      ((hpost_meas.comp ((measurable_samplePrefix n).comp measurable_snd)).sub
        (hf_meas.comp measurable_fst))
  refine Integrable.of_bound hg_meas.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ ?_)
  have hpost_le : ‖∫ ϑ, f ϑ ∂(κ (samplePrefix n p.2))‖ ≤ 1 := by
    have hle := norm_integral_le_of_norm_le_const (μ := κ (samplePrefix n p.2)) (C := 1)
      (ae_of_all _ hf_norm)
    simpa using hle
  have hsub_le : ‖(∫ ϑ, f ϑ ∂(κ (samplePrefix n p.2))) - f p.1‖ ≤ 2 := by
    calc ‖(∫ ϑ, f ϑ ∂(κ (samplePrefix n p.2))) - f p.1‖
      _ ≤ ‖∫ ϑ, f ϑ ∂(κ (samplePrefix n p.2))‖ + ‖f p.1‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hpost_le (hf_norm p.1)
      _ = 2 := by norm_num
  simpa only [Real.norm_eq_abs, abs_abs] using hsub_le

/-- **Exact $L^1$ posterior mean risk without identifiability**: for distinct parameters
$\theta_0 \neq \theta_1$ in a standard Borel space $\Theta$, weight $0 \le \alpha \le 1$, any
Markov kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$ with $P_{\theta_0} = P_{\theta_1} = P_\star$,
observable $f = \mathbf{1}_{\{\theta_1\}}$, and every sample size $n \in \mathbb{N}$, the joint
$L^1$ posterior mean error under `twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P` equals
$2\alpha(1 - \alpha)$. -/
theorem integral_abs_samplePosteriorKernel_sub_eq_two_mul {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁) {P_star : Measure Ω}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star)
    (n : ℕ) :
    ∫ p,
        |(∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
            ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
              (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n
              (samplePrefix n p.2))) -
          ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) p.1|
      ∂(twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P) = 2 * α * (1 - α) := by
  let f : Θ → ℝ := ({θ₁} : Set Θ).indicator 1
  let Q : Measure Θ := twoPointMixturePrior θ₀ θ₁ α
  have hQ_int : ∫ ϑ, f ϑ ∂Q = α := by
    rw [integral_indicator_one (MeasurableSet.singleton θ₁),
      measureReal_twoPointMixturePrior_singleton_right hθ hα₀ hα₁]
  have hint := integrable_abs_samplePosteriorKernel_sub θ₀ θ₁ hα₀ hα₁ P n
  rw [Measure.integral_compProd hint, integral_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁]
  have h_inner₀ :
      (∫ ω,
          |(∫ ϑ, f ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P Q _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n
                (samplePrefix n ω))) - f θ₀|
        ∂(infiniteSampleKernel P θ₀)) = α := by
    have hae :
        (fun ω ↦
          |(∫ ϑ, f ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P Q _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n
                (samplePrefix n ω))) - f θ₀|) =ᵐ[infiniteSampleKernel P θ₀]
          fun _ ↦ α := by
      filter_upwards [ae_forall_samplePosteriorKernel_samplePrefix_eq hα₀ hα₁ hP₀ hP₁
        (mem_insert θ₀ {θ₁})] with ω hω
      have hf₀ : f θ₀ = 0 := indicator_of_notMem (by simpa using hθ) 1
      rw [hω n, hQ_int, hf₀, sub_zero, abs_of_nonneg hα₀]
    rw [integral_congr_ae hae, integral_const]
    simp
  have h_inner₁ :
      (∫ ω,
          |(∫ ϑ, f ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P Q _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n
                (samplePrefix n ω))) - f θ₁|
        ∂(infiniteSampleKernel P θ₁)) = 1 - α := by
    have hae :
        (fun ω ↦
          |(∫ ϑ, f ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P Q _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀ hα₁) _ n
                (samplePrefix n ω))) - f θ₁|) =ᵐ[infiniteSampleKernel P θ₁]
          fun _ ↦ 1 - α := by
      filter_upwards [ae_forall_samplePosteriorKernel_samplePrefix_eq hα₀ hα₁ hP₀ hP₁
        (mem_insert_of_mem θ₀ (mem_singleton θ₁))] with ω hω
      have hf₁ : f θ₁ = 1 := indicator_of_mem (mem_singleton θ₁) 1
      rw [hω n, hQ_int, hf₁, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα₁)]
    rw [integral_congr_ae hae, integral_const]
    simp
  rw [h_inner₀, h_inner₁]
  ring

/-- **Failure of posterior mean consistency without identifiability**: for distinct parameters
$\theta_0 \neq \theta_1$ in a standard Borel space $\Theta$, weight $\alpha \in (0, 1)$, prior
$Q = \mathrm{twoPointMixturePrior}\,\theta_0\,\theta_1\,\alpha$, and any Markov kernel
$P : \mathrm{Kernel}\,\Theta\,\Omega$ with $P_{\theta_0} = P_{\theta_1} = P_\star$, the bounded
observable $f = \mathbf{1}_{\{\theta_1\}} \in L^1(Q)$ satisfies:
1. for every $\theta \in \{\theta_0, \theta_1\}$ ($Q(\{\theta_0, \theta_1\}) = 1 > 0$) and
   $(P_\theta)^{\otimes \mathbb{N}}$-almost every $\omega$, the $n$-sample posterior means of $f$
   converge to $\alpha \neq f(\theta)$ (hence do not converge to $f(\theta)$);
2. for every $n \in \mathbb{N}$, the $L^1(Q \otimes P^{\mathbb{N}})$ posterior mean error equals the
   strictly positive constant $2\alpha(1 - \alpha) > 0$ (hence does not converge to $0$). -/
theorem not_posteriorMeanConsistent_of_twoPointMixturePrior {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [StandardBorelSpace Θ]
    {θ₀ θ₁ : Θ} (hθ : θ₀ ≠ θ₁) {P_star : Measure Ω}
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {P : Kernel Θ Ω} [IsMarkovKernel P] (hP₀ : P θ₀ = P_star) (hP₁ : P θ₁ = P_star) :
    Measurable (({θ₁} : Set Θ).indicator (1 : Θ → ℝ)) ∧
      Integrable (({θ₁} : Set Θ).indicator (1 : Θ → ℝ)) (twoPointMixturePrior θ₀ θ₁ α) ∧
      0 < 2 * α * (1 - α) ∧
      (∀ n : ℕ,
        ∫ p,
            |(∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
                ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
                  (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
                  (samplePrefix n p.2))) -
              ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) p.1|
          ∂(twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P) = 2 * α * (1 - α)) ∧
      ¬ Tendsto
        (fun n ↦
          ∫ p,
              |(∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
                  ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
                    (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
                    (samplePrefix n p.2))) -
                ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) p.1|
            ∂(twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P))
        atTop (𝓝 0) ∧
      ∀ θ ∈ ({θ₀, θ₁} : Set Θ), ∀ᵐ ω ∂(infiniteSampleKernel P θ),
        Tendsto
          (fun n ↦
            ∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
                (samplePrefix n ω)))
          atTop (𝓝 α) ∧
        α ≠ ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) θ ∧
        ¬ Tendsto
          (fun n ↦
            ∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
                (samplePrefix n ω)))
          atTop (𝓝 (({θ₁} : Set Θ).indicator (1 : Θ → ℝ) θ)) := by
  have hf_meas : Measurable (({θ₁} : Set Θ).indicator (1 : Θ → ℝ)) :=
    measurable_const.indicator (MeasurableSet.singleton θ₁)
  have hf_int : Integrable (({θ₁} : Set Θ).indicator (1 : Θ → ℝ))
      (twoPointMixturePrior θ₀ θ₁ α) :=
    integrable_twoPointMixturePrior θ₀ θ₁ α _
  have hpos : 0 < 2 * α * (1 - α) := by
    have : 0 < 1 - α := sub_pos.mpr hα₁
    positivity
  have h_l1 : ∀ n : ℕ,
      ∫ p,
          |(∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
              ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
                (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
                (samplePrefix n p.2))) -
            ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) p.1|
        ∂(twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P) = 2 * α * (1 - α) :=
    integral_abs_samplePosteriorKernel_sub_eq_two_mul hθ hα₀.le hα₁.le hP₀ hP₁
  have h_not_l1 : ¬ Tendsto
      (fun n ↦
        ∫ p,
            |(∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
                ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
                  (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
                  (samplePrefix n p.2))) -
              ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) p.1|
          ∂(twoPointMixturePrior θ₀ θ₁ α ⊗ₘ infiniteSampleKernel P))
      atTop (𝓝 0) := by
    rw [funext h_l1]
    exact fun hc ↦ hpos.ne' (tendsto_nhds_unique tendsto_const_nhds hc)
  refine ⟨hf_meas, hf_int, hpos, h_l1, h_not_l1, fun θ hθ_mem ↦ ?_⟩
  have hne := ne_indicator_singleton_right_of_mem_pair hθ hα₀ hα₁ hθ_mem
  filter_upwards [ae_forall_samplePosteriorKernel_samplePrefix_eq hα₀.le hα₁.le hP₀ hP₁ hθ_mem]
    with ω hω
  have htend : Tendsto
      (fun n ↦
        ∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
          ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
            (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
            (samplePrefix n ω)))
      atTop (𝓝 α) := by
    have hconst : (fun n ↦
        ∫ ϑ, ({θ₁} : Set Θ).indicator (1 : Θ → ℝ) ϑ
          ∂(@samplePosteriorKernel Θ Ω _ _ P (twoPointMixturePrior θ₀ θ₁ α) _
            (isProbabilityMeasure_twoPointMixturePrior θ₀ θ₁ hα₀.le hα₁.le) _ n
            (samplePrefix n ω))) = fun _ ↦ α := by
      ext n
      rw [hω n, integral_indicator_one (MeasurableSet.singleton θ₁),
        measureReal_twoPointMixturePrior_singleton_right hθ hα₀.le hα₁.le]
    rw [hconst]
    exact tendsto_const_nhds
  exact ⟨htend, hne, fun htend' ↦ hne (tendsto_nhds_unique htend htend')⟩

end DoobIdentifiabilitySharpness

/-! ### Concrete fair-Bernoulli counterexample on `Bool` -/

section BoolBernoulliCounterexample

/-- The fair coin measure $\frac{1}{2}\delta_{\mathrm{false}} + \frac{1}{2}\delta_{\mathrm{true}}$
on `Bool` is a probability measure. -/
theorem isProbabilityMeasure_half_dirac_bool :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- **Concrete `Bool` Bernoulli identifiability counterexample**: instantiating on
$\Theta = \Omega = \mathrm{Bool}$, $\theta_0 = \mathrm{false}$, $\theta_1 = \mathrm{true}$,
$\alpha = 1/2$, $P_\star = \frac{1}{2}\delta_{\mathrm{false}} + \frac{1}{2}\delta_{\mathrm{true}}$,
prior $Q = \mathrm{twoPointMixturePrior}\,\mathrm{false}\,\mathrm{true}\,(1/2)$, and constant Markov
kernel $P = \mathrm{Kernel.const}\,\mathrm{Bool}\,P_\star$ verifies `StandardBorelSpace Bool`,
`IsProbabilityMeasure P_star`, `¬ Function.Injective P`, failure of infinite-sample Dirac collapse,
failure of posterior set consistency at every $\theta \in \mathrm{Bool}$, and exact $L^1$ posterior
mean error $1 / 2$ for every sample size $n \in \mathbb{N}$. -/
theorem bool_bernoulli_identifiability_counterexample :
    let P_star : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let P : Kernel Bool Bool := Kernel.const Bool P_star
    let Q : Measure Bool := twoPointMixturePrior false true (1 / 2)
    let f : Bool → ℝ := ({true} : Set Bool).indicator 1
    StandardBorelSpace Bool ∧
      IsProbabilityMeasure P_star ∧
      ¬ Function.Injective P ∧
      (∀ᵐ ω ∂(@infiniteSampleKernel Bool Bool _ _ P
          ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ ∘ₘ Q),
        @infinitePosteriorKernel Bool Bool _ _ P Q _
          (isProbabilityMeasure_twoPointMixturePrior false true (by norm_num) (by norm_num))
          ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ ω = Q ∧
          ∀ b : Bool,
            @infinitePosteriorKernel Bool Bool _ _ P Q _
              (isProbabilityMeasure_twoPointMixturePrior false true (by norm_num) (by norm_num))
              ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ ω ≠ Measure.dirac b) ∧
      (∀ θ : Bool, ∀ᵐ ω ∂(@infiniteSampleKernel Bool Bool _ _ P
          ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ θ),
        Tendsto
          (fun n ↦
            (@samplePosteriorKernel Bool Bool _ _ P Q _
              (isProbabilityMeasure_twoPointMixturePrior false true (by norm_num) (by norm_num))
              ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ n (samplePrefix n ω)).real {true})
          atTop (𝓝 (1 / 2 : ℝ)) ∧
        ¬ Tendsto
          (fun n ↦
            (@samplePosteriorKernel Bool Bool _ _ P Q _
              (isProbabilityMeasure_twoPointMixturePrior false true (by norm_num) (by norm_num))
              ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ n (samplePrefix n ω)).real {true})
          atTop (𝓝 (f θ))) ∧
      ∀ n : ℕ,
        ∫ p,
            |(∫ ϑ, f ϑ
                ∂(@samplePosteriorKernel Bool Bool _ _ P Q _
                  (isProbabilityMeasure_twoPointMixturePrior false true (by norm_num) (by norm_num))
                  ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩ n (samplePrefix n p.2))) -
              f p.1|
          ∂(Q ⊗ₘ @infiniteSampleKernel Bool Bool _ _ P
            ⟨fun _ ↦ isProbabilityMeasure_half_dirac_bool⟩) = 1 / 2 := by
  dsimp only
  let P_star : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let _ : IsProbabilityMeasure P_star := isProbabilityMeasure_half_dirac_bool
  let P : Kernel Bool Bool := Kernel.const Bool P_star
  have hθ : false ≠ true := Bool.false_ne_true
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hP₀ : P false = P_star := Kernel.const_apply P_star false
  have hP₁ : P true = P_star := Kernel.const_apply P_star true
  refine ⟨inferInstance, isProbabilityMeasure_half_dirac_bool,
    not_injective_kernel_of_eq hθ hP₀ hP₁,
    (infinitePosteriorKernel_ne_dirac_ae_of_eq hθ hα₀ hα₁ hP₀ hP₁).2,
    fun θ ↦ ?_, fun n ↦ ?_⟩
  · have hmem : θ ∈ ({false, true} : Set Bool) := by cases θ <;> simp
    filter_upwards [(not_posteriorSetConsistent_of_twoPointMixturePrior
      hθ hα₀ hα₁ hP₀ hP₁).2.2.2.2 θ hmem] with ω hω
    exact ⟨hω.1, hω.2.2⟩
  · calc
      ∫ p,
          |(∫ ϑ, ({true} : Set Bool).indicator (1 : Bool → ℝ) ϑ
              ∂(@samplePosteriorKernel Bool Bool _ _ P (twoPointMixturePrior false true (1 / 2)) _
                (isProbabilityMeasure_twoPointMixturePrior false true (by norm_num) (by norm_num))
                _ n (samplePrefix n p.2))) -
            ({true} : Set Bool).indicator (1 : Bool → ℝ) p.1|
        ∂(twoPointMixturePrior false true (1 / 2) ⊗ₘ infiniteSampleKernel P)
        = 2 * (1 / 2 : ℝ) * (1 - 1 / 2) :=
          integral_abs_samplePosteriorKernel_sub_eq_two_mul hθ hα₀.le hα₁.le hP₀ hP₁ n
      _ = 1 / 2 := by norm_num

end BoolBernoulliCounterexample

end PaperLib.ProbabilityTheory
