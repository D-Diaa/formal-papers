module

public import PaperLib.Probability.MonteCarlo.MetropolisMinorization.Doeblin

/-!
# Uniform-Interval Random-Walk Metropolis Kernels and Small-Set Minorization

This module develops compactly supported uniform-interval random-walk Metropolis kernels on
$\mathbb{R}$, their reversibility, Bochner expectations for continuous observables, support
propagation, failure of global Doeblin minorization, and two-step small-set Lebesgue minorization:

1. **Random-walk Metropolis kernels on $\mathbb{R}$**: `ProbabilityTheory.rwStepDensity`,
   `ProbabilityTheory.rwMetropolisKernel`, detailed balance and invariance, continuous Bochner
   expectations, $k$-step support on $[x - k\delta, x + k\delta]$, and failure of global Doeblin
   minorization (`ProbabilityTheory.not_hasPosDoeblinMinorization_rwMetropolisKernel_pow`).
2. **Two-step small-set Lebesgue minorization**: `ProbabilityTheory.rwSmallSetMeasure`,
   extended-real and real-valued two-step minorization over $[-\delta, \delta]$, and positivity of
   the minorization weight when $0 < m \le p \le M < \infty$ on $[-\delta, \delta]$.

## Main declarations

* `ProbabilityTheory.rwStepDensity`, `ProbabilityTheory.rwMetropolisKernel`,
  `ProbabilityTheory.rwMetropolisKernel_eq_acceptRejectKernel`,
  `ProbabilityTheory.integrable_rwMetropolisKernel_of_continuous`,
  `ProbabilityTheory.integral_rwMetropolisKernel_of_continuous`,
  `ProbabilityTheory.rwMetropolisKernel_pow_apply_Icc`,
  `ProbabilityTheory.not_hasPosDoeblinMinorization_rwMetropolisKernel_pow`.
* `ProbabilityTheory.rwSmallSetMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_rwSmallSetMeasure`,
  `ProbabilityTheory.rwMetropolisKernel_sq_ge_rwSmallSetMeasure`,
  `ProbabilityTheory.rwMetropolisKernel_sq_real_ge_rwSmallSetMeasure`,
  `ProbabilityTheory.pos_and_rwMetropolisKernel_sq_real_ge_rwSmallSetMeasure`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- For step half-width $\delta \in \mathbb{R}$, the symmetric *uniform-interval random-walk step
density* on $\mathbb{R}$ equals $(2\delta)^{-1}\,\mathbf{1}_{[x - \delta, x + \delta]}(y)$ when
$\delta > 0$ and $0$ when $\delta \le 0$. -/
noncomputable def rwStepDensity (δ : ℝ) (x y : ℝ) : ℝ≥0∞ :=
  if 0 < δ then (Icc (x - δ) (x + δ)).indicator (fun _ ↦ ENNReal.ofReal ((2 * δ)⁻¹)) y else 0

/-- Definitional unfolding of `ProbabilityTheory.rwStepDensity`. -/
theorem rwStepDensity_def (δ x y : ℝ) :
    rwStepDensity δ x y =
      if 0 < δ then (Icc (x - δ) (x + δ)).indicator (fun _ ↦ ENNReal.ofReal ((2 * δ)⁻¹)) y
      else 0 := rfl

/-- For nonpositive step half-width $\delta \le 0$, `ProbabilityTheory.rwStepDensity` vanishes
identically. -/
@[simp, grind =]
theorem rwStepDensity_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) (x y : ℝ) : rwStepDensity δ x y = 0 := by
  rw [rwStepDensity_def, ite_eq_right (not_lt.mpr hδ)]

/-- For positive step half-width $\delta > 0$, `ProbabilityTheory.rwStepDensity` equals
$(2\delta)^{-1}\,\mathbf{1}_{[x - \delta, x + \delta]}(y)$. -/
@[simp, grind =]
theorem rwStepDensity_of_pos {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    rwStepDensity δ x y =
      (Icc (x - δ) (x + δ)).indicator (fun _ ↦ ENNReal.ofReal ((2 * δ)⁻¹)) y := by
  rw [rwStepDensity_def, ite_eq_left hδ]

/-- Inside the step interval $y \in [x - \delta, x + \delta]$ with $\delta > 0$,
`ProbabilityTheory.rwStepDensity` equals $(2\delta)^{-1}$. -/
theorem rwStepDensity_of_mem {δ x y : ℝ} (hδ : 0 < δ) (hy : y ∈ Icc (x - δ) (x + δ)) :
    rwStepDensity δ x y = ENNReal.ofReal ((2 * δ)⁻¹) := by
  rw [rwStepDensity_of_pos hδ, indicator_of_mem hy]

/-- Outside the step interval $y \notin [x - \delta, x + \delta]$,
`ProbabilityTheory.rwStepDensity` vanishes. -/
theorem rwStepDensity_of_notMem {δ x y : ℝ} (hy : y ∉ Icc (x - δ) (x + δ)) :
    rwStepDensity δ x y = 0 := by
  by_cases hδ : 0 < δ
  · rw [rwStepDensity_of_pos hδ, indicator_of_notMem hy]
  · exact rwStepDensity_of_nonpos (not_lt.mp hδ) x y

/-- Symmetry of `ProbabilityTheory.rwStepDensity` in the current and candidate states. -/
theorem rwStepDensity_symm (δ x y : ℝ) : rwStepDensity δ x y = rwStepDensity δ y x := by
  by_cases hδ : 0 < δ
  · have hmem : y ∈ Icc (x - δ) (x + δ) ↔ x ∈ Icc (y - δ) (y + δ) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ Icc (x - δ) (x + δ)
    · rw [rwStepDensity_of_mem hδ hy, rwStepDensity_of_mem hδ (hmem.mp hy)]
    · rw [rwStepDensity_of_notMem hy, rwStepDensity_of_notMem (mt hmem.mpr hy)]
  · rw [rwStepDensity_of_nonpos (not_lt.mp hδ), rwStepDensity_of_nonpos (not_lt.mp hδ)]

/-- `ProbabilityTheory.rwStepDensity` is finite everywhere. -/
theorem rwStepDensity_ne_top (δ x y : ℝ) : rwStepDensity δ x y ≠ ⊤ := by
  by_cases hδ : 0 < δ
  · by_cases hy : y ∈ Icc (x - δ) (x + δ)
    · rw [rwStepDensity_of_mem hδ hy]; exact ENNReal.ofReal_ne_top
    · rw [rwStepDensity_of_notMem hy]; exact ENNReal.zero_ne_top
  · rw [rwStepDensity_of_nonpos (not_lt.mp hδ)]; exact ENNReal.zero_ne_top

/-- Joint measurability of `ProbabilityTheory.rwStepDensity`. -/
theorem measurable_uncurry_rwStepDensity (δ : ℝ) :
    Measurable (Function.uncurry (rwStepDensity δ)) := by
  by_cases hδ : 0 < δ
  · have hset : MeasurableSet {q : ℝ × ℝ | q.1 - δ ≤ q.2 ∧ q.2 ≤ q.1 + δ} :=
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    have heq : Function.uncurry (rwStepDensity δ) =
        {q : ℝ × ℝ | q.1 - δ ≤ q.2 ∧ q.2 ≤ q.1 + δ}.indicator
          (fun _ ↦ ENNReal.ofReal ((2 * δ)⁻¹)) := by
      ext ⟨x, y⟩; rw [Function.uncurry_apply_pair, rwStepDensity_of_pos hδ]
      by_cases hy : y ∈ Icc (x - δ) (x + δ)
      · rw [indicator_of_mem hy, indicator_of_mem (mem_Icc.mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem fun h ↦ hy (mem_Icc.mpr h)]
    rw [heq]; exact measurable_const.indicator hset
  · rw [show Function.uncurry (rwStepDensity δ) = 0 from
      funext fun ⟨x, y⟩ ↦ rwStepDensity_of_nonpos (not_lt.mp hδ) x y]
    exact measurable_const

/-- For $\delta > 0$ and every $x \in \mathbb{R}$, `ProbabilityTheory.rwStepDensity` integrates
to $1$ against Lebesgue measure on $\mathbb{R}$. -/
theorem lintegral_rwStepDensity {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : ∫⁻ y, rwStepDensity δ x y = 1 := by
  have h2δ : 0 < 2 * δ := by positivity
  simp_rw [rwStepDensity_of_pos hδ]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    show x + δ - (x - δ) = 2 * δ by ring, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2δ.le),
    inv_mul_cancel₀ h2δ.ne', ENNReal.ofReal_one]

/-- For step half-width $\delta \in \mathbb{R}$ and unnormalized target density $p : \mathbb{R}
\to [0, \infty]$, the *uniform-interval random-walk Metropolis kernel* on $\mathbb{R}$ is
`ProbabilityTheory.mhKernel volume p (rwStepDensity δ)`. -/
noncomputable def rwMetropolisKernel (δ : ℝ) (p : ℝ → ℝ≥0∞) : Kernel ℝ ℝ :=
  mhKernel volume p (rwStepDensity δ)

/-- Definitional unfolding of `ProbabilityTheory.rwMetropolisKernel`. -/
theorem rwMetropolisKernel_def (δ : ℝ) (p : ℝ → ℝ≥0∞) :
    rwMetropolisKernel δ p = mhKernel volume p (rwStepDensity δ) := rfl

/-- For nonpositive step half-width $\delta \le 0$, `ProbabilityTheory.rwMetropolisKernel` is the
zero kernel. -/
@[simp, grind =]
theorem rwMetropolisKernel_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) (p : ℝ → ℝ≥0∞) :
    rwMetropolisKernel δ p = 0 := by
  have hq0 : rwStepDensity δ = 0 := funext fun x ↦ funext fun y ↦ rwStepDensity_of_nonpos hδ x y
  have hP0 : proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ) = 0 := by
    rw [hq0, proposalDensityKernel_def, Kernel.withDensity_zero]
  rw [rwMetropolisKernel_def, mhKernel_def, hP0]
  by_cases hα : Measurable (Function.uncurry (mhAcceptProb p (rwStepDensity δ)))
  · ext x s hs; rw [acceptRejectKernel_apply' 0 hα x hs]; simp
  · exact acceptRejectKernel_of_not_measurable 0 hα

/-- For Borel measurable $p : \mathbb{R} \to [0, \infty]$, `ProbabilityTheory.rwMetropolisKernel`
coincides with the accept–reject kernel driven by `proposalDensityKernel volume (rwStepDensity
δ)` and `ProbabilityTheory.targetRatioAcceptProb p`. -/
theorem rwMetropolisKernel_eq_acceptRejectKernel (δ : ℝ) {p : ℝ → ℝ≥0∞} (hp : Measurable p) :
    rwMetropolisKernel δ p =
      acceptRejectKernel (proposalDensityKernel volume (rwStepDensity δ))
        (targetRatioAcceptProb p) :=
  mhKernel_eq_acceptRejectKernel_of_symm volume hp (measurable_uncurry_rwStepDensity δ)
    (rwStepDensity_symm δ) (rwStepDensity_ne_top δ)

/-- Detailed balance of `ProbabilityTheory.rwMetropolisKernel` with respect to
`volume.withDensity p` whenever $p$ is measurable and finite everywhere. -/
theorem isReversible_rwMetropolisKernel (δ : ℝ) {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hp_top : ∀ x, p x ≠ ⊤) : (rwMetropolisKernel δ p).IsReversible (volume.withDensity p) :=
  isReversible_mhKernel volume hp (measurable_uncurry_rwStepDensity δ) hp_top
    (rwStepDensity_ne_top δ)

/-- Detailed balance of `ProbabilityTheory.rwMetropolisKernel` with respect to
`ProbabilityTheory.normalizedDensityMeasure volume p` when $p$ is measurable and finite. -/
theorem isReversible_rwMetropolisKernel_normalizedDensityMeasure (δ : ℝ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hp_top : ∀ x, p x ≠ ⊤) :
    (rwMetropolisKernel δ p).IsReversible (normalizedDensityMeasure volume p) :=
  isReversible_mhKernel_normalizedDensityMeasure volume hp (measurable_uncurry_rwStepDensity δ)
    hp_top (rwStepDensity_ne_top δ)

/-- Whenever $\delta > 0$ and $p$ is measurable, `ProbabilityTheory.rwMetropolisKernel` is a
Markov kernel. -/
theorem isMarkovKernel_rwMetropolisKernel {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) : IsMarkovKernel (rwMetropolisKernel δ p) :=
  isMarkovKernel_mhKernel volume hp (measurable_uncurry_rwStepDensity δ)
    (lintegral_rwStepDensity hδ)

/-- Whenever $\delta > 0$ and $p$ is measurable and finite everywhere, `volume.withDensity p` is
invariant under `ProbabilityTheory.rwMetropolisKernel`. -/
theorem invariant_rwMetropolisKernel {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hp_top : ∀ x, p x ≠ ⊤) : (rwMetropolisKernel δ p).Invariant (volume.withDensity p) :=
  invariant_mhKernel volume hp (measurable_uncurry_rwStepDensity δ) hp_top
    (rwStepDensity_ne_top δ) (lintegral_rwStepDensity hδ)

/-- Whenever $\delta > 0$ and $p$ is measurable and finite everywhere,
`ProbabilityTheory.normalizedDensityMeasure volume p` is invariant under
`ProbabilityTheory.rwMetropolisKernel`. -/
theorem invariant_rwMetropolisKernel_normalizedDensityMeasure {δ : ℝ} (hδ : 0 < δ)
    {p : ℝ → ℝ≥0∞} (hp : Measurable p) (hp_top : ∀ x, p x ≠ ⊤) :
    (rwMetropolisKernel δ p).Invariant (normalizedDensityMeasure volume p) :=
  invariant_mhKernel_normalizedDensityMeasure volume hp (measurable_uncurry_rwStepDensity δ)
    hp_top (rwStepDensity_ne_top δ) (lintegral_rwStepDensity hδ)

private lemma toReal_rwStepDensity_mul_eq_indicator {δ : ℝ} (hδ : 0 < δ) (p : ℝ → ℝ≥0∞)
    (g : ℝ → ℝ) (x : ℝ) :
    (fun y ↦ ((rwStepDensity δ x * targetRatioAcceptProb p x) y).toReal • g y) =
      (Icc (x - δ) (x + δ)).indicator
        (fun y ↦ (1 / (2 * δ)) * ((targetRatioAcceptProb p x y).toReal * g y)) := by
  ext y; simp only [Pi.mul_apply, smul_eq_mul, ENNReal.toReal_mul, one_div]
  by_cases hy : y ∈ Icc (x - δ) (x + δ)
  · rw [rwStepDensity_of_mem hδ hy, indicator_of_mem hy,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), mul_assoc]
  · simp [rwStepDensity_of_notMem hy, hy]

private lemma integrable_accepted_rwMetropolis {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Integrable f ((proposalDensityKernel volume (rwStepDensity δ) x).withDensity
      (targetRatioAcceptProb p x)) := by
  have hq := measurable_uncurry_rwStepDensity δ
  have hα := measurable_uncurry_targetRatioAcceptProb hp
  rw [proposalDensityKernel_apply volume hq x,
    ← withDensity_mul volume hq.of_uncurry_left hα.of_uncurry_left]
  have hw_lt : ∀ᵐ y : ℝ, (rwStepDensity δ x * targetRatioAcceptProb p x) y < ⊤ :=
    ae_of_all _ fun y ↦ ENNReal.mul_lt_top (rwStepDensity_ne_top δ x y).lt_top
      ((targetRatioAcceptProb_le_one p x y).trans_lt ENNReal.one_lt_top)
  rw [integrable_withDensity_iff_integrable_smul' (hq.of_uncurry_left.mul hα.of_uncurry_left) hw_lt,
    toReal_rwStepDensity_mul_eq_indicator hδ p f x, integrable_indicator_iff measurableSet_Icc]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (Icc (x - δ) (x + δ))) := ⟨by simp [Real.volume_Icc]⟩
  refine (Integrable.of_bound
    ((hα.of_uncurry_left.ennreal_toReal.mul hf.measurable).aestronglyMeasurable) (max C 0)
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ ?_)).const_mul _
  have hα_le : (targetRatioAcceptProb p x y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (targetRatioAcceptProb_le_one p x y)
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_mul hα_le ((hC y hy).trans (le_max_left C 0)) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma integrable_rejected_rwMetropolis {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) (f : ℝ → ℝ) (x : ℝ) :
    Integrable f (acceptRejectRejectionProb (proposalDensityKernel volume (rwStepDensity δ))
      (targetRatioAcceptProb p) x • Measure.dirac x) := by
  let P := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have : IsMarkovKernel P :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_rwStepDensity δ)
      (lintegral_rwStepDensity hδ)
  have hr_le : acceptRejectRejectionProb P (targetRatioAcceptProb p) x ≤ 1 := by
    rw [acceptRejectRejectionProb_eq_one_sub P (measurable_uncurry_targetRatioAcceptProb hp) x
      (targetRatioAcceptProb_le_one p x)]
    exact tsub_le_self
  exact (integrable_dirac (a := x) (f := f) (by simp)).smul_measure
    (ne_top_of_le_ne_top ENNReal.one_ne_top hr_le)

/-- When $\delta > 0$ and $p$ is Borel measurable, every continuous $f : \mathbb{R} \to
\mathbb{R}$ is Bochner integrable against `rwMetropolisKernel δ p x`. -/
theorem integrable_rwMetropolisKernel_of_continuous {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Integrable f (rwMetropolisKernel δ p x) := by
  have : IsMarkovKernel (proposalDensityKernel volume (rwStepDensity δ)) :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_rwStepDensity δ)
      (lintegral_rwStepDensity hδ)
  rw [rwMetropolisKernel_eq_acceptRejectKernel δ hp,
    acceptRejectKernel_apply _ (measurable_uncurry_targetRatioAcceptProb hp) x]
  exact (integrable_accepted_rwMetropolis hδ hp hf x).add_measure
    (integrable_rejected_rwMetropolis hδ hp f x)

/-- Bochner expectation formula for a continuous observable $f : \mathbb{R} \to \mathbb{R}$
against `ProbabilityTheory.rwMetropolisKernel` when $\delta > 0$ and $p$ is measurable. -/
theorem integral_rwMetropolisKernel_of_continuous {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    ∫ y, f y ∂(rwMetropolisKernel δ p x) =
      (1 / (2 * δ)) *
          (∫ y in (x - δ)..(x + δ), (targetRatioAcceptProb p x y).toReal * f y) +
        (1 - (1 / (2 * δ)) * ∫ y in (x - δ)..(x + δ), (targetRatioAcceptProb p x y).toReal) *
          f x := by
  let P := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have hq := measurable_uncurry_rwStepDensity δ
  have : IsMarkovKernel P :=
    isMarkovKernel_proposalDensityKernel volume hq (lintegral_rwStepDensity hδ)
  have hα := measurable_uncurry_targetRatioAcceptProb hp
  rw [rwMetropolisKernel_eq_acceptRejectKernel δ hp, acceptRejectKernel_apply P hα x,
    integral_add_measure (integrable_accepted_rwMetropolis hδ hp hf x)
      (integrable_rejected_rwMetropolis hδ hp f x)]
  have hw_meas : Measurable (rwStepDensity δ x * targetRatioAcceptProb p x) :=
    hq.of_uncurry_left.mul hα.of_uncurry_left
  have hw_lt : ∀ᵐ y : ℝ, (rwStepDensity δ x * targetRatioAcceptProb p x) y < ⊤ :=
    ae_of_all _ fun y ↦ ENNReal.mul_lt_top (rwStepDensity_ne_top δ x y).lt_top
      ((targetRatioAcceptProb_le_one p x y).trans_lt ENNReal.one_lt_top)
  have hacc : ∀ g : ℝ → ℝ, ∫ y, g y ∂((P x).withDensity (targetRatioAcceptProb p x)) =
      (1 / (2 * δ)) * ∫ y in (x - δ)..(x + δ), (targetRatioAcceptProb p x y).toReal * g y :=
    fun g ↦ by
      rw [proposalDensityKernel_apply volume hq x,
        ← withDensity_mul volume hq.of_uncurry_left hα.of_uncurry_left,
        integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt,
        toReal_rwStepDensity_mul_eq_indicator hδ p g x, integral_indicator measurableSet_Icc,
        integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ)]
  rw [hacc f, integral_smul_measure, integral_dirac, smul_eq_mul]
  congr 2
  have hlint_le : (∫⁻ y, targetRatioAcceptProb p x y ∂(P x)) ≤ 1 :=
    (lintegral_mono (targetRatioAcceptProb_le_one p x)).trans_eq (by simp)
  rw [acceptRejectRejectionProb_eq_one_sub P hα x (targetRatioAcceptProb_le_one p x),
    ENNReal.toReal_sub_of_le hlint_le ENNReal.one_ne_top, ENNReal.toReal_one]
  congr 1
  have hacc1 := hacc (fun _ ↦ 1)
  simp only [mul_one, integral_const, Measure.real, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul] at hacc1
  exact hacc1

private lemma rwMetropolisKernel_apply_Icc_of_measurable {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry (mhAcceptProb p (rwStepDensity δ)))) (x : ℝ) :
    rwMetropolisKernel δ p x (Icc (x - δ) (x + δ)) = 1 := by
  let P := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have hq := measurable_uncurry_rwStepDensity δ
  have : IsMarkovKernel P :=
    isMarkovKernel_proposalDensityKernel volume hq (lintegral_rwStepDensity hδ)
  have : IsMarkovKernel (rwMetropolisKernel δ p) := by
    rw [rwMetropolisKernel_def, mhKernel_def]
    exact isMarkovKernel_acceptRejectKernel P hα (mhAcceptProb_le_one p (rwStepDensity δ))
  have hx_not : x ∉ (Icc (x - δ) (x + δ))ᶜ := fun h ↦ h ⟨by linarith, by linarith⟩
  rw [← prob_compl_eq_zero_iff measurableSet_Icc, rwMetropolisKernel_def, mhKernel_def,
    acceptRejectKernel_apply' P hα x measurableSet_Icc.compl,
    indicator_of_notMem hx_not, zero_mul, add_zero, proposalDensityKernel_apply volume hq x,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hq.of_uncurry_left hα.of_uncurry_left
      measurableSet_Icc.compl]
  refine (setLIntegral_eq_zero_iff measurableSet_Icc.compl
    (hq.of_uncurry_left.mul hα.of_uncurry_left)).mpr (ae_of_all _ fun y hy ↦ ?_)
  simp [rwStepDensity_of_notMem hy]

private lemma rwMetropolisKernel_pow_apply_Icc_of_measurable {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry (mhAcceptProb p (rwStepDensity δ)))) (x : ℝ) (k : ℕ) :
    (rwMetropolisKernel δ p ^ k) x (Icc (x - k * δ) (x + k * δ)) = 1 := by
  have : IsMarkovKernel (proposalDensityKernel volume (rwStepDensity δ)) :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_rwStepDensity δ)
      (lintegral_rwStepDensity hδ)
  have : IsMarkovKernel (rwMetropolisKernel δ p) := by
    rw [rwMetropolisKernel_def, mhKernel_def]
    exact isMarkovKernel_acceptRejectKernel _ hα (mhAcceptProb_le_one p (rwStepDensity δ))
  induction k generalizing x with
  | zero =>
    have h0 : (rwMetropolisKernel δ p ^ 0 : Kernel ℝ ℝ) = Kernel.id := pow_zero _
    rw [h0, Nat.cast_zero, zero_mul, sub_zero, add_zero, Kernel.id_apply,
      Measure.dirac_apply' x measurableSet_Icc]; simp
  | succ k ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ k x measurableSet_Icc]
    have hcompl := (prob_compl_eq_zero_iff measurableSet_Icc).mpr (ih x)
    have hae : ∀ᵐ z ∂((rwMetropolisKernel δ p ^ k) x),
        rwMetropolisKernel δ p z (Icc (x - (k + 1 : ℕ) * δ) (x + (k + 1 : ℕ) * δ)) = 1 := by
      refine (ae_iff.mpr hcompl).mono fun z hz ↦ ?_
      have hsub : Icc (z - δ) (z + δ) ⊆ Icc (x - (k + 1 : ℕ) * δ) (x + (k + 1 : ℕ) * δ) := by
        intro y hy; simp only [mem_Icc, Nat.cast_add, Nat.cast_one] at hz hy ⊢
        constructor <;> linarith
      exact le_antisymm prob_le_one
        ((rwMetropolisKernel_apply_Icc_of_measurable hδ hα z).symm.trans_le (measure_mono hsub))
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]

/-- Interval support propagation: when $\delta > 0$ and $p$ is measurable, the $k$-step
random-walk Metropolis kernel from $x \in \mathbb{R}$ concentrates mass $1$ on $[x - k\delta, x +
k\delta]$ for every $k \in \mathbb{N}$. -/
theorem rwMetropolisKernel_pow_apply_Icc {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) (x : ℝ) (k : ℕ) :
    (rwMetropolisKernel δ p ^ k) x (Icc (x - k * δ) (x + k * δ)) = 1 :=
  rwMetropolisKernel_pow_apply_Icc_of_measurable hδ
    (measurable_uncurry_mhAcceptProb hp (measurable_uncurry_rwStepDensity δ)) x k

private lemma not_hasPosDoeblinMinorization_of_pow_support {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry (mhAcceptProb p (rwStepDensity δ)))) (k : ℕ) :
    ¬ HasPosDoeblinMinorization (rwMetropolisKernel δ p ^ k) := by
  intro hpos
  obtain ⟨ν, ε, hε, hdm⟩ := hasPosDoeblinMinorization_iff.mp hpos
  obtain ⟨hmk, hprob, _, hle⟩ := satisfiesDoeblinMinorization_iff.mp hdm
  let S : Set ℝ := Icc (-(k : ℝ) * δ) ((k : ℝ) * δ)
  have hS : MeasurableSet S := measurableSet_Icc
  have h0_supp : (rwMetropolisKernel δ p ^ k) 0 S = 1 := by
    simpa [S] using rwMetropolisKernel_pow_apply_Icc_of_measurable hδ hα 0 k
  have h0_c : ((rwMetropolisKernel δ p ^ k) 0).real Sᶜ = 0 := by
    have hc : ((rwMetropolisKernel δ p ^ k) 0) Sᶜ = 0 := (prob_compl_eq_zero_iff hS).mpr h0_supp
    simp [Measure.real, hc]
  let x₂ : ℝ := 2 * k * δ + 1
  have hT_supp := rwMetropolisKernel_pow_apply_Icc_of_measurable hδ hα x₂ k
  have hST_sub : S ⊆ (Icc (x₂ - k * δ) (x₂ + k * δ))ᶜ := by
    intro u hu huT; simp only [S, x₂, mem_Icc] at hu huT
    have : 0 ≤ (k : ℝ) * δ := by positivity
    linarith
  have hx2_S : ((rwMetropolisKernel δ p ^ k) x₂).real S = 0 := by
    have hc := measure_mono_null hST_sub ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hT_supp)
    simp [Measure.real, hc]
  have hνc : ν.real Sᶜ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right ((hle 0 hS.compl).trans_eq h0_c) hε) measureReal_nonneg
  have hνs : ν.real S = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right ((hle x₂ hS).trans_eq hx2_S) hε) measureReal_nonneg
  have huniv : ν.real S + ν.real Sᶜ = 1 := by rw [measureReal_compl hS]; simp [Measure.real]
  linarith

/-- Failure of global Doeblin minorization for compactly supported random-walk Metropolis on
$\mathbb{R}$: for every $\delta \in \mathbb{R}$, $p : \mathbb{R} \to [0, \infty]$, and $k \in
\mathbb{N}$, `(rwMetropolisKernel δ p) ^ k` admits no positive Doeblin minorization. -/
theorem not_hasPosDoeblinMinorization_rwMetropolisKernel_pow (δ : ℝ) (p : ℝ → ℝ≥0∞) (k : ℕ) :
    ¬ HasPosDoeblinMinorization (rwMetropolisKernel δ p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : (rwMetropolisKernel δ p ^ 0 : Kernel ℝ ℝ) = rwMetropolisKernel 1 1 ^ 0 := by
      rw [pow_zero, pow_zero]
    rw [h0]
    exact not_hasPosDoeblinMinorization_of_pow_support zero_lt_one
      (measurable_uncurry_mhAcceptProb measurable_const (measurable_uncurry_rwStepDensity 1)) 0
  · have hzero : ∀ hK0 : rwMetropolisKernel δ p = 0,
        ¬ HasPosDoeblinMinorization (rwMetropolisKernel δ p ^ k) := fun hK0 hpos ↦ by
      obtain ⟨_, _, _, hdm⟩ := hasPosDoeblinMinorization_iff.mp hpos
      obtain ⟨hmk, _, _, _⟩ := satisfiesDoeblinMinorization_iff.mp hdm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h1 : (rwMetropolisKernel δ p ^ (m + 1)) 0 univ = 1 := measure_univ
      rw [Kernel.pow_succ_apply_eq_lintegral _ m 0 MeasurableSet.univ, hK0] at h1
      simp at h1
    by_cases hδ : 0 < δ
    · by_cases hα : Measurable (Function.uncurry (mhAcceptProb p (rwStepDensity δ)))
      · exact not_hasPosDoeblinMinorization_of_pow_support hδ hα k
      · exact hzero (by
          rw [rwMetropolisKernel_def, mhKernel_def]
          exact acceptRejectKernel_of_not_measurable _ hα)
    · exact hzero (rwMetropolisKernel_of_nonpos (not_lt.mp hδ) p)

/-- For $\delta \in \mathbb{R}$, the *small-set uniform Lebesgue measure* on $[-\delta / 2,
\delta / 2]$ is `ProbabilityTheory.normalizedDensityMeasure volume ((Set.Icc (-δ / 2) (δ /
2)).indicator 1)`. -/
noncomputable def rwSmallSetMeasure (δ : ℝ) : Measure ℝ :=
  normalizedDensityMeasure volume ((Icc (-δ / 2) (δ / 2)).indicator 1)

/-- Definitional unfolding of `ProbabilityTheory.rwSmallSetMeasure`. -/
theorem rwSmallSetMeasure_def (δ : ℝ) :
    rwSmallSetMeasure δ = normalizedDensityMeasure volume ((Icc (-δ / 2) (δ / 2)).indicator 1) :=
  rfl

/-- For nonpositive $\delta \le 0$, `ProbabilityTheory.rwSmallSetMeasure` is the zero measure. -/
@[simp, grind =]
theorem rwSmallSetMeasure_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) : rwSmallSetMeasure δ = 0 := by
  rw [rwSmallSetMeasure_def, normalizedDensityMeasure_def,
    withDensity_indicator_one measurableSet_Icc]
  have hvol : volume (Icc (-δ / 2) (δ / 2)) = 0 := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_eq_zero.mpr (by linarith)
  rw [Measure.restrict_eq_zero.mpr hvol, smul_zero]

/-- Set evaluation of `ProbabilityTheory.rwSmallSetMeasure` on $A \subseteq \mathbb{R}$. -/
@[grind =] theorem rwSmallSetMeasure_apply (δ : ℝ) (A : Set ℝ) :
    rwSmallSetMeasure δ A = (ENNReal.ofReal δ)⁻¹ * volume (A ∩ Icc (-δ / 2) (δ / 2)) := by
  rw [rwSmallSetMeasure_def, normalizedDensityMeasure_def,
    lintegral_indicator_one measurableSet_Icc, Real.volume_Icc,
    show δ / 2 - -δ / 2 = δ by ring, withDensity_indicator_one measurableSet_Icc,
    smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]

/-- Real-valued set evaluation of `ProbabilityTheory.rwSmallSetMeasure` for $\delta > 0$:
$(\nu_\delta)_{\mathbb{R}}(A) = \delta^{-1}\,\lambda_{\mathbb{R}}(A \cap [-\delta / 2, \delta /
2])$. -/
theorem rwSmallSetMeasure_real_apply {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    (rwSmallSetMeasure δ).real A = δ⁻¹ * volume.real (A ∩ Icc (-δ / 2) (δ / 2)) := by
  rw [Measure.real, rwSmallSetMeasure_apply δ A, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hδ.le, Measure.real]

/-- For every $\delta > 0$, `ProbabilityTheory.rwSmallSetMeasure δ` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_rwSmallSetMeasure {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (rwSmallSetMeasure δ) := by
  rw [rwSmallSetMeasure_def]
  have hZ : ∫⁻ x : ℝ, (Icc (-δ / 2) (δ / 2)).indicator 1 x = ENNReal.ofReal δ := by
    rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; ring_nf
  exact isProbabilityMeasure_normalizedDensityMeasure
    (by rw [hZ]; exact ENNReal.ofReal_pos.mpr hδ) (by rw [hZ]; exact ENNReal.ofReal_ne_top)

private lemma div_le_mul_targetRatioAcceptProb {p : ℝ → ℝ≥0∞} {m M : ℝ≥0∞} {x z y : ℝ}
    (hx : m ≤ p x ∧ p x ≤ M) (hz : m ≤ p z ∧ p z ≤ M) (hy : m ≤ p y ∧ p y ≤ M) :
    m / M ≤ targetRatioAcceptProb p x z * targetRatioAcceptProb p z y := by
  by_cases hm₀ : m = 0; · simp [hm₀]
  by_cases hM_top : M = ⊤; · simp [hM_top]
  have hpx₀ : p x ≠ 0 := fun h ↦ hm₀ (nonpos_iff_eq_zero.mp (h ▸ hx.1))
  have hpz₀ : p z ≠ 0 := fun h ↦ hm₀ (nonpos_iff_eq_zero.mp (h ▸ hz.1))
  have hpx_top : p x ≠ ⊤ := ne_top_of_le_ne_top hM_top hx.2
  have hpz_top : p z ≠ ⊤ := ne_top_of_le_ne_top hM_top hz.2
  have hM₀ : M ≠ 0 := fun h ↦ hpz₀ (nonpos_iff_eq_zero.mp (h ▸ hz.2))
  rw [targetRatioAcceptProb_of_ne_zero hpx₀, targetRatioAcceptProb_of_ne_zero hpz₀]
  rcases le_total (p x) (p z) with hxz | hzx
  · rw [min_eq_left
        ((ENNReal.div_self hpx₀ hpx_top).symm.trans_le (ENNReal.div_le_div_right hxz _)),
      one_mul]
    exact le_min ((ENNReal.div_le_div_right (hx.1.trans hx.2) M).trans_eq
      (ENNReal.div_self hM₀ hM_top)) (ENNReal.div_le_div hy.1 hz.2)
  · rw [min_eq_right ((ENNReal.div_le_div_right hzx _).trans_eq (ENNReal.div_self hpx₀ hpx_top))]
    rcases le_total (p z) (p y) with hzy | hyz
    · rw [min_eq_left
        ((ENNReal.div_self hpz₀ hpz_top).symm.trans_le (ENNReal.div_le_div_right hzy _)), mul_one]
      exact ENNReal.div_le_div hz.1 hx.2
    · rw [min_eq_right ((ENNReal.div_le_div_right hyz _).trans_eq (ENNReal.div_self hpz₀ hpz_top))]
      have hcancel : (p z / p x) * (p y / p z) = p y / p x := by
        calc (p z / p x) * (p y / p z)
          _ = p y * (p x)⁻¹ * (p z * (p z)⁻¹) := by simp only [div_eq_mul_inv]; ring
          _ = p y / p x := by rw [ENNReal.mul_inv_cancel hpz₀ hpz_top, mul_one, div_eq_mul_inv]
      rw [hcancel]; exact ENNReal.div_le_div hy.1 hx.2

/-- Two-step small-set Lebesgue minorization (`ℝ≥0∞` version): if $\delta > 0$, $p : \mathbb{R}
\to [0, \infty]$ is Borel measurable, and $m \le p(u) \le M$ for all $u \in [-\delta, \delta]$,
then for every $x \in [-\delta, \delta]$ and measurable $A \subseteq \mathbb{R}$, $\frac{m /
M}{8}\,\nu_\delta(A) \le \bigl(K^{\mathrm{RW}}_{\delta, p}\bigr)^2(x, A)$. -/
theorem rwMetropolisKernel_sq_ge_rwSmallSetMeasure {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) {m M : ℝ≥0∞}
    (hp_bdd : ∀ u ∈ Icc (-δ) δ, m ≤ p u ∧ p u ≤ M) {x : ℝ} (hx : x ∈ Icc (-δ) δ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ((m / M) / 8) * rwSmallSetMeasure δ A ≤ (rwMetropolisKernel δ p ^ 2) x A := by
  let P := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have hq := measurable_uncurry_rwStepDensity δ
  have : IsMarkovKernel P :=
    isMarkovKernel_proposalDensityKernel volume hq (lintegral_rwStepDensity hδ)
  have hα := measurable_uncurry_targetRatioAcceptProb hp
  let J : Set ℝ := if 0 ≤ x then Icc 0 (δ / 2) else Icc (-δ / 2) 0
  have hJ_vol : volume J = ENNReal.ofReal (δ / 2) := by
    dsimp only [J]; split_ifs <;> rw [Real.volume_Icc] <;> ring_nf
  have hJ_sub_box : J ⊆ Icc (-δ) δ := by
    intro z hz; dsimp only [J] at hz
    split_ifs at hz <;> simp only [mem_Icc] at hz ⊢ <;> constructor <;> linarith
  have hJ_sub_step : J ⊆ Icc (x - δ) (x + δ) := by
    intro z hz; dsimp only [J] at hz; simp only [mem_Icc] at hx
    split_ifs at hz <;> simp only [mem_Icc] at hz ⊢ <;> constructor <;> linarith
  have hJ_bridge : ∀ z ∈ J, Icc (-δ / 2) (δ / 2) ⊆ Icc (z - δ) (z + δ) := by
    intro z hz y hy; dsimp only [J] at hz
    split_ifs at hz <;> simp only [mem_Icc] at hz hy ⊢ <;> constructor <;> linarith
  let B := A ∩ Icc (-δ / 2) (δ / 2)
  have hB_meas : MeasurableSet B := hA.inter measurableSet_Icc
  have hstep_ge : ∀ (u : ℝ) {S : Set ℝ}, MeasurableSet S →
      (∫⁻ w in S, rwStepDensity δ u w * targetRatioAcceptProb p u w) ≤
        rwMetropolisKernel δ p u S := fun u S hS ↦ by
    rw [rwMetropolisKernel_eq_acceptRejectKernel δ hp, acceptRejectKernel_apply' P hα u hS,
      proposalDensityKernel_apply volume hq u,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hq.of_uncurry_left hα.of_uncurry_left hS]
    exact self_le_add_right _ _
  have hck : (rwMetropolisKernel δ p ^ 2) x A =
      ∫⁻ z, rwMetropolisKernel δ p z A ∂(acceptRejectKernel P (targetRatioAcceptProb p) x) := by
    rw [← rwMetropolisKernel_eq_acceptRejectKernel δ hp]
    simpa using Kernel.pow_add_apply_eq_lintegral (rwMetropolisKernel δ p) 1 1 x hA
  have h_outer : (∫⁻ z in J, rwStepDensity δ x z * targetRatioAcceptProb p x z *
      rwMetropolisKernel δ p z A) ≤ (rwMetropolisKernel δ p ^ 2) x A := by
    rw [hck, lintegral_acceptRejectKernel P hα
      (Kernel.measurable_coe (rwMetropolisKernel δ p) hA) x]
    refine le_trans ?_ (self_le_add_right _ _)
    have hm_prod : Measurable
        (fun z ↦ targetRatioAcceptProb p x z * rwMetropolisKernel δ p z A) :=
      Measurable.mul (f := fun z ↦ targetRatioAcceptProb p x z)
        (g := fun z ↦ rwMetropolisKernel δ p z A) hα.of_uncurry_left (Kernel.measurable_coe _ hA)
    rw [proposalDensityKernel_apply volume hq x,
      lintegral_withDensity_eq_lintegral_mul volume hq.of_uncurry_left hm_prod]
    simp only [Pi.mul_apply, ← mul_assoc]; exact setLIntegral_le_lintegral J _
  refine le_trans ?_ h_outer
  have h_inner : ∀ z ∈ J,
      ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) * (m / M) * volume B ≤
        rwStepDensity δ x z * targetRatioAcceptProb p x z * rwMetropolisKernel δ p z A := by
    intro z hz; rw [rwStepDensity_of_mem hδ (hJ_sub_step hz)]
    have hz_step := (hstep_ge z hB_meas).trans (measure_mono inter_subset_left)
    calc ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) * (m / M) * volume B
      _ = ∫⁻ _ in B, ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) * (m / M) := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal ((2 * δ)⁻¹) * targetRatioAcceptProb p x z *
            (rwStepDensity δ z y * targetRatioAcceptProb p z y) := by
        refine setLIntegral_mono
          (measurable_const.mul (hq.of_uncurry_left.mul hα.of_uncurry_left)) fun y hy ↦ ?_
        rw [rwStepDensity_of_mem hδ (hJ_bridge z hz hy.2)]
        have hy_box : y ∈ Icc (-δ) δ := by
          simp only [B, mem_inter_iff, mem_Icc] at hy; constructor <;> linarith
        exact (mul_le_mul_right (div_le_mul_targetRatioAcceptProb (hp_bdd x hx)
          (hp_bdd z (hJ_sub_box hz)) (hp_bdd y hy_box)) _).trans_eq (by ring)
      _ = ENNReal.ofReal ((2 * δ)⁻¹) * targetRatioAcceptProb p x z *
            ∫⁻ y in B, rwStepDensity δ z y * targetRatioAcceptProb p z y :=
        lintegral_const_mul _ (hq.of_uncurry_left.mul hα.of_uncurry_left)
      _ ≤ ENNReal.ofReal ((2 * δ)⁻¹) * targetRatioAcceptProb p x z *
            rwMetropolisKernel δ p z A := mul_le_mul_right hz_step _
  have h8δ : ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) *
      ENNReal.ofReal (δ / 2) = 8⁻¹ * (ENNReal.ofReal δ)⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), ← ENNReal.ofReal_mul (by positivity),
      show (2 * δ)⁻¹ * (2 * δ)⁻¹ * (δ / 2) = (8 * δ)⁻¹ by field_simp; ring,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  calc ((m / M) / 8) * rwSmallSetMeasure δ A
    _ = (ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) * (m / M) * volume B) *
          volume J := by
      rw [rwSmallSetMeasure_apply δ A, hJ_vol, div_eq_mul_inv (m / M) 8]
      calc (m / M * 8⁻¹) * ((ENNReal.ofReal δ)⁻¹ * volume B)
        _ = (8⁻¹ * (ENNReal.ofReal δ)⁻¹) * (m / M) * volume B := by ring
        _ = (ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) * (m / M) * volume B) *
              ENNReal.ofReal (δ / 2) := by rw [← h8δ]; ring
    _ = ∫⁻ _ in J,
          ENNReal.ofReal ((2 * δ)⁻¹) * ENNReal.ofReal ((2 * δ)⁻¹) * (m / M) * volume B := by
      rw [setLIntegral_const]
    _ ≤ ∫⁻ z in J, rwStepDensity δ x z * targetRatioAcceptProb p x z *
          rwMetropolisKernel δ p z A := setLIntegral_mono
        ((hq.of_uncurry_left.mul hα.of_uncurry_left).mul (Kernel.measurable_coe _ hA)) h_inner

/-- Real-valued two-step small-set Lebesgue minorization: if $\delta > 0$, $p$ is measurable, and
$m \le p(u) \le M$ on $[-\delta, \delta]$, then for all $x \in [-\delta, \delta]$ and measurable
$A \subseteq \mathbb{R}$, $\frac{(m / M)_{\mathbb{R}}}{8}\,(\nu_\delta)_{\mathbb{R}}(A) \le
\bigl((K^{\mathrm{RW}}_{\delta, p})^2(x, A)\bigr)_{\mathbb{R}}$. -/
theorem rwMetropolisKernel_sq_real_ge_rwSmallSetMeasure {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) {m M : ℝ≥0∞}
    (hp_bdd : ∀ u ∈ Icc (-δ) δ, m ≤ p u ∧ p u ≤ M) {x : ℝ} (hx : x ∈ Icc (-δ) δ)
    {A : Set ℝ} (hA : MeasurableSet A) : ((m / M).toReal / 8) * (rwSmallSetMeasure δ).real A ≤
      ((rwMetropolisKernel δ p ^ 2) x).real A := by
  have : IsMarkovKernel (rwMetropolisKernel δ p) := isMarkovKernel_rwMetropolisKernel hδ hp
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_div] using
    ENNReal.toReal_mono (measure_ne_top ((rwMetropolisKernel δ p ^ 2) x) A)
      (rwMetropolisKernel_sq_ge_rwSmallSetMeasure hδ hp hp_bdd hx hA)

/-- Non-degenerate two-step small-set Lebesgue minorization when $0 < m \le p(u) \le M < \infty$
on $[-\delta, \delta]$: the minorization weight $(m / M)_{\mathbb{R}} / 8$ is strictly positive
and lower-bounds $((K^{\mathrm{RW}}_{\delta, p})^2(x, A))_{\mathbb{R}}$ against
$(\nu_\delta)_{\mathbb{R}}(A)$ uniformly over $x \in [-\delta, \delta]$. -/
theorem pos_and_rwMetropolisKernel_sq_real_ge_rwSmallSetMeasure {δ : ℝ} (hδ : 0 < δ)
    {p : ℝ → ℝ≥0∞} (hp : Measurable p) {m M : ℝ≥0∞} (hm₀ : 0 < m) (hM_top : M ≠ ⊤)
    (hp_bdd : ∀ u ∈ Icc (-δ) δ, m ≤ p u ∧ p u ≤ M) : 0 < (m / M).toReal / 8 ∧
      ∀ x ∈ Icc (-δ) δ, ∀ ⦃A : Set ℝ⦄, MeasurableSet A →
        ((m / M).toReal / 8) * (rwSmallSetMeasure δ).real A ≤
          ((rwMetropolisKernel δ p ^ 2) x).real A := by
  have hm_le_M : m ≤ M :=
    (hp_bdd 0 ⟨by linarith, by linarith⟩).1.trans (hp_bdd 0 ⟨by linarith, by linarith⟩).2
  exact ⟨div_pos (ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨hm₀.ne', hM_top⟩)
      (ENNReal.div_ne_top (ne_top_of_le_ne_top hM_top hm_le_M) (hm₀.trans_le hm_le_M).ne'))
      (by norm_num),
    fun x hx A hA ↦ rwMetropolisKernel_sq_real_ge_rwSmallSetMeasure hδ hp hp_bdd hx hA⟩

end ProbabilityTheory
