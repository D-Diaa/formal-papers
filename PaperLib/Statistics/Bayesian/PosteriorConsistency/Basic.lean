module

public import PaperLib.Statistics.HighDimensional.MetricAssouad

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Scheffé's Total Variation–$L^1$ Identity, $\sigma$-Finite Reductions, and Sample Kernels

Foundational measure-theoretic and kernel infrastructure for Bayesian posterior consistency on
general measurable spaces:

1. **Guarded event-supremum and Scheffé's $\sigma$-finite total variation–$L^1$ identity**:
   the nonempty, bounded-above set `PaperLib.ProbabilityTheory.eventAbsDiffSet` of absolute
   event-mass differences $|\nu_1(A) - \nu_2(A)|$, its supremum bridge to
   `ProbabilityTheory.probTvDist`, the explicit Hahn decomposition $\{ \mathrm{d}\nu_1/\mathrm{d}\mu
   \le \mathrm{d}\nu_2/\mathrm{d}\mu \}$ with respect to any $\sigma$-finite dominating measure
   $\mu$, Scheffé's identity `tvDist ν₁ ν₂ = ∫ |p₁ - p₂| ∂μ` and
   `probTvDist ν₁ ν₂ = (1 / 2) * ∫ |p₁ - p₂| ∂μ`, and bounded $L^1$-to-$L^2$ convergence
   `PaperLib.ProbabilityTheory.tendsto_integral_sq_of_tendsto_integral_abs`.
2. **$\sigma$-finite dominating measure reduction to an equivalent probability measure**:
   every nonzero $\sigma$-finite measure $\mu$ admits a strictly positive measurable integrable
   unit-mass density $h : \Omega \to (0, \infty)$ whose weighted measure
   $\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$ is a probability measure mutually
   absolutely continuous with $\mu$, preserving a.e. predicates on $\Omega$ and $\Omega \times
   \Omega'$, rescaling Radon–Nikodym densities by $p / h$, and preserving $L^1$ density distances.
3. **Finite-prefix filtrations, countable sample kernels, and dominated Markov kernels**:
   the coordinate prefix projections `PaperLib.ProbabilityTheory.samplePrefix`, monotonicity and
   tail generation `(⨆ n, comap (samplePrefix n) _) = inferInstance` on $\Omega^{\mathbb{N}}$, the
   countable i.i.d. kernel `PaperLib.ProbabilityTheory.infiniteSampleKernel` with prefix marginals
   equal to `ProbabilityTheory.iidSampleKernel`, measurability of dominated probability families
   with jointly measurable Radon–Nikodym densities
   (`PaperLib.ProbabilityTheory.measurable_of_dominated_rnDeriv`),
   `PaperLib.ProbabilityTheory.dominatedMarkovKernel`, and Gaussian location benchmarks on
   $\mathbb{R}$.

## Main declarations

- `PaperLib.ProbabilityTheory.eventAbsDiffSet`,
  `PaperLib.ProbabilityTheory.eventAbsDiffSet_nonempty`,
  `PaperLib.ProbabilityTheory.eventAbsDiffSet_bddAbove`,
  `PaperLib.ProbabilityTheory.probTvDist_eq_sSup_eventAbsDiffSet`: guarded event-difference
  supremum for normalized total-variation distance.
- `PaperLib.ProbabilityTheory.isHahnDecomposition_rnDeriv_le`,
  `PaperLib.ProbabilityTheory.integrable_abs_sub_of_rnDeriv`,
  `PaperLib.ProbabilityTheory.tvDist_eq_integral_abs_sub_of_rnDeriv`,
  `PaperLib.ProbabilityTheory.probTvDist_eq_half_integral_abs_sub_of_rnDeriv`,
  `PaperLib.ProbabilityTheory.sSup_eventAbsDiffSet_eq_half_integral_abs_sub`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_le_two_of_rnDeriv`,
  `PaperLib.ProbabilityTheory.tendsto_probTvDist_of_tendsto_integral_abs_sub`,
  `PaperLib.ProbabilityTheory.tendsto_integral_sq_of_tendsto_integral_abs`: Scheffé's
  $\sigma$-finite TV–$L^1$ identities and bounded $L^1 \to L^2$ convergence.
- `PaperLib.ProbabilityTheory.exists_pos_measurable_probability_withDensity`,
  `PaperLib.ProbabilityTheory.absolutelyContinuous_of_pos_withDensity`,
  `PaperLib.ProbabilityTheory.ae_withDensity_pos_iff`,
  `PaperLib.ProbabilityTheory.ae_prod_withDensity_pos_iff`,
  `PaperLib.ProbabilityTheory.rnDeriv_div_ae_eq_of_pos_withDensity`,
  `PaperLib.ProbabilityTheory.integral_abs_div_sub_div_withDensity`: reduction of a nonzero
  $\sigma$-finite dominating measure to an equivalent probability measure.
- `PaperLib.ProbabilityTheory.samplePrefix`,
  `PaperLib.ProbabilityTheory.monotone_comap_samplePrefix`,
  `PaperLib.ProbabilityTheory.iSup_comap_samplePrefix_eq`,
  `PaperLib.ProbabilityTheory.infiniteSampleKernel`,
  `PaperLib.ProbabilityTheory.map_samplePrefix_infiniteSampleKernel`,
  `PaperLib.ProbabilityTheory.measurable_of_dominated_rnDeriv`,
  `PaperLib.ProbabilityTheory.dominatedMarkovKernel`: prefix $\sigma$-algebra filtration, countable
  i.i.d. sample kernels, and dominated Markov kernels, with Gaussian sanity checks
  `PaperLib.ProbabilityTheory.probTvDist_gaussianReal_zero_one_pos_and_l1`,
  `PaperLib.ProbabilityTheory.exists_pos_withDensity_gaussianReal_zero_one`, and
  `PaperLib.ProbabilityTheory.dominatedMarkovKernel_gaussianReal_location`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Guarded event-supremum and Scheffé's $\sigma$-finite TV–$L^1$ identity -/

section EventSupremum

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Set of absolute real event-measure differences $\{|\nu_1(A) - \nu_2(A)| : A \in \mathcal{F}\}$
between two measures $\nu_1, \nu_2$ on $\Omega$. -/
noncomputable def eventAbsDiffSet (ν₁ ν₂ : Measure Ω) : Set ℝ :=
  {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |ν₁.real A - ν₂.real A|}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eventAbsDiffSet`. -/
theorem eventAbsDiffSet_def (ν₁ ν₂ : Measure Ω) :
    eventAbsDiffSet ν₁ ν₂ =
      {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |ν₁.real A - ν₂.real A|} := by rfl

@[grind =] theorem mem_eventAbsDiffSet_iff {ν₁ ν₂ : Measure Ω} {r : ℝ} :
    r ∈ eventAbsDiffSet ν₁ ν₂ ↔
      ∃ A : Set Ω, MeasurableSet A ∧ r = |ν₁.real A - ν₂.real A| := Iff.rfl

/-- For every measurable event $A$, $|\nu_1(A) - \nu_2(A)|$ belongs to `eventAbsDiffSet ν₁ ν₂`. -/
theorem abs_measureReal_sub_mem_eventAbsDiffSet (ν₁ ν₂ : Measure Ω) {A : Set Ω}
    (hA : MeasurableSet A) : |ν₁.real A - ν₂.real A| ∈ eventAbsDiffSet ν₁ ν₂ := ⟨A, hA, rfl⟩

/-- Zero belongs to `eventAbsDiffSet ν₁ ν₂` via the empty event. -/
theorem zero_mem_eventAbsDiffSet (ν₁ ν₂ : Measure Ω) : (0 : ℝ) ∈ eventAbsDiffSet ν₁ ν₂ :=
  ⟨∅, MeasurableSet.empty, by simp⟩

/-- Symmetry of `eventAbsDiffSet` in its two measure arguments. -/
theorem eventAbsDiffSet_comm (ν₁ ν₂ : Measure Ω) :
    eventAbsDiffSet ν₁ ν₂ = eventAbsDiffSet ν₂ ν₁ := by
  ext r; simp only [mem_eventAbsDiffSet_iff]
  exact ⟨fun ⟨A, hA, hr⟩ ↦ ⟨A, hA, hr.trans (abs_sub_comm _ _)⟩,
    fun ⟨A, hA, hr⟩ ↦ ⟨A, hA, hr.trans (abs_sub_comm _ _)⟩⟩

@[simp, grind =] theorem eventAbsDiffSet_self (ν : Measure Ω) : eventAbsDiffSet ν ν = {0} := by
  ext r; simp only [mem_eventAbsDiffSet_iff, sub_self, abs_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨∅, MeasurableSet.empty, hr⟩⟩

/-- `eventAbsDiffSet ν₁ ν₂` is always nonempty (witnessed by $\emptyset$). -/
theorem eventAbsDiffSet_nonempty (ν₁ ν₂ : Measure Ω) : (eventAbsDiffSet ν₁ ν₂).Nonempty :=
  ⟨0, zero_mem_eventAbsDiffSet ν₁ ν₂⟩

/-- For finite measures $\nu_1, \nu_2$, `eventAbsDiffSet ν₁ ν₂` is bounded above by
`tvDist ν₁ ν₂`. -/
theorem eventAbsDiffSet_bddAbove (ν₁ ν₂ : Measure Ω)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] : BddAbove (eventAbsDiffSet ν₁ ν₂) :=
  ⟨tvDist ν₁ ν₂, by rintro _ ⟨A, hA, rfl⟩; exact abs_measureReal_sub_le_tvDist hA⟩

/-- Every measurable event difference $|\nu_1(A) - \nu_2(A)|$ between finite measures is bounded by
`sSup (eventAbsDiffSet ν₁ ν₂)`. -/
theorem abs_measureReal_sub_le_sSup_eventAbsDiffSet (ν₁ ν₂ : Measure Ω)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {A : Set Ω} (hA : MeasurableSet A) :
    |ν₁.real A - ν₂.real A| ≤ sSup (eventAbsDiffSet ν₁ ν₂) :=
  le_csSup (eventAbsDiffSet_bddAbove ν₁ ν₂) (abs_measureReal_sub_mem_eventAbsDiffSet ν₁ ν₂ hA)

/-- Nonnegativity of `sSup (eventAbsDiffSet ν₁ ν₂)`. -/
theorem sSup_eventAbsDiffSet_nonneg (ν₁ ν₂ : Measure Ω) : 0 ≤ sSup (eventAbsDiffSet ν₁ ν₂) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Symmetry of `sSup (eventAbsDiffSet ν₁ ν₂)`. -/
theorem sSup_eventAbsDiffSet_comm (ν₁ ν₂ : Measure Ω) :
    sSup (eventAbsDiffSet ν₁ ν₂) = sSup (eventAbsDiffSet ν₂ ν₁) := by rw [eventAbsDiffSet_comm]

/-- Evaluating `sSup (eventAbsDiffSet ν ν)` on identical measures yields zero. -/
@[grind =] theorem sSup_eventAbsDiffSet_self (ν : Measure Ω) :
    sSup (eventAbsDiffSet ν ν) = 0 := by simp

/-- Eventwise upper bounds on $|\nu_1(A) - \nu_2(A)|$ bound `sSup (eventAbsDiffSet ν₁ ν₂)`. -/
theorem sSup_eventAbsDiffSet_le_of_forall {ν₁ ν₂ : Measure Ω} {b : ℝ}
    (h : ∀ A : Set Ω, MeasurableSet A → |ν₁.real A - ν₂.real A| ≤ b) :
    sSup (eventAbsDiffSet ν₁ ν₂) ≤ b :=
  csSup_le (eventAbsDiffSet_nonempty ν₁ ν₂) fun _ ⟨A, hA, hr⟩ ↦ hr ▸ h A hA

/-- For probability measures $\nu_1, \nu_2$, the normalized total-variation distance
`probTvDist ν₁ ν₂` equals the guarded supremum `sSup (eventAbsDiffSet ν₁ ν₂)`. -/
theorem probTvDist_eq_sSup_eventAbsDiffSet (ν₁ ν₂ : Measure Ω)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    probTvDist ν₁ ν₂ = sSup (eventAbsDiffSet ν₁ ν₂) := by
  apply le_antisymm
  · rw [probTvDist_eq_iSup_abs_measureReal_sub ν₁ ν₂]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]; exact abs_measureReal_sub_le_sSup_eventAbsDiffSet ν₁ ν₂ hB
    · simp [hB, sSup_eventAbsDiffSet_nonneg]
  · exact sSup_eventAbsDiffSet_le_of_forall fun _ hA ↦ abs_measureReal_sub_le_probTvDist ν₁ ν₂ hA

/-- For probability measures $\nu_1, \nu_2$, `sSup (eventAbsDiffSet ν₁ ν₂) ≤ 1`. -/
theorem sSup_eventAbsDiffSet_le_one (ν₁ ν₂ : Measure Ω)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    sSup (eventAbsDiffSet ν₁ ν₂) ≤ 1 := by
  rw [← probTvDist_eq_sSup_eventAbsDiffSet]; exact probTvDist_le_one ν₁ ν₂

end EventSupremum

section ScheffeTV

/-- For finite measures $\nu_1, \nu_2$ dominated by a $\sigma$-finite measure $\mu$, the measurable
set $\{\omega : \frac{\mathrm{d}\nu_1}{\mathrm{d}\mu}(\omega) \le
\frac{\mathrm{d}\nu_2}{\mathrm{d}\mu}(\omega)\}$ is a Hahn decomposition for $(\nu_1, \nu_2)$. -/
theorem isHahnDecomposition_rnDeriv_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ν₁ ν₂ : Measure Ω} [SigmaFinite μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ν₁ ≪ μ) (h₂ : ν₂ ≪ μ) :
    IsHahnDecomposition ν₁ ν₂ {ω | ν₁.rnDeriv μ ω ≤ ν₂.rnDeriv μ ω} where
  measurableSet :=
    measurableSet_le (Measure.measurable_rnDeriv ν₁ μ) (Measure.measurable_rnDeriv ν₂ μ)
  le_on := Measure.le_iff.mpr fun t ht ↦ by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      ← Measure.setLIntegral_rnDeriv h₁, ← Measure.setLIntegral_rnDeriv h₂]
    exact setLIntegral_mono (Measure.measurable_rnDeriv ν₂ μ) fun _ hω ↦ hω.2
  ge_on_compl := Measure.le_iff.mpr fun t ht ↦ by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      ← Measure.setLIntegral_rnDeriv h₁, ← Measure.setLIntegral_rnDeriv h₂]
    exact setLIntegral_mono (Measure.measurable_rnDeriv ν₁ μ) fun _ hω ↦ le_of_not_ge hω.2

/-- If $p_1$ and $p_2$ are $\mu$-almost-everywhere equal to the real Radon–Nikodym derivatives of
finite measures $\nu_1$ and $\nu_2$ against $\mu$, then $|p_1 - p_2|$ is $\mu$-integrable. -/
theorem integrable_abs_sub_of_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν₁ ν₂ : Measure Ω} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {p₁ p₂ : Ω → ℝ}
    (hp₁ : p₁ =ᵐ[μ] fun ω ↦ (ν₁.rnDeriv μ ω).toReal)
    (hp₂ : p₂ =ᵐ[μ] fun ω ↦ (ν₂.rnDeriv μ ω).toReal) :
    Integrable (fun ω ↦ |p₁ ω - p₂ ω|) μ := by
  have hi₁ : Integrable p₁ μ := (integrable_congr hp₁).mpr Measure.integrable_toReal_rnDeriv
  have hi₂ : Integrable p₂ μ := (integrable_congr hp₂).mpr Measure.integrable_toReal_rnDeriv
  exact (hi₁.sub hi₂).abs

/-- **Scheffé's total variation–$L^1$ identity (unnormalized `tvDist`)**: if finite measures
$\nu_1, \nu_2 \ll \mu$ have $\mu$-almost-everywhere real Radon–Nikodym densities $p_1, p_2$ with
respect to a $\sigma$-finite measure $\mu$, then
$\mathrm{tvDist}(\nu_1, \nu_2) = \int |p_1 - p_2|\,\mathrm{d}\mu$. -/
theorem tvDist_eq_integral_abs_sub_of_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν₁ ν₂ : Measure Ω} [SigmaFinite μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {p₁ p₂ : Ω → ℝ} (h₁ : ν₁ ≪ μ) (h₂ : ν₂ ≪ μ)
    (hp₁ : p₁ =ᵐ[μ] fun ω ↦ (ν₁.rnDeriv μ ω).toReal)
    (hp₂ : p₂ =ᵐ[μ] fun ω ↦ (ν₂.rnDeriv μ ω).toReal) :
    tvDist ν₁ ν₂ = ∫ ω, |p₁ ω - p₂ ω| ∂μ := by
  set s : Set Ω := {ω | ν₁.rnDeriv μ ω ≤ ν₂.rnDeriv μ ω}
  have h_hahn : IsHahnDecomposition ν₁ ν₂ s := isHahnDecomposition_rnDeriv_le h₁ h₂
  have hs : MeasurableSet s := h_hahn.measurableSet
  have hq₁ : Integrable (fun ω ↦ (ν₁.rnDeriv μ ω).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hq₂ : Integrable (fun ω ↦ (ν₂.rnDeriv μ ω).toReal) μ := Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq,
    ← Measure.setIntegral_toReal_rnDeriv h₂ s, ← Measure.setIntegral_toReal_rnDeriv h₁ s,
    ← Measure.setIntegral_toReal_rnDeriv h₁ sᶜ, ← Measure.setIntegral_toReal_rnDeriv h₂ sᶜ,
    ← integral_sub hq₂.integrableOn hq₁.integrableOn,
    ← integral_sub hq₁.integrableOn hq₂.integrableOn]
  have hs_eq :
      ∫ ω in s, ((ν₂.rnDeriv μ ω).toReal - (ν₁.rnDeriv μ ω).toReal) ∂μ =
        ∫ ω in s, |(ν₁.rnDeriv μ ω).toReal - (ν₂.rnDeriv μ ω).toReal| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (Measure.rnDeriv_ne_top ν₂ μ)]
      with ω hω htop
    have hle : (ν₁.rnDeriv μ ω).toReal ≤ (ν₂.rnDeriv μ ω).toReal := ENNReal.toReal_mono htop hω
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hsc_eq :
      ∫ ω in sᶜ, ((ν₁.rnDeriv μ ω).toReal - (ν₂.rnDeriv μ ω).toReal) ∂μ =
        ∫ ω in sᶜ, |(ν₁.rnDeriv μ ω).toReal - (ν₂.rnDeriv μ ω).toReal| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae (Measure.rnDeriv_ne_top ν₁ μ)]
      with ω hω htop
    have hle : (ν₂.rnDeriv μ ω).toReal ≤ (ν₁.rnDeriv μ ω).toReal :=
      ENNReal.toReal_mono htop (le_of_not_ge hω)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hq_abs :
      Integrable (fun ω ↦ |(ν₁.rnDeriv μ ω).toReal - (ν₂.rnDeriv μ ω).toReal|) μ :=
    (hq₁.sub hq₂).abs
  rw [hs_eq, hsc_eq, integral_add_compl hs hq_abs]
  refine integral_congr_ae ?_
  filter_upwards [hp₁, hp₂] with ω hω₁ hω₂
  rw [hω₁, hω₂]

/-- **Scheffé's identity for normalized total-variation distance**: for finite measures
$\nu_1, \nu_2 \ll \mu$ with $\mu$-almost-everywhere real densities $p_1, p_2$ against a
$\sigma$-finite measure $\mu$,
$\mathrm{probTvDist}(\nu_1, \nu_2) = \frac{1}{2} \int |p_1 - p_2|\,\mathrm{d}\mu$. -/
theorem probTvDist_eq_half_integral_abs_sub_of_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν₁ ν₂ : Measure Ω} [SigmaFinite μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {p₁ p₂ : Ω → ℝ} (h₁ : ν₁ ≪ μ) (h₂ : ν₂ ≪ μ)
    (hp₁ : p₁ =ᵐ[μ] fun ω ↦ (ν₁.rnDeriv μ ω).toReal)
    (hp₂ : p₂ =ᵐ[μ] fun ω ↦ (ν₂.rnDeriv μ ω).toReal) :
    probTvDist ν₁ ν₂ = (1 / 2 : ℝ) * ∫ ω, |p₁ ω - p₂ ω| ∂μ := by
  rw [probTvDist_def, tvDist_eq_integral_abs_sub_of_rnDeriv h₁ h₂ hp₁ hp₂]

/-- **Scheffé's event-supremum identity**: for probability measures $\nu_1, \nu_2 \ll \mu$ with
$\mu$-almost-everywhere real densities $p_1, p_2$ against a $\sigma$-finite measure $\mu$,
$\sup_{A \in \mathcal{F}} |\nu_1(A) - \nu_2(A)| = \frac{1}{2} \int |p_1 - p_2|\,\mathrm{d}\mu$. -/
theorem sSup_eventAbsDiffSet_eq_half_integral_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ ν₁ ν₂ : Measure Ω} [SigmaFinite μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {p₁ p₂ : Ω → ℝ} (h₁ : ν₁ ≪ μ) (h₂ : ν₂ ≪ μ)
    (hp₁ : p₁ =ᵐ[μ] fun ω ↦ (ν₁.rnDeriv μ ω).toReal)
    (hp₂ : p₂ =ᵐ[μ] fun ω ↦ (ν₂.rnDeriv μ ω).toReal) :
    sSup (eventAbsDiffSet ν₁ ν₂) = (1 / 2 : ℝ) * ∫ ω, |p₁ ω - p₂ ω| ∂μ := by
  rw [← probTvDist_eq_sSup_eventAbsDiffSet,
    probTvDist_eq_half_integral_abs_sub_of_rnDeriv h₁ h₂ hp₁ hp₂]

/-- For probability measures $\nu_1, \nu_2 \ll \mu$ with $\mu$-almost-everywhere real densities
$p_1, p_2$ against a $\sigma$-finite measure $\mu$, $\int |p_1 - p_2|\,\mathrm{d}\mu \le 2$. -/
theorem integral_abs_sub_le_two_of_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν₁ ν₂ : Measure Ω} [SigmaFinite μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {p₁ p₂ : Ω → ℝ} (h₁ : ν₁ ≪ μ) (h₂ : ν₂ ≪ μ)
    (hp₁ : p₁ =ᵐ[μ] fun ω ↦ (ν₁.rnDeriv μ ω).toReal)
    (hp₂ : p₂ =ᵐ[μ] fun ω ↦ (ν₂.rnDeriv μ ω).toReal) :
    ∫ ω, |p₁ ω - p₂ ω| ∂μ ≤ 2 := by
  have hle := probTvDist_le_one ν₁ ν₂
  rw [probTvDist_eq_half_integral_abs_sub_of_rnDeriv h₁ h₂ hp₁ hp₂] at hle
  linarith

/-- **Scheffé's $L^1$-to-total-variation convergence**: if finite measures $\nu_n, \nu \ll \mu$ on
a $\sigma$-finite space $(\Omega, \mu)$ have densities $p_n, p$ satisfying
$\int |p_n - p|\,\mathrm{d}\mu \to 0$, then $\mathrm{probTvDist}(\nu_n, \nu) \to 0$. -/
theorem tendsto_probTvDist_of_tendsto_integral_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {ν_seq : ℕ → Measure Ω} {ν : Measure Ω}
    [∀ n, IsFiniteMeasure (ν_seq n)] [IsFiniteMeasure ν]
    {p_seq : ℕ → Ω → ℝ} {p : Ω → ℝ}
    (h_ac_seq : ∀ n, ν_seq n ≪ μ) (h_ac : ν ≪ μ)
    (hp_seq : ∀ n, p_seq n =ᵐ[μ] fun ω ↦ ((ν_seq n).rnDeriv μ ω).toReal)
    (hp : p =ᵐ[μ] fun ω ↦ (ν.rnDeriv μ ω).toReal)
    (htend : Tendsto (fun n ↦ ∫ ω, |p_seq n ω - p ω| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ probTvDist (ν_seq n) ν) atTop (𝓝 0) := by
  have heq :
      (fun n ↦ probTvDist (ν_seq n) ν) =
        fun n ↦ (1 / 2 : ℝ) * ∫ ω, |p_seq n ω - p ω| ∂μ :=
    funext fun n ↦ probTvDist_eq_half_integral_abs_sub_of_rnDeriv
      (h_ac_seq n) h_ac (hp_seq n) hp
  rw [heq, show (0 : ℝ) = (1 / 2 : ℝ) * 0 by ring]
  exact htend.const_mul (1 / 2 : ℝ)

/-- **Uniformly bounded $L^1$ convergence implies $L^2$ convergence**: if integrable real random
variables $X_n$ satisfy $|X_n| \le a$ almost everywhere ($a \ge 0$) and $\int |X_n|\,\mathrm{d}P \to
0$, then each $X_n^2$ is $P$-integrable and $\int X_n^2\,\mathrm{d}P \to 0$. -/
theorem tendsto_integral_sq_of_tendsto_integral_abs {S : Type*} [MeasurableSpace S]
    {P : Measure S} {X : ℕ → S → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hX : ∀ n, Integrable (X n) P) (hbdd : ∀ n, ∀ᵐ s ∂P, |X n s| ≤ a)
    (htend : Tendsto (fun n ↦ ∫ s, |X n s| ∂P) atTop (𝓝 0)) :
    (∀ n, Integrable (fun s ↦ (X n s) ^ 2) P) ∧
      Tendsto (fun n ↦ ∫ s, (X n s) ^ 2 ∂P) atTop (𝓝 0) := by
  have hmaj : ∀ n, Integrable (fun s ↦ a * |X n s|) P := fun n ↦ (hX n).abs.const_mul a
  have hle : ∀ n, ∀ᵐ s ∂P, (X n s) ^ 2 ≤ a * |X n s| := fun n ↦ by
    filter_upwards [hbdd n] with s hs
    calc (X n s) ^ 2 = |X n s| ^ 2 := (sq_abs (X n s)).symm
      _ = |X n s| * |X n s| := sq |X n s|
      _ ≤ a * |X n s| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hsq : ∀ n, Integrable (fun s ↦ (X n s) ^ 2) P := fun n ↦ by
    refine (hmaj n).mono ((continuous_pow 2).comp_aestronglyMeasurable (hX n).aestronglyMeasurable)
      ?_
    filter_upwards [hle n] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg ha]
    exact hs
  refine ⟨hsq, ?_⟩
  have hupper : Tendsto (fun n ↦ a * ∫ s, |X n s| ∂P) atTop (𝓝 0) := by
    simpa [mul_zero] using htend.const_mul a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ integral_nonneg fun s ↦ sq_nonneg (X n s)) fun n ↦ ?_
  calc ∫ s, (X n s) ^ 2 ∂P ≤ ∫ s, a * |X n s| ∂P := integral_mono_ae (hsq n) (hmaj n) (hle n)
    _ = a * ∫ s, |X n s| ∂P := integral_const_mul a _

end ScheffeTV

/-! ### Reduction of a nonzero $\sigma$-finite measure to an equivalent probability measure -/

section SigmaFiniteReduction

/-- Every nonzero $\sigma$-finite measure $\mu$ on $\Omega$ admits a strictly positive measurable
integrable function $h : \Omega \to \mathbb{R}$ with $\int h\,\mathrm{d}\mu = 1$ such that
$\mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$ is a probability measure. -/
theorem exists_pos_measurable_probability_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] [NeZero μ] :
    ∃ h : Ω → ℝ, Measurable h ∧ (∀ ω, 0 < h ω) ∧ Integrable h μ ∧
      ∫ ω, h ω ∂μ = 1 ∧ IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) := by
  obtain ⟨g, hg_pos, hg_meas, hg_lt⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  set I : ℝ≥0∞ := ∫⁻ ω, (g ω : ℝ≥0∞) ∂μ
  have hI_ne_top : I ≠ ∞ := (hg_lt.trans ENNReal.one_lt_top).ne
  have hI_ne_zero : I ≠ 0 := by
    intro h0
    have hae : (fun ω ↦ (g ω : ℝ≥0∞)) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff hg_meas.coe_nnreal_ennreal).mp h0
    have hfalse : ∀ᵐ _ ∂μ, False :=
      hae.mono fun ω hω ↦ (ENNReal.coe_pos.mpr (hg_pos ω)).ne' hω
    have huniv : μ Set.univ = 0 := by
      rw [ae_iff] at hfalse
      simpa using hfalse
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp huniv)
  set c : ℝ := I.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hI_ne_zero hI_ne_top
  let h : Ω → ℝ := fun ω ↦ (g ω : ℝ) / c
  have hh_meas : Measurable h := hg_meas.coe_nnreal_real.div_const c
  have hh_pos : ∀ ω, 0 < h ω := fun ω ↦ div_pos (NNReal.coe_pos.mpr (hg_pos ω)) hc_pos
  have hg_int : Integrable (fun ω ↦ (g ω : ℝ)) μ := by
    simpa only [ENNReal.coe_toReal] using
      integrable_toReal_of_lintegral_ne_top hg_meas.coe_nnreal_ennreal.aemeasurable hI_ne_top
  have hh_int : Integrable h μ := hg_int.div_const c
  have hh_int_eq : ∫ ω, h ω ∂μ = 1 := by
    dsimp only [h]
    rw [integral_div]
    have hg_eq_c : ∫ ω, (g ω : ℝ) ∂μ = c := by
      simpa only [ENNReal.coe_toReal, c, I] using
        integral_toReal hg_meas.coe_nnreal_ennreal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
    rw [hg_eq_c, div_self hc_pos.ne']
  have hprob : IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ fun ω ↦ (hh_pos ω).le),
        hh_int_eq, ENNReal.ofReal_one]⟩
  exact ⟨h, hh_meas, hh_pos, hh_int, hh_int_eq, hprob⟩

/-- For any measurable strictly positive function $h : \Omega \to (0, \infty)$, $\mu$ and
$\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$ are mutually absolutely continuous. -/
theorem absolutelyContinuous_of_pos_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω) :
    μ ≪ μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω)) ∧
      μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω)) ≪ μ :=
  ⟨withDensity_absolutelyContinuous' hh_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun ω ↦ (ENNReal.ofReal_pos.mpr (hh_pos ω)).ne'),
    withDensity_absolutelyContinuous μ _⟩

/-- Weighting a measure $\mu$ by a measurable strictly positive density $h : \Omega \to (0, \infty)$
preserves almost-everywhere predicates. -/
theorem ae_withDensity_pos_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    {Q : Ω → Prop} :
    (∀ᵐ ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)), Q ω) ↔ ∀ᵐ ω ∂μ, Q ω := by
  rw [ae_withDensity_iff hh_meas.ennreal_ofReal]
  exact ⟨fun hQ ↦ hQ.mono fun ω hω ↦ hω (ENNReal.ofReal_pos.mpr (hh_pos ω)).ne',
    fun hQ ↦ hQ.mono fun _ hω _ ↦ hω⟩

/-- Weighting $\mu$ by a measurable strictly positive density $h$ preserves almost-everywhere
function equality. -/
theorem ae_eq_withDensity_pos_iff {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    {f g : Ω → α} :
    f =ᵐ[μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)] g ↔ f =ᵐ[μ] g :=
  ae_withDensity_pos_iff hh_meas hh_pos

/-- Weighting the first factor $\mu$ of a product measure $\mu \otimes \nu$ ($s$-finite $\nu$) by a
measurable strictly positive density $h : \Omega \to (0, \infty)$ preserves almost-everywhere
predicates on $\Omega \times \Omega'$. -/
theorem ae_prod_withDensity_pos_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite ν]
    {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    {R : Ω × Ω' → Prop} :
    (∀ᵐ z ∂((μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)).prod ν), R z) ↔
      ∀ᵐ z ∂(μ.prod ν), R z := by
  rw [prod_withDensity_left hh_meas.ennreal_ofReal]
  exact ae_withDensity_pos_iff (hh_meas.comp measurable_fst) fun z ↦ hh_pos z.1

/-- Weighting the first factor $\mu$ of $\mu \otimes \nu$ ($s$-finite $\nu$) by a measurable
strictly positive density $h$ preserves almost-everywhere function equality on
$\Omega \times \Omega'$. -/
theorem ae_eq_prod_withDensity_pos_iff {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite ν]
    {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    {f g : Ω × Ω' → α} :
    f =ᵐ[(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)).prod ν] g ↔ f =ᵐ[μ.prod ν] g :=
  ae_prod_withDensity_pos_iff hh_meas hh_pos

/-- **Change of dominating measure for Radon–Nikodym densities**: if $\mu$ is $\sigma$-finite,
$h : \Omega \to (0, \infty)$ is measurable, $\nu$ is finite with $\nu \ll \mu$, and $p$ is a
$\mu$-a.e. real Radon–Nikodym density of $\nu$ with respect to $\mu$, then $\nu \ll \mu_0$ and
$p / h$ is a $\mu_0$-a.e. real Radon–Nikodym density of $\nu$ with respect to
$\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$. -/
theorem rnDeriv_div_ae_eq_of_pos_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [SigmaFinite μ] [IsFiniteMeasure ν]
    {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    {p : Ω → ℝ} (hν : ν ≪ μ) (hp : p =ᵐ[μ] fun ω ↦ (ν.rnDeriv μ ω).toReal) :
    ν ≪ μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω)) ∧
      (fun ω ↦ p ω / h ω) =ᵐ[μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)]
        fun ω ↦ (ν.rnDeriv (μ.withDensity fun ω' ↦ ENNReal.ofReal (h ω')) ω).toReal := by
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (h ω)
  have hf_ne_zero : ∀ᵐ ω ∂μ, f ω ≠ 0 :=
    ae_of_all _ fun ω ↦ (ENNReal.ofReal_pos.mpr (hh_pos ω)).ne'
  have hf_ne_top : ∀ᵐ ω ∂μ, f ω ≠ ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  refine ⟨hν.trans (absolutelyContinuous_of_pos_withDensity μ hh_meas hh_pos).1, ?_⟩
  rw [ae_eq_withDensity_pos_iff hh_meas hh_pos]
  have hrn :=
    Measure.rnDeriv_withDensity_right ν μ hh_meas.ennreal_ofReal.aemeasurable hf_ne_zero hf_ne_top
  filter_upwards [hp, hrn] with ω hωp hωrn
  rw [hωp, hωrn, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hh_pos ω).le, div_eq_inv_mul]

/-- Integrability transfer between $p / h$ under $\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal}
\circ h)$ and $p$ under $\mu$ for measurable $h > 0$. -/
theorem integrable_div_withDensity_pos_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    (p : Ω → ℝ) :
    Integrable (fun ω ↦ p ω / h ω) (μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) ↔
      Integrable p μ := by
  rw [integrable_withDensity_iff_integrable_smul' hh_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_pos ω).le, mul_div_cancel₀ _ (hh_pos ω).ne']

/-- Integral invariance $\int (p / h)\,\mathrm{d}\mu_0 = \int p\,\mathrm{d}\mu$ for
$\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$ with measurable $h > 0$. -/
theorem integral_div_withDensity_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    (p : Ω → ℝ) :
    ∫ ω, p ω / h ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) = ∫ ω, p ω ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hh_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_pos ω).le, mul_div_cancel₀ _ (hh_pos ω).ne']

/-- Equivalence of $L^1$ integrability of rescaled density differences $|p_1/h - p_2/h|$ under
$\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$ and $|p_1 - p_2|$ under $\mu$. -/
theorem integrable_abs_div_sub_div_withDensity_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    (p₁ p₂ : Ω → ℝ) :
    Integrable (fun ω ↦ |p₁ ω / h ω - p₂ ω / h ω|)
        (μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) ↔
      Integrable (fun ω ↦ |p₁ ω - p₂ ω|) μ := by
  have hpt : (fun ω ↦ |p₁ ω / h ω - p₂ ω / h ω|) = fun ω ↦ |p₁ ω - p₂ ω| / h ω := by
    ext ω
    rw [← sub_div, abs_div, abs_of_pos (hh_pos ω)]
  rw [hpt]
  exact integrable_div_withDensity_pos_iff hh_meas hh_pos fun ω ↦ |p₁ ω - p₂ ω|

/-- **$L^1$ invariance under positive dominating-density change**: for measurable $h > 0$ and
$\mu_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ h)$,
$\int |p_1 / h - p_2 / h|\,\mathrm{d}\mu_0 = \int |p_1 - p_2|\,\mathrm{d}\mu$. -/
theorem integral_abs_div_sub_div_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ ω, 0 < h ω)
    (p₁ p₂ : Ω → ℝ) :
    ∫ ω, |p₁ ω / h ω - p₂ ω / h ω| ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) =
      ∫ ω, |p₁ ω - p₂ ω| ∂μ := by
  have hpt : (fun ω ↦ |p₁ ω / h ω - p₂ ω / h ω|) = fun ω ↦ |p₁ ω - p₂ ω| / h ω := by
    ext ω
    rw [← sub_div, abs_div, abs_of_pos (hh_pos ω)]
  rw [hpt]
  exact integral_div_withDensity_pos hh_meas hh_pos fun ω ↦ |p₁ ω - p₂ ω|

end SigmaFiniteReduction

/-! ### Prefix projections, sample kernels, and dominated Markov kernels -/

section SampleKernels

/-- Coordinate prefix projection $\pi_n : \Omega^{\mathbb{N}} \to \Omega^{\mathrm{Fin}\, n}$
extracting the first $n$ observations $(\omega_0, \dots, \omega_{n-1})$. -/
@[expose] def samplePrefix {Ω : Type*} (n : ℕ) (ω : ℕ → Ω) : Fin n → Ω := fun i ↦ ω i.val

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.samplePrefix`. -/
theorem samplePrefix_def {Ω : Type*} (n : ℕ) :
    samplePrefix (Ω := Ω) n = fun ω i ↦ ω i.val := rfl

@[simp, grind =] theorem samplePrefix_apply {Ω : Type*} (n : ℕ) (ω : ℕ → Ω) (i : Fin n) :
    samplePrefix n ω i = ω i.val := rfl

/-- Coordinate prefix projection `samplePrefix n` is measurable. -/
@[fun_prop] theorem measurable_samplePrefix {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    Measurable (samplePrefix (Ω := Ω) n) :=
  Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val

/-- Restricting `samplePrefix n ω` along `Fin.castLE hmn` recovers `samplePrefix m ω`. -/
theorem samplePrefix_comp_castLE {Ω : Type*} {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → Ω) :
    (fun i : Fin m ↦ samplePrefix n ω (Fin.castLE hmn i)) = samplePrefix m ω := rfl

/-- Every finite-prefix $\sigma$-algebra $\sigma(\pi_n)$ is contained in the product
$\sigma$-algebra on $\Omega^{\mathbb{N}}$. -/
theorem comap_samplePrefix_le {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    MeasurableSpace.comap (samplePrefix (Ω := Ω) n) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → Ω)) := (measurable_samplePrefix n).comap_le

/-- The filtration $n \mapsto \sigma(\pi_n)$ generated by `samplePrefix n` is monotone in $n$. -/
theorem monotone_comap_samplePrefix {Ω : Type*} [MeasurableSpace Ω] :
    Monotone fun n : ℕ ↦ MeasurableSpace.comap (samplePrefix (Ω := Ω) n) inferInstance := by
  intro m n hmn; dsimp only
  let r : (Fin n → Ω) → (Fin m → Ω) := fun x i ↦ x (Fin.castLE hmn i)
  have hr : Measurable r :=
    Measurable.of_eval fun i : Fin m ↦ measurable_pi_apply (Fin.castLE hmn i)
  have hcomp : samplePrefix (Ω := Ω) m = r ∘ samplePrefix n := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hr.comap_le

/-- The supremum $\bigvee_{n \in \mathbb{N}} \sigma(\pi_n)$ of finite-prefix $\sigma$-algebras
equals the full countable-product $\sigma$-algebra on $\Omega^{\mathbb{N}}$. -/
theorem iSup_comap_samplePrefix_eq {Ω : Type*} [MeasurableSpace Ω] :
    (⨆ n : ℕ, MeasurableSpace.comap (samplePrefix (Ω := Ω) n) inferInstance) =
      (inferInstance : MeasurableSpace (ℕ → Ω)) := by
  apply le_antisymm (iSup_le comap_samplePrefix_le)
  change (⨆ k : ℕ, MeasurableSpace.comap (fun ω : ℕ → Ω ↦ ω k) inferInstance) ≤ _
  refine iSup_le fun k ↦ ?_
  let idx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let ev : (Fin (k + 1) → Ω) → Ω := fun x ↦ x idx
  have hev : Measurable ev := measurable_pi_apply idx
  have hcomp : (fun ω : ℕ → Ω ↦ ω k) = ev ∘ samplePrefix (k + 1) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono hev.comap_le).trans
    (le_iSup (fun n : ℕ ↦ MeasurableSpace.comap (samplePrefix (Ω := Ω) n) inferInstance) (k + 1))

/-- Countable i.i.d. sample Markov kernel $\theta \mapsto (P_\theta)^{\otimes \mathbb{N}}$
associated to a single-observation Markov kernel $P : \mathrm{Kernel}\,\Theta\,\Omega$. -/
noncomputable def infiniteSampleKernel {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] : Kernel Θ (ℕ → Ω) where
  toFun θ := Measure.infinitePi fun _ : ℕ ↦ P θ
  measurable' := TauCeti.MeasureTheory.measurable_infinitePi_const.comp
    (P.measurable.subtype_mk : Measurable fun θ ↦ (⟨P θ, inferInstance⟩ : ProbabilityMeasure Ω))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infiniteSampleKernel`. -/
theorem infiniteSampleKernel_def {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] :
    (infiniteSampleKernel P : Θ → Measure (ℕ → Ω)) =
      fun θ ↦ Measure.infinitePi fun _ : ℕ ↦ P θ := by rfl

@[simp, grind =] theorem infiniteSampleKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (θ : Θ) :
    infiniteSampleKernel P θ = Measure.infinitePi fun _ : ℕ ↦ P θ := by rfl

/-- The countable i.i.d. sample kernel `infiniteSampleKernel P` of a Markov kernel $P$ is a Markov
kernel. -/
instance instIsMarkovKernelInfiniteSampleKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] :
    IsMarkovKernel (infiniteSampleKernel P) :=
  ⟨fun θ ↦ by rw [infiniteSampleKernel_apply]; infer_instance⟩

/-- Pushing `infiniteSampleKernel P` forward along `samplePrefix n` yields the $n$-sample i.i.d.
kernel `iidSampleKernel P n`. -/
@[simp] theorem map_samplePrefix_infiniteSampleKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (n : ℕ) :
    (infiniteSampleKernel P).map (samplePrefix n) = iidSampleKernel P n := by
  ext θ : 1
  rw [Kernel.map_apply _ (measurable_samplePrefix n), infiniteSampleKernel_apply,
    iidSampleKernel_apply]
  exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const
    (⟨P θ, inferInstance⟩ : ProbabilityMeasure Ω) n

/-- Pushing `infiniteSampleKernel P` forward along any single-coordinate evaluation $\omega \mapsto
\omega_k$ recovers the single-observation Markov kernel $P$. -/
theorem map_eval_infiniteSampleKernel {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] (k : ℕ) :
    (infiniteSampleKernel P).map (fun ω : ℕ → Ω ↦ ω k) = P := by
  ext θ : 1; rw [Kernel.map_apply _ (measurable_pi_apply k), infiniteSampleKernel_apply]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ P θ) k

/-- Every finite measure dominated by a $\sigma$-finite measure $\mu$ with $\mu$-almost-everywhere
real Radon–Nikodym density $p_\theta$ coincides with $\mu.\mathrm{withDensity}(\mathrm{ofReal}
\circ p_\theta)$. -/
theorem eq_withDensity_of_dominated_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [SigmaFinite μ] [IsFiniteMeasure ν] {p : Ω → ℝ}
    (h_ac : ν ≪ μ) (h_rn : p =ᵐ[μ] fun ω ↦ (ν.rnDeriv μ ω).toReal) :
    ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω)) := by
  have hae : (fun ω ↦ ENNReal.ofReal (p ω)) =ᵐ[μ] ν.rnDeriv μ := by
    filter_upwards [h_rn, Measure.rnDeriv_ne_top ν μ] with ω hω htop
    rw [hω, ENNReal.ofReal_toReal htop]
  rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq ν μ h_ac]

/-- **Giry measurability of dominated measure families**: if $(P_\theta)_{\theta \in \Theta}$ is a
family of probability measures dominated by a $\sigma$-finite measure $\mu$ on $\Omega$ with a
jointly measurable real Radon–Nikodym density $p : \Theta \times \Omega \to \mathbb{R}$, then
$\theta \mapsto P_\theta$ is measurable. -/
theorem measurable_of_dominated_rnDeriv {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] (P_fam : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P_fam θ)]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P_fam θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P_fam θ).rnDeriv μ ω).toReal) :
    Measurable P_fam := by
  have heq : P_fam = fun θ ↦ μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω)) :=
    funext fun θ ↦ eq_withDensity_of_dominated_rnDeriv (h_ac θ) (h_rn θ)
  rw [heq]
  exact measurable_withDensity (μ := μ) hp_meas.ennreal_ofReal

/-- Markov kernel $\Theta \leadsto \Omega$ constructed from a family of probability measures
$(P_\theta)_{\theta \in \Theta}$ dominated by a $\sigma$-finite measure $\mu$ with jointly
measurable real Radon–Nikodym density $p$. -/
noncomputable def dominatedMarkovKernel {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] (P_fam : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P_fam θ)]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P_fam θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P_fam θ).rnDeriv μ ω).toReal) :
    Kernel Θ Ω where
  toFun := P_fam
  measurable' := measurable_of_dominated_rnDeriv P_fam hp_meas h_ac h_rn

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dominatedMarkovKernel`. -/
theorem dominatedMarkovKernel_def {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] (P_fam : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P_fam θ)]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P_fam θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P_fam θ).rnDeriv μ ω).toReal) :
    (dominatedMarkovKernel P_fam hp_meas h_ac h_rn : Θ → Measure Ω) = P_fam := by
  rfl

@[simp, grind =]
theorem dominatedMarkovKernel_apply {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] (P_fam : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P_fam θ)]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (h_ac : ∀ θ, P_fam θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P_fam θ).rnDeriv μ ω).toReal) (θ : Θ) :
    dominatedMarkovKernel P_fam hp_meas h_ac h_rn θ = P_fam θ := by
  rfl

/-- `dominatedMarkovKernel P_fam hp_meas h_ac h_rn` is a Markov kernel. -/
instance instIsMarkovKernelDominatedMarkovKernel {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] (P_fam : Θ → Measure Ω)
    [∀ θ, IsProbabilityMeasure (P_fam θ)] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (h_ac : ∀ θ, P_fam θ ≪ μ)
    (h_rn : ∀ θ, p θ =ᵐ[μ] fun ω ↦ ((P_fam θ).rnDeriv μ ω).toReal) :
    IsMarkovKernel (dominatedMarkovKernel P_fam hp_meas h_ac h_rn) :=
  ⟨fun θ ↦ by rw [dominatedMarkovKernel_apply]; infer_instance⟩

end SampleKernels

/-! ### Continuous Gaussian benchmarks on $(\mathbb{R}, \mathrm{volume})$ -/

section GaussianBenchmarks

private lemma gaussianPDFReal_ae_eq_toReal_rnDeriv (θ : ℝ) :
    gaussianPDFReal θ 1 =ᵐ[volume] fun x ↦ ((gaussianReal θ 1).rnDeriv volume x).toReal := by
  filter_upwards [rnDeriv_gaussianReal θ 1] with x hx
  rw [hx, toReal_gaussianPDF]

private lemma gaussianReal_zero_one_ne_one_one :
    gaussianReal 0 1 ≠ gaussianReal 1 1 := by
  intro heq
  have hrn : gaussianPDF 0 1 =ᵐ[volume] gaussianPDF 1 1 :=
    (rnDeriv_gaussianReal 0 1).symm.trans (heq ▸ rnDeriv_gaussianReal 1 1)
  have hreal : gaussianPDFReal 0 1 =ᵐ[volume] gaussianPDFReal 1 1 := by
    filter_upwards [hrn] with x hx
    simpa only [toReal_gaussianPDF] using congrArg ENNReal.toReal hx
  have hcont₀ : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hcont₁ : Continuous (gaussianPDFReal 1 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hpt : gaussianPDFReal 0 1 0 = gaussianPDFReal 1 1 0 :=
    congrFun ((hcont₀.ae_eq_iff_eq volume hcont₁).mp hreal) 0
  have hlt : gaussianPDFReal 1 1 0 < gaussianPDFReal 0 1 0 := by
    rw [gaussianPDFReal, gaussianPDFReal]
    have hexp : Real.exp (-(0 - 1 : ℝ) ^ 2 / (2 * (1 : ℝ≥0))) <
        Real.exp (-(0 - 0 : ℝ) ^ 2 / (2 * (1 : ℝ≥0))) := by
      apply Real.exp_lt_exp.mpr
      norm_num
    have hpre : 0 < (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
    exact mul_lt_mul_of_pos_left hexp hpre
  exact hlt.ne hpt.symm

/-- Non-vacuity benchmark for Scheffé's $\sigma$-finite TV–$L^1$ identity on $(\mathbb{R},
\mathrm{volume})$: `gaussianReal 0 1` and `gaussianReal 1 1` have strictly positive normalized
total-variation distance equal to both `sSup (eventAbsDiffSet ...)` and half the Lebesgue $L^1$
distance between their Gaussian densities. -/
theorem probTvDist_gaussianReal_zero_one_pos_and_l1 :
    0 < probTvDist (gaussianReal 0 1) (gaussianReal 1 1) ∧
      probTvDist (gaussianReal 0 1) (gaussianReal 1 1) ≤ 1 ∧
      sSup (eventAbsDiffSet (gaussianReal 0 1) (gaussianReal 1 1)) =
        (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| ∂volume ∧
      probTvDist (gaussianReal 0 1) (gaussianReal 1 1) =
        (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x| ∂volume := by
  have hac₀ : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hac₁ : gaussianReal 1 1 ≪ volume := gaussianReal_absolutelyContinuous 1 one_ne_zero
  have hrn₀ := gaussianPDFReal_ae_eq_toReal_rnDeriv 0
  have hrn₁ := gaussianPDFReal_ae_eq_toReal_rnDeriv 1
  have hpos : 0 < probTvDist (gaussianReal 0 1) (gaussianReal 1 1) := by
    refine lt_of_le_of_ne (probTvDist_nonneg _ _) fun h0 ↦ gaussianReal_zero_one_ne_one_one ?_
    have htv0 : tvDist (gaussianReal 0 1) (gaussianReal 1 1) = 0 := by
      rw [probTvDist_def] at h0
      linarith
    exact tvDist_eq_zero_iff.mp htv0
  exact ⟨hpos, probTvDist_le_one _ _,
    sSup_eventAbsDiffSet_eq_half_integral_abs_sub hac₀ hac₁ hrn₀ hrn₁,
    probTvDist_eq_half_integral_abs_sub_of_rnDeriv hac₀ hac₁ hrn₀ hrn₁⟩

/-- Non-vacuity benchmark for the $\sigma$-finite dominating measure reduction on $(\mathbb{R},
\mathrm{volume})$: there exists a measurable $h : \mathbb{R} \to (0, \infty)$ turning Lebesgue
measure into an equivalent probability measure $\mu_0$ under which `gaussianReal 0 1` and
`gaussianReal 1 1` have densities `gaussianPDFReal θ 1 / h` with unchanged $L^1$ TV integral. -/
theorem exists_pos_withDensity_gaussianReal_zero_one :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x, 0 < h x) ∧ Integrable h volume ∧ ∫ x, h x ∂volume = 1 ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ∧
      probTvDist (gaussianReal 0 1) (gaussianReal 1 1) =
        (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal 0 1 x / h x - gaussianPDFReal 1 1 x / h x|
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (h x)) := by
  obtain ⟨h, hh_meas, hh_pos, hh_int, hh_eq, hprob⟩ :=
    exists_pos_measurable_probability_withDensity (volume : Measure ℝ)
  refine ⟨h, hh_meas, hh_pos, hh_int, hh_eq, hprob, ?_⟩
  rw [integral_abs_div_sub_div_withDensity hh_meas hh_pos]
  exact probTvDist_eq_half_integral_abs_sub_of_rnDeriv
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    (gaussianReal_absolutelyContinuous 1 one_ne_zero)
    (gaussianPDFReal_ae_eq_toReal_rnDeriv 0)
    (gaussianPDFReal_ae_eq_toReal_rnDeriv 1)

/-- Non-vacuity benchmark for `dominatedMarkovKernel` and `infiniteSampleKernel`: the unit-variance
Gaussian location family $\theta \mapsto \mathcal{N}(\theta, 1)$ on $(\mathbb{R}, \mathrm{volume})$
forms a dominated Markov kernel whose countable sample kernel pushes forward along `samplePrefix n`
to the $n$-fold Gaussian product law. -/
theorem dominatedMarkovKernel_gaussianReal_location (n : ℕ) (θ : ℝ) :
    ∃ κ : Kernel ℝ ℝ, ∃ _ : IsMarkovKernel κ,
      (∀ θ', κ θ' = gaussianReal θ' 1) ∧
      ((infiniteSampleKernel κ).map (samplePrefix n)) θ =
        Measure.pi fun _ : Fin n ↦ gaussianReal θ 1 := by
  have hp_meas : Measurable (Function.uncurry fun (θ' x : ℝ) ↦ gaussianPDFReal θ' 1 x) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let κ : Kernel ℝ ℝ :=
    dominatedMarkovKernel (μ := volume) (fun θ' : ℝ ↦ gaussianReal θ' 1) hp_meas
      (fun θ' ↦ gaussianReal_absolutelyContinuous θ' one_ne_zero)
      gaussianPDFReal_ae_eq_toReal_rnDeriv
  refine ⟨κ, inferInstance, fun θ' ↦ dominatedMarkovKernel_apply _ _ _ _ θ', ?_⟩
  rw [map_samplePrefix_infiniteSampleKernel, iidSampleKernel_apply, dominatedMarkovKernel_apply]

end GaussianBenchmarks

end PaperLib.ProbabilityTheory
