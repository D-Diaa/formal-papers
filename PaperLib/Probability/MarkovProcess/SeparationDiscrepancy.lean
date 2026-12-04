module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Measure-Theoretic Separation Discrepancy, Total Variation Bounds, and Density Lower Bounds

This module develops the measure-theoretic separation discrepancy
$\mathfrak{s}(\mu, \nu) = \mathrm{ess\,sup}_\nu\bigl(1 - \frac{d\mu}{d\nu}\bigr)$ between measures
on a general measurable space $(E, \mathcal{E})$, establishes its unit-interval range, reflexivity,
faithfulness on probability measures, and scalar lower-domination upper bounds, connects it to
canonical total variation distance (`MeasureTheory.etvDist`, `MeasureTheory.tvDist`) and finite
probability distributions (`PMF`, `ProbabilityTheory.IsProbDist`), and proves pointwise lower
bounds for continuous densities with respect to `MeasureTheory.Measure.IsOpenPosMeasure` reference
and volume measures.

## Main declarations

- `ProbabilityTheory.ennrealSeparationDiscrepancy`, `ProbabilityTheory.separationDiscrepancy`,
  `ProbabilityTheory.ofReal_separationDiscrepancy`,
  `ProbabilityTheory.toReal_ennrealSeparationDiscrepancy_of_measure_univ_le`,
  `ProbabilityTheory.separationDiscrepancy_eq_toReal`:
  extended-nonnegative and real-valued separation discrepancy and their finiteness-preserving
  coercion bridges between $\mathbb{R}_{\ge 0}^\infty$ and $\mathbb{R}$.
- `ProbabilityTheory.separationDiscrepancy_nonneg`,
  `ProbabilityTheory.separationDiscrepancy_le_one`,
  `ProbabilityTheory.separationDiscrepancy_mem_Icc`,
  `ProbabilityTheory.separationDiscrepancy_self`,
  `ProbabilityTheory.separationDiscrepancy_eq_zero_iff`,
  `ProbabilityTheory.separationDiscrepancy_pos_iff`,
  `ProbabilityTheory.separationDiscrepancy_le_of_le_smul`,
  `ProbabilityTheory.separationDiscrepancy_dirac_eq_one_of_ne`:
  unit-interval range, reflexivity, faithful separation characterization on probability measures,
  scalar lower-domination bound, and maximal separation of distinct Dirac point masses, together
  with nontrivial positive and negative witnesses on `Bool` and `[Nontrivial E]`.
- `ProbabilityTheory.one_sub_div_le_separationDiscrepancy`,
  `ProbabilityTheory.abs_measureReal_sub_le_separationDiscrepancy`,
  `ProbabilityTheory.etvDist_le_two_mul_ennrealSeparationDiscrepancy`,
  `ProbabilityTheory.tvDist_le_two_mul_separationDiscrepancy`,
  `ProbabilityTheory.half_sum_abs_sub_le_separationDiscrepancy_pmf`,
  `ProbabilityTheory.half_sum_abs_sub_le_separationDiscrepancy_isProbDist`:
  measurable-event ratio lower bound, eventwise mass-difference bound, comparison with signed-norm
  total variation distance (`MeasureTheory.etvDist`, `MeasureTheory.tvDist`), and discrete $\ell^1$
  bridges for `PMF` and `ProbabilityTheory.IsProbDist`.
- `ProbabilityTheory.one_sub_continuous_density_le_separationDiscrepancy`,
  `ProbabilityTheory.one_sub_mul_measureReal_univ_le_separationDiscrepancy`,
  `ProbabilityTheory.div_measureReal_univ_le_continuous_density`:
  pointwise continuous-density and volume-normalized transition-density lower bounds on topological
  spaces equipped with `OpensMeasurableSpace` and `MeasureTheory.Measure.IsOpenPosMeasure`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

section SeparationDiscrepancy

variable {E : Type*} [MeasurableSpace E]

/-- Given measures $\mu, \nu$ on a measurable space $E$, the extended-nonnegative separation
discrepancy is $\mathrm{ess\,sup}_\nu\bigl(1 - \frac{d\mu}{d\nu}\bigr) \in [0, \infty]$, formed
using truncating subtraction in $\mathbb{R}_{\ge 0}^\infty$ on the Radon–Nikodym derivative
`MeasureTheory.Measure.rnDeriv`. -/
noncomputable def ennrealSeparationDiscrepancy (μ ν : Measure E) : ℝ≥0∞ :=
  essSup (fun x ↦ 1 - μ.rnDeriv ν x) ν

/-- Unfolding formula for `ProbabilityTheory.ennrealSeparationDiscrepancy`. -/
@[grind =]
theorem ennrealSeparationDiscrepancy_def (μ ν : Measure E) :
    ennrealSeparationDiscrepancy μ ν = essSup (fun x ↦ 1 - μ.rnDeriv ν x) ν :=
  rfl

/-- Given measures $\mu, \nu$ on a measurable space $E$, the real-valued separation discrepancy is
$\mathfrak{s}(\mu, \nu) = \mathrm{ess\,sup}_\nu\bigl(1 - \frac{d\mu}{d\nu}\bigr)$, where
$\frac{d\mu}{d\nu}$ is evaluated in $\mathbb{R}$ via `ENNReal.toReal`. -/
noncomputable def separationDiscrepancy (μ ν : Measure E) : ℝ :=
  essSup (fun x ↦ 1 - (μ.rnDeriv ν x).toReal) ν

/-- Unfolding formula for `ProbabilityTheory.separationDiscrepancy`. -/
@[grind =]
theorem separationDiscrepancy_def (μ ν : Measure E) :
    separationDiscrepancy μ ν = essSup (fun x ↦ 1 - (μ.rnDeriv ν x).toReal) ν :=
  rfl

/-- For any measure $\mu$ on a measurable space $E$, the extended-nonnegative separation
discrepancy of $\mu$ with respect to the zero measure $0$ vanishes. -/
@[simp]
theorem ennrealSeparationDiscrepancy_zero_right (μ : Measure E) :
    ennrealSeparationDiscrepancy μ 0 = 0 := by
  rw [ennrealSeparationDiscrepancy_def]
  simp

/-- For any measure $\mu$ on a measurable space $E$, the real-valued separation discrepancy
$\mathfrak{s}(\mu, 0)$ with respect to the zero measure $0$ vanishes. -/
@[simp]
theorem separationDiscrepancy_zero_right (μ : Measure E) :
    separationDiscrepancy μ 0 = 0 := by
  rw [separationDiscrepancy_def, essSup, ae_zero]
  exact Real.limsup_of_not_isCoboundedUnder
    (by simp [IsCoboundedUnder, isCobounded_bot, exists_lt])

/-- The extended-nonnegative separation discrepancy between any two measures is at most $1$. -/
theorem ennrealSeparationDiscrepancy_le_one (μ ν : Measure E) :
    ennrealSeparationDiscrepancy μ ν ≤ 1 :=
  essSup_le_of_ae_le 1 (ae_of_all ν fun _ ↦ tsub_le_self)

/-- For any measures $\mu, \nu$ on a measurable space $E$, the extended-nonnegative separation
discrepancy $\mathrm{ess\,sup}_\nu\bigl(1 - \frac{d\mu}{d\nu}\bigr)$ is strictly less than
$\infty$. -/
theorem ennrealSeparationDiscrepancy_ne_top (μ ν : Measure E) :
    ennrealSeparationDiscrepancy μ ν ≠ ∞ :=
  ((ennrealSeparationDiscrepancy_le_one μ ν).trans_lt ENNReal.one_lt_top).ne

/-- For any $\sigma$-finite measure $\nu$, the extended-nonnegative separation discrepancy from
$\nu$ to itself vanishes. -/
@[simp, grind =]
theorem ennrealSeparationDiscrepancy_self (ν : Measure E) [SigmaFinite ν] :
    ennrealSeparationDiscrepancy ν ν = 0 := by
  rw [ennrealSeparationDiscrepancy_def, ENNReal.essSup_eq_zero_iff]
  filter_upwards [ν.rnDeriv_self] with x hx
  simp [hx]

/-- The real integrand $x \mapsto 1 - (\frac{d\mu}{d\nu}(x)).\mathrm{toReal}$ is bounded above by
$1$ under the almost-everywhere filter of $\nu$. -/
theorem isBoundedUnder_one_sub_toReal_rnDeriv (μ ν : Measure E) :
    IsBoundedUnder (· ≤ ·) (ae ν) (fun x ↦ 1 - (μ.rnDeriv ν x).toReal) :=
  ⟨1, eventually_map.mpr (ae_of_all ν fun _ ↦ sub_le_self 1 ENNReal.toReal_nonneg)⟩

/-- For finite measures $\mu, \nu$ on $E$ and any measurable set $s \subseteq E$ with
$\nu(s) \ne 0$, the Radon–Nikodym derivative $\frac{d\mu}{d\nu}$ is frequently at most
$\mu(s) / \nu(s)$ with respect to $\nu|_s$. -/
theorem frequently_rnDeriv_le_div (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E)
    [IsFiniteMeasure ν] {s : Set E} (hs : MeasurableSet s) (hνs : ν s ≠ 0) :
    ∃ᶠ x in ae (ν.restrict s), μ.rnDeriv ν x ≤ μ s / ν s := by
  by_contra hfreq
  rw [Filter.not_frequently] at hfreq
  have hlt : ∀ᵐ x ∂(ν.restrict s), μ s / ν s < μ.rnDeriv ν x := by
    simpa only [not_le] using hfreq
  have hrestr_ne : ν.restrict s ≠ 0 := by
    intro h0
    exact hνs (by simpa using congr_arg (fun m : Measure E ↦ m s) h0)
  have hconst_ne_top : ∫⁻ _ in s, μ s / ν s ∂ν ≠ ∞ := by
    rw [setLIntegral_const, ENNReal.div_mul_cancel hνs (measure_ne_top ν s)]
    exact measure_ne_top μ s
  have hstrict : ∫⁻ _ in s, μ s / ν s ∂ν < ∫⁻ x in s, μ.rnDeriv ν x ∂ν :=
    lintegral_strict_mono hrestr_ne (μ.measurable_rnDeriv ν).aemeasurable hconst_ne_top hlt
  have hle : ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := by
    rw [← withDensity_apply _ hs]
    exact Measure.withDensity_rnDeriv_le μ ν s
  rw [setLIntegral_const, ENNReal.div_mul_cancel hνs (measure_ne_top ν s)] at hstrict
  exact (hstrict.trans_le hle).false

/-- For finite measures $\mu, \nu$ on $E$ and any measurable set $s \subseteq E$ with
$\nu(s) \ne 0$, the real defect $1 - (\frac{d\mu}{d\nu}(x)).\mathrm{toReal}$ is frequently at least
$1 - \mu_{\mathbb{R}}(s) / \nu_{\mathbb{R}}(s)$ with respect to $\nu|_s$. -/
theorem frequently_one_sub_toReal_rnDeriv_ge (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E)
    [IsFiniteMeasure ν] {s : Set E} (hs : MeasurableSet s) (hνs : ν s ≠ 0) :
    ∃ᶠ x in ae (ν.restrict s), 1 - μ.real s / ν.real s ≤ 1 - (μ.rnDeriv ν x).toReal := by
  have hfreq := frequently_rnDeriv_le_div μ ν hs hνs
  have hdiv_ne_top : μ s / ν s ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top μ s) hνs
  have hae_top : ∀ᵐ x ∂(ν.restrict s), μ.rnDeriv ν x ≠ ∞ :=
    ae_restrict_of_ae (μ.rnDeriv_ne_top ν)
  exact (hfreq.and_eventually hae_top).mono fun x ⟨hle, htop⟩ ↦ by
    have htoReal : (μ.rnDeriv ν x).toReal ≤ μ.real s / ν.real s := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_div]
      exact (ENNReal.toReal_le_toReal htop hdiv_ne_top).mpr hle
    linarith

/-- For any finite measure $\mu$ and nonzero finite reference measure $\nu$, the real integrand
$x \mapsto 1 - (\frac{d\mu}{d\nu}(x)).\mathrm{toReal}$ is cobounded under `(· ≤ ·)` along `ae ν`. -/
theorem isCoboundedUnder_one_sub_toReal_rnDeriv (μ : Measure E) [IsFiniteMeasure μ]
    (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] :
    IsCoboundedUnder (· ≤ ·) (ae ν) (fun x ↦ 1 - (μ.rnDeriv ν x).toReal) := by
  have hν_univ : ν univ ≠ 0 := NeZero.ne (ν univ)
  have hfreq : ∃ᶠ x in ae ν, 1 - μ.real univ / ν.real univ ≤ 1 - (μ.rnDeriv ν x).toReal := by
    simpa [Measure.restrict_univ] using
      frequently_one_sub_toReal_rnDeriv_ge μ ν MeasurableSet.univ hν_univ
  exact IsCoboundedUnder.of_frequently_ge hfreq

/-- On a finite measure $\mu$ and a nonzero finite reference measure $\nu$ with
$\mu(E) \le \nu(E)$ (in particular, when $\mu$ and $\nu$ are probability measures), the real
separation discrepancy $\mathfrak{s}(\mu, \nu)$ is nonnegative. -/
theorem separationDiscrepancy_nonneg_of_measure_univ_le (μ : Measure E) [IsFiniteMeasure μ]
    (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] (hμν : μ univ ≤ ν univ) :
    0 ≤ separationDiscrepancy μ ν := by
  have hν_univ : ν univ ≠ 0 := NeZero.ne (ν univ)
  have hfreq : ∃ᶠ x in ae ν, 1 - μ.real univ / ν.real univ ≤ 1 - (μ.rnDeriv ν x).toReal := by
    simpa [Measure.restrict_univ] using
      frequently_one_sub_toReal_rnDeriv_ge μ ν MeasurableSet.univ hν_univ
  have hratio_le : μ.real univ / ν.real univ ≤ 1 := by
    have hν_pos : 0 < ν.real univ := ENNReal.toReal_pos hν_univ (measure_ne_top ν univ)
    rw [div_le_one hν_pos, measureReal_def, measureReal_def]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ univ) (measure_ne_top ν univ)).mpr hμν
  have h0_le : 0 ≤ 1 - μ.real univ / ν.real univ := sub_nonneg.mpr hratio_le
  rw [separationDiscrepancy_def, essSup]
  refine le_limsup_of_le (isBoundedUnder_one_sub_toReal_rnDeriv μ ν) fun b hb ↦ ?_
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually hb).exists
  exact (h0_le.trans hx1).trans hx2

/-- For any two probability measures $\mu$ and $\nu$ on $E$, the separation discrepancy
$\mathfrak{s}(\mu, \nu)$ is nonnegative. -/
theorem separationDiscrepancy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 ≤ separationDiscrepancy μ ν :=
  separationDiscrepancy_nonneg_of_measure_univ_le μ ν (by simp)

/-- For any finite measure $\mu$ and finite reference measure $\nu$, the separation discrepancy
$\mathfrak{s}(\mu, \nu)$ is at most $1$. -/
theorem separationDiscrepancy_le_one (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    separationDiscrepancy μ ν ≤ 1 := by
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp
  · rw [separationDiscrepancy_def]
    exact essSup_le_of_ae_le 1 (ae_of_all ν fun _ ↦ sub_le_self 1 ENNReal.toReal_nonneg)
      (isCoboundedUnder_one_sub_toReal_rnDeriv μ ν)

/-- Between probability measures $\mu$ and $\nu$ on $E$, the separation discrepancy lies in the
unit interval $[0, 1]$. -/
theorem separationDiscrepancy_mem_Icc (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : separationDiscrepancy μ ν ∈ Set.Icc 0 1 :=
  ⟨separationDiscrepancy_nonneg μ ν, separationDiscrepancy_le_one μ ν⟩

/-- For any finite measure $\mu$ and finite reference measure $\nu$, `ENNReal.ofReal` maps
`ProbabilityTheory.separationDiscrepancy` to `ProbabilityTheory.ennrealSeparationDiscrepancy`. -/
@[simp]
theorem ofReal_separationDiscrepancy (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (separationDiscrepancy μ ν) = ennrealSeparationDiscrepancy μ ν := by
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp
  · rw [separationDiscrepancy_def, ennrealSeparationDiscrepancy_def,
      ENNReal.ofReal_essSup (isCoboundedUnder_one_sub_toReal_rnDeriv μ ν)
        (isBoundedUnder_one_sub_toReal_rnDeriv μ ν)]
    refine essSup_congr_ae ?_
    filter_upwards [μ.rnDeriv_ne_top ν] with x hx
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hx]

/-- For any finite measure $\mu$ and nonzero finite reference measure $\nu$ with
$\mu(E) \le \nu(E)$, `ENNReal.toReal` of `ProbabilityTheory.ennrealSeparationDiscrepancy`
coincides with `ProbabilityTheory.separationDiscrepancy`. -/
theorem toReal_ennrealSeparationDiscrepancy_of_measure_univ_le (μ : Measure E)
    [IsFiniteMeasure μ] (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] (hμν : μ univ ≤ ν univ) :
    (ennrealSeparationDiscrepancy μ ν).toReal = separationDiscrepancy μ ν := by
  rw [← ofReal_separationDiscrepancy μ ν,
    ENNReal.toReal_ofReal (separationDiscrepancy_nonneg_of_measure_univ_le μ ν hμν)]

/-- For any two probability measures $\mu$ and $\nu$ on $E$, the real separation discrepancy
$\mathfrak{s}(\mu, \nu)$ coincides with `ENNReal.toReal` of
`ProbabilityTheory.ennrealSeparationDiscrepancy`. -/
@[simp]
theorem separationDiscrepancy_eq_toReal (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (ennrealSeparationDiscrepancy μ ν).toReal = separationDiscrepancy μ ν :=
  toReal_ennrealSeparationDiscrepancy_of_measure_univ_le μ ν (by simp)

/-- The real separation discrepancy from any finite measure $\nu$ to itself vanishes. -/
@[simp, grind =]
theorem separationDiscrepancy_self (ν : Measure E) [IsFiniteMeasure ν] :
    separationDiscrepancy ν ν = 0 := by
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp
  · rw [separationDiscrepancy_def]
    have hcongr : (fun x ↦ 1 - (ν.rnDeriv ν x).toReal) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ν.rnDeriv_self] with x hx
      simp [hx]
    rw [essSup_congr_ae hcongr, essSup_const']

/-- Between probability measures $\mu$ and $\nu$ on $E$, the separation discrepancy
$\mathfrak{s}(\mu, \nu)$ vanishes if and only if $\mu = \nu$. -/
theorem separationDiscrepancy_eq_zero_iff (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : separationDiscrepancy μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ separationDiscrepancy_self ν⟩
  have henn : ennrealSeparationDiscrepancy μ ν = 0 := by
    rw [← ofReal_separationDiscrepancy μ ν, h0, ENNReal.ofReal_zero]
  rw [ennrealSeparationDiscrepancy_def, ENNReal.essSup_eq_zero_iff] at henn
  have h1_le : (fun _ : E ↦ (1 : ℝ≥0∞)) ≤ᵐ[ν] μ.rnDeriv ν := by
    filter_upwards [henn] with x hx
    exact tsub_eq_zero_iff_le.mp hx
  have hint_le : ∫⁻ x, μ.rnDeriv ν x ∂ν ≤ 1 := by
    calc
      ∫⁻ x, μ.rnDeriv ν x ∂ν = ν.withDensity (μ.rnDeriv ν) univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ μ univ := Measure.withDensity_rnDeriv_le μ ν univ
      _ = 1 := measure_univ
  have h1_int : ∫⁻ _ : E, (1 : ℝ≥0∞) ∂ν = 1 := by simp
  have hae_eq : (fun _ : E ↦ (1 : ℝ≥0∞)) =ᵐ[ν] μ.rnDeriv ν := by
    have hmeas : AEMeasurable (μ.rnDeriv ν) ν := (μ.measurable_rnDeriv ν).aemeasurable
    rw [← lintegral_eq_iff_ae_eq_of_ae_le (by simp [h1_int]) hmeas h1_le]
    exact le_antisymm (lintegral_mono_ae h1_le) (hint_le.trans_eq h1_int.symm)
  have hwd_eq : ν.withDensity (μ.rnDeriv ν) = ν := by
    calc
      ν.withDensity (μ.rnDeriv ν) = ν.withDensity 1 := withDensity_congr_ae hae_eq.symm
      _ = ν := withDensity_one
  have hdecomp : μ = μ.singularPart ν + ν := by
    conv_lhs => rw [μ.haveLebesgueDecomposition_add ν, hwd_eq]
  have hsing_univ : μ.singularPart ν univ = 0 := by
    have huniv : μ univ = μ.singularPart ν univ + ν univ := by
      simpa using congr_arg (fun m : Measure E ↦ m univ) hdecomp
    rw [measure_univ (μ := μ), measure_univ (μ := ν)] at huniv
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using huniv.symm)
  have hsing_zero : μ.singularPart ν = 0 := Measure.measure_univ_eq_zero.mp hsing_univ
  simpa [hsing_zero] using hdecomp

/-- Between probability measures $\mu$ and $\nu$ on $E$, the separation discrepancy
$\mathfrak{s}(\mu, \nu)$ is strictly positive if and only if $\mu \ne \nu$. -/
theorem separationDiscrepancy_pos_iff (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 < separationDiscrepancy μ ν ↔ μ ≠ ν := by
  rw [← not_iff_not, not_ne_iff, not_lt]
  exact ⟨fun hle ↦ (separationDiscrepancy_eq_zero_iff μ ν).mp
    (le_antisymm hle (separationDiscrepancy_nonneg μ ν)),
    fun h ↦ ((separationDiscrepancy_eq_zero_iff μ ν).mpr h).le⟩

/-- If $c \cdot \nu \le \mu$ for an $s$-finite measure $\mu$, a $\sigma$-finite measure $\nu$, and
a scalar $c \in [0, \infty]$, then the Radon–Nikodym derivative satisfies
$c \le \frac{d\mu}{d\nu}$ $\nu$-almost everywhere. -/
theorem rnDeriv_ge_const_of_le (μ ν : Measure E) [SFinite μ] [SigmaFinite ν] {c : ℝ≥0∞}
    (h : c • ν ≤ μ) : (fun _ : E ↦ c) ≤ᵐ[ν] μ.rnDeriv ν := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ ↦ ?_
  obtain ⟨t, ht_meas, hsing_t, hν_tc⟩ := μ.mutuallySingular_singularPart ν
  have hsing_inter : μ.singularPart ν (s ∩ t) = 0 :=
    measure_mono_null inter_subset_right hsing_t
  have hν_eq : ν (s ∩ t) = ν s := by
    have hν_stc : ν (s \ t) = 0 := by
      rw [Set.sdiff_eq]
      exact measure_mono_null inter_subset_right hν_tc
    have hsplit := measure_inter_add_sdiff s ht_meas (μ := ν)
    simpa [hν_stc] using hsplit
  calc
    ∫⁻ _ in s, c ∂ν = c * ν s := setLIntegral_const s c
    _ = c * ν (s ∩ t) := by rw [hν_eq]
    _ = (c • ν) (s ∩ t) := by simp
    _ ≤ μ (s ∩ t) := h (s ∩ t)
    _ = μ.singularPart ν (s ∩ t) + ν.withDensity (μ.rnDeriv ν) (s ∩ t) := by
      conv_lhs => rw [μ.haveLebesgueDecomposition_add ν]
      rfl
    _ = ∫⁻ x in s ∩ t, μ.rnDeriv ν x ∂ν := by
      rw [hsing_inter, zero_add, withDensity_apply _ (hs.inter ht_meas)]
    _ ≤ ∫⁻ x in s, μ.rnDeriv ν x ∂ν := lintegral_mono_set inter_subset_left

/-- If $(1 - c) \cdot \nu \le \mu$ for an $s$-finite measure $\mu$, a $\sigma$-finite measure $\nu$,
and $c \in [0, \infty]$, then the extended-nonnegative separation discrepancy satisfies
$\mathfrak{s}_{[0, \infty]}(\mu, \nu) \le c$. -/
theorem ennrealSeparationDiscrepancy_le_of_le_smul (μ ν : Measure E) [SFinite μ] [SigmaFinite ν]
    {c : ℝ≥0∞} (hle : (1 - c) • ν ≤ μ) : ennrealSeparationDiscrepancy μ ν ≤ c := by
  rw [ennrealSeparationDiscrepancy_def]
  refine essSup_le_of_ae_le c ?_
  filter_upwards [rnDeriv_ge_const_of_le μ ν hle] with x hx
  rcases le_or_gt c 1 with hc | hc
  · exact tsub_le_iff_tsub_le.mp hx
  · exact tsub_le_self.trans hc.le

/-- If $\mu, \nu$ are finite measures with $\nu \ne 0$ and $\mu \ge (1 - s)\,\nu$ for a real
scalar $s \le 1$, then $\mathfrak{s}(\mu, \nu) \le s$. -/
theorem separationDiscrepancy_le_of_le_smul (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NeZero ν] {s : ℝ} (hs : s ≤ 1)
    (hle : ENNReal.ofReal (1 - s) • ν ≤ μ) : separationDiscrepancy μ ν ≤ s := by
  have hrn : (fun _ : E ↦ ENNReal.ofReal (1 - s)) ≤ᵐ[ν] μ.rnDeriv ν :=
    rnDeriv_ge_const_of_le μ ν hle
  have hae : (fun x : E ↦ 1 - (μ.rnDeriv ν x).toReal) ≤ᵐ[ν] fun _ ↦ s := by
    filter_upwards [hrn, μ.rnDeriv_ne_top ν] with x hx htop
    have htoReal : 1 - s ≤ (μ.rnDeriv ν x).toReal := by
      have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).mpr hx
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hs)] at h1
    linarith
  rw [separationDiscrepancy_def]
  exact essSup_le_of_ae_le s hae (isCoboundedUnder_one_sub_toReal_rnDeriv μ ν)

/-- **Measurable-event ratio lower bound**: for any finite measures $\mu, \nu$ on $E$ and any
measurable event $A \subseteq E$ with $\nu(A) \ne 0$,
$1 - \mu_{\mathbb{R}}(A) / \nu_{\mathbb{R}}(A) \le \mathfrak{s}(\mu, \nu)$. -/
theorem one_sub_div_le_separationDiscrepancy (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E)
    [IsFiniteMeasure ν] {A : Set E} (hA : MeasurableSet A) (hνA : ν A ≠ 0) :
    1 - μ.real A / ν.real A ≤ separationDiscrepancy μ ν := by
  have hfreq : ∃ᶠ x in ae (ν.restrict A),
      1 - μ.real A / ν.real A ≤ 1 - (μ.rnDeriv ν x).toReal :=
    frequently_one_sub_toReal_rnDeriv_ge μ ν hA hνA
  have hac : ν.restrict A ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  have hfreq_ν : ∃ᶠ x in ae ν, 1 - μ.real A / ν.real A ≤ 1 - (μ.rnDeriv ν x).toReal :=
    hfreq.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hac)
  rw [separationDiscrepancy_def, essSup]
  refine le_limsup_of_le (isBoundedUnder_one_sub_toReal_rnDeriv μ ν) fun b hb ↦ ?_
  obtain ⟨x, hx1, hx2⟩ := (hfreq_ν.and_eventually hb).exists
  exact hx1.trans hx2

/-- For distinct points $x \ne y$ in a measurable space $E$ with measurable singletons, the Dirac
masses $\delta_x$ and $\delta_y$ achieve the maximal separation discrepancy
$\mathfrak{s}(\delta_x, \delta_y) = 1$. -/
theorem separationDiscrepancy_dirac_eq_one_of_ne [MeasurableSingletonClass E] {x y : E}
    (hxy : x ≠ y) :
    separationDiscrepancy (Measure.dirac x) (Measure.dirac y) = 1 := by
  refine le_antisymm (separationDiscrepancy_le_one _ _) ?_
  have hlow := one_sub_div_le_separationDiscrepancy (Measure.dirac x) (Measure.dirac y)
    (measurableSet_singleton y) (by simp)
  have hx_mem : x ∉ ({y} : Set E) := by simp [hxy]
  have hx0 : (Measure.dirac x).real {y} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' x (measurableSet_singleton y),
      Set.indicator_of_notMem hx_mem, ENNReal.toReal_zero]
  have hy1 : (Measure.dirac y).real {y} = 1 := by
    simp [measureReal_def]
  rw [hx0, hy1, zero_div, sub_zero] at hlow
  exact hlow

/-- For distinct points $x \ne y$ in a measurable space $E$ with measurable singletons, the
extended-nonnegative separation discrepancy between $\delta_x$ and $\delta_y$ equals $1$. -/
theorem ennrealSeparationDiscrepancy_dirac_eq_one_of_ne [MeasurableSingletonClass E] {x y : E}
    (hxy : x ≠ y) :
    ennrealSeparationDiscrepancy (Measure.dirac x) (Measure.dirac y) = 1 := by
  rw [← ofReal_separationDiscrepancy, separationDiscrepancy_dirac_eq_one_of_ne hxy,
    ENNReal.ofReal_one]

/-- On `Bool`, the Dirac point masses at `true` and `false` achieve maximal separation discrepancy
$\mathfrak{s}(\delta_{\mathrm{true}}, \delta_{\mathrm{false}}) = 1$. -/
theorem separationDiscrepancy_dirac_bool_true_false :
    separationDiscrepancy (Measure.dirac true : Measure Bool) (Measure.dirac false) = 1 :=
  separationDiscrepancy_dirac_eq_one_of_ne (by decide)

/-- On `Bool`, the Dirac point masses at `true` and `false` have strictly positive separation
discrepancy. -/
theorem separationDiscrepancy_dirac_bool_pos :
    0 < separationDiscrepancy (Measure.dirac true : Measure Bool) (Measure.dirac false) := by
  rw [separationDiscrepancy_dirac_bool_true_false]
  exact zero_lt_one

/-- Nontrivial positive witness: on any nontrivial measurable space $E$ with measurable singletons,
there exist distinct probability measures $\mu \ne \nu$ with $0 < \mathfrak{s}(\mu, \nu)$. -/
theorem exists_separationDiscrepancy_pos [Nontrivial E] [MeasurableSingletonClass E] :
    ∃ μ ν : Measure E, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ 0 < separationDiscrepancy μ ν := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < separationDiscrepancy (Measure.dirac x) (Measure.dirac y) := by
    rw [separationDiscrepancy_dirac_eq_one_of_ne hxy]
    exact zero_lt_one
  exact ⟨Measure.dirac x, Measure.dirac y, inferInstance, inferInstance,
    (separationDiscrepancy_pos_iff _ _).mp hpos, hpos⟩

/-- Nontrivial negative witness: on any nontrivial measurable space $E$, there exist equal
probability measures $\mu = \nu$ with $\mathfrak{s}(\mu, \nu) = 0$. -/
theorem exists_separationDiscrepancy_eq_zero [Nontrivial E] :
    ∃ μ ν : Measure E, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ = ν ∧ separationDiscrepancy μ ν = 0 := by
  obtain ⟨x, _, _⟩ := exists_pair_ne E
  exact ⟨Measure.dirac x, Measure.dirac x, inferInstance, inferInstance, rfl,
    separationDiscrepancy_self _⟩

end SeparationDiscrepancy

section TotalVariationAndFiniteDistributions

variable {E : Type*} [MeasurableSpace E]

/-- For probability measures $\mu, \nu$ on $E$ and any measurable event $B \subseteq E$, the
one-sided mass deficit $\nu_{\mathbb{R}}(B) - \mu_{\mathbb{R}}(B)$ is bounded above by
$\mathfrak{s}(\mu, \nu)$. -/
theorem measureReal_sub_le_separationDiscrepancy (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {B : Set E} (hB : MeasurableSet B) :
    ν.real B - μ.real B ≤ separationDiscrepancy μ ν := by
  have hs_nonneg : 0 ≤ separationDiscrepancy μ ν := separationDiscrepancy_nonneg μ ν
  by_cases hνB : ν B = 0
  · have hreal0 : ν.real B = 0 := by simp [measureReal_def, hνB]
    have hμ_nonneg : 0 ≤ μ.real B := measureReal_nonneg
    linarith
  · have hνB_pos : 0 < ν.real B := ENNReal.toReal_pos hνB (measure_ne_top ν B)
    have hνB_le : ν.real B ≤ 1 := by simp
    have hdiv := one_sub_div_le_separationDiscrepancy μ ν hB hνB
    have hmul : ν.real B * (1 - μ.real B / ν.real B) ≤ ν.real B * separationDiscrepancy μ ν :=
      mul_le_mul_of_nonneg_left hdiv hνB_pos.le
    have hident : ν.real B * (1 - μ.real B / ν.real B) = ν.real B - μ.real B := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hνB_pos.ne']
    have hprod_le : ν.real B * separationDiscrepancy μ ν ≤ 1 * separationDiscrepancy μ ν :=
      mul_le_mul_of_nonneg_right hνB_le hs_nonneg
    linarith

/-- **Eventwise mass-difference bound**: for any probability measures $\mu, \nu$ on $E$ and any
measurable event $C \subseteq E$,
$|\mu_{\mathbb{R}}(C) - \nu_{\mathbb{R}}(C)| \le \mathfrak{s}(\mu, \nu)$. -/
theorem abs_measureReal_sub_le_separationDiscrepancy (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C : Set E} (hC : MeasurableSet C) :
    |μ.real C - ν.real C| ≤ separationDiscrepancy μ ν := by
  rw [abs_sub_le_iff]
  refine ⟨?_, measureReal_sub_le_separationDiscrepancy μ ν hC⟩
  have hcompl : μ.real C - ν.real C = ν.real Cᶜ - μ.real Cᶜ := by
    rw [probReal_compl_eq_one_sub hC, probReal_compl_eq_one_sub hC]
    ring
  rw [hcompl]
  exact measureReal_sub_le_separationDiscrepancy μ ν hC.compl

/-- **Extended total variation comparison**: for any probability measures $\mu, \nu$ on $E$, the
signed-norm total variation distance `MeasureTheory.etvDist` (normalized on $[0, 2]$ so that
$\mathrm{etvDist}(\mu, \nu) = 2 \sup_A (\mu(A) - \nu(A))$) satisfies
$\mathrm{etvDist}(\mu, \nu) \le 2\,\mathfrak{s}_{[0, \infty]}(\mu, \nu)$. -/
theorem etvDist_le_two_mul_ennrealSeparationDiscrepancy (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    etvDist μ ν ≤ 2 * ennrealSeparationDiscrepancy μ ν := by
  rw [etvDist_le_two_mul_iff (by simp)]
  intro A hA
  have hreal : μ.real A ≤ ν.real A + separationDiscrepancy μ ν := by
    have habs := abs_measureReal_sub_le_separationDiscrepancy μ ν hA
    linarith [(abs_sub_le_iff.mp habs).1]
  have hofReal := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_add measureReal_nonneg (separationDiscrepancy_nonneg μ ν),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ A),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν A),
    ofReal_separationDiscrepancy μ ν] at hofReal

/-- **Total variation comparison**: for any probability measures $\mu, \nu$ on $E$, the real
signed-norm total variation distance `MeasureTheory.tvDist` (normalized on $[0, 2]$) satisfies
$\mathrm{tvDist}(\mu, \nu) \le 2\,\mathfrak{s}(\mu, \nu)$. -/
theorem tvDist_le_two_mul_separationDiscrepancy (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    tvDist μ ν ≤ 2 * separationDiscrepancy μ ν := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (separationDiscrepancy_nonneg μ ν)),
    ofReal_tvDist μ ν, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ofReal_separationDiscrepancy μ ν]
  exact etvDist_le_two_mul_ennrealSeparationDiscrepancy μ ν

/-- Halved total variation bound: for any probability measures $\mu, \nu$ on $E$,
$\frac{1}{2}\,\mathrm{tvDist}(\mu, \nu) \le \mathfrak{s}(\mu, \nu)$. -/
theorem half_tvDist_le_separationDiscrepancy (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * tvDist μ ν ≤ separationDiscrepancy μ ν := by
  linarith [tvDist_le_two_mul_separationDiscrepancy μ ν]

/-- **Discrete $\ell^1$ bound for probability mass functions**: on a finite measurable space $E$
with measurable singletons, for any `p q : PMF E`,
$\frac{1}{2} \sum_{x \in E} |(p(x)).\mathrm{toReal} - (q(x)).\mathrm{toReal}| \le
\mathfrak{s}(p.\mathrm{toMeasure}, q.\mathrm{toMeasure})$. -/
theorem half_sum_abs_sub_le_separationDiscrepancy_pmf [Fintype E] [MeasurableSingletonClass E]
    (p q : PMF E) :
    (1 / 2 : ℝ) * ∑ x : E, |(p x).toReal - (q x).toReal| ≤
      separationDiscrepancy p.toMeasure q.toMeasure := by
  have htv : tvDist p.toMeasure q.toMeasure = ∑ x : E, |(p x).toReal - (q x).toReal| := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
    simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [← htv]
  exact half_tvDist_le_separationDiscrepancy p.toMeasure q.toMeasure

/-- **Discrete $\ell^1$ bound for real probability distributions**: on a finite measurable space $E$
with measurable singletons, for real-valued probability distributions $p, q : E \to \mathbb{R}$
satisfying `ProbabilityTheory.IsProbDist`,
$\frac{1}{2} \sum_{x \in E} |p(x) - q(x)| \le
\mathfrak{s}(hp.\mathrm{toPMF}.\mathrm{toMeasure}, hq.\mathrm{toPMF}.\mathrm{toMeasure})$. -/
theorem half_sum_abs_sub_le_separationDiscrepancy_isProbDist [Fintype E]
    [MeasurableSingletonClass E] {p q : E → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (1 / 2 : ℝ) * ∑ x : E, |p x - q x| ≤
      separationDiscrepancy hp.toPMF.toMeasure hq.toPMF.toMeasure := by
  simpa only [hp.toReal_toPMF_apply, hq.toReal_toPMF_apply] using
    half_sum_abs_sub_le_separationDiscrepancy_pmf hp.toPMF hq.toPMF

end TotalVariationAndFiniteDistributions

section ContinuousDensityLowerBounds

variable {E : Type*} [MeasurableSpace E]

/-- **Pointwise continuous-density lower bound**: let $E$ be a topological space with
`OpensMeasurableSpace`, let $\nu$ be a $\sigma$-finite `MeasureTheory.Measure.IsOpenPosMeasure`
reference measure, and let $p : E \to \mathbb{R}$ be a continuous nonnegative density with
$\mu = \nu.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ p)$. Then for every point $y \in E$,
$1 - p(y) \le \mathfrak{s}(\mu, \nu)$. -/
theorem one_sub_continuous_density_le_separationDiscrepancy [TopologicalSpace E]
    [OpensMeasurableSpace E] (μ ν : Measure E) [SigmaFinite ν]
    [ν.IsOpenPosMeasure] {p : E → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (hμ : μ = ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) (y : E) :
    1 - p y ≤ separationDiscrepancy μ ν := by
  have hrn : μ.rnDeriv ν =ᵐ[ν] fun z ↦ ENNReal.ofReal (p z) := by
    rw [hμ]
    exact ν.rnDeriv_withDensity hp_cont.measurable.ennreal_ofReal
  have hcongr : (fun z ↦ 1 - (μ.rnDeriv ν z).toReal) =ᵐ[ν] fun z ↦ 1 - p z := by
    filter_upwards [hrn] with z hz
    rw [hz, ENNReal.toReal_ofReal (hp_nonneg z)]
  have hae_le : ∀ᵐ z ∂ν, 1 - p z ≤ separationDiscrepancy μ ν := by
    have h1 := ae_le_essSup (f := fun z ↦ 1 - (μ.rnDeriv ν z).toReal) (μ := ν)
      (isBoundedUnder_one_sub_toReal_rnDeriv μ ν)
    filter_upwards [h1, hcongr] with z hz hcz
    rwa [← separationDiscrepancy_def, hcz] at hz
  by_contra hlt
  push Not at hlt
  let U : Set E := {z : E | separationDiscrepancy μ ν < 1 - p z}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.sub hp_cont)
  have hyU : y ∈ U := hlt
  have hU_pos : 0 < ν U := hU_open.measure_pos ν ⟨y, hyU⟩
  have hU_zero : ν U = 0 := by
    have hsub : U ⊆ {z : E | ¬ (1 - p z ≤ separationDiscrepancy μ ν)} :=
      fun _ hz ↦ not_le_of_gt hz
    exact measure_mono_null hsub (ae_iff.mp hae_le)
  exact hU_pos.ne' hU_zero

/-- **Volume-normalized continuous-density lower bound**: let $E$ be a topological space with
`OpensMeasurableSpace`, let $\mathrm{vol}$ be a finite `MeasureTheory.Measure.IsOpenPosMeasure`
volume measure on $E$ with normalization $\nu = (\mathrm{vol}(E))^{-1} \cdot \mathrm{vol}$, and let
$p : E \to \mathbb{R}$ be a continuous nonnegative density with respect to $\mathrm{vol}$ such that
$\mu = \mathrm{vol}.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ p)$. Then for every
$y \in E$, $1 - p(y)\,\mathrm{vol}_{\mathbb{R}}(E) \le \mathfrak{s}(\mu, \nu)$. -/
theorem one_sub_mul_measureReal_univ_le_separationDiscrepancy [TopologicalSpace E]
    [OpensMeasurableSpace E] (μ vol : Measure E) [IsFiniteMeasure vol]
    [vol.IsOpenPosMeasure] {p : E → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (hμ : μ = vol.withDensity (fun y ↦ ENNReal.ofReal (p y))) (y : E) :
    1 - p y * vol.real univ ≤ separationDiscrepancy μ ((vol univ)⁻¹ • vol) := by
  have hvol_ne_zero : vol univ ≠ 0 := (isOpen_univ.measure_pos vol ⟨y, mem_univ y⟩).ne'
  have hvol_ne_top : vol univ ≠ ∞ := measure_ne_top vol univ
  have hinv_ne_zero : (vol univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvol_ne_top
  let ν : Measure E := (vol univ)⁻¹ • vol
  have : ν.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul vol hinv_ne_zero
  have hμ_ν : μ = ν.withDensity (fun z ↦ ENNReal.ofReal (p z * vol.real univ)) := by
    rw [hμ]
    dsimp [ν]
    rw [withDensity_smul_measure]
    ext s hs
    have hmeas : Measurable (fun z : E ↦ ENNReal.ofReal (p z * vol.real univ)) :=
      (hp_cont.mul continuous_const).measurable.ennreal_ofReal
    rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul _ hmeas]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_mul (hp_nonneg z), measureReal_def,
      ENNReal.ofReal_toReal hvol_ne_top, mul_comm (ENNReal.ofReal (p z)), ← mul_assoc,
      ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top, one_mul]
  exact one_sub_continuous_density_le_separationDiscrepancy μ ν
    (hp_cont.mul continuous_const) (fun z ↦ mul_nonneg (hp_nonneg z) measureReal_nonneg) hμ_ν y

/-- **Rearranged pointwise heat-kernel / transition-density lower bound**: let $E$ be a topological
space with `OpensMeasurableSpace`, let $\mathrm{vol}$ be a finite
`MeasureTheory.Measure.IsOpenPosMeasure` volume measure on $E$ with normalization
$\nu = (\mathrm{vol}(E))^{-1} \cdot \mathrm{vol}$, and let $p : E \to \mathbb{R}$ be a continuous
nonnegative density with respect to $\mathrm{vol}$ such that
$\mu = \mathrm{vol}.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ p)$. Then for every
$y \in E$, $(1 - \mathfrak{s}(\mu, \nu)) / \mathrm{vol}_{\mathbb{R}}(E) \le p(y)$. -/
theorem div_measureReal_univ_le_continuous_density [TopologicalSpace E]
    [OpensMeasurableSpace E] (μ vol : Measure E) [IsFiniteMeasure vol]
    [vol.IsOpenPosMeasure] {p : E → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (hμ : μ = vol.withDensity (fun y ↦ ENNReal.ofReal (p y))) (y : E) :
    (1 - separationDiscrepancy μ ((vol univ)⁻¹ • vol)) / vol.real univ ≤ p y := by
  have hvol_pos : 0 < vol.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos vol ⟨y, mem_univ y⟩).ne' (measure_ne_top vol univ)
  have hle := one_sub_mul_measureReal_univ_le_separationDiscrepancy μ vol hp_cont hp_nonneg hμ y
  rw [div_le_iff₀ hvol_pos]
  linarith

end ContinuousDensityLowerBounds

end ProbabilityTheory
