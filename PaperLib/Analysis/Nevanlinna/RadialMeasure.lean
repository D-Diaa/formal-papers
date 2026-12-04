module

public import PaperLib.NumberTheory.Analytic.LogarithmicMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Radial Linear and Logarithmic Measures for Value Distribution Theory

This module develops the radial linear measure $dt$ on $(0, \infty)$ and the radial logarithmic
measure $dt / t$ on $(1, \infty)$ used for exceptional sets in value distribution theory, together
with their exponential-pushforward characterization, interval evaluations, comparisons against
Lebesgue measure and `MeasureTheory.logMeasure`, closure and unboundedness properties, divergence
criteria for disjoint interval families, and a Markov inequality on compact intervals.

## Main declarations

- **Radial linear measure (`MeasureTheory.radialLinearMeasure`)**: restriction of Lebesgue measure
  to $(0, \infty)$, with `radialLinearMeasure_def`, `radialLinearMeasure_apply`,
  `radialLinearMeasure_Icc`, `radialLinearMeasure_Ioi_le_volume`, and
  `radialLinearMeasure_lt_top_of_volume_lt_top`.
- **Radial logarithmic measure (`MeasureTheory.radialLogMeasure`,
  `MeasureTheory.HasFiniteRadialLogMeasure`)**: the Borel measure $(dt / t)\mathbf{1}_{(1, \infty)}$
  on $\mathbb{R}$, with `radialLogMeasure_def`, `hasFiniteRadialLogMeasure_def`,
  `hasFiniteRadialLogMeasure_iff`, exponential pushforward `radialLogMeasure_eq_map_exp`,
  `radialLogMeasure_apply`, `radialLogMeasure_image_exp`, atomlessness
  `instNullSingletonClassRadialLogMeasure`, support properties `radialLogMeasure_le_one` and
  `radialLogMeasure_Iic_one`, and interval formulas `radialLogMeasure_Icc`, `radialLogMeasure_Ioc`,
  `radialLogMeasure_Ico`, and `radialLogMeasure_Ioo`.
- **Comparison and bridge to `MeasureTheory.logMeasure`**:
  `radialLogMeasure_le_radialLinearMeasure`, `radialLogMeasure_le_volume`,
  `radialLogMeasure_le_div_mul_volume`, `hasFiniteRadialLogMeasure_of_radialLinearMeasure_lt_top`,
  `logMeasure_le_radialLogMeasure`, `radialLogMeasure_le_logMeasure_add`, and
  `hasFiniteRadialLogMeasure_iff_hasFiniteLogMeasure`.
- **Closure, unboundedness, Markov bound, and divergent interval families**:
  `hasFiniteRadialLogMeasure_empty`, `hasFiniteRadialLogMeasure_countable`,
  `hasFiniteRadialLogMeasure_Icc`, `hasFiniteRadialLogMeasure_Iic`,
  `HasFiniteRadialLogMeasure.mono`, `HasFiniteRadialLogMeasure.union`,
  `HasFiniteRadialLogMeasure.iUnion_of_tsum_lt_top`,
  `HasFiniteRadialLogMeasure.iUnion_of_summable`, `not_hasFiniteRadialLogMeasure_Ici`,
  `frequently_mem_sdiff_of_not_hasFiniteRadialLogMeasure`, `radialLogMeasure_markov_Icc`,
  `not_hasFiniteRadialLogMeasure_iUnion_Icc`,
  `not_hasFiniteRadialLogMeasure_iUnion_Icc_div_harmonic`, and
  `not_hasFiniteRadialLogMeasure_iUnion_Icc_mul_harmonic`.
- **Positive and negative witnesses**: `radialLogMeasure_Icc_one_two`,
  `hasFiniteRadialLogMeasure_Icc_one_two`, and `not_hasFiniteRadialLogMeasure_Ioi_one`.
-/

public section

namespace MeasureTheory

open scoped Function

/-! ### Radial Linear Measure on `(0, ∞)` -/

/-- The radial linear measure $dt$ supported on $(0, \infty)$. -/
noncomputable def radialLinearMeasure : Measure ℝ :=
  volume.restrict (Set.Ioi (0 : ℝ))

/-- Definitional equality for `MeasureTheory.radialLinearMeasure`. -/
theorem radialLinearMeasure_def :
    radialLinearMeasure = volume.restrict (Set.Ioi (0 : ℝ)) := by
  rfl

/-- Evaluation of `MeasureTheory.radialLinearMeasure` by intersecting with $(0, \infty)$. -/
theorem radialLinearMeasure_apply (s : Set ℝ) :
    radialLinearMeasure s = volume (s ∩ Set.Ioi 0) := by
  rw [radialLinearMeasure_def, Measure.restrict_apply' measurableSet_Ioi]

/-- The radial linear measure of a closed interval $[a, b] \subseteq [0, \infty)$ is
$b - a$. -/
theorem radialLinearMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    radialLinearMeasure (Set.Icc a b) = ENNReal.ofReal (b - a) := by
  rw [radialLinearMeasure_apply]
  rcases eq_or_lt_of_le hab with rfl | _
  · rw [Set.Icc_self, sub_self, ENNReal.ofReal_zero]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  · refine le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_Icc) ?_
    have hsub : Set.Ioc a b ⊆ Set.Icc a b ∩ Set.Ioi (0 : ℝ) := fun x hx ↦
      ⟨⟨hx.1.le, hx.2⟩, ha.trans_lt hx.1⟩
    exact Real.volume_Ioc.symm.le.trans (measure_mono hsub)

/-- The radial linear measure of any set is bounded above by its Lebesgue measure. -/
theorem radialLinearMeasure_Ioi_le_volume (S : Set ℝ) :
    radialLinearMeasure S ≤ volume S := by
  rw [radialLinearMeasure_def]
  exact Measure.restrict_le_self S

/-- Any set of finite Lebesgue measure has finite radial linear measure. -/
theorem radialLinearMeasure_lt_top_of_volume_lt_top {S : Set ℝ} (hS : volume S < ⊤) :
    radialLinearMeasure S < ⊤ :=
  lt_of_le_of_lt (radialLinearMeasure_Ioi_le_volume S) hS

/-! ### Radial Logarithmic Measure on `(1, ∞)` -/

/-- The radial logarithmic measure $dt / t$ supported on $(1, \infty)$. -/
noncomputable def radialLogMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (1 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)

/-- Definitional equality for `MeasureTheory.radialLogMeasure`. -/
theorem radialLogMeasure_def :
    radialLogMeasure =
      (volume.restrict (Set.Ioi (1 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) := by
  rfl

/-- A subset of $\mathbb{R}$ has finite radial logarithmic measure if its `radialLogMeasure` is
finite. -/
def HasFiniteRadialLogMeasure (S : Set ℝ) : Prop :=
  radialLogMeasure S < ⊤

/-- Definitional equality for `MeasureTheory.HasFiniteRadialLogMeasure`. -/
theorem hasFiniteRadialLogMeasure_def (S : Set ℝ) :
    HasFiniteRadialLogMeasure S ↔ radialLogMeasure S < ⊤ := by
  rfl

/-- Characterization of `MeasureTheory.HasFiniteRadialLogMeasure`. -/
@[simp, grind =]
theorem hasFiniteRadialLogMeasure_iff {S : Set ℝ} :
    HasFiniteRadialLogMeasure S ↔ radialLogMeasure S < ⊤ := by
  rfl

private lemma measurableEmbedding_exp : MeasurableEmbedding Real.exp := by
  refine ⟨Real.exp_injective, Real.continuous_exp.measurable, fun s hs ↦ ?_⟩
  have h : Real.exp '' s = Set.Ioi 0 ∩ Real.log ⁻¹' s := by
    ext t
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ ⟨Real.exp_pos u, by rwa [Real.log_exp]⟩,
      fun ⟨ht, hlog⟩ ↦ ⟨Real.log t, hlog, Real.exp_log ht⟩⟩
  rw [h]
  exact measurableSet_Ioi.inter (Real.measurable_log hs)

/-- The radial logarithmic measure on $(1, \infty)$ equals the pushforward of Lebesgue measure on
$(0, \infty)$ under `Real.exp`. -/
theorem radialLogMeasure_eq_map_exp :
    radialLogMeasure = Measure.map Real.exp (volume.restrict (Set.Ioi (0 : ℝ))) := by
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs,
    Measure.restrict_apply (Real.continuous_exp.measurable hs),
    radialLogMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg : Real.exp '' (Real.exp ⁻¹' s ∩ Set.Ioi (0 : ℝ)) = s ∩ Set.Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, htu⟩ ↦ htu ▸ ⟨hu1, Real.one_lt_exp_iff.mpr hu2⟩, ?_⟩
    rintro ⟨ht1, ht2⟩
    have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht2
    exact ⟨Real.log t, ⟨by rwa [Real.exp_log ht_pos], Real.log_pos ht2⟩, Real.exp_log ht_pos⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul
    ((Real.continuous_exp.measurable hs).inter measurableSet_Ioi)
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have hconst : ∀ u : ℝ,
      ENNReal.ofReal |Real.exp u| * ENNReal.ofReal (Real.exp u)⁻¹ = 1 := fun u ↦ by
    rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
      mul_inv_cancel₀ (Real.exp_pos u).ne', ENNReal.ofReal_one]
  simp_rw [hconst]
  simp

/-- Evaluation of `MeasureTheory.radialLogMeasure` via pullback under `Real.exp`. -/
theorem radialLogMeasure_apply (s : Set ℝ) :
    radialLogMeasure s = volume (Real.exp ⁻¹' s ∩ Set.Ioi 0) := by
  rw [radialLogMeasure_eq_map_exp, measurableEmbedding_exp.map_apply,
    Measure.restrict_apply' measurableSet_Ioi]

/-- Evaluation of `MeasureTheory.radialLogMeasure` on the exponential image of a subset of
$(0, \infty)$. -/
theorem radialLogMeasure_image_exp {E : Set ℝ} (hE : E ⊆ Set.Ioi 0) :
    radialLogMeasure (Real.exp '' E) = volume E := by
  rw [radialLogMeasure_apply, Real.exp_injective.preimage_image, Set.inter_eq_left.mpr hE]

/-- `MeasureTheory.radialLogMeasure` has no atoms (singletons have measure zero). -/
instance instNullSingletonClassRadialLogMeasure : NullSingletonClass radialLogMeasure where
  measure_singleton x := by
    rw [radialLogMeasure_apply]
    refine measure_mono_null (t := {Real.log x}) ?_ Real.volume_singleton
    rintro u ⟨hux, _⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hux ⊢
    rw [← hux, Real.log_exp]

/-- Any subset of $(-\infty, 1]$ has zero radial logarithmic measure. -/
theorem radialLogMeasure_le_one {S : Set ℝ} (hS : S ⊆ Set.Iic 1) :
    radialLogMeasure S = 0 := by
  rw [radialLogMeasure_apply]
  have hempty : Real.exp ⁻¹' S ∩ Set.Ioi (0 : ℝ) = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hu1 hu2
    have hexp : Real.exp u ≤ 1 := hS hu1
    exact not_lt_of_ge hexp (Real.one_lt_exp_iff.mpr hu2)
  rw [hempty, measure_empty]

/-- The closed ray $(-\infty, 1]$ has zero radial logarithmic measure. -/
@[simp]
theorem radialLogMeasure_Iic_one : radialLogMeasure (Set.Iic (1 : ℝ)) = 0 :=
  radialLogMeasure_le_one Set.Subset.rfl

/-- The radial logarithmic measure of a closed interval $[a, b] \subseteq [1, \infty)$ is
$\log(b / a)$. -/
theorem radialLogMeasure_Icc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    radialLogMeasure (Set.Icc a b) = ENNReal.ofReal (Real.log (b / a)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  rw [radialLogMeasure_apply, Real.log_div hb_pos.ne' ha_pos.ne']
  refine le_antisymm ?_ ?_
  · have hsub : Real.exp ⁻¹' Set.Icc a b ∩ Set.Ioi (0 : ℝ) ⊆
        Set.Icc (Real.log a) (Real.log b) := by
      rintro u ⟨⟨h1, h2⟩, _⟩
      exact ⟨by simpa [Real.log_exp] using Real.log_le_log ha_pos h1,
        by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos u) h2⟩
    exact (measure_mono hsub).trans_eq Real.volume_Icc
  · have hsub : Set.Ioc (Real.log a) (Real.log b) ⊆
        Real.exp ⁻¹' Set.Icc a b ∩ Set.Ioi (0 : ℝ) := by
      rintro u ⟨h1, h2⟩
      refine ⟨⟨?_, ?_⟩, (Real.log_nonneg ha).trans_lt h1⟩
      · rw [← Real.exp_log ha_pos]
        exact Real.exp_le_exp.mpr h1.le
      · rw [← Real.exp_log hb_pos]
        exact Real.exp_le_exp.mpr h2
    exact Real.volume_Ioc.symm.le.trans (measure_mono hsub)

/-- The radial logarithmic measure of $(a, b] \subseteq [1, \infty)$ is $\log(b / a)$. -/
theorem radialLogMeasure_Ioc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    radialLogMeasure (Set.Ioc a b) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [measure_congr (Ioc_ae_eq_Icc (μ := radialLogMeasure)), radialLogMeasure_Icc ha hab]

/-- The radial logarithmic measure of $[a, b) \subseteq [1, \infty)$ is $\log(b / a)$. -/
theorem radialLogMeasure_Ico {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    radialLogMeasure (Set.Ico a b) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [measure_congr (Ico_ae_eq_Icc (μ := radialLogMeasure)), radialLogMeasure_Icc ha hab]

/-- The radial logarithmic measure of $(a, b) \subseteq [1, \infty)$ is $\log(b / a)$. -/
theorem radialLogMeasure_Ioo {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    radialLogMeasure (Set.Ioo a b) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [measure_congr (Ioo_ae_eq_Icc (μ := radialLogMeasure)), radialLogMeasure_Icc ha hab]

/-! ### Comparison Bounds and Bridge to `MeasureTheory.logMeasure` -/

private lemma radialLogMeasure_le_radialLinearMeasure_measure :
    radialLogMeasure ≤ radialLinearMeasure := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [radialLogMeasure_def, withDensity_apply _ hs, radialLinearMeasure_def]
  have hle :
      ∫⁻ t in s, ENNReal.ofReal t⁻¹ ∂(volume.restrict (Set.Ioi (1 : ℝ))) ≤
        ∫⁻ _t in s, (1 : ENNReal) ∂(volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (s := Set.Ioi (1 : ℝ))
      measurableSet_Ioi)] with t ht
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt ht)
    exact (ENNReal.ofReal_le_ofReal hinv).trans_eq ENNReal.ofReal_one
  refine hle.trans ?_
  rw [setLIntegral_one]
  exact Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl s

/-- The radial logarithmic measure is bounded above by the radial linear measure on every set. -/
theorem radialLogMeasure_le_radialLinearMeasure (S : Set ℝ) :
    radialLogMeasure S ≤ radialLinearMeasure S :=
  radialLogMeasure_le_radialLinearMeasure_measure S

/-- The radial logarithmic measure is bounded above by Lebesgue measure on every set. -/
theorem radialLogMeasure_le_volume (S : Set ℝ) :
    radialLogMeasure S ≤ volume S :=
  (radialLogMeasure_le_radialLinearMeasure S).trans (radialLinearMeasure_Ioi_le_volume S)

/-- On any subset of $[a, \infty)$ with $a \ge 1$, the radial logarithmic measure is at most
$a^{-1}$ times the Lebesgue measure. -/
theorem radialLogMeasure_le_div_mul_volume {a : ℝ} (ha : 1 ≤ a) {S : Set ℝ}
    (hS : S ⊆ Set.Ici a) :
    radialLogMeasure S ≤ ENNReal.ofReal a⁻¹ * volume S := by
  have hmeas_le :
      radialLogMeasure.restrict (Set.Ici a) ≤
        ENNReal.ofReal a⁻¹ • volume.restrict (Set.Ici a) := by
    refine Measure.le_iff.mpr fun T hT ↦ ?_
    rw [Measure.restrict_apply hT, radialLogMeasure_def,
      withDensity_apply _ (hT.inter measurableSet_Ici)]
    have hbound :
        ∫⁻ t in T ∩ Set.Ici a, ENNReal.ofReal t⁻¹ ∂(volume.restrict (Set.Ioi (1 : ℝ))) ≤
          ∫⁻ _t in T ∩ Set.Ici a, ENNReal.ofReal a⁻¹
            ∂(volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
      exact Filter.Eventually.of_forall fun t ht ↦
        ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_of_lt_of_le zero_lt_one ha) ht.2)
    refine hbound.trans ?_
    rw [setLIntegral_const, smul_apply, smul_eq_mul, Measure.restrict_apply hT]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self _) zero_le
  have hS_le := hmeas_le S
  rw [Measure.restrict_apply' measurableSet_Ici, Set.inter_eq_left.mpr hS, smul_apply,
    smul_eq_mul, Measure.restrict_apply' measurableSet_Ici, Set.inter_eq_left.mpr hS] at hS_le
  exact hS_le

/-- Any set of finite radial linear measure has finite radial logarithmic measure. -/
theorem hasFiniteRadialLogMeasure_of_radialLinearMeasure_lt_top {S : Set ℝ}
    (hS : radialLinearMeasure S < ⊤) : HasFiniteRadialLogMeasure S :=
  lt_of_le_of_lt (radialLogMeasure_le_radialLinearMeasure S) hS

/-- `MeasureTheory.logMeasure` is bounded above by `MeasureTheory.radialLogMeasure`. -/
theorem logMeasure_le_radialLogMeasure (S : Set ℝ) :
    logMeasure S ≤ radialLogMeasure S := by
  rw [logMeasure_apply, radialLogMeasure_apply]
  refine measure_mono fun u hu ↦ ⟨hu.1, ?_⟩
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hu.2

/-- `MeasureTheory.radialLogMeasure` exceeds `MeasureTheory.logMeasure` by at most $\log 2$. -/
theorem radialLogMeasure_le_logMeasure_add (S : Set ℝ) :
    radialLogMeasure S ≤ logMeasure S + ENNReal.ofReal (Real.log 2) := by
  rw [radialLogMeasure_apply, logMeasure_apply]
  have hsub :
      Real.exp ⁻¹' S ∩ Set.Ioi (0 : ℝ) ⊆
        (Real.exp ⁻¹' S ∩ Set.Ici (Real.log 2)) ∪ Set.Ioc 0 (Real.log 2) := by
    intro u ⟨huS, hu0⟩
    rcases le_or_gt (Real.log 2) u with hle | hlt
    · exact Or.inl ⟨huS, hle⟩
    · exact Or.inr ⟨hu0, hlt.le⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ioc, sub_zero]

/-- Finiteness of `MeasureTheory.radialLogMeasure` coincides with finiteness of
`MeasureTheory.logMeasure`. -/
theorem hasFiniteRadialLogMeasure_iff_hasFiniteLogMeasure {S : Set ℝ} :
    HasFiniteRadialLogMeasure S ↔ HasFiniteLogMeasure S := by
  refine ⟨fun h ↦ lt_of_le_of_lt (logMeasure_le_radialLogMeasure S) h, fun h ↦ ?_⟩
  rw [hasFiniteRadialLogMeasure_iff]
  exact lt_of_le_of_lt (radialLogMeasure_le_logMeasure_add S)
    (ENNReal.add_lt_top.mpr ⟨h, ENNReal.ofReal_lt_top⟩)

/-! ### Closure Properties, Unboundedness, and Markov Bound -/

/-- The empty set has finite radial logarithmic measure. -/
theorem hasFiniteRadialLogMeasure_empty : HasFiniteRadialLogMeasure ∅ := by
  simp [hasFiniteRadialLogMeasure_iff]

/-- Every countable subset of $\mathbb{R}$ has finite radial logarithmic measure. -/
theorem hasFiniteRadialLogMeasure_countable {S : Set ℝ} (hS : S.Countable) :
    HasFiniteRadialLogMeasure S := by
  rw [hasFiniteRadialLogMeasure_iff, hS.measure_zero radialLogMeasure]
  exact ENNReal.zero_lt_top

/-- Every compact interval $[a, b] \subseteq \mathbb{R}$ has finite radial logarithmic measure. -/
theorem hasFiniteRadialLogMeasure_Icc (a b : ℝ) :
    HasFiniteRadialLogMeasure (Set.Icc a b) :=
  hasFiniteRadialLogMeasure_iff_hasFiniteLogMeasure.mpr (hasFiniteLogMeasure_Icc a b)

/-- Every closed lower ray $(-\infty, b]$ has finite radial logarithmic measure. -/
theorem hasFiniteRadialLogMeasure_Iic (b : ℝ) :
    HasFiniteRadialLogMeasure (Set.Iic b) := by
  rw [hasFiniteRadialLogMeasure_iff]
  have hsub : Set.Iic b ⊆ Set.Iic (1 : ℝ) ∪ Set.Icc (1 : ℝ) (max b 1) := fun x hx ↦
    (le_or_gt x 1).imp id fun hgt ↦ ⟨hgt.le, hx.trans (le_max_left b 1)⟩
  calc radialLogMeasure (Set.Iic b)
      ≤ radialLogMeasure (Set.Iic (1 : ℝ)) +
          radialLogMeasure (Set.Icc (1 : ℝ) (max b 1)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (Real.log (max b 1 / 1)) := by
        rw [radialLogMeasure_Iic_one, zero_add,
          radialLogMeasure_Icc le_rfl (le_max_right b 1)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Monotonicity of `MeasureTheory.HasFiniteRadialLogMeasure` under set inclusion. -/
theorem HasFiniteRadialLogMeasure.mono {S T : Set ℝ} (hS : HasFiniteRadialLogMeasure S)
    (hTS : T ⊆ S) : HasFiniteRadialLogMeasure T :=
  lt_of_le_of_lt (measure_mono hTS) hS

/-- Finite unions preserve `MeasureTheory.HasFiniteRadialLogMeasure`. -/
theorem HasFiniteRadialLogMeasure.union {S T : Set ℝ}
    (hS : HasFiniteRadialLogMeasure S) (hT : HasFiniteRadialLogMeasure T) :
    HasFiniteRadialLogMeasure (S ∪ T) :=
  lt_of_le_of_lt (measure_union_le S T) (ENNReal.add_lt_top.mpr ⟨hS, hT⟩)

/-- A countable union of sets whose radial logarithmic measures have finite sum has finite radial
logarithmic measure. -/
theorem HasFiniteRadialLogMeasure.iUnion_of_tsum_lt_top {ι : Type*} [Countable ι]
    {S : ι → Set ℝ} (h : (∑' i, radialLogMeasure (S i)) < ⊤) :
    HasFiniteRadialLogMeasure (⋃ i, S i) :=
  lt_of_le_of_lt (measure_iUnion_le S) h

/-- A countable union of sets whose radial logarithmic measures are dominated by a summable real
sequence has finite radial logarithmic measure. -/
theorem HasFiniteRadialLogMeasure.iUnion_of_summable {ι : Type*} [Countable ι]
    {S : ι → Set ℝ} {b : ι → ℝ} (hb : Summable b)
    (hS : ∀ i, radialLogMeasure (S i) ≤ ENNReal.ofReal (b i)) :
    HasFiniteRadialLogMeasure (⋃ i, S i) := by
  refine HasFiniteRadialLogMeasure.iUnion_of_tsum_lt_top
    (lt_of_le_of_lt (tsum_le_tsum hS) ?_)
  have hnn : Summable (fun i ↦ max (b i) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun i ↦ max_le (le_abs_self _) (abs_nonneg _)) hb.abs
  have hsum : (∑' i, ENNReal.ofReal (b i)) = ENNReal.ofReal (∑' i, max (b i) 0) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ le_max_right _ _) hnn]
    congr 1 with i
    rcases le_total 0 (b i) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
  rw [hsum]
  exact ENNReal.ofReal_lt_top

/-- Every upper ray $[a, \infty)$ has infinite radial logarithmic measure. -/
theorem not_hasFiniteRadialLogMeasure_Ici (a : ℝ) :
    ¬ HasFiniteRadialLogMeasure (Set.Ici a) := by
  rw [hasFiniteRadialLogMeasure_iff_hasFiniteLogMeasure]
  exact not_hasFiniteLogMeasure_Ici a

/-- Any set of infinite radial logarithmic measure has arbitrarily large elements outside any
given set of finite radial logarithmic measure. -/
theorem frequently_mem_sdiff_of_not_hasFiniteRadialLogMeasure {S E : Set ℝ}
    (hS : ¬ HasFiniteRadialLogMeasure S) (hE : HasFiniteRadialLogMeasure E) :
    ∃ᶠ r in Filter.atTop, r ∈ S \ E := by
  rw [Filter.frequently_atTop]
  intro R₀
  by_contra! hno
  have htail : S ∩ Set.Ici R₀ ⊆ E := fun r ⟨hrS, hrR⟩ ↦ by
    by_contra hrE
    exact hno r hrR ⟨hrS, hrE⟩
  have hfin_tail : HasFiniteRadialLogMeasure (S ∩ Set.Ici R₀) := hE.mono htail
  have hfin_head : HasFiniteRadialLogMeasure (S ∩ Set.Iic R₀) :=
    (hasFiniteRadialLogMeasure_Iic R₀).mono Set.inter_subset_right
  have hS_eq : S = (S ∩ Set.Iic R₀) ∪ (S ∩ Set.Ici R₀) := by
    ext r
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun hr ↦ (le_total r R₀).imp (fun h ↦ ⟨hr, h⟩) (fun h ↦ ⟨hr, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  exact hS (hS_eq ▸ hfin_head.union hfin_tail)

/-- Markov inequality for `MeasureTheory.radialLogMeasure` on a compact interval
$[a, b] \subseteq [1, \infty)$. -/
theorem radialLogMeasure_markov_Icc {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g t)
    (hg_meas : AEMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_int : IntegrableOn g (Set.Icc a b)) :
    radialLogMeasure {t ∈ Set.Icc a b | c ≤ g t} ≤
      ENNReal.ofReal ((∫ t in a..b, g t / t) / c) := by
  have hae : (Set.Icc a b ∩ Set.Ioi (1 : ℝ) : Set ℝ) =ᵐ[volume] Set.Icc a b := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_ne (ha.trans h.1) (Ne.symm ht)⟩⟩
  have hμ :
      radialLogMeasure.restrict (Set.Icc a b) =
        (volume.restrict (Set.Icc a b)).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) := by
    rw [radialLogMeasure_def, restrict_withDensity measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Measure.restrict_congr_set hae]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := radialLogMeasure.restrict (Set.Icc a b))
    (f := fun t ↦ ENNReal.ofReal (g t))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hg_meas.mono_ac (hμ ▸ withDensity_absolutelyContinuous _ _)))
    (ENNReal.ofReal c)
  have hset :
      radialLogMeasure.restrict (Set.Icc a b) {t | ENNReal.ofReal c ≤ ENNReal.ofReal (g t)} =
        radialLogMeasure {t ∈ Set.Icc a b | c ≤ g t} := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    congr 1
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, ht⟩ ↦ ⟨ht, (ENNReal.ofReal_le_ofReal_iff (hg_nn t ht)).mp h⟩,
      fun ⟨ht, h⟩ ↦ ⟨ENNReal.ofReal_le_ofReal h, ht⟩⟩
  have hdiv_int : IntegrableOn (fun t ↦ g t / t) (Set.Icc a b) := by
    have hinv_meas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹) (volume.restrict (Set.Icc a b)) :=
      (continuousOn_inv₀.mono (show Set.Icc a b ⊆ {(0 : ℝ)}ᶜ from fun t ht ↦
        (lt_of_lt_of_le zero_lt_one (ha.trans ht.1)).ne')).aestronglyMeasurable
        measurableSet_Icc
    have hinv_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖t⁻¹‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem (s := Set.Icc a b) measurableSet_Icc] with t ht
      have ht1 : 1 ≤ t := ha.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht1))]
      exact inv_le_one_of_one_le₀ ht1
    simpa only [IntegrableOn, div_eq_inv_mul] using hg_int.bdd_mul hinv_meas hinv_bdd
  have hg_ofReal :
      AEMeasurable (fun t ↦ ENNReal.ofReal (g t)) (volume.restrict (Set.Icc a b)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_meas
  have hinv_ofReal :
      AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (volume.restrict (Set.Icc a b)) :=
    (ENNReal.measurable_ofReal.comp measurable_inv).aemeasurable
  have hlint :
      ∫⁻ t, ENNReal.ofReal (g t) ∂(radialLogMeasure.restrict (Set.Icc a b)) =
        ENNReal.ofReal (∫ t in a..b, g t / t) := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hinv_ofReal hg_ofReal]
    simp only [Pi.mul_apply]
    have hcongr :
        ∫⁻ t in Set.Icc a b, ENNReal.ofReal t⁻¹ * ENNReal.ofReal (g t) =
          ∫⁻ t in Set.Icc a b, ENNReal.ofReal (g t / t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (s := Set.Icc a b) measurableSet_Icc] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht.1)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le), mul_comm, ← div_eq_mul_inv]
    have hnn_div : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), 0 ≤ g t / t := by
      filter_upwards [ae_restrict_mem (s := Set.Icc a b) measurableSet_Icc] with t ht
      exact div_nonneg (hg_nn t ht) (zero_le_one.trans (ha.trans ht.1))
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdiv_int hnn_div,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [hset, hlint] at hmarkov
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmarkov

/-! ### Divergent Disjoint Interval Families and Witnesses -/

private lemma pairwise_disjoint_Icc_of_lt_succ {r R : ℕ → ℝ} (hle : ∀ n, r n ≤ R n)
    (hstep : ∀ n, R n < r (n + 1)) :
    Pairwise (Disjoint on fun n ↦ Set.Icc (r n) (R n)) := by
  have hmono : ∀ {m n : ℕ}, m < n → R m < r n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact ((ih hlt).trans_le (hle k)).trans (hstep k)
      · exact hstep m
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact not_lt_of_ge hxm.2 ((hmono hlt).trans_le hxn.1)
  · exact not_lt_of_ge hxn.2 ((hmono hgt).trans_le hxm.1)

private lemma not_summable_inv_add_two :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) := by
  intro hsum
  have hle : ∀ n : ℕ, (n : ℝ)⁻¹ ≤ 3 * ((1 : ℝ) / ((n : ℝ) + 2)) := fun n ↦ by
    cases n with
    | zero => norm_num
    | succ m =>
      rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
  exact Real.not_summable_natCast_inv
    (Summable.of_nonneg_of_le (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hle (hsum.mul_left 3))

private lemma one_div_succ_le_log_one_add_inv {k : ℝ} (hk : 0 < k) :
    1 / (k + 1) ≤ Real.log (1 + 1 / k) := by
  have hpos : 0 < (k + 1) / k := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hlhs : 1 - ((k + 1) / k)⁻¹ = 1 / (k + 1) := by field_simp; ring
  have hrhs : (k + 1) / k = 1 + 1 / k := by field_simp
  rwa [hlhs, hrhs] at hlog

/-- A pairwise disjoint union of intervals $[r_n, R_n] \subseteq [1, \infty)$ whose logarithmic
lengths $\log(R_n / r_n)$ fail to be summable has infinite radial logarithmic measure. -/
theorem not_hasFiniteRadialLogMeasure_iUnion_Icc {r R : ℕ → ℝ}
    (h1 : ∀ n, 1 ≤ r n) (hle : ∀ n, r n ≤ R n)
    (hdisj : Pairwise (Disjoint on fun n ↦ Set.Icc (r n) (R n)))
    (hdiv : ¬ Summable (fun n ↦ Real.log (R n / r n))) :
    ¬ HasFiniteRadialLogMeasure (⋃ n, Set.Icc (r n) (R n)) := by
  intro hfin
  rw [hasFiniteRadialLogMeasure_iff,
    measure_iUnion hdisj (fun _ ↦ measurableSet_Icc)] at hfin
  have hsum_toReal :
      Summable (fun n ↦ (radialLogMeasure (Set.Icc (r n) (R n))).toReal) :=
    ENNReal.summable_toReal hfin.ne
  refine hdiv ?_
  refine hsum_toReal.congr fun n ↦ ?_
  rw [radialLogMeasure_Icc (h1 n) (hle n), ENNReal.toReal_ofReal]
  have hr_pos : 0 < r n := lt_of_lt_of_le zero_lt_one (h1 n)
  exact Real.log_nonneg ((one_le_div hr_pos).mpr (hle n))

/-- The union of pairwise disjoint intervals $[R_n / (1 + 1/(n+1)), R_n] \subseteq [1, \infty)$
has infinite radial logarithmic measure. -/
theorem not_hasFiniteRadialLogMeasure_iUnion_Icc_div_harmonic {R : ℕ → ℝ}
    (h1 : ∀ n : ℕ, 1 ≤ R n / (1 + 1 / ((n : ℝ) + 1)))
    (hstep : ∀ n : ℕ, R n < R (n + 1) / (1 + 1 / (((n + 1 : ℕ) : ℝ) + 1))) :
    ¬ HasFiniteRadialLogMeasure
        (⋃ n, Set.Icc (R n / (1 + 1 / ((n : ℝ) + 1))) (R n)) := by
  let r : ℕ → ℝ := fun n ↦ R n / (1 + 1 / ((n : ℝ) + 1))
  have hpos_fac : ∀ n : ℕ, 0 < 1 + 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hge1_fac : ∀ n : ℕ, 1 ≤ 1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
    have hr1 : 1 ≤ r n := h1 n
    have hmul := mul_le_mul_of_nonneg_right hr1 (hpos_fac n).le
    rw [div_mul_cancel₀ _ (hpos_fac n).ne', one_mul] at hmul
    exact lt_of_lt_of_le (hpos_fac n) hmul
  have hle : ∀ n, r n ≤ R n := fun n ↦
    div_le_self (hR_pos n).le (hge1_fac n)
  have hdisj : Pairwise (Disjoint on fun n ↦ Set.Icc (r n) (R n)) :=
    pairwise_disjoint_Icc_of_lt_succ hle hstep
  have hdiv : ¬ Summable (fun n ↦ Real.log (R n / r n)) := by
    intro hsum
    have hlog_eq : ∀ n, Real.log (R n / r n) = Real.log (1 + 1 / ((n : ℝ) + 1)) := fun n ↦ by
      dsimp [r]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (hR_pos n).ne']
    have hlow : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ≤ Real.log (R n / r n) := fun n ↦ by
      rw [hlog_eq n]
      have hsub := one_div_succ_le_log_one_add_inv (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      simpa [add_assoc, one_add_one_eq_two] using hsub
    exact not_summable_inv_add_two
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hsum)
  exact not_hasFiniteRadialLogMeasure_iUnion_Icc h1 hle hdisj hdiv

/-- The union of pairwise disjoint intervals $[r_n, (1 + 1/(n+1)) r_n] \subseteq [1, \infty)$
has infinite radial logarithmic measure. -/
theorem not_hasFiniteRadialLogMeasure_iUnion_Icc_mul_harmonic {r : ℕ → ℝ}
    (h1 : ∀ n : ℕ, 1 ≤ r n)
    (hstep : ∀ n : ℕ, (1 + 1 / ((n : ℝ) + 1)) * r n < r (n + 1)) :
    ¬ HasFiniteRadialLogMeasure
        (⋃ n, Set.Icc (r n) ((1 + 1 / ((n : ℝ) + 1)) * r n)) := by
  let R : ℕ → ℝ := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) * r n
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ lt_of_lt_of_le zero_lt_one (h1 n)
  have hle : ∀ n, r n ≤ R n := fun n ↦ by
    dsimp [R]
    exact le_mul_of_one_le_left (hr_pos n).le
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hdisj : Pairwise (Disjoint on fun n ↦ Set.Icc (r n) (R n)) :=
    pairwise_disjoint_Icc_of_lt_succ hle hstep
  have hdiv : ¬ Summable (fun n ↦ Real.log (R n / r n)) := by
    intro hsum
    have hlow : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ≤ Real.log (R n / r n) := fun n ↦ by
      have hdiv_eq : R n / r n = 1 + 1 / ((n : ℝ) + 1) := by
        dsimp [R]
        exact mul_div_cancel_right₀ _ (hr_pos n).ne'
      rw [hdiv_eq]
      have hsub := one_div_succ_le_log_one_add_inv (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      simpa [add_assoc, one_add_one_eq_two] using hsub
    exact not_summable_inv_add_two
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hsum)
  exact not_hasFiniteRadialLogMeasure_iUnion_Icc h1 hle hdisj hdiv

/-- Exact radial logarithmic measure of the dyadic shell $[1, 2]$. -/
theorem radialLogMeasure_Icc_one_two :
    radialLogMeasure (Set.Icc (1 : ℝ) 2) = ENNReal.ofReal (Real.log 2) := by
  simpa using radialLogMeasure_Icc (a := 1) (b := 2) le_rfl (by norm_num)

/-- Positive witness: $[1, 2]$ has finite radial logarithmic measure. -/
theorem hasFiniteRadialLogMeasure_Icc_one_two :
    HasFiniteRadialLogMeasure (Set.Icc (1 : ℝ) 2) :=
  hasFiniteRadialLogMeasure_Icc 1 2

/-- Negative witness: $(1, \infty)$ does not have finite radial logarithmic measure. -/
theorem not_hasFiniteRadialLogMeasure_Ioi_one :
    ¬ HasFiniteRadialLogMeasure (Set.Ioi (1 : ℝ)) := fun h ↦
  not_hasFiniteRadialLogMeasure_Ici 2 (h.mono fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx)

end MeasureTheory
