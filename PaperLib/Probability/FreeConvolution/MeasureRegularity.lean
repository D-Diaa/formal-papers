module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Local Real-Analyticity, Analyticity at Infinity, and Meromorphicity of Measures on `ℝ`

This module defines local real-analyticity, exterior and projective-chart analyticity at infinity,
and local meromorphicity for Borel measures on `ℝ`, together with their open-neighborhood,
inversion-pushforward, punctured-restriction, and Lebesgue-decomposition characterizations:

1. **Analyticity at finite points**:
   - `MeasureTheory.Measure.IsAnalyticAt`: local Lebesgue absolute continuity on an open interval
     around `s` with a nonnegative real-analytic density, characterized on arbitrary open
     neighborhoods via `MeasureTheory.Measure.isAnalyticAt_iff` and closed under finite scaling and
     addition (`MeasureTheory.Measure.IsAnalyticAt.smul`, `MeasureTheory.Measure.IsAnalyticAt.add`),
     with open analyticity locus `MeasureTheory.Measure.isOpen_isAnalyticAt`.
2. **Weak exterior vs. projective-chart analyticity at infinity**:
   - `MeasureTheory.Measure.IsWeaklyAnalyticAtInfty`: Lebesgue absolute continuity on
     `{s : ℝ | R < |s|}` (`R > 0`) with a nonnegative real-analytic density.
   - `MeasureTheory.Measure.IsAnalyticAtInfty`: analyticity at `0` of the inverted punctured measure
     `(ρ.restrict {0}ᶜ).map Inv.inv`, equivalent to an exterior density of the form
     `s ↦ q s⁻¹ / s ^ 2` for `q` nonnegative and real-analytic near `0`
     (`MeasureTheory.Measure.isAnalyticAtInfty_iff_exists_density`), implying
     `MeasureTheory.Measure.IsWeaklyAnalyticAtInfty`
     (`MeasureTheory.Measure.IsAnalyticAtInfty.isWeaklyAnalyticAtInfty`) and satisfied by every
     bounded-support measure (`MeasureTheory.Measure.isAnalyticAtInfty_of_isBounded_support`).
3. **Meromorphicity at finite points**:
   - `MeasureTheory.Measure.IsMeromorphicAt`: local decomposition on `(a, b) ∋ s` into
     `ρ {s} • Measure.dirac s` plus a nonnegative real-analytic Lebesgue density, equivalent to
     `(ρ.restrict {s}ᶜ).IsAnalyticAt s`
     (`MeasureTheory.Measure.isMeromorphicAt_iff_restrict_compl_singleton`) and, for finite
     measures, to the singular-part and Radon–Nikodym condition
     (`MeasureTheory.Measure.isMeromorphicAt_iff_lebesgue_decomposition`).

## Main declarations

* `MeasureTheory.Measure.IsAnalyticAt`, `MeasureTheory.Measure.isAnalyticAt_def`,
  `MeasureTheory.Measure.isAnalyticAt_iff`
* `MeasureTheory.Measure.isAnalyticAt_of_notMem_support`,
  `MeasureTheory.Measure.isAnalyticAt_zero`, `MeasureTheory.Measure.isAnalyticAt_volume`,
  `MeasureTheory.Measure.IsAnalyticAt.measure_singleton_eq_zero`,
  `MeasureTheory.Measure.not_isAnalyticAt_dirac`, `MeasureTheory.Measure.IsAnalyticAt.smul`,
  `MeasureTheory.Measure.IsAnalyticAt.add`, `MeasureTheory.Measure.isOpen_isAnalyticAt`
* `MeasureTheory.Measure.IsWeaklyAnalyticAtInfty`,
  `MeasureTheory.Measure.isWeaklyAnalyticAtInfty_def`,
  `MeasureTheory.Measure.isWeaklyAnalyticAtInfty_iff`,
  `MeasureTheory.Measure.isWeaklyAnalyticAtInfty_zero`,
  `MeasureTheory.Measure.isWeaklyAnalyticAtInfty_volume`,
  `MeasureTheory.Measure.not_isWeaklyAnalyticAtInfty_sum_dirac`
* `MeasureTheory.Measure.IsAnalyticAtInfty`, `MeasureTheory.Measure.isAnalyticAtInfty_def`,
  `MeasureTheory.Measure.isAnalyticAtInfty_iff_exists_density`,
  `MeasureTheory.Measure.IsAnalyticAtInfty.isWeaklyAnalyticAtInfty`,
  `MeasureTheory.Measure.isAnalyticAtInfty_of_isBounded_support`,
  `MeasureTheory.Measure.isAnalyticAtInfty_zero`,
  `MeasureTheory.Measure.isAnalyticAtInfty_dirac`,
  `MeasureTheory.Measure.not_isAnalyticAtInfty_volume`
* `MeasureTheory.Measure.IsMeromorphicAt`, `MeasureTheory.Measure.isMeromorphicAt_def`,
  `MeasureTheory.Measure.IsAnalyticAt.isMeromorphicAt`,
  `MeasureTheory.Measure.isMeromorphicAt_zero`, `MeasureTheory.Measure.isMeromorphicAt_volume`,
  `MeasureTheory.Measure.isMeromorphicAt_dirac`,
  `MeasureTheory.Measure.IsMeromorphicAt.exists_Ioo_measure_singleton_eq_zero`,
  `MeasureTheory.Measure.isMeromorphicAt_iff_restrict_compl_singleton`,
  `MeasureTheory.Measure.isMeromorphicAt_iff_lebesgue_decomposition`,
  `MeasureTheory.Measure.not_isMeromorphicAt_sum_dirac`
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-! ### Measure regularity predicates -/

namespace MeasureTheory.Measure

/-- A Borel measure `ρ` on `ℝ` is *real-analytic at `s`* if its restriction to some open
interval `(a, b)` containing `s` is Lebesgue absolutely continuous with a nonnegative real-analytic
density on `(a, b)`. -/
def IsAnalyticAt (ρ : Measure ℝ) (s : ℝ) : Prop :=
  ∃ a b : ℝ, a < s ∧ s < b ∧ ∃ p : ℝ → ℝ,
    AnalyticOnNhd ℝ p (Ioo a b) ∧ (∀ x ∈ Ioo a b, 0 ≤ p x) ∧
    ρ.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional characterization of `MeasureTheory.Measure.IsAnalyticAt`. -/
theorem isAnalyticAt_def (ρ : Measure ℝ) (s : ℝ) :
    ρ.IsAnalyticAt s ↔ ∃ a b : ℝ, a < s ∧ s < b ∧ ∃ p : ℝ → ℝ,
      AnalyticOnNhd ℝ p (Ioo a b) ∧ (∀ x ∈ Ioo a b, 0 ≤ p x) ∧
      ρ.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
  Iff.rfl

private lemma measurable_indicator_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {p : ℝ → ℝ}
    (hp : ContinuousOn p U) : Measurable (U.indicator p) := by
  classical
  intro V hV
  have hpre : U.indicator p ⁻¹' V =
      (Subtype.val '' ((U.domRestrict p) ⁻¹' V)) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0, Set.mem_image]
  rw [hpre]
  refine MeasurableSet.union
    ((MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
      (hV.preimage (continuousOn_iff_continuous_domRestrict.mp hp).measurable)) ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

private lemma withDensity_ofReal_indicator {U : Set ℝ} (hU : MeasurableSet U) (p : ℝ → ℝ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (U.indicator p x)) =
      (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    Measure.restrict_restrict hA, ← lintegral_indicator (hA.inter hU)]
  congr 1; ext x; by_cases hxA : x ∈ A <;> by_cases hxU : x ∈ U <;> simp [hxA, hxU]

private lemma analyticOnNhd_indicator {U : Set ℝ} (hU : IsOpen U) {p : ℝ → ℝ}
    (hp : AnalyticOnNhd ℝ p U) : AnalyticOnNhd ℝ (U.indicator p) U := fun x hx ↦
  (hp x hx).congr (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (Set.indicator_of_mem hy p).symm)

/-- Open-set characterization of `IsAnalyticAt`: `ρ` is real-analytic at `s` if and only if on
some open neighborhood `U` of `s`, `ρ.restrict U` is given by `volume.restrict U` with a
nonnegative real-analytic density on `U`. -/
theorem isAnalyticAt_iff {ρ : Measure ℝ} {s : ℝ} :
    ρ.IsAnalyticAt s ↔ ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ ∃ p : ℝ → ℝ,
      AnalyticOnNhd ℝ p U ∧ (∀ x ∈ U, 0 ≤ p x) ∧
      ρ.restrict U = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  constructor
  · rintro ⟨a, b, has, hsb, p, hp, hpnn, hρ⟩
    refine ⟨Ioo a b, isOpen_Ioo, ⟨has, hsb⟩, p, hp, hpnn, ?_⟩
    have hres := congrArg (fun m : Measure ℝ ↦ m.restrict (Ioo a b)) hρ
    rwa [Measure.restrict_restrict measurableSet_Ioo, Set.inter_self,
      restrict_withDensity measurableSet_Ioo] at hres
  · rintro ⟨U, hU, hsU, p, hp, hpnn, hρ⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU s hsU
    have hsub : Ioo (s - r) (s + r) ⊆ U := fun x hx ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    refine ⟨s - r, s + r, by linarith, by linarith, (Ioo (s - r) (s + r)).indicator p,
      analyticOnNhd_indicator isOpen_Ioo (hp.mono hsub),
      fun x hx ↦ by rw [Set.indicator_of_mem hx]; exact hpnn x (hsub hx), ?_⟩
    rw [withDensity_ofReal_indicator measurableSet_Ioo, ← Set.inter_eq_left.mpr hsub,
      ← Measure.restrict_restrict measurableSet_Ioo, hρ, restrict_withDensity measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]

/-- A measure is real-analytic at every point outside its topological support. -/
theorem isAnalyticAt_of_notMem_support {ρ : Measure ℝ} {s : ℝ} (hs : s ∉ ρ.support) :
    ρ.IsAnalyticAt s := by
  obtain ⟨U, hU, hρU⟩ := Measure.notMem_support_iff_exists.mp hs
  obtain ⟨V, hVU, hVopen, hsV⟩ := mem_nhds_iff.mp hU
  rw [isAnalyticAt_iff]
  refine ⟨V, hVopen, hsV, 0, analyticOnNhd_const, fun _ _ ↦ le_rfl, ?_⟩
  simp [Measure.restrict_eq_zero.mpr (measure_mono_null hVU hρU)]

/-- The zero measure is real-analytic everywhere on `ℝ`. -/
@[simp] theorem isAnalyticAt_zero (s : ℝ) : (0 : Measure ℝ).IsAnalyticAt s :=
  isAnalyticAt_of_notMem_support (by simp)

/-- Lebesgue measure is real-analytic everywhere on `ℝ`. -/
@[simp] theorem isAnalyticAt_volume (s : ℝ) : (volume : Measure ℝ).IsAnalyticAt s :=
  isAnalyticAt_iff.mpr ⟨Set.univ, isOpen_univ, trivial, 1, analyticOnNhd_const,
    fun _ _ ↦ zero_le_one, by simp⟩

/-- If `ρ` is real-analytic at `s`, then `ρ {s} = 0`. -/
theorem IsAnalyticAt.measure_singleton_eq_zero {ρ : Measure ℝ} {s : ℝ} (h : ρ.IsAnalyticAt s) :
    ρ {s} = 0 := by
  obtain ⟨a, b, has, hsb, p, _, _, hρ⟩ := h
  have h1 : ρ {s} = (ρ.restrict (Ioo a b)) {s} := by
    rw [Measure.restrict_apply (measurableSet_singleton s),
      Set.singleton_inter_of_mem (⟨has, hsb⟩ : s ∈ Ioo a b)]
  rw [h1, hρ, withDensity_apply _ (measurableSet_singleton s), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

/-- A Dirac point mass is not real-analytic at its atom. -/
theorem not_isAnalyticAt_dirac (s : ℝ) : ¬ (Measure.dirac s).IsAnalyticAt s := fun h ↦ by
  have h0 := h.measure_singleton_eq_zero
  simp at h0

/-- Scaling by a finite `ℝ≥0∞` constant preserves `IsAnalyticAt`. -/
theorem IsAnalyticAt.smul {ρ : Measure ℝ} {s : ℝ} (h : ρ.IsAnalyticAt s) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) : (c • ρ).IsAnalyticAt s := by
  rw [isAnalyticAt_iff] at h ⊢
  obtain ⟨U, hU, hsU, p, hp, hpnn, hρ⟩ := h
  refine ⟨U, hU, hsU, fun x ↦ c.toReal * p x, analyticOnNhd_const.mul hp,
    fun x hx ↦ mul_nonneg ENNReal.toReal_nonneg (hpnn x hx), ?_⟩
  rw [Measure.restrict_smul, hρ, ← withDensity_smul' c _ hc]
  congr 1; ext x
  simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc]

/-- Addition of measures preserves `IsAnalyticAt`. -/
theorem IsAnalyticAt.add {ρ₁ ρ₂ : Measure ℝ} {s : ℝ} (h₁ : ρ₁.IsAnalyticAt s)
    (h₂ : ρ₂.IsAnalyticAt s) : (ρ₁ + ρ₂).IsAnalyticAt s := by
  rw [isAnalyticAt_iff] at h₁ h₂ ⊢
  obtain ⟨U₁, hU₁, hs₁, p₁, hp₁, hp₁nn, hρ₁⟩ := h₁
  obtain ⟨U₂, hU₂, hs₂, p₂, hp₂, hp₂nn, hρ₂⟩ := h₂
  set U := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  refine ⟨U, hU, ⟨hs₁, hs₂⟩, fun x ↦ U.indicator p₁ x + U.indicator p₂ x,
    (analyticOnNhd_indicator hU (hp₁.mono inter_subset_left)).add
      (analyticOnNhd_indicator hU (hp₂.mono inter_subset_right)),
    fun x hx ↦ by dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
                  exact add_nonneg (hp₁nn x hx.1) (hp₂nn x hx.2), ?_⟩
  have hmeas₁ : Measurable (fun x ↦ ENNReal.ofReal (U.indicator p₁ x)) :=
    (measurable_indicator_of_continuousOn hU
      ((hp₁.mono inter_subset_left).continuousOn)).ennreal_ofReal
  have hsub : ∀ {ρ : Measure ℝ} {V : Set ℝ} {q : ℝ → ℝ}, U ⊆ V →
      ρ.restrict V = (volume.restrict V).withDensity (fun x ↦ ENNReal.ofReal (q x)) →
      ρ.restrict U = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (q x)) := by
    intro ρ V q hUV hρV
    rw [← Set.inter_eq_left.mpr hUV, ← Measure.restrict_restrict hU.measurableSet, hρV,
      restrict_withDensity hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
      Set.inter_eq_left.mpr hUV]
  rw [Measure.restrict_add, hsub inter_subset_left hρ₁, hsub inter_subset_right hρ₂,
    ← withDensity_ofReal_indicator hU.measurableSet p₁,
    ← withDensity_ofReal_indicator hU.measurableSet p₂, ← withDensity_add_left hmeas₁,
    ← withDensity_ofReal_indicator hU.measurableSet (fun x ↦ U.indicator p₁ x + U.indicator p₂ x)]
  congr 1; ext x
  by_cases hx : x ∈ U
  · simp only [Pi.add_apply, Set.indicator_of_mem hx,
      ENNReal.ofReal_add (hp₁nn x hx.1) (hp₂nn x hx.2)]
  · simp [hx]

/-- The locus where `ρ` is real-analytic is open in `ℝ`. -/
theorem isOpen_isAnalyticAt (ρ : Measure ℝ) : IsOpen {s : ℝ | ρ.IsAnalyticAt s} := by
  rw [isOpen_iff_forall_mem_open]
  intro s hs
  obtain ⟨U, hU, hsU, p, hp, hpnn, hρ⟩ := isAnalyticAt_iff.mp hs
  exact ⟨U, fun t ht ↦ isAnalyticAt_iff.mpr ⟨U, hU, ht, p, hp, hpnn, hρ⟩, hU, hsU⟩

/-- A Borel measure `ρ` on `ℝ` is *weakly analytic at `∞`* if its restriction to `{s : ℝ | R < |s|}`
for some `R > 0` is Lebesgue absolutely continuous with a nonnegative real-analytic density. -/
def IsWeaklyAnalyticAtInfty (ρ : Measure ℝ) : Prop :=
  ∃ R > (0 : ℝ), ∃ p : ℝ → ℝ,
    AnalyticOnNhd ℝ p {s : ℝ | R < |s|} ∧ (∀ s : ℝ, R < |s| → 0 ≤ p s) ∧
    ρ.restrict {s : ℝ | R < |s|} = volume.withDensity (fun s ↦ ENNReal.ofReal (p s))

/-- Definitional characterization of `MeasureTheory.Measure.IsWeaklyAnalyticAtInfty`. -/
theorem isWeaklyAnalyticAtInfty_def (ρ : Measure ℝ) :
    ρ.IsWeaklyAnalyticAtInfty ↔ ∃ R > (0 : ℝ), ∃ p : ℝ → ℝ,
      AnalyticOnNhd ℝ p {s : ℝ | R < |s|} ∧ (∀ s : ℝ, R < |s| → 0 ≤ p s) ∧
      ρ.restrict {s : ℝ | R < |s|} = volume.withDensity (fun s ↦ ENNReal.ofReal (p s)) :=
  Iff.rfl

private lemma isOpen_norm_gt (R : ℝ) : IsOpen {s : ℝ | R < |s|} :=
  isOpen_lt continuous_const continuous_abs

private lemma measurableSet_norm_gt (R : ℝ) : MeasurableSet {s : ℝ | R < |s|} :=
  (isOpen_norm_gt R).measurableSet

/-- Restricted-volume characterization of `IsWeaklyAnalyticAtInfty`: `ρ` is weakly analytic at `∞`
if and only if for some `R > 0`, `ρ.restrict {s : ℝ | R < |s|}` is given by
`(volume.restrict {s : ℝ | R < |s|}).withDensity` with a nonnegative real-analytic density on
`{s : ℝ | R < |s|}`. -/
theorem isWeaklyAnalyticAtInfty_iff {ρ : Measure ℝ} :
    ρ.IsWeaklyAnalyticAtInfty ↔ ∃ R > (0 : ℝ), ∃ p : ℝ → ℝ,
      AnalyticOnNhd ℝ p {s : ℝ | R < |s|} ∧ (∀ s : ℝ, R < |s| → 0 ≤ p s) ∧
      ρ.restrict {s : ℝ | R < |s|} =
        (volume.restrict {s : ℝ | R < |s|}).withDensity (fun s ↦ ENNReal.ofReal (p s)) := by
  constructor
  · rintro ⟨R, hR, p, hp, hpnn, hρ⟩
    refine ⟨R, hR, p, hp, hpnn, ?_⟩
    have hres := congrArg (fun m : Measure ℝ ↦ m.restrict {s : ℝ | R < |s|}) hρ
    rwa [Measure.restrict_restrict (measurableSet_norm_gt R), Set.inter_self,
      restrict_withDensity (measurableSet_norm_gt R)] at hres
  · rintro ⟨R, hR, p, hp, hpnn, hρ⟩
    set S : Set ℝ := {s : ℝ | R < |s|}
    refine ⟨R, hR, S.indicator p, analyticOnNhd_indicator (isOpen_norm_gt R) hp,
      fun s hs ↦ by rw [Set.indicator_of_mem hs]; exact hpnn s hs, ?_⟩
    rw [withDensity_ofReal_indicator (measurableSet_norm_gt R), hρ]

/-- The zero measure is weakly analytic at `∞`. -/
@[simp] theorem isWeaklyAnalyticAtInfty_zero : (0 : Measure ℝ).IsWeaklyAnalyticAtInfty :=
  isWeaklyAnalyticAtInfty_iff.mpr
    ⟨1, zero_lt_one, 0, analyticOnNhd_const, fun _ _ ↦ le_rfl, by simp⟩

/-- Lebesgue measure on `ℝ` is weakly analytic at `∞`. -/
@[simp] theorem isWeaklyAnalyticAtInfty_volume : (volume : Measure ℝ).IsWeaklyAnalyticAtInfty :=
  isWeaklyAnalyticAtInfty_iff.mpr
    ⟨1, zero_lt_one, 1, analyticOnNhd_const, fun _ _ ↦ zero_le_one, by simp⟩

/-- A Borel measure `ρ` on `ℝ` is *analytic at `∞`* if its pushforward under inversion
`s ↦ s⁻¹` (after removing any atom at `0`) is real-analytic at `0`. -/
def IsAnalyticAtInfty (ρ : Measure ℝ) : Prop :=
  ((ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv).IsAnalyticAt 0

/-- Definitional characterization of `MeasureTheory.Measure.IsAnalyticAtInfty`. -/
theorem isAnalyticAtInfty_def (ρ : Measure ℝ) :
    ρ.IsAnalyticAtInfty ↔ ((ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv).IsAnalyticAt 0 :=
  Iff.rfl

/-- Projective-chart analyticity at `∞` is equivalent to the existence of `R > 0` and a
nonnegative real-analytic function `q` on `(-R⁻¹, R⁻¹)` such that `ρ` restricted to
`{s : ℝ | R < |s|}` has Lebesgue density `s ↦ q s⁻¹ / s ^ 2`. -/
theorem isAnalyticAtInfty_iff_exists_density {ρ : Measure ℝ} :
    ρ.IsAnalyticAtInfty ↔ ∃ R > (0 : ℝ), ∃ q : ℝ → ℝ,
      AnalyticOnNhd ℝ q (Ioo (-R⁻¹) R⁻¹) ∧ (∀ u ∈ Ioo (-R⁻¹) R⁻¹, 0 ≤ q u) ∧
      ρ.restrict {s : ℝ | R < |s|} =
        (volume.restrict {s : ℝ | R < |s|}).withDensity
          (fun s ↦ ENNReal.ofReal (q s⁻¹ / s ^ 2)) := by
  constructor
  · rintro ⟨a, b, ha0, hb0, q, hq, hqnn, hσ⟩
    set r : ℝ := min (-a) b
    have hr : 0 < r := lt_min (neg_pos.mpr ha0) hb0
    set R : ℝ := r⁻¹
    have hR : 0 < R := inv_pos.mpr hr
    have hRinv : R⁻¹ = r := inv_inv r
    have hrIoo : Ioo (-R⁻¹) R⁻¹ ⊆ Ioo a b := fun u hu ↦ by
      rw [hRinv] at hu
      exact ⟨by linarith [hu.1, min_le_left (-a) b], by linarith [hu.2, min_le_right (-a) b]⟩
    set S : Set ℝ := {s : ℝ | R < |s|}
    have hS_ne0 : ∀ s ∈ S, s ≠ 0 := by
      rintro s hs rfl
      have hlt : R < 0 := by simpa [S] using hs
      linarith
    have hS_inv : ∀ s ∈ S, s⁻¹ ∈ Ioo (-R⁻¹) R⁻¹ := fun s hs ↦ by
      have hRs : R < |s| := hs
      rw [hRinv]
      exact abs_lt.mp (by
        rw [abs_inv, inv_lt_comm₀ (abs_pos.mpr (hS_ne0 s hs)) hr]
        simpa [R] using hRs)
    refine ⟨R, hR, q, hq.mono hrIoo, fun u hu ↦ hqnn u (hrIoo hu), Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.restrict_apply hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
    set B : Set ℝ := A ∩ S
    have hB : MeasurableSet B := hA.inter (measurableSet_norm_gt R)
    have hinv_pre : Inv.inv ⁻¹' (Inv.inv '' B) = B :=
      Set.preimage_image_eq B inv_injective
    have hinvB_meas : MeasurableSet (Inv.inv '' B) := by
      rw [show Inv.inv '' B = Inv.inv ⁻¹' B from by
        ext u
        exact ⟨fun ⟨s, hs, hsu⟩ ↦ by simpa [← hsu] using hs, fun hu ↦ ⟨u⁻¹, hu, inv_inv u⟩⟩]
      exact measurable_inv hB
    have hinvB_sub : Inv.inv '' B ⊆ Ioo a b := by
      rintro u ⟨s, ⟨_, hsS⟩, rfl⟩; exact hrIoo (hS_inv s hsS)
    have hρB : ρ B = ((ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv).restrict (Ioo a b) (Inv.inv '' B) := by
      have hB_sub0 : B ⊆ {(0 : ℝ)}ᶜ := fun s ⟨_, hsS⟩ ↦
        Set.mem_compl_singleton_iff.mpr (hS_ne0 s hsS)
      rw [Measure.restrict_apply hinvB_meas, Set.inter_eq_left.mpr hinvB_sub,
        Measure.map_apply measurable_inv hinvB_meas, hinv_pre,
        Measure.restrict_apply hB, Set.inter_eq_left.mpr hB_sub0]
    rw [hρB, hσ, withDensity_apply _ hinvB_meas,
      lintegral_image_eq_lintegral_abs_deriv_mul hB
        (fun s ⟨_, hsS⟩ ↦ (hasDerivAt_inv (hS_ne0 s hsS)).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ inv_injective h)]
    refine setLIntegral_congr_fun hB fun s _ ↦ ?_
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s)), div_eq_inv_mul]
  · rintro ⟨R, hR, q, hq, hqnn, hρ⟩
    rw [isAnalyticAtInfty_def, isAnalyticAt_iff]
    set U : Set ℝ := Ioo (-R⁻¹) R⁻¹
    have h0U : (0 : ℝ) ∈ U := ⟨neg_lt_zero.mpr (inv_pos.mpr hR), inv_pos.mpr hR⟩
    set S : Set ℝ := {s : ℝ | R < |s|}
    refine ⟨U, isOpen_Ioo, h0U, q, hq, hqnn, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.restrict_apply hE, withDensity_apply _ hE, Measure.restrict_restrict hE,
      Measure.map_apply measurable_inv (hE.inter measurableSet_Ioo),
      Measure.restrict_apply (measurable_inv (hE.inter measurableSet_Ioo))]
    set C : Set ℝ := (E ∩ U) \ {0}
    have hC : MeasurableSet C := (hE.inter measurableSet_Ioo).diff (measurableSet_singleton 0)
    have hpre_eq : Inv.inv ⁻¹' (E ∩ U) ∩ {(0 : ℝ)}ᶜ = Inv.inv '' C := by
      ext s
      simp only [C, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
        Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨hsEU, hs0⟩
        exact ⟨s⁻¹, ⟨hsEU, inv_ne_zero hs0⟩, inv_inv s⟩
      · rintro ⟨u, ⟨huEU, hu0⟩, rfl⟩
        rw [inv_inv]
        exact ⟨huEU, inv_ne_zero hu0⟩
    have hC_sub_S : Inv.inv '' C ⊆ S := by
      rintro _ ⟨u, ⟨⟨_, huU⟩, hu0⟩, rfl⟩
      have hu_abs : |u| < R⁻¹ := abs_lt.mpr huU
      change R < |u⁻¹|
      rw [abs_inv]
      exact (lt_inv_comm₀ hR (abs_pos.mpr hu0)).mpr hu_abs
    have hinvC_meas : MeasurableSet (Inv.inv '' C) := by
      rw [← hpre_eq]
      exact (measurable_inv (hE.inter measurableSet_Ioo)).inter (measurableSet_singleton 0).compl
    have hρC : ρ (Inv.inv '' C) =
        ((volume.restrict S).withDensity (fun s ↦ ENNReal.ofReal (q s⁻¹ / s ^ 2)))
          (Inv.inv '' C) := by
      rw [← hρ, Measure.restrict_apply hinvC_meas, Set.inter_eq_left.mpr hC_sub_S]
    rw [hpre_eq, hρC, withDensity_apply _ hinvC_meas, Measure.restrict_restrict hinvC_meas,
      Set.inter_eq_left.mpr hC_sub_S,
      lintegral_image_eq_lintegral_abs_deriv_mul hC
        (fun u hu ↦ (hasDerivAt_inv hu.2).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ inv_injective h)]
    have hcongr : ∫⁻ u in C,
        ENNReal.ofReal |-(u ^ 2)⁻¹| * ENNReal.ofReal (q u⁻¹⁻¹ / (u⁻¹) ^ 2) =
        ∫⁻ u in C, ENNReal.ofReal (q u) := by
      refine setLIntegral_congr_fun hC fun u hu ↦ ?_
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.2
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u)), inv_inv, inv_pow,
        mul_div_cancel₀ _ (inv_ne_zero hu2)]
    have hdiff0 : ∫⁻ u in C, ENNReal.ofReal (q u) = ∫⁻ u in E ∩ U, ENNReal.ofReal (q u) := by
      have hsplit : E ∩ U = C ∪ ((E ∩ U) ∩ {0}) := (sdiff_union_inter (E ∩ U) {0}).symm
      have hnull0 : volume ((E ∩ U) ∩ {0}) = 0 :=
        measure_mono_null Set.inter_subset_right (measure_singleton 0)
      conv_rhs => rw [hsplit]
      rw [lintegral_union ((hE.inter measurableSet_Ioo).inter (measurableSet_singleton 0))
        (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right),
        setLIntegral_measure_zero _ _ hnull0, add_zero]
    rw [hcongr, hdiff0]

/-- Projective-chart analyticity at `∞` implies weak analyticity at `∞`. -/
theorem IsAnalyticAtInfty.isWeaklyAnalyticAtInfty {ρ : Measure ℝ} (h : ρ.IsAnalyticAtInfty) :
    ρ.IsWeaklyAnalyticAtInfty := by
  obtain ⟨R, hR, q, hq, hqnn, hρ⟩ := isAnalyticAtInfty_iff_exists_density.mp h
  rw [isWeaklyAnalyticAtInfty_iff]
  have hS_ne0 : ∀ s : ℝ, R < |s| → s ≠ 0 := by
    rintro s hs rfl
    have hlt : R < 0 := by simpa using hs
    linarith
  have hS_inv : ∀ s : ℝ, R < |s| → s⁻¹ ∈ Ioo (-R⁻¹) R⁻¹ := fun s hs ↦
    abs_lt.mp (by rw [abs_inv]; exact (inv_lt_inv₀ (abs_pos.mpr (hS_ne0 s hs)) hR).mpr hs)
  refine ⟨R, hR, fun s ↦ q s⁻¹ / s ^ 2, fun s hs ↦ ?_,
    fun s hs ↦ div_nonneg (hqnn s⁻¹ (hS_inv s hs)) (sq_nonneg s), hρ⟩
  exact ((hq s⁻¹ (hS_inv s hs)).comp (analyticAt_inv (hS_ne0 s hs))).div
    (analyticAt_id.pow 2) (pow_ne_zero 2 (hS_ne0 s hs))

/-- Every measure on `ℝ` with bounded topological support is analytic at `∞`. -/
theorem isAnalyticAtInfty_of_isBounded_support {ρ : Measure ℝ} (h : Bornology.IsBounded ρ.support) :
    ρ.IsAnalyticAtInfty := by
  obtain ⟨R, hR⟩ := h.subset_ball (0 : ℝ)
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_max_of_lt_right zero_lt_one
  have hsub : {s : ℝ | R' < |s|} ⊆ (Measure.support ρ)ᶜ := fun s hs hsupp ↦ by
    have hmem := abs_lt.mp (by simpa [Real.dist_eq] using hR hsupp)
    have : |s| ≤ R' := abs_le.mpr ⟨by linarith [le_max_left R 1], by linarith [le_max_left R 1]⟩
    linarith [show R' < |s| from hs]
  have hnull : ρ {s : ℝ | R' < |s|} = 0 := measure_mono_null hsub measure_compl_support
  have hσ_null : ((ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv) (Ioo (-R'⁻¹) R'⁻¹) = 0 := by
    rw [Measure.map_apply measurable_inv measurableSet_Ioo,
      Measure.restrict_apply (measurable_inv measurableSet_Ioo)]
    refine measure_mono_null (fun s ⟨hinv, hne0⟩ ↦ ?_) hnull
    rw [Set.mem_preimage, Set.mem_Ioo, ← abs_lt, abs_inv] at hinv
    exact (inv_lt_inv₀ (abs_pos.mpr hne0) hR').mp hinv
  exact isAnalyticAt_of_notMem_support (Measure.notMem_support_iff_exists.mpr
    ⟨Ioo (-R'⁻¹) R'⁻¹, isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr (inv_pos.mpr hR'), inv_pos.mpr hR'⟩,
      hσ_null⟩)

/-- The zero measure is analytic at `∞`. -/
@[simp] theorem isAnalyticAtInfty_zero : (0 : Measure ℝ).IsAnalyticAtInfty :=
  isAnalyticAtInfty_of_isBounded_support (by simp)

/-- Every Dirac point mass on `ℝ` is analytic at `∞`. -/
@[simp] theorem isAnalyticAtInfty_dirac (s : ℝ) : (Measure.dirac s).IsAnalyticAtInfty :=
  isAnalyticAtInfty_of_isBounded_support ((Bornology.isBounded_singleton (x := s)).subset
    fun _ hx ↦ by_contra fun hxs ↦ Measure.notMem_support_iff_exists.mpr
      ⟨{s}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hxs,
        by rw [Measure.dirac_apply' s (measurableSet_singleton s).compl]; simp⟩ hx)

/-- A countable geometric sum of Dirac masses at the natural numbers is not weakly analytic at
`∞`. -/
theorem not_isWeaklyAnalyticAtInfty_sum_dirac :
    ¬ (Measure.sum fun n : ℕ ↦
      (2⁻¹ ^ (n + 1) : ℝ≥0∞) • Measure.dirac (n : ℝ)).IsWeaklyAnalyticAtInfty := by
  rintro ⟨R, _, p, _, _, hρ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hnS : (n : ℝ) ∈ {s : ℝ | R < |s|} :=
    lt_of_lt_of_le hn (le_abs_self (n : ℝ))
  have hzero :
      ((Measure.sum fun k : ℕ ↦ (2⁻¹ ^ (k + 1) : ℝ≥0∞) • Measure.dirac (k : ℝ)).restrict
        {s : ℝ | R < |s|}) {(n : ℝ)} = 0 := by
    rw [hρ, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]
  rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem hnS] at hzero
  have hle : ((2⁻¹ ^ (n + 1) : ℝ≥0∞) • Measure.dirac (n : ℝ)) {(n : ℝ)} ≤ 0 :=
    hzero ▸ Measure.le_sum (fun k : ℕ ↦ (2⁻¹ ^ (k + 1) : ℝ≥0∞) • Measure.dirac (k : ℝ)) n {(n : ℝ)}
  rw [nonpos_iff_eq_zero, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one] at hle
  exact pow_ne_zero (n + 1) (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hle

/-- Lebesgue measure on `ℝ` is not analytic at `∞` (even though it is weakly analytic at `∞`). -/
theorem not_isAnalyticAtInfty_volume : ¬ (volume : Measure ℝ).IsAnalyticAtInfty := by
  rintro ⟨a, b, ha0, hb0, q, hq, _, hσ⟩
  set r : ℝ := min (-a) b / 2
  have hmin : 0 < min (-a) b := lt_min (neg_pos.mpr ha0) hb0
  have hr : 0 < r := half_pos hmin
  have hr_lt : r < min (-a) b := half_lt_self hmin
  have hsubIcc : Icc (-r) r ⊆ Ioo a b := fun u hu ↦
    ⟨by linarith [hu.1, hr_lt, min_le_left (-a) b],
     by linarith [hu.2, hr_lt, min_le_right (-a) b]⟩
  have hsubIoo : Ioo 0 r ⊆ Ioo a b := fun u hu ↦
    hsubIcc ⟨by linarith [hu.1, hr], hu.2.le⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.continuousOn.mono hsubIcc)
  have hLHS : (((volume : Measure ℝ).restrict {(0 : ℝ)}ᶜ).map Inv.inv).restrict (Ioo a b)
      (Ioo 0 r) = ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsubIoo,
      Measure.map_apply measurable_inv measurableSet_Ioo,
      Measure.restrict_apply (measurable_inv measurableSet_Ioo)]
    have hsub_Ioi : Ioi r⁻¹ ⊆ Inv.inv ⁻¹' Ioo 0 r ∩ {(0 : ℝ)}ᶜ := fun s hs ↦ by
      have hs_pos : 0 < s := lt_trans (inv_pos.mpr hr) hs
      exact ⟨⟨inv_pos.mpr hs_pos, (inv_lt_comm₀ hs_pos hr).mpr hs⟩, hs_pos.ne'⟩
    exact top_unique (Real.volume_Ioi (a := r⁻¹) ▸ measure_mono hsub_Ioi)
  rw [hσ, withDensity_apply _ measurableSet_Ioo] at hLHS
  have hle : ∫⁻ u in Ioo 0 r, ENNReal.ofReal (q u) ≤
      ENNReal.ofReal (max M 0) * volume (Ioo 0 r) := by
    calc ∫⁻ u in Ioo 0 r, ENNReal.ofReal (q u)
        ≤ ∫⁻ _ in Ioo 0 r, ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono measurable_const fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
          have huIcc : u ∈ Icc (-r) r := ⟨by linarith [hu.1, hr], hu.2.le⟩
          exact le_trans (le_trans (le_abs_self _) (by simpa using hM u huIcc)) (le_max_left M 0)
      _ = ENNReal.ofReal (max M 0) * volume (Ioo 0 r) := by simp
  rw [hLHS, Real.volume_Ioo, sub_zero] at hle
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).not_ge hle

/-- A Borel measure `ρ` on `ℝ` is *meromorphic at `s`* if its restriction to some open
interval `(a, b)` containing `s` splits as `ρ {s} • Measure.dirac s` plus a Lebesgue absolutely
continuous measure with a nonnegative real-analytic density on `(a, b)`. -/
def IsMeromorphicAt (ρ : Measure ℝ) (s : ℝ) : Prop :=
  ∃ a b : ℝ, a < s ∧ s < b ∧ ∃ p : ℝ → ℝ,
    AnalyticOnNhd ℝ p (Ioo a b) ∧ (∀ x ∈ Ioo a b, 0 ≤ p x) ∧
    ρ.restrict (Ioo a b) =
      ρ {s} • Measure.dirac s + volume.withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional characterization of `MeasureTheory.Measure.IsMeromorphicAt`. -/
theorem isMeromorphicAt_def (ρ : Measure ℝ) (s : ℝ) :
    ρ.IsMeromorphicAt s ↔ ∃ a b : ℝ, a < s ∧ s < b ∧ ∃ p : ℝ → ℝ,
      AnalyticOnNhd ℝ p (Ioo a b) ∧ (∀ x ∈ Ioo a b, 0 ≤ p x) ∧
      ρ.restrict (Ioo a b) =
        ρ {s} • Measure.dirac s + volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
  Iff.rfl

/-- Every measure real-analytic at `s` is meromorphic at `s`. -/
theorem IsAnalyticAt.isMeromorphicAt {ρ : Measure ℝ} {s : ℝ} (h : ρ.IsAnalyticAt s) :
    ρ.IsMeromorphicAt s := by
  have hs0 : ρ {s} = 0 := h.measure_singleton_eq_zero
  obtain ⟨a, b, has, hsb, p, hp, hpnn, hρ⟩ := h
  exact ⟨a, b, has, hsb, p, hp, hpnn, by simp [hs0, hρ]⟩

/-- The zero measure is meromorphic everywhere on `ℝ`. -/
@[simp] theorem isMeromorphicAt_zero (s : ℝ) : (0 : Measure ℝ).IsMeromorphicAt s :=
  (isAnalyticAt_zero s).isMeromorphicAt

/-- Lebesgue measure is meromorphic everywhere on `ℝ`. -/
@[simp] theorem isMeromorphicAt_volume (s : ℝ) : (volume : Measure ℝ).IsMeromorphicAt s :=
  (isAnalyticAt_volume s).isMeromorphicAt

/-- A Dirac point mass is meromorphic at its atom. -/
@[simp] theorem isMeromorphicAt_dirac (s : ℝ) : (Measure.dirac s).IsMeromorphicAt s := by
  refine ⟨s - 1, s + 1, by linarith, by linarith, 0, analyticOnNhd_const, fun _ _ ↦ le_rfl, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' s (measurableSet_singleton s),
    Measure.dirac_apply' s (hA.inter measurableSet_Ioo), Measure.dirac_apply' s hA,
    withDensity_apply _ hA]
  simp only [Pi.zero_apply, ENNReal.ofReal_zero, lintegral_zero, add_zero]
  by_cases hsA : s ∈ A
  · simp [hsA, show s ∈ A ∩ Ioo (s - 1) (s + 1) from ⟨hsA, by linarith, by linarith⟩]
  · simp [hsA, show s ∉ A ∩ Ioo (s - 1) (s + 1) from fun h ↦ hsA h.1]

/-- `ρ` is meromorphic at `s` if and only if removing the point mass at `s` makes `ρ`
real-analytic at `s`. -/
theorem isMeromorphicAt_iff_restrict_compl_singleton {ρ : Measure ℝ} {s : ℝ} :
    ρ.IsMeromorphicAt s ↔ (ρ.restrict {s}ᶜ).IsAnalyticAt s := by
  constructor
  · rintro ⟨a, b, has, hsb, p, hp, hpnn, hρ⟩
    refine ⟨a, b, has, hsb, p, hp, hpnn, ?_⟩
    rw [Measure.restrict_comm measurableSet_Ioo, hρ, Measure.restrict_add, Measure.restrict_smul]
    have hdir : (Measure.dirac s).restrict {s}ᶜ = 0 := by rw [Measure.restrict_eq_zero]; simp
    have hwd : (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).restrict {s}ᶜ =
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff, show {a : ℝ | a ∉ ({s}ᶜ : Set ℝ)} = {s} from by ext; simp,
        withDensity_apply _ (measurableSet_singleton s), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]
    rw [hdir, smul_zero, zero_add, hwd]
  · rintro ⟨a, b, has, hsb, p, hp, hpnn, hρ⟩
    refine ⟨a, b, has, hsb, p, hp, hpnn, ?_⟩
    conv_lhs => rw [(Measure.restrict_add_restrict_compl (μ := ρ) (measurableSet_singleton s)).symm]
    rw [Measure.restrict_add, hρ, Measure.restrict_comm measurableSet_Ioo,
      Measure.restrict_singleton, Measure.restrict_apply (measurableSet_singleton s),
      Set.singleton_inter_of_mem (⟨has, hsb⟩ : s ∈ Ioo a b)]

/-- If `ρ` is meromorphic at `s`, then `s` is isolated from all other atoms of `ρ`: there is an
open interval `(a, b)` containing `s` on which `ρ {x} = 0` for every `x ≠ s`. -/
theorem IsMeromorphicAt.exists_Ioo_measure_singleton_eq_zero {ρ : Measure ℝ} {s : ℝ}
    (h : ρ.IsMeromorphicAt s) :
    ∃ a b : ℝ, a < s ∧ s < b ∧ ∀ x ∈ Ioo a b, x ≠ s → ρ {x} = 0 := by
  obtain ⟨a, b, has, hsb, p, _, _, hρ⟩ := isMeromorphicAt_iff_restrict_compl_singleton.mp h
  refine ⟨a, b, has, hsb, fun x hx hxs ↦ ?_⟩
  have h1 : ρ {x} = ((ρ.restrict {s}ᶜ).restrict (Ioo a b)) {x} := by
    rw [Measure.restrict_apply (measurableSet_singleton x), Set.singleton_inter_of_mem hx,
      Measure.restrict_apply (measurableSet_singleton x),
      Set.singleton_inter_of_mem (Set.mem_compl_singleton_iff.mpr hxs)]
  rw [h1, hρ, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

/-- Equivalence with the Lebesgue-decomposition formulation of meromorphicity at `s` for finite
measures: `ρ.IsMeromorphicAt s` if and only if on some open interval `I ∋ s`, the singular part of
`ρ.restrict I` is `ρ {s} • Measure.dirac s` and `ρ.rnDeriv volume` agrees `volume`-a.e. on `I`
with a function real-analytic on `I`. -/
theorem isMeromorphicAt_iff_lebesgue_decomposition {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {s : ℝ} :
    ρ.IsMeromorphicAt s ↔ ∃ a b : ℝ, a < s ∧ s < b ∧
      (ρ.restrict (Ioo a b)).singularPart volume = ρ {s} • Measure.dirac s ∧
      ∃ p : ℝ → ℝ, AnalyticOnNhd ℝ p (Ioo a b) ∧
        ∀ᵐ x ∂(volume.restrict (Ioo a b)), (ρ.rnDeriv volume x).toReal = p x := by
  constructor
  · rintro ⟨a, b, has, hsb, p, hp, hpnn, hρ⟩
    let p' : ℝ → ℝ := (Ioo a b).indicator p
    have hp'_meas : Measurable (fun x ↦ ENNReal.ofReal (p' x)) :=
      (measurable_indicator_of_continuousOn isOpen_Ioo hp.continuousOn).ennreal_ofReal
    have hdirac_res : (ρ {s} • Measure.dirac s).restrict (Ioo a b) = ρ {s} • Measure.dirac s := by
      rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem]; simp [has, hsb]
    have hρ' : ρ.restrict (Ioo a b) =
        ρ {s} • Measure.dirac s + volume.withDensity (fun x ↦ ENNReal.ofReal (p' x)) := by
      have hres := congrArg (fun m : Measure ℝ ↦ m.restrict (Ioo a b)) hρ
      rwa [Measure.restrict_restrict measurableSet_Ioo, Set.inter_self, Measure.restrict_add,
        hdirac_res, restrict_withDensity measurableSet_Ioo,
        ← withDensity_ofReal_indicator measurableSet_Ioo p] at hres
    have hmut : (ρ {s} • Measure.dirac s) ⟂ₘ volume :=
      ⟨{s}ᶜ, (measurableSet_singleton s).compl, by simp, by simp⟩
    refine ⟨a, b, has, hsb, (Measure.eq_singularPart hp'_meas hmut hρ').symm, p, hp, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [Measure.eq_rnDeriv hp'_meas hmut hρ',
      Measure.rnDeriv_restrict ρ volume (measurableSet_Ioo (a := a) (b := b))] with x hx1 hx2 hxI
    have hx' : ENNReal.ofReal (p x) = ρ.rnDeriv volume x := by
      simpa [p', Set.indicator_of_mem hxI] using hx1.trans hx2
    rw [← hx', ENNReal.toReal_ofReal (hpnn x hxI)]
  · rintro ⟨a, b, has, hsb, hsing, p, hp, hrn⟩
    have hpnn : ∀ x ∈ Ioo a b, 0 ≤ p x := by
      intro x hx; by_contra! hneg
      have hcont := (hp.continuousOn.continuousWithinAt hx).continuousAt (isOpen_Ioo.mem_nhds hx)
      obtain ⟨U, hUx, hUopen, hU⟩ := eventually_nhds_iff.mp
        ((isOpen_Ioo.eventually_mem hx).and (hcont.eventually_lt continuousAt_const hneg))
      have hpos : 0 < (volume.restrict (Ioo a b)) U := by
        rw [Measure.restrict_apply hUopen.measurableSet,
          Set.inter_eq_left.mpr fun y hy ↦ (hUx y hy).1]
        exact hUopen.measure_pos volume ⟨x, hU⟩
      have hle : (volume.restrict (Ioo a b)) U ≤
          (volume.restrict (Ioo a b)) {y | (ρ.rnDeriv volume y).toReal ≠ p y} :=
        measure_mono fun y hy heq ↦ by
          linarith [(hUx y hy).2, ENNReal.toReal_nonneg (a := ρ.rnDeriv volume y)]
      rw [ae_iff.mp hrn] at hle
      exact hpos.not_ge hle
    refine ⟨a, b, has, hsb, (Ioo a b).indicator p, analyticOnNhd_indicator isOpen_Ioo hp,
      fun x hx ↦ by rw [Set.indicator_of_mem hx]; exact hpnn x hx, ?_⟩
    have hrn_res : (ρ.restrict (Ioo a b)).rnDeriv volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal ((Ioo a b).indicator p x) := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hrn
      filter_upwards [Measure.rnDeriv_restrict ρ volume (measurableSet_Ioo (a := a) (b := b)),
        hrn, Measure.rnDeriv_lt_top ρ volume] with x hx2 hxp hxtop
      by_cases hxI : x ∈ Ioo a b
      · rw [hx2, Set.indicator_of_mem hxI, Set.indicator_of_mem hxI, ← hxp hxI,
          ENNReal.ofReal_toReal hxtop.ne]
      · simp [hx2, Set.indicator_of_notMem hxI]
    calc ρ.restrict (Ioo a b)
        = (ρ.restrict (Ioo a b)).singularPart volume +
            volume.withDensity ((ρ.restrict (Ioo a b)).rnDeriv volume) :=
          (Measure.singularPart_add_rnDeriv (ρ.restrict (Ioo a b)) volume).symm
      _ = ρ {s} • Measure.dirac s +
            volume.withDensity (fun x ↦ ENNReal.ofReal ((Ioo a b).indicator p x)) := by
          rw [hsing, withDensity_congr_ae hrn_res]

/-- A countable geometric sum of Dirac masses accumulating at `s` is not meromorphic at `s`. -/
theorem not_isMeromorphicAt_sum_dirac (s : ℝ) :
    ¬ (Measure.sum fun n : ℕ ↦
      (2⁻¹ ^ (n + 1) : ℝ≥0∞) • Measure.dirac (s + ((n : ℝ) + 1)⁻¹)).IsMeromorphicAt s := by
  intro h
  obtain ⟨a, b, has, hsb, hiso⟩ := h.exists_Ioo_measure_singleton_eq_zero
  obtain ⟨n, hn⟩ := exists_nat_gt (b - s)⁻¹
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn1_pos
  have hinv_lt : ((n : ℝ) + 1)⁻¹ < b - s :=
    (inv_lt_comm₀ (sub_pos.mpr hsb) hn1_pos).mp (lt_trans hn (lt_add_one (n : ℝ)))
  set x : ℝ := s + ((n : ℝ) + 1)⁻¹
  have hxI : x ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hxs : x ≠ s := by linarith
  have hzero := hiso x hxI hxs
  have hle : ((2⁻¹ ^ (n + 1) : ℝ≥0∞) • Measure.dirac (s + ((n : ℝ) + 1)⁻¹)) {x} ≤ 0 :=
    hzero ▸ Measure.le_sum
      (fun k : ℕ ↦ (2⁻¹ ^ (k + 1) : ℝ≥0∞) • Measure.dirac (s + ((k : ℝ) + 1)⁻¹)) n {x}
  rw [nonpos_iff_eq_zero, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, smul_eq_mul, mul_one] at hle
  exact pow_ne_zero (n + 1) (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hle

end MeasureTheory.Measure
