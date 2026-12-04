/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Estimation.Elicitability.Basic
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Measure-Level Elicitability, Identifiability, Mean–Variance Scoring, and Cauchy Mixtures

Reusable measure-theoretic library extending `PaperLib.Statistics.Estimation.Elicitability.Defs`
and `.Basic` from densities to general probability measures:

1. **Measure-level consistency, elicitability, and identifiability** (`PaperLib.Statistics`
   namespace): `PaperLib.Statistics.IsMeasureConsistent`,
   `PaperLib.Statistics.IsMeasureStrictlyConsistent`, `PaperLib.Statistics.IsMeasureElicitable`,
   `PaperLib.Statistics.IsMeasureStrictlyIdentifiable`,
   `PaperLib.Statistics.IsMeasureIdentifiable`, Osband's convex-level-sets principle for convex
   combinations of measures `ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂`, and a
   Radon–Nikodym / `withDensity` bridge to density-level elicitability.
2. **Concrete measure-level benchmarks**:
   `PaperLib.Statistics.meanMeasureSet`,
   `PaperLib.Statistics.linearIdentFun_isMeasureStrictlyIdentifiable_mean`,
   `PaperLib.Statistics.squaredLoss_isMeasureStrictlyConsistent_mean`; Osband's non-elicitability
   of the variance `PaperLib.Statistics.varianceMeasureSet`
   (`PaperLib.Statistics.not_isMeasureElicitable_variance`) witnessed by `gaussianReal 0 1`,
   `gaussianReal 2 1`, and their `1/2`-mixture; and Fissler–Ziegel joint elicitability of
   `(mean, variance)` (`PaperLib.Statistics.meanVarianceMeasureSet`,
   `PaperLib.Statistics.fisslerZiegelMeanVarScore`,
   `PaperLib.Statistics.isMeasureStrictlyConsistent_meanVariance`).
3. **Cauchy tail and convex-mixture non-integrability** (`PaperLib.ProbabilityTheory` namespace):
   `PaperLib.ProbabilityTheory.not_integrable_abs_cauchyMeasure`,
   `PaperLib.ProbabilityTheory.not_integrable_sq_cauchyMeasure`,
   `PaperLib.ProbabilityTheory.not_integrable_id_convexMix_cauchyMeasure`,
   `PaperLib.ProbabilityTheory.not_integrable_sq_sub_convexMix_cauchyMeasure`.

## Main definitions

- `PaperLib.Statistics.IsMeasureConsistent`, `PaperLib.Statistics.IsMeasureStrictlyConsistent`,
  `PaperLib.Statistics.IsMeasureElicitable`, `PaperLib.Statistics.IsMeasureStrictlyIdentifiable`,
  `PaperLib.Statistics.IsMeasureIdentifiable`.
- `PaperLib.Statistics.meanMeasureSet`, `PaperLib.Statistics.varianceMeasureSet`,
  `PaperLib.Statistics.meanVarianceMeasureSet`, `PaperLib.Statistics.fisslerZiegelMeanVarScore`.

## Main results

- `PaperLib.Statistics.IsMeasureStrictlyIdentifiable.levelSet_convex_subset`,
  `PaperLib.Statistics.IsMeasureStrictlyConsistent.levelSet_convex_subset`,
  `PaperLib.Statistics.IsMeasureStrictlyConsistent.inter_eq_of_mix`.
- `PaperLib.Statistics.isStrictlyConsistent_withDensity_iff`,
  `PaperLib.Statistics.isStrictlyIdentifiable_withDensity_iff`.
- `PaperLib.Statistics.linearIdentFun_isMeasureStrictlyIdentifiable_mean`,
  `PaperLib.Statistics.squaredLoss_isMeasureStrictlyConsistent_mean`,
  `PaperLib.Statistics.not_isMeasureElicitable_variance`,
  `PaperLib.Statistics.isMeasureStrictlyConsistent_meanVariance`.
- `PaperLib.ProbabilityTheory.not_integrable_abs_cauchyMeasure`,
  `PaperLib.ProbabilityTheory.not_integrable_sq_cauchyMeasure`,
  `PaperLib.ProbabilityTheory.not_integrable_id_convexMix_cauchyMeasure`,
  `PaperLib.ProbabilityTheory.not_integrable_sq_sub_convexMix_cauchyMeasure`.

## References

- T. Fissler and J. F. Ziegel, *Higher order elicitability and Osband's principle*,
  Ann. Statist. 44 (2016), no. 4, 1680–1707, doi:10.1214/16-aos1439.
- T. Gneiting, *Making and Evaluating Point Forecasts*, J. Amer. Statist. Assoc. 106 (2011),
  746–762, doi:10.1198/jasa.2011.r10138.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace PaperLib.Statistics

/-! ### Measure-level consistency, elicitability, and identifiability -/

section MeasureDefs

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {ℱ ℱ' : Set (Measure α)} {T T' : Measure α → Set β} {s v : β × α → ℝ}

/-- A jointly measurable scoring function `s : β × α → ℝ` is **`ℱ`-consistent** at the measure
level for a set-valued functional `T : Measure α → Set β` if `y ↦ s (x, y)` is `P`-integrable for
all `P ∈ ℱ` and `x : β`, and every `t ∈ T P` minimizes the expected score
`∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P`. -/
def IsMeasureConsistent (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
      ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P

theorem isMeasureConsistent_def (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (s : β × α → ℝ) :
    IsMeasureConsistent ℱ T s ↔
      Measurable s ∧
        ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
          ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P :=
  Iff.rfl

@[grind =]
theorem isMeasureConsistent_iff :
    IsMeasureConsistent ℱ T s ↔
      Measurable s ∧
        ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
          ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P :=
  Iff.rfl

/-- A jointly measurable scoring function `s : β × α → ℝ` is **strictly `ℱ`-consistent** at the
measure level for `T : Measure α → Set β` if it is `ℱ`-consistent and equality of expected scores
forces `x ∈ T P`. -/
def IsMeasureStrictlyConsistent (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
      ∀ t ∈ T P,
        ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P ∧
          (∫ y, s (x, y) ∂P = ∫ y, s (t, y) ∂P → x ∈ T P)

theorem isMeasureStrictlyConsistent_def (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (s : β × α → ℝ) :
    IsMeasureStrictlyConsistent ℱ T s ↔
      Measurable s ∧
        ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
          ∀ t ∈ T P,
            ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P ∧
              (∫ y, s (x, y) ∂P = ∫ y, s (t, y) ∂P → x ∈ T P) :=
  Iff.rfl

@[grind =]
theorem isMeasureStrictlyConsistent_iff :
    IsMeasureStrictlyConsistent ℱ T s ↔
      Measurable s ∧
        ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
          ∀ t ∈ T P,
            ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P ∧
              (∫ y, s (x, y) ∂P = ∫ y, s (t, y) ∂P → x ∈ T P) :=
  Iff.rfl

theorem IsMeasureStrictlyConsistent.measurable (hs : IsMeasureStrictlyConsistent ℱ T s) :
    Measurable s :=
  hs.1

theorem IsMeasureStrictlyConsistent.isMeasureConsistent
    (hs : IsMeasureStrictlyConsistent ℱ T s) : IsMeasureConsistent ℱ T s :=
  ⟨hs.1, fun P hP x ↦ ⟨(hs.2 P hP x).1, fun t ht ↦ ((hs.2 P hP x).2 t ht).1⟩⟩

theorem IsMeasureStrictlyConsistent.integrable (hs : IsMeasureStrictlyConsistent ℱ T s)
    {P : Measure α} (hP : P ∈ ℱ) (x : β) : Integrable (fun y ↦ s (x, y)) P :=
  (hs.2 P hP x).1

theorem IsMeasureStrictlyConsistent.expectedScore_le (hs : IsMeasureStrictlyConsistent ℱ T s)
    {P : Measure α} (hP : P ∈ ℱ) {t : β} (ht : t ∈ T P) (x : β) :
    ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P :=
  ((hs.2 P hP x).2 t ht).1

theorem IsMeasureStrictlyConsistent.expectedScore_lt (hs : IsMeasureStrictlyConsistent ℱ T s)
    {P : Measure α} (hP : P ∈ ℱ) {t x : β} (ht : t ∈ T P) (hx : x ∉ T P) :
    ∫ y, s (t, y) ∂P < ∫ y, s (x, y) ∂P := by
  refine lt_of_le_of_ne (hs.expectedScore_le hP ht x) fun h_eq ↦ ?_
  exact hx (((hs.2 P hP x).2 t ht).2 h_eq.symm)

theorem IsMeasureStrictlyConsistent.mono (hs : IsMeasureStrictlyConsistent ℱ' T s)
    (hsub : ℱ ⊆ ℱ') : IsMeasureStrictlyConsistent ℱ T s :=
  ⟨hs.1, fun P hP ↦ hs.2 P (hsub hP)⟩

theorem IsMeasureStrictlyConsistent.congr_functional (hs : IsMeasureStrictlyConsistent ℱ T s)
    (hT : ∀ P ∈ ℱ, T P = T' P) : IsMeasureStrictlyConsistent ℱ T' s := by
  refine ⟨hs.1, fun P hP x ↦ ⟨hs.integrable hP x, fun t ht ↦ ?_⟩⟩
  have htP : t ∈ T P := (hT P hP).symm ▸ ht
  have h := (hs.2 P hP x).2 t htP
  exact ⟨h.1, fun h_eq ↦ (hT P hP) ▸ h.2 h_eq⟩

/-- A functional `T : Measure α → Set β` is **elicitable** relative to a measure family `ℱ`
if it admits a strictly `ℱ`-consistent scoring function. -/
def IsMeasureElicitable (ℱ : Set (Measure α)) (T : Measure α → Set β) : Prop :=
  ∃ s : β × α → ℝ, IsMeasureStrictlyConsistent ℱ T s

theorem isMeasureElicitable_def (ℱ : Set (Measure α)) (T : Measure α → Set β) :
    IsMeasureElicitable ℱ T ↔ ∃ s : β × α → ℝ, IsMeasureStrictlyConsistent ℱ T s :=
  Iff.rfl

@[grind =]
theorem isMeasureElicitable_iff :
    IsMeasureElicitable ℱ T ↔ ∃ s : β × α → ℝ, IsMeasureStrictlyConsistent ℱ T s :=
  Iff.rfl

theorem IsMeasureElicitable.anti (hT : IsMeasureElicitable ℱ' T) (hsub : ℱ ⊆ ℱ') :
    IsMeasureElicitable ℱ T :=
  let ⟨s, hs⟩ := hT
  ⟨s, hs.mono hsub⟩

theorem not_isMeasureElicitable_of_subset (hsub : ℱ ⊆ ℱ')
    (hnot : ¬ IsMeasureElicitable ℱ T) : ¬ IsMeasureElicitable ℱ' T :=
  fun h ↦ hnot (h.anti hsub)

theorem IsMeasureElicitable.congr_functional (h : IsMeasureElicitable ℱ T)
    (hT : ∀ P ∈ ℱ, T P = T' P) : IsMeasureElicitable ℱ T' :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.congr_functional hT⟩

/-- A jointly measurable function `v : β × α → ℝ` is a **strict `ℱ`-identification function**
at the measure level for `T : Measure α → Set β` if `y ↦ v (x, y)` is `P`-integrable for all
`P ∈ ℱ` and `x : β`, and `∫ y, v (x, y) ∂P = 0 ↔ x ∈ T P`. -/
def IsMeasureStrictlyIdentifiable (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (v : β × α → ℝ) : Prop :=
  Measurable v ∧
    ∀ P ∈ ℱ, ∀ x : β,
      Integrable (fun y ↦ v (x, y)) P ∧ (∫ y, v (x, y) ∂P = 0 ↔ x ∈ T P)

theorem isMeasureStrictlyIdentifiable_def (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (v : β × α → ℝ) :
    IsMeasureStrictlyIdentifiable ℱ T v ↔
      Measurable v ∧
        ∀ P ∈ ℱ, ∀ x : β,
          Integrable (fun y ↦ v (x, y)) P ∧ (∫ y, v (x, y) ∂P = 0 ↔ x ∈ T P) :=
  Iff.rfl

@[grind =]
theorem isMeasureStrictlyIdentifiable_iff :
    IsMeasureStrictlyIdentifiable ℱ T v ↔
      Measurable v ∧
        ∀ P ∈ ℱ, ∀ x : β,
          Integrable (fun y ↦ v (x, y)) P ∧ (∫ y, v (x, y) ∂P = 0 ↔ x ∈ T P) :=
  Iff.rfl

theorem IsMeasureStrictlyIdentifiable.measurable (hv : IsMeasureStrictlyIdentifiable ℱ T v) :
    Measurable v :=
  hv.1

theorem IsMeasureStrictlyIdentifiable.integrable (hv : IsMeasureStrictlyIdentifiable ℱ T v)
    {P : Measure α} (hP : P ∈ ℱ) (x : β) : Integrable (fun y ↦ v (x, y)) P :=
  (hv.2 P hP x).1

theorem IsMeasureStrictlyIdentifiable.integral_eq_zero_iff
    (hv : IsMeasureStrictlyIdentifiable ℱ T v) {P : Measure α} (hP : P ∈ ℱ) (x : β) :
    ∫ y, v (x, y) ∂P = 0 ↔ x ∈ T P :=
  (hv.2 P hP x).2

theorem IsMeasureStrictlyIdentifiable.mono (hv : IsMeasureStrictlyIdentifiable ℱ' T v)
    (hsub : ℱ ⊆ ℱ') : IsMeasureStrictlyIdentifiable ℱ T v :=
  ⟨hv.1, fun P hP ↦ hv.2 P (hsub hP)⟩

theorem IsMeasureStrictlyIdentifiable.congr_functional
    (hv : IsMeasureStrictlyIdentifiable ℱ T v) (hT : ∀ P ∈ ℱ, T P = T' P) :
    IsMeasureStrictlyIdentifiable ℱ T' v :=
  ⟨hv.1, fun P hP x ↦
    ⟨hv.integrable hP x, (hv.integral_eq_zero_iff hP x).trans (by rw [hT P hP])⟩⟩

/-- A functional `T : Measure α → Set β` is **identifiable** relative to a measure family `ℱ`
if it admits a strict `ℱ`-identification function. -/
def IsMeasureIdentifiable (ℱ : Set (Measure α)) (T : Measure α → Set β) : Prop :=
  ∃ v : β × α → ℝ, IsMeasureStrictlyIdentifiable ℱ T v

theorem isMeasureIdentifiable_def (ℱ : Set (Measure α)) (T : Measure α → Set β) :
    IsMeasureIdentifiable ℱ T ↔ ∃ v : β × α → ℝ, IsMeasureStrictlyIdentifiable ℱ T v :=
  Iff.rfl

@[grind =]
theorem isMeasureIdentifiable_iff :
    IsMeasureIdentifiable ℱ T ↔ ∃ v : β × α → ℝ, IsMeasureStrictlyIdentifiable ℱ T v :=
  Iff.rfl

theorem IsMeasureIdentifiable.anti (hT : IsMeasureIdentifiable ℱ' T) (hsub : ℱ ⊆ ℱ') :
    IsMeasureIdentifiable ℱ T :=
  let ⟨v, hv⟩ := hT
  ⟨v, hv.mono hsub⟩

theorem not_isMeasureIdentifiable_of_subset (hsub : ℱ ⊆ ℱ')
    (hnot : ¬ IsMeasureIdentifiable ℱ T) : ¬ IsMeasureIdentifiable ℱ' T :=
  fun h ↦ hnot (h.anti hsub)

theorem IsMeasureIdentifiable.congr_functional (h : IsMeasureIdentifiable ℱ T)
    (hT : ∀ P ∈ ℱ, T P = T' P) : IsMeasureIdentifiable ℱ T' :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.congr_functional hT⟩

private lemma integral_convexMix_measure {g : α → ℝ} {P₁ P₂ : Measure α} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h₁ : Integrable g P₁) (h₂ : Integrable g P₂) :
    ∫ y, g y ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) =
      c * ∫ y, g y ∂P₁ + (1 - c) * ∫ y, g y ∂P₂ := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal h1c]

/-- **Osband's convex-level-sets property (measure-level identifiability)**: for `0 ≤ c ≤ 1`,
if `v` strictly identifies `T` on `ℱ` and `P₁, P₂` and `c • P₁ + (1 - c) • P₂` belong to `ℱ`,
then `T P₁ ∩ T P₂ ⊆ T (c • P₁ + (1 - c) • P₂)`. -/
theorem IsMeasureStrictlyIdentifiable.levelSet_convex_subset
    (hv : IsMeasureStrictlyIdentifiable ℱ T v) {P₁ P₂ : Measure α} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hP₁ : P₁ ∈ ℱ) (hP₂ : P₂ ∈ ℱ)
    (hmix : ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ ℱ) :
    T P₁ ∩ T P₂ ⊆ T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) := by
  intro t ⟨ht₁, ht₂⟩
  rw [← hv.integral_eq_zero_iff hmix t,
    integral_convexMix_measure hc0 hc1 (hv.integrable hP₁ t) (hv.integrable hP₂ t),
    (hv.integral_eq_zero_iff hP₁ t).2 ht₁, (hv.integral_eq_zero_iff hP₂ t).2 ht₂]
  ring

/-- **Osband's convex-level-sets property (measure-level elicitability)**: for `0 ≤ c ≤ 1`, if
`s` is strictly `ℱ`-consistent for `T`, `P₁, P₂` and `P_mix := c • P₁ + (1 - c) • P₂` lie in
`ℱ`, and `T P_mix` is nonempty, then `T P₁ ∩ T P₂ ⊆ T P_mix`. -/
theorem IsMeasureStrictlyConsistent.levelSet_convex_subset
    (hs : IsMeasureStrictlyConsistent ℱ T s) {P₁ P₂ : Measure α} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hP₁ : P₁ ∈ ℱ) (hP₂ : P₂ ∈ ℱ)
    (hmix : ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ ℱ)
    (hmix_ne : (T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂)).Nonempty) :
    T P₁ ∩ T P₂ ⊆ T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) := by
  intro t ⟨ht₁, ht₂⟩
  obtain ⟨u, hu⟩ := hmix_ne
  have hle :
      ∫ y, s (t, y) ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) ≤
        ∫ y, s (u, y) ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) := by
    rw [integral_convexMix_measure hc0 hc1 (hs.integrable hP₁ t) (hs.integrable hP₂ t),
      integral_convexMix_measure hc0 hc1 (hs.integrable hP₁ u) (hs.integrable hP₂ u)]
    refine add_le_add (mul_le_mul_of_nonneg_left (hs.expectedScore_le hP₁ ht₁ u) hc0)
      (mul_le_mul_of_nonneg_left (hs.expectedScore_le hP₂ ht₂ u) (sub_nonneg.mpr hc1))
  have hge :
      ∫ y, s (u, y) ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) ≤
        ∫ y, s (t, y) ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) :=
    hs.expectedScore_le hmix hu t
  exact ((hs.2 _ hmix t).2 u hu).2 (le_antisymm hle hge)

/-- **Osband's exact intersection identity (measure level)**: for `0 < c < 1`, if
`T P₁ ∩ T P₂` and `T (c • P₁ + (1 - c) • P₂)` are nonempty, then
`T (c • P₁ + (1 - c) • P₂) = T P₁ ∩ T P₂`. -/
theorem IsMeasureStrictlyConsistent.inter_eq_of_mix
    (hs : IsMeasureStrictlyConsistent ℱ T s) {P₁ P₂ : Measure α} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hP₁ : P₁ ∈ ℱ) (hP₂ : P₂ ∈ ℱ)
    (hmix : ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ ℱ)
    (hinter_ne : (T P₁ ∩ T P₂).Nonempty)
    (hmix_ne : (T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂)).Nonempty) :
    T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) = T P₁ ∩ T P₂ := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (hs.levelSet_convex_subset hc0.le hc1.le hP₁ hP₂ hmix hmix_ne)
  obtain ⟨t, ht₁, ht₂⟩ := hinter_ne
  have h1 : ∫ y, s (t, y) ∂P₁ ≤ ∫ y, s (u, y) ∂P₁ := hs.expectedScore_le hP₁ ht₁ u
  have h2 : ∫ y, s (t, y) ∂P₂ ≤ ∫ y, s (u, y) ∂P₂ := hs.expectedScore_le hP₂ ht₂ u
  have hmix_le :
      ∫ y, s (u, y) ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) ≤
        ∫ y, s (t, y) ∂(ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) :=
    hs.expectedScore_le hmix hu t
  rw [integral_convexMix_measure hc0.le hc1.le (hs.integrable hP₁ u) (hs.integrable hP₂ u),
    integral_convexMix_measure hc0.le hc1.le (hs.integrable hP₁ t) (hs.integrable hP₂ t)]
      at hmix_le
  have h1_eq : ∫ y, s (u, y) ∂P₁ = ∫ y, s (t, y) ∂P₁ := by
    have hdiff : 0 ≤ (1 - c) * ∫ y, s (u, y) ∂P₂ - (1 - c) * ∫ y, s (t, y) ∂P₂ := by
      rw [← mul_sub]
      exact mul_nonneg (sub_pos.mpr hc1).le (sub_nonneg.mpr h2)
    have hmul : c * ∫ y, s (u, y) ∂P₁ ≤ c * ∫ y, s (t, y) ∂P₁ := by linarith
    exact le_antisymm (le_of_mul_le_mul_left hmul hc0) h1
  have h2_eq : ∫ y, s (u, y) ∂P₂ = ∫ y, s (t, y) ∂P₂ := by
    have hc_eq : c * ∫ y, s (u, y) ∂P₁ = c * ∫ y, s (t, y) ∂P₁ := by rw [h1_eq]
    have hmul : (1 - c) * ∫ y, s (u, y) ∂P₂ ≤ (1 - c) * ∫ y, s (t, y) ∂P₂ := by linarith
    exact le_antisymm (le_of_mul_le_mul_left hmul (sub_pos.mpr hc1)) h2
  exact ⟨((hs.2 P₁ hP₁ u).2 t ht₁).2 h1_eq, ((hs.2 P₂ hP₂ u).2 t ht₂).2 h2_eq⟩

/-! ### Bridge between density-level and measure-level elicitability -/

/-- Exact bridge between density-level strict consistency with respect to `μ` and measure-level
strict consistency on the pushed-forward family `{μ.withDensity (ENNReal.ofReal ∘ f) | f ∈ F'}`
when every density in `F'` is `μ`-a.e. measurable and `μ`-a.e. nonnegative. -/
theorem isStrictlyConsistent_withDensity_iff {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tf : (α → ℝ) → Set β} {Tm : Measure α → Set β}
    (hcompat : ∀ f ∈ F', Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Tf f)
    {s : β × α → ℝ} :
    IsMeasureStrictlyConsistent
        {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} Tm s ↔
      IsStrictlyConsistent μ F' Tf s := by
  have hint_eq : ∀ f ∈ F', ∀ x : β,
      Integrable (fun y ↦ s (x, y)) (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) ↔
        Integrable (fun y ↦ s (x, y) * f y) μ := fun f hf x ↦ by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff (hF'_meas f hf) (hF'_nn f hf)]
    simp only [smul_eq_mul, mul_comm]
  have hval_eq : ∀ f ∈ F', ∀ x : β,
      ∫ y, s (x, y) ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) =
        ∫ y, s (x, y) * f y ∂μ := fun f hf x ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal (hF'_meas f hf) (hF'_nn f hf)]
    simp only [smul_eq_mul, mul_comm]
  constructor
  · intro hm
    refine isStrictlyConsistent_iff.2 ⟨hm.measurable, fun f hf x ↦ ?_⟩
    have hP : μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∈
        {P | ∃ g ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (g y))} := ⟨f, hf, rfl⟩
    refine ⟨(hint_eq f hf x).mp (hm.integrable hP x), fun t ht ↦ ?_⟩
    have htm : t ∈ Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := (hcompat f hf).symm ▸ ht
    have hle := hm.expectedScore_le hP htm x
    rw [hval_eq f hf t, hval_eq f hf x] at hle
    refine ⟨hle, fun heq ↦ ?_⟩
    by_contra hx
    have hxm : x ∉ Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := (hcompat f hf).symm ▸ hx
    have hlt := hm.expectedScore_lt hP htm hxm
    rw [hval_eq f hf t, hval_eq f hf x] at hlt
    exact hlt.ne heq.symm
  · intro hd
    refine isMeasureStrictlyConsistent_iff.2 ⟨hd.measurable, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ x
    refine ⟨(hint_eq f hf x).mpr (hd.integrable hf x), fun t htm ↦ ?_⟩
    have htf : t ∈ Tf f := (hcompat f hf) ▸ htm
    have hle := hd.expectedScore_le hf htf x
    rw [← hval_eq f hf t, ← hval_eq f hf x] at hle
    refine ⟨hle, fun heq ↦ ?_⟩
    by_contra hx
    have hxf : x ∉ Tf f := (hcompat f hf) ▸ hx
    have hlt := hd.expectedScore_lt hf htf hxf
    rw [← hval_eq f hf t, ← hval_eq f hf x] at hlt
    exact hlt.ne heq.symm

/-- Exact bridge between density-level strict identifiability with respect to `μ` and measure-level
strict identifiability on `{μ.withDensity (ENNReal.ofReal ∘ f) | f ∈ F'}`. -/
theorem isStrictlyIdentifiable_withDensity_iff {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tf : (α → ℝ) → Set β} {Tm : Measure α → Set β}
    (hcompat : ∀ f ∈ F', Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Tf f)
    {v : β × α → ℝ} :
    IsMeasureStrictlyIdentifiable
        {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} Tm v ↔
      IsStrictlyIdentifiable μ F' Tf v := by
  have hint_eq : ∀ f ∈ F', ∀ x : β,
      Integrable (fun y ↦ v (x, y)) (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) ↔
        Integrable (fun y ↦ v (x, y) * f y) μ := fun f hf x ↦ by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff (hF'_meas f hf) (hF'_nn f hf)]
    simp only [smul_eq_mul, mul_comm]
  have hval_eq : ∀ f ∈ F', ∀ x : β,
      ∫ y, v (x, y) ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) =
        ∫ y, v (x, y) * f y ∂μ := fun f hf x ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal (hF'_meas f hf) (hF'_nn f hf)]
    simp only [smul_eq_mul, mul_comm]
  constructor
  · intro hm
    refine isStrictlyIdentifiable_iff.2 ⟨hm.measurable, fun f hf x ↦ ?_⟩
    have hP : μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∈
        {P | ∃ g ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (g y))} := ⟨f, hf, rfl⟩
    refine ⟨(hint_eq f hf x).mp (hm.integrable hP x), ?_⟩
    rw [← hval_eq f hf x, hm.integral_eq_zero_iff hP x, hcompat f hf]
  · intro hd
    refine isMeasureStrictlyIdentifiable_iff.2 ⟨hd.measurable, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ x
    refine ⟨(hint_eq f hf x).mpr (hd.integrable hf x), ?_⟩
    rw [hval_eq f hf x, hd.integral_eq_zero_iff hf x, hcompat f hf]

end MeasureDefs

/-! ### Measure-level benchmarks: mean, variance non-elicitability, and (mean, variance) -/

section MeasureBenchmarks

/-- The measure-level **mean functional** `P ↦ {∫ y, y ∂P}` on real measures. -/
@[expose] noncomputable def meanMeasureSet (P : Measure ℝ) : Set ℝ :=
  {∫ y, y ∂P}

theorem meanMeasureSet_def (P : Measure ℝ) : meanMeasureSet P = {∫ y, y ∂P} := rfl

@[simp, grind =]
theorem mem_meanMeasureSet_iff {P : Measure ℝ} {x : ℝ} :
    x ∈ meanMeasureSet P ↔ x = ∫ y, y ∂P :=
  Iff.rfl

/-- The linear moment function `v (x, y) := x - y` strictly identifies `meanMeasureSet` on all
probability measures on `ℝ` with finite first moment. -/
theorem linearIdentFun_isMeasureStrictlyIdentifiable_mean :
    let ℱ₁ : Set (Measure ℝ) := {P | IsProbabilityMeasure P ∧ Integrable id P}
    IsMeasureStrictlyIdentifiable ℱ₁ meanMeasureSet (fun p ↦ p.1 - p.2) := by
  intro ℱ₁
  refine isMeasureStrictlyIdentifiable_iff.2 ⟨measurable_fst.sub measurable_snd, fun P hP x ↦ ?_⟩
  rcases hP with ⟨hP_prob, hP_m1⟩
  have : IsProbabilityMeasure P := hP_prob
  have hint : Integrable (fun y : ℝ ↦ x - y) P := (integrable_const x).sub hP_m1
  refine ⟨hint, ?_⟩
  dsimp only
  rw [integral_sub (integrable_const x) (show Integrable (fun y : ℝ ↦ y) P from hP_m1),
    integral_const, probReal_univ, one_smul, sub_eq_zero, mem_meanMeasureSet_iff]

/-- The squared loss `s (x, y) := (x - y) ^ 2` is strictly consistent for `meanMeasureSet` on all
probability measures on `ℝ` with finite second moment. -/
theorem squaredLoss_isMeasureStrictlyConsistent_mean :
    let ℱ₂ : Set (Measure ℝ) :=
      {P | IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P}
    IsMeasureStrictlyConsistent ℱ₂ meanMeasureSet (fun p ↦ (p.1 - p.2) ^ 2) := by
  intro ℱ₂
  refine isMeasureStrictlyConsistent_iff.2
    ⟨(measurable_fst.sub measurable_snd).pow_const 2, fun P hP x ↦ ?_⟩
  rcases hP with ⟨hP_prob, hP_m2⟩
  have : IsProbabilityMeasure P := hP_prob
  have hP_m1 : Integrable (fun y : ℝ ↦ y) P := by
    have hdom : Integrable (fun y : ℝ ↦ 1 + y ^ 2) P := (integrable_const 1).add hP_m2
    refine hdom.mono' measurable_id'.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases le_total |y| 1 with h | h
    · linarith [sq_nonneg y]
    · have hsq : |y| ≤ |y| ^ 2 := le_self_pow₀ h (by norm_num)
      rw [sq_abs] at hsq
      linarith
  have hint : ∀ z : ℝ, Integrable (fun y : ℝ ↦ (z - y) ^ 2) P := fun z ↦ by
    have hfun : (fun y : ℝ ↦ (z - y) ^ 2) = fun y ↦ (z ^ 2 - 2 * z * y) + y ^ 2 := by
      ext y; ring
    rw [hfun]
    exact ((integrable_const (z ^ 2)).sub (hP_m1.const_mul (2 * z))).add hP_m2
  refine ⟨hint x, fun t ht ↦ ?_⟩
  rw [mem_meanMeasureSet_iff] at ht
  have hdiff : ∫ y, (x - y) ^ 2 ∂P - ∫ y, (t - y) ^ 2 ∂P = (x - t) ^ 2 := by
    rw [← integral_sub (hint x) (hint t)]
    have hsub : (fun y : ℝ ↦ (x - y) ^ 2 - (t - y) ^ 2) =
        fun y ↦ (x - t) ^ 2 + 2 * (x - t) * (t - y) := by
      ext y; ring
    have hint1 : Integrable (fun _ : ℝ ↦ (x - t) ^ 2) P := integrable_const _
    have hint2 : Integrable (fun y : ℝ ↦ 2 * (x - t) * (t - y)) P :=
      ((integrable_const t).sub hP_m1).const_mul _
    rw [hsub, integral_add hint1 hint2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub (integrable_const t) hP_m1, integral_const, probReal_univ,
      one_smul, ← ht, sub_self, mul_zero, add_zero]
  exact ⟨by linarith [sq_nonneg (x - t)], fun heq ↦ by
    have hsq0 : (x - t) ^ 2 = 0 := by linarith
    have hxt : x = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [hxt]
    exact ht⟩

/-- The measure-level **variance functional** `P ↦ {variance id P}` on real measures. -/
@[expose] noncomputable def varianceMeasureSet (P : Measure ℝ) : Set ℝ :=
  {variance id P}

theorem varianceMeasureSet_def (P : Measure ℝ) :
    varianceMeasureSet P = {variance id P} := rfl

@[simp, grind =]
theorem mem_varianceMeasureSet_iff {P : Measure ℝ} {x : ℝ} :
    x ∈ varianceMeasureSet P ↔ x = variance id P :=
  Iff.rfl

private lemma variance_id_half_mix_gaussian :
    variance id
        (ENNReal.ofReal (1 / 2) • gaussianReal 0 1 +
          ENNReal.ofReal (1 - 1 / 2) • gaussianReal 2 1) = 2 := by
  let P₁ : Measure ℝ := gaussianReal 0 1
  let P₂ : Measure ℝ := gaussianReal 2 1
  let Pmix : Measure ℝ := ENNReal.ofReal (1 / 2) • P₁ + ENNReal.ofReal (1 - 1 / 2) • P₂
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hm1 : Integrable id P₁ := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hm2 : Integrable id P₂ := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hs1 : Integrable (fun x : ℝ ↦ x ^ 2) P₁ := (memLp_id_gaussianReal 2).integrable_sq
  have hs2 : Integrable (fun x : ℝ ↦ x ^ 2) P₂ := (memLp_id_gaussianReal 2).integrable_sq
  have : IsProbabilityMeasure Pmix :=
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.ofReal_add hc0 (by norm_num)]; norm_num) P₁ P₂
  have hmem2 : MemLp id 2 Pmix := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) Pmix :=
      (hs1.smul_measure ENNReal.ofReal_ne_top).add_measure (hs2.smul_measure ENNReal.ofReal_ne_top)
    simpa [Real.norm_eq_abs, sq_abs] using hsq_int
  have hmean : ∫ x, x ∂Pmix = 1 := by
    change ∫ y, id y ∂(ENNReal.ofReal (1 / 2) • P₁ + ENNReal.ofReal (1 - 1 / 2) • P₂) = 1
    rw [integral_convexMix_measure hc0 hc1 hm1 hm2]
    simp only [id_eq, P₁, P₂, integral_id_gaussianReal]
    norm_num
  have hsq : ∫ x, x ^ 2 ∂Pmix = 3 := by
    change ∫ y, y ^ 2 ∂(ENNReal.ofReal (1 / 2) • P₁ + ENNReal.ofReal (1 - 1 / 2) • P₂) = 3
    rw [integral_convexMix_measure hc0 hc1 hs1 hs2]
    simp only [P₁, P₂, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  change variance id Pmix = 2
  rw [variance_eq_sub hmem2]
  simp only [id_eq, Pi.pow_apply, hmean, hsq]
  norm_num

/-- **Osband's non-elicitability of the variance**: `varianceMeasureSet` is not elicitable relative
to any family of real measures containing `N(0, 1)`, `N(2, 1)`, and their symmetric `1/2`-mixture
(and hence relative to the class of all probability measures with finite variance or all moments).
-/
theorem not_isMeasureElicitable_variance {ℱ : Set (Measure ℝ)}
    (h0 : gaussianReal 0 1 ∈ ℱ) (h2 : gaussianReal 2 1 ∈ ℱ)
    (hmix : ENNReal.ofReal (1 / 2) • gaussianReal 0 1 +
      ENNReal.ofReal (1 - 1 / 2) • gaussianReal 2 1 ∈ ℱ) :
    ¬ IsMeasureElicitable ℱ varianceMeasureSet := by
  rintro ⟨s, hs⟩
  have hv0 : (1 : ℝ) ∈ varianceMeasureSet (gaussianReal 0 1) := by
    simp [mem_varianceMeasureSet_iff, variance_id_gaussianReal]
  have hv2 : (1 : ℝ) ∈ varianceMeasureSet (gaussianReal 2 1) := by
    simp [mem_varianceMeasureSet_iff, variance_id_gaussianReal]
  have hvmix : (2 : ℝ) ∈ varianceMeasureSet
      (ENNReal.ofReal (1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 - 1 / 2) • gaussianReal 2 1) := by
    rw [mem_varianceMeasureSet_iff, variance_id_half_mix_gaussian]
  have hsub := hs.levelSet_convex_subset (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) h0 h2 hmix ⟨2, hvmix⟩
  have h1_mem : (1 : ℝ) ∈ varianceMeasureSet
      (ENNReal.ofReal (1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 - 1 / 2) • gaussianReal 2 1) := hsub ⟨hv0, hv2⟩
  rw [mem_varianceMeasureSet_iff, variance_id_half_mix_gaussian] at h1_mem
  norm_num at h1_mem

/-- The joint **(mean, variance) functional** `P ↦ {(∫ y, y ∂P, variance id P)}` on `ℝ`. -/
@[expose] noncomputable def meanVarianceMeasureSet (P : Measure ℝ) : Set (ℝ × ℝ) :=
  {(∫ y, y ∂P, variance id P)}

theorem meanVarianceMeasureSet_def (P : Measure ℝ) :
    meanVarianceMeasureSet P = {(∫ y, y ∂P, variance id P)} := rfl

@[simp, grind =]
theorem mem_meanVarianceMeasureSet_iff {P : Measure ℝ} {p : ℝ × ℝ} :
    p ∈ meanVarianceMeasureSet P ↔ p = (∫ y, y ∂P, variance id P) :=
  Iff.rfl

/-- Concrete strictly consistent **Fissler–Ziegel scoring function** for `(mean, variance)` using
the strictly convex generator `ψ(z) = √(1 + z^2)` (with `ψ'(z) = z / √(1 + z^2)`):
`S((m, v), y) = -√(1 + (m^2 + v)^2) + ((m^2 + v) - y^2) * (m^2 + v) / √(1 + (m^2 + v)^2) +`
`(m - y)^2`. -/
@[expose] noncomputable def fisslerZiegelMeanVarScore (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let m : ℝ := p.1.1
  let v : ℝ := p.1.2
  let y : ℝ := p.2
  let z₂ : ℝ := m ^ 2 + v
  let d₂ : ℝ := √(1 + z₂ ^ 2)
  (-d₂ + (z₂ - y ^ 2) * (z₂ / d₂)) + (m - y) ^ 2

theorem fisslerZiegelMeanVarScore_def (p : (ℝ × ℝ) × ℝ) :
    fisslerZiegelMeanVarScore p =
      let m : ℝ := p.1.1
      let v : ℝ := p.1.2
      let y : ℝ := p.2
      let z₂ : ℝ := m ^ 2 + v
      let d₂ : ℝ := √(1 + z₂ ^ 2)
      (-d₂ + (z₂ - y ^ 2) * (z₂ / d₂)) + (m - y) ^ 2 := rfl

private lemma psi_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ √(1 + z ^ 2)) (x / √(1 + x ^ 2)) x := by
  have hpos : 1 + x ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by ring)
  refine (hinner.sqrt hpos).congr_deriv ?_
  have hden : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hden]

private lemma psi_hasDerivAt_deriv (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z / √(1 + z ^ 2)) (1 / √(1 + x ^ 2) ^ 3) x := by
  have hden_ne : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hid : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
  refine (hid.div (psi_hasDerivAt x) hden_ne).congr_deriv ?_
  have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hden_ne]
  rw [hsq]
  ring

private lemma strictConvexOn_psi :
    StrictConvexOn ℝ univ (fun z : ℝ ↦ √(1 + z ^ 2)) := by
  refine strictConvexOn_univ_of_deriv2_pos (by fun_prop) fun x ↦ ?_
  have hderiv : deriv (fun z : ℝ ↦ √(1 + z ^ 2)) = fun z ↦ z / √(1 + z ^ 2) :=
    funext fun z ↦ (psi_hasDerivAt z).deriv
  have h2 : deriv (deriv (fun z : ℝ ↦ √(1 + z ^ 2))) x = 1 / √(1 + x ^ 2) ^ 3 := by
    rw [hderiv]
    exact (psi_hasDerivAt_deriv x).deriv
  change 0 < deriv (deriv (fun z : ℝ ↦ √(1 + z ^ 2))) x
  rw [h2]
  positivity

private lemma bregman_psi_pos {a b : ℝ} (hab : a ≠ b) :
    0 < √(1 + a ^ 2) - √(1 + b ^ 2) - (a - b) * (b / √(1 + b ^ 2)) := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hslope := strictConvexOn_psi.slope_lt_of_hasDerivAt (mem_univ a) (mem_univ b) hlt
      (psi_hasDerivAt b)
    rw [slope_def_field] at hslope
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hmul := (div_lt_iff₀' hpos).mp hslope
    linarith
  · have hslope := strictConvexOn_psi.lt_slope_of_hasDerivAt (mem_univ b) (mem_univ a) hlt
      (psi_hasDerivAt b)
    rw [slope_def_field] at hslope
    have hpos : 0 < a - b := sub_pos.mpr hlt
    have hmul := (lt_div_iff₀' hpos).mp hslope
    linarith

private lemma bregman_psi_nonneg (a b : ℝ) :
    0 ≤ √(1 + a ^ 2) - √(1 + b ^ 2) - (a - b) * (b / √(1 + b ^ 2)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · exact (bregman_psi_pos hab).le

private lemma measurable_fisslerZiegelMeanVarScore :
    Measurable fisslerZiegelMeanVarScore := by
  rw [funext fisslerZiegelMeanVarScore_def]
  fun_prop

/-- **Joint elicitability of `(mean, variance)`** (Fissler–Ziegel): `fisslerZiegelMeanVarScore`
is strictly consistent for `meanVarianceMeasureSet` on all probability measures on `ℝ` with finite
second moment. -/
theorem isMeasureStrictlyConsistent_meanVariance :
    let ℱ₂ : Set (Measure ℝ) :=
      {P | IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P}
    IsMeasureStrictlyConsistent ℱ₂ meanVarianceMeasureSet fisslerZiegelMeanVarScore := by
  intro ℱ₂
  refine isMeasureStrictlyConsistent_iff.2 ⟨measurable_fisslerZiegelMeanVarScore, fun P hP x ↦ ?_⟩
  rcases hP with ⟨hP_prob, hP_m2⟩
  have : IsProbabilityMeasure P := hP_prob
  have hP_m1 : Integrable (fun y : ℝ ↦ y) P := by
    have hdom : Integrable (fun y : ℝ ↦ 1 + y ^ 2) P := (integrable_const 1).add hP_m2
    refine hdom.mono' measurable_id'.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases le_total |y| 1 with h | h
    · linarith [sq_nonneg y]
    · have hsq : |y| ≤ |y| ^ 2 := le_self_pow₀ h (by norm_num)
      rw [sq_abs] at hsq
      linarith
  have hmem2 : MemLp id 2 P := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    simpa [Real.norm_eq_abs, sq_abs] using hP_m2
  have hint_sq : ∀ m : ℝ, Integrable (fun y : ℝ ↦ (m - y) ^ 2) P := fun m ↦ by
    have hfun : (fun y : ℝ ↦ (m - y) ^ 2) = fun y ↦ (m ^ 2 - 2 * m * y) + y ^ 2 := by
      ext y; ring
    rw [hfun]
    exact ((integrable_const (m ^ 2)).sub (hP_m1.const_mul (2 * m))).add hP_m2
  have hint : ∀ p : ℝ × ℝ, Integrable (fun y : ℝ ↦ fisslerZiegelMeanVarScore (p, y)) P :=
    fun p ↦ by
      let z₂ := p.1 ^ 2 + p.2
      let d₂ := √(1 + z₂ ^ 2)
      have h1 : Integrable (fun y : ℝ ↦ -d₂ + (z₂ - y ^ 2) * (z₂ / d₂)) P :=
        (integrable_const _).add (((integrable_const _).sub hP_m2).mul_const (z₂ / d₂))
      exact h1.add (hint_sq p.1)
  have heval_sq : ∀ m : ℝ,
      ∫ y, (m - y) ^ 2 ∂P = (m - ∫ y, y ∂P) ^ 2 + variance id P := fun m ↦ by
    have hfun : (fun y : ℝ ↦ (m - y) ^ 2) =
        fun y ↦ (m - ∫ u, u ∂P) ^ 2 + 2 * (m - ∫ u, u ∂P) * ((∫ u, u ∂P) - y) +
          (y - ∫ u, u ∂P) ^ 2 := by
      ext y; ring
    have h1 : Integrable (fun _ : ℝ ↦ (m - ∫ u, u ∂P) ^ 2) P := integrable_const _
    have h2 : Integrable (fun y : ℝ ↦ 2 * (m - ∫ u, u ∂P) * ((∫ u, u ∂P) - y)) P :=
      ((integrable_const _).sub hP_m1).const_mul _
    have h12 : Integrable
        (fun y : ℝ ↦ (m - ∫ u, u ∂P) ^ 2 + 2 * (m - ∫ u, u ∂P) * ((∫ u, u ∂P) - y)) P :=
      h1.add h2
    have h3 : Integrable (fun y : ℝ ↦ (y - ∫ u, u ∂P) ^ 2) P := by
      have hswap : (fun y : ℝ ↦ (y - ∫ u, u ∂P) ^ 2) = fun y ↦ ((∫ u, u ∂P) - y) ^ 2 := by
        ext y; ring
      rw [hswap]
      exact hint_sq _
    have hvar_int : ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P = variance id P := by
      simpa only [id_eq] using (variance_eq_integral measurable_id.aemeasurable).symm
    change ∫ y, (m - y) ^ 2 ∂P = _
    rw [hfun,
      integral_add (f := fun y ↦ (m - ∫ u, u ∂P) ^ 2 +
        2 * (m - ∫ u, u ∂P) * ((∫ u, u ∂P) - y)) (g := fun y ↦ (y - ∫ u, u ∂P) ^ 2) h12 h3,
      integral_add (f := fun _ : ℝ ↦ (m - ∫ u, u ∂P) ^ 2)
        (g := fun y ↦ 2 * (m - ∫ u, u ∂P) * ((∫ u, u ∂P) - y)) h1 h2,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub (integrable_const _) hP_m1, integral_const, probReal_univ, one_smul,
      sub_self, mul_zero, add_zero, hvar_int]
  have heval : ∀ p : ℝ × ℝ,
      ∫ y, fisslerZiegelMeanVarScore (p, y) ∂P =
        -√(1 + (p.1 ^ 2 + p.2) ^ 2) +
          ((p.1 ^ 2 + p.2) - ∫ y, y ^ 2 ∂P) *
            ((p.1 ^ 2 + p.2) / √(1 + (p.1 ^ 2 + p.2) ^ 2)) +
        ((p.1 - ∫ y, y ∂P) ^ 2 + variance id P) := fun p ↦ by
    let z₂ := p.1 ^ 2 + p.2
    let d₂ := √(1 + z₂ ^ 2)
    have hsub_int : Integrable (fun y : ℝ ↦ z₂ - y ^ 2) P := (integrable_const z₂).sub hP_m2
    have hmul_int : Integrable (fun y : ℝ ↦ (z₂ - y ^ 2) * (z₂ / d₂)) P :=
      hsub_int.mul_const (z₂ / d₂)
    have h1 : Integrable (fun y : ℝ ↦ -d₂ + (z₂ - y ^ 2) * (z₂ / d₂)) P :=
      (integrable_const (-d₂)).add hmul_int
    change ∫ y, (-d₂ + (z₂ - y ^ 2) * (z₂ / d₂)) + (p.1 - y) ^ 2 ∂P = _
    rw [integral_add (f := fun y ↦ -d₂ + (z₂ - y ^ 2) * (z₂ / d₂))
        (g := fun y ↦ (p.1 - y) ^ 2) h1 (hint_sq p.1),
      integral_add (f := fun _ : ℝ ↦ -d₂) (g := fun y ↦ (z₂ - y ^ 2) * (z₂ / d₂))
        (integrable_const (-d₂)) hmul_int,
      integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_sub (integrable_const z₂) hP_m2, integral_const, probReal_univ, one_smul,
      heval_sq p.1]
  have hvar_eq : (∫ y, y ∂P) ^ 2 + variance id P = ∫ y, y ^ 2 ∂P := by
    rw [variance_eq_sub hmem2]
    simp only [id_eq, Pi.pow_apply]
    ring
  refine ⟨hint x, fun t ht ↦ ?_⟩
  rw [mem_meanVarianceMeasureSet_iff] at ht
  subst ht
  let μ := ∫ y, y ∂P
  let σ₂ := variance id P
  let M₂ := ∫ y, y ^ 2 ∂P
  have hM₂ : M₂ = μ ^ 2 + σ₂ := hvar_eq.symm
  have ht_val :
      ∫ y, fisslerZiegelMeanVarScore ((μ, σ₂), y) ∂P = -√(1 + M₂ ^ 2) + σ₂ := by
    rw [heval (μ, σ₂)]
    dsimp only [μ, σ₂]
    rw [← hM₂, sub_self, zero_mul, add_zero, sub_self, zero_pow two_ne_zero, zero_add]
  have hdiff :
      ∫ y, fisslerZiegelMeanVarScore (x, y) ∂P -
        ∫ y, fisslerZiegelMeanVarScore ((μ, σ₂), y) ∂P =
        (√(1 + M₂ ^ 2) - √(1 + (x.1 ^ 2 + x.2) ^ 2) -
          (M₂ - (x.1 ^ 2 + x.2)) * ((x.1 ^ 2 + x.2) / √(1 + (x.1 ^ 2 + x.2) ^ 2))) +
        (x.1 - μ) ^ 2 := by
    rw [heval x, ht_val]
    dsimp only [M₂, μ, σ₂]
    ring
  have hbreg_nn := bregman_psi_nonneg M₂ (x.1 ^ 2 + x.2)
  have hsq_nn : 0 ≤ (x.1 - μ) ^ 2 := sq_nonneg _
  constructor
  · linarith
  · intro heq
    have _hsum0 :
        (√(1 + M₂ ^ 2) - √(1 + (x.1 ^ 2 + x.2) ^ 2) -
          (M₂ - (x.1 ^ 2 + x.2)) * ((x.1 ^ 2 + x.2) / √(1 + (x.1 ^ 2 + x.2) ^ 2))) +
        (x.1 - μ) ^ 2 = 0 := by linarith
    have hx1 : x.1 = μ := by
      have hsq0 : (x.1 - μ) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hxz : x.1 ^ 2 + x.2 = M₂ := by
      by_contra hne
      have hpos := bregman_psi_pos (Ne.symm hne)
      linarith
    have hx2 : x.2 = σ₂ := by
      rw [hx1, hM₂] at hxz
      linarith
    rw [mem_meanVarianceMeasureSet_iff]
    exact Prod.ext hx1 hx2

end MeasureBenchmarks

end PaperLib.Statistics

/-! ### Cauchy tail moments and convex-mixture non-integrability -/

namespace PaperLib.ProbabilityTheory

section CauchyMoments

/-- A nondegenerate Cauchy law `cauchyMeasure x₀ γ` (`γ ≠ 0`) has no finite first absolute
moment. -/
theorem not_integrable_abs_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable (fun y : ℝ ↦ |y|) (cauchyMeasure x₀ γ) := by
  intro hint
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ
    (hint.mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, id_eq]))

/-- A nondegenerate Cauchy law `cauchyMeasure x₀ γ` (`γ ≠ 0`) has no finite second moment
(including centered second moments `(y - c)^2`). -/
theorem not_integrable_sq_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (c : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ (y - c) ^ 2) (cauchyMeasure x₀ γ) := by
  intro hsq
  have : IsProbabilityMeasure (cauchyMeasure x₀ γ) := inferInstance
  have hm1 : Integrable id (cauchyMeasure x₀ γ) := by
    have hdom : Integrable (fun y : ℝ ↦ (1 + |c|) + 2 * (y - c) ^ 2) (cauchyMeasure x₀ γ) :=
      (integrable_const _).add (hsq.const_mul 2)
    refine hdom.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, id_eq]
    have htri : |y| ≤ |y - c| + |c| := by
      calc
        |y| = |(y - c) + c| := by ring_nf
        _ ≤ |y - c| + |c| := abs_add_le _ _
    have hsq_lin : |y - c| ≤ 1 + (y - c) ^ 2 := by
      rcases le_total |y - c| 1 with h | h
      · linarith [sq_nonneg (y - c)]
      · have hle : |y - c| ≤ |y - c| ^ 2 := le_self_pow₀ h (by norm_num)
        rw [sq_abs] at hle
        linarith
    linarith [sq_nonneg (y - c)]
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ hm1

/-- Any nontrivial convex-type mixture `(1 - t) • F + t • cauchyMeasure x₀ γ` with `0 < t` and
`γ ≠ 0` fails to have finite first moment. -/
theorem not_integrable_id_convexMix_cauchyMeasure (F : Measure ℝ) {t : ℝ} (ht0 : 0 < t)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable id (ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • cauchyMeasure x₀ γ) := by
  intro hint
  have hsmul : Integrable id (ENNReal.ofReal t • cauchyMeasure x₀ γ) :=
    hint.mono_measure (Measure.le_add_left le_rfl)
  have hc0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
  have hc_top : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ
    ((integrable_smul_measure hc0 hc_top).mp hsmul)

/-- Any nontrivial convex-type mixture `(1 - t) • F + t • cauchyMeasure x₀ γ` with `0 < t` and
`γ ≠ 0` fails to have finite second moment around any center `c : ℝ`. -/
theorem not_integrable_sq_sub_convexMix_cauchyMeasure (F : Measure ℝ) {t : ℝ} (ht0 : 0 < t)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (c : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ (y - c) ^ 2)
      (ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • cauchyMeasure x₀ γ) := by
  intro hint
  have hsmul : Integrable (fun y : ℝ ↦ (y - c) ^ 2) (ENNReal.ofReal t • cauchyMeasure x₀ γ) :=
    hint.mono_measure (Measure.le_add_left le_rfl)
  have hc0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
  have hc_top : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  exact not_integrable_sq_cauchyMeasure x₀ hγ c
    ((integrable_smul_measure hc0 hc_top).mp hsmul)

end CauchyMoments

end PaperLib.ProbabilityTheory
