/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.BoundedVariation.OneDimensionalSet.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.BoundedVariation.Real

/-!
# Uniqueness, One-Sided Density, and Sharpness Witnesses for 1D Sets of Finite Perimeter

Uniqueness, Lebesgue density / `TauCeti.MeasureTheory.preciseRepresentative` jump
characterizations, essential-boundary coincidence, and sharpness counterexamples for one-dimensional
sets of finite perimeter, proved unconditionally under standard Lean axioms:

1. **Uniqueness of interval representations**: strictly ordered finite interval unions agreeing
   almost everywhere have identical interval counts and endpoint tuples
   (`PaperLib.MeasureTheory.ae_eq_iUnion_Ioo_unique`,
   `PaperLib.MeasureTheory.ae_eq_iUnion_Ioo_unique_of_ae_eq`).
2. **One-sided Lebesgue density and precise representative**: characterizes `y ∈ reducedBoundary`
   with `outerNormal = ±1` via one-sided interval densities and one-sided limits of
   `TauCeti.MeasureTheory.preciseRepresentative`
   (`PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_neg_one_iff_density`,
   `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_one_iff_density`,
   `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_neg_one_iff_preciseRepresentative`,
   `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_one_iff_preciseRepresentative`),
   proves the density dichotomy (`0` or `1` outside `reducedBoundary`, `2⁻¹` on `reducedBoundary`),
   and identifies `reducedBoundary volume ⊤ E = essentialBoundary volume E`
   (`PaperLib.MeasureTheory.reducedBoundary_eq_essentialBoundary_of_perimeter_lt_top`).
3. **Sharpness witnesses**: `Set.Ioi (0 : ℝ)`
   (`PaperLib.MeasureTheory.sharpness_witness_Ioi_zero`: infinite volume, perimeter `1`, odd
   reduced boundary `{0}`), `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals`
   (finite volume, infinite perimeter), and `PaperLib.MeasureTheory.harmonicSquaredIntervals`
   (bounded inside `(0, 1)`, exact volume `ENNReal.ofReal (Real.pi ^ 2 / 24)`, infinite
   perimeter `⊤`).

## Main definitions

- `PaperLib.MeasureTheory.harmonicSquaredIntervals`: bounded open subset
  `⋃ k : ℕ, Set.Ioo (1 / (k + 1) - 1 / (4 * (k + 1)^2)) (1 / (k + 1))` of `(0, 1)` with finite
  Lebesgue measure and infinite perimeter.

## Main results

- `PaperLib.MeasureTheory.ae_eq_iUnion_Ioo_unique`,
  `PaperLib.MeasureTheory.ae_eq_iUnion_Ioo_unique_of_ae_eq`: uniqueness of strictly ordered finite
  open-interval representations up to Lebesgue-null sets.
- `PaperLib.MeasureTheory.hasDensityAt_volume_real_iff`,
  `PaperLib.MeasureTheory.outerNormal_eq_neg_one_or_one_of_mem_reducedBoundary`,
  `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_neg_one_iff_density`,
  `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_one_iff_density`,
  `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_neg_one_iff_preciseRepresentative`,
  `PaperLib.MeasureTheory.mem_reducedBoundary_outerNormal_eq_one_iff_preciseRepresentative`:
  one-sided Lebesgue density and `preciseRepresentative` jump characterizations of reduced-boundary
  endpoints.
- `PaperLib.MeasureTheory.hasDensityAt_zero_or_one_of_notMem_reducedBoundary`,
  `PaperLib.MeasureTheory.tendsto_symmetric_density_zero_or_one_of_notMem_reducedBoundary`,
  `PaperLib.MeasureTheory.hasDensityAt_half_of_mem_reducedBoundary`,
  `PaperLib.MeasureTheory.reducedBoundary_eq_essentialBoundary_of_perimeter_lt_top`:
  Lebesgue density dichotomy and equality of reduced and essential boundaries.
- `PaperLib.MeasureTheory.variationMeasure_Ioi`, `PaperLib.MeasureTheory.reducedBoundary_Ioi`,
  `PaperLib.MeasureTheory.outerNormal_Ioi`, `PaperLib.MeasureTheory.sharpness_witness_Ioi_zero`:
  half-line sharpness witness `Set.Ioi (0 : ℝ)` with infinite volume, perimeter `1`, and odd
  reduced boundary `{0}`.
- `PaperLib.MeasureTheory.harmonicAlternatingIntervals_subset_Ioo`,
  `PaperLib.MeasureTheory.volume_harmonicAlternatingIntervals_lt_top`,
  `PaperLib.MeasureTheory.perimeter_harmonicAlternatingIntervals`,
  `PaperLib.MeasureTheory.harmonicSquaredIntervals_def`,
  `PaperLib.MeasureTheory.mem_harmonicSquaredIntervals`,
  `PaperLib.MeasureTheory.isOpen_harmonicSquaredIntervals`,
  `PaperLib.MeasureTheory.measurableSet_harmonicSquaredIntervals`,
  `PaperLib.MeasureTheory.harmonicSquaredIntervals_subset_Ioo`,
  `PaperLib.MeasureTheory.volume_harmonicSquaredIntervals`,
  `PaperLib.MeasureTheory.volume_harmonicSquaredIntervals_lt_top`,
  `PaperLib.MeasureTheory.perimeter_harmonicSquaredIntervals`: bounded finite-volume
  infinite-perimeter sharpness witnesses in `(0, 1)`.

## References

* [L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*][ambrosio_fusco_pallara_2000] (2000), Oxford University Press, Proposition 3.52 and
  Theorem 3.61.
* [F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*][maggi_2012] (2012),
  Cambridge University Press, Chapters 12 and 15.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2nd ed., 2025), CRC Press, Section 5.7,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.

## Tags

bounded variation, finite perimeter, reduced boundary, Lebesgue density, essential boundary,
precise representative
-/

public section

open Filter MeasureTheory TauCeti Metric Set TopologicalSpace TestFunction
open PaperLib.Geometry.MeasureTheory
open scoped Distributions ENNReal Topology

namespace PaperLib.MeasureTheory

section StructureAndUniqueness

/-- **Uniqueness of the interval representation.** If two strictly ordered finite interval unions
agree almost everywhere, then they have the same number of intervals and identical endpoint
tuples. -/
theorem ae_eq_iUnion_Ioo_unique {m₁ m₂ : ℕ} {a₁ b₁ : Fin m₁ → ℝ} {a₂ b₂ : Fin m₂ → ℝ}
    (hab₁ : ∀ i, a₁ i < b₁ i) (hba₁ : ∀ i j, i < j → b₁ i < a₁ j)
    (hab₂ : ∀ i, a₂ i < b₂ i) (hba₂ : ∀ i j, i < j → b₂ i < a₂ j)
    (hae : (⋃ i : Fin m₁, Ioo (a₁ i) (b₁ i)) =ᵐ[volume] ⋃ i : Fin m₂, Ioo (a₂ i) (b₂ i)) :
    ∃ h : m₁ = m₂, (∀ i, a₁ i = a₂ (i.cast h)) ∧ (∀ i, b₁ i = b₂ (i.cast h)) := by
  have hm_eq : ((2 * m₁ : ℕ) : ℝ≥0∞) = ((2 * m₂ : ℕ) : ℝ≥0∞) := by
    have h := perimeter_congr_ae (μ := volume) (Ω := ⊤) (ae_restrict_of_ae hae)
    rw [perimeter_iUnion_Ioo hab₁ hba₁, perimeter_iUnion_Ioo hab₂ hba₂] at h
    simpa [Nat.cast_mul] using h
  have hm : m₁ = m₂ := Nat.mul_left_cancel two_pos (Nat.cast_injective hm_eq)
  subst hm
  have h1 := filter_outerNormal_of_ae_eq_iUnion_Ioo hab₁ hba₁ EventuallyEqSet.rfl
  have h2 := filter_outerNormal_of_ae_eq_iUnion_Ioo hab₂ hba₂ EventuallyEqSet.rfl
  have hrb := reducedBoundary_congr_ae (μ := volume) (Ω := ⊤) (ae_restrict_of_ae hae)
  have hno := outerNormal_congr_ae (μ := volume) (Ω := ⊤) (ae_restrict_of_ae hae)
  have hra : Set.range a₁ = Set.range a₂ := by rw [← h1.1, ← h2.1, hrb, hno]
  have hrb' : Set.range b₁ = Set.range b₂ := by rw [← h1.2, ← h2.2, hrb, hno]
  have ha₁ : StrictMono a₁ := fun i j hij ↦ (hab₁ i).trans (hba₁ i j hij)
  have ha₂ : StrictMono a₂ := fun i j hij ↦ (hab₂ i).trans (hba₂ i j hij)
  have hb₁ : StrictMono b₁ := fun i j hij ↦ (hba₁ i j hij).trans (hab₁ j)
  have hb₂ : StrictMono b₂ := fun i j hij ↦ (hba₂ i j hij).trans (hab₂ j)
  exact ⟨rfl, fun i ↦ congrFun ((ha₁.range_inj_of_wellFoundedLT ha₂).mp hra) i,
    fun i ↦ congrFun ((hb₁.range_inj_of_wellFoundedLT hb₂).mp hrb') i⟩

/-- **Uniqueness for almost-everywhere equal sets.** If `E₁ =ᵐ[volume] E₂` have interval
representations `(m₁, a₁, b₁)` and `(m₂, a₂, b₂)`, then `m₁ = m₂` and the endpoint tuples
coincide. -/
theorem ae_eq_iUnion_Ioo_unique_of_ae_eq {E₁ E₂ : Set ℝ} {m₁ m₂ : ℕ}
    {a₁ b₁ : Fin m₁ → ℝ} {a₂ b₂ : Fin m₂ → ℝ}
    (hab₁ : ∀ i, a₁ i < b₁ i) (hba₁ : ∀ i j, i < j → b₁ i < a₁ j)
    (hab₂ : ∀ i, a₂ i < b₂ i) (hba₂ : ∀ i j, i < j → b₂ i < a₂ j)
    (hE : E₁ =ᵐ[volume] E₂) (h₁ : E₁ =ᵐ[volume] ⋃ i : Fin m₁, Ioo (a₁ i) (b₁ i))
    (h₂ : E₂ =ᵐ[volume] ⋃ i : Fin m₂, Ioo (a₂ i) (b₂ i)) :
    ∃ h : m₁ = m₂, (∀ i, a₁ i = a₂ (i.cast h)) ∧ (∀ i, b₁ i = b₂ (i.cast h)) :=
  ae_eq_iUnion_Ioo_unique hab₁ hba₁ hab₂ hba₂ (h₁.symm.trans (hE.trans h₂))

end StructureAndUniqueness

/-! ### One-Sided Lebesgue Density and Precise Representative Characterization -/

section OneSidedDensity

/-- On `ℝ`, `TauCeti.HasDensityAt volume E y d` is equivalent to convergence of the symmetric
open-interval density `(2h)⁻¹ volume (E ∩ (y - h, y + h))` to `d` as `h → 0⁺`. -/
theorem hasDensityAt_volume_real_iff {E : Set ℝ} {y : ℝ} {d : ℝ≥0∞} :
    HasDensityAt volume E y d ↔
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) (y + h)) / ENNReal.ofReal (2 * h))
        (𝓝[>] 0) (𝓝 d) := by
  rw [hasDensityAt_iff]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have heq : E ∩ closedBall y h =ᵐ[volume] E ∩ Ioo (y - h) (y + h) := by
    rw [Real.closedBall_eq_Icc]
    exact EventuallyEqSet.inter EventuallyEqSet.rfl Ioo_ae_eq_Icc.symm
  rw [measure_congr heq, Real.volume_closedBall]

private lemma trichotomy_iUnion_Ioo_point {m : ℕ} {a b : Fin m → ℝ} (y : ℝ) :
    y ∈ Set.range a ∨ y ∈ Set.range b ∨
      y ∈ (⋃ i : Fin m, Ioo (a i) (b i)) ∨ y ∉ (⋃ i : Fin m, Icc (a i) (b i)) := by
  by_cases ha : y ∈ Set.range a
  · exact Or.inl ha
  · by_cases hb : y ∈ Set.range b
    · exact Or.inr (Or.inl hb)
    · by_cases hU : y ∈ ⋃ i : Fin m, Ioo (a i) (b i)
      · exact Or.inr (Or.inr (Or.inl hU))
      · refine Or.inr (Or.inr (Or.inr fun hIcc ↦ ?_))
        obtain ⟨i, hi⟩ := mem_iUnion.mp hIcc
        rcases eq_or_lt_of_le hi.1 with rfl | hy_gt
        · exact ha (mem_range_self i)
        · rcases eq_or_lt_of_le hi.2 with rfl | hy_lt
          · exact hb (mem_range_self i)
          · exact hU (mem_iUnion.mpr ⟨i, hy_gt, hy_lt⟩)

private lemma gap_at_endpoint {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (i : Fin m) :
    (∃ δ > 0, Ioo (a i) (a i + δ) ⊆ (⋃ j, Ioo (a j) (b j)) ∧
      Disjoint (Ioo (a i - δ) (a i)) (⋃ j, Icc (a j) (b j))) ∧
    (∃ δ > 0, Disjoint (Ioo (b i) (b i + δ)) (⋃ j, Icc (a j) (b j)) ∧
      Ioo (b i - δ) (b i) ⊆ (⋃ j, Ioo (a j) (b j))) := by
  have ha_mono : StrictMono a := fun j k hjk ↦ (hab j).trans (hba j k hjk)
  have hb_mono : StrictMono b := fun j k hjk ↦ (hba j k hjk).trans (hab k)
  refine ⟨?_, ?_⟩
  -- Left endpoint `a i`: interior right neighborhood inside `U`, gap on the left.
  · have hR : Ioo (a i) (a i + (b i - a i)) ⊆ ⋃ j, Ioo (a j) (b j) :=
      fun x hx ↦ mem_iUnion.mpr ⟨i, hx.1, by linarith [hx.2]⟩
    by_cases hi0 : (i : ℕ) = 0
    · refine ⟨b i - a i, sub_pos.mpr (hab i), hR, Set.disjoint_left.mpr fun x hx hxC ↦ ?_⟩
      obtain ⟨j, hjx⟩ := mem_iUnion.mp hxC
      linarith [hx.2, hjx.1,
        ha_mono.monotone (show i ≤ j from Fin.le_def.mpr (by omega))]
    · have hi1 : (i : ℕ) - 1 < m := by omega
      have hsub_r : a i + min (b i - a i) (a i - b ⟨(i : ℕ) - 1, hi1⟩) ≤ a i + (b i - a i) := by
        linarith [min_le_left (b i - a i) (a i - b ⟨(i : ℕ) - 1, hi1⟩)]
      refine ⟨min (b i - a i) (a i - b ⟨(i : ℕ) - 1, hi1⟩),
        lt_min (sub_pos.mpr (hab i)) (sub_pos.mpr (hba ⟨(i : ℕ) - 1, hi1⟩ i
          (Fin.lt_def.mpr (by dsimp; omega)))),
        (Ioo_subset_Ioo_right hsub_r).trans hR, Set.disjoint_left.mpr fun x hx hxC ↦ ?_⟩
      obtain ⟨j, hjx⟩ := mem_iUnion.mp hxC
      rcases lt_or_ge (j : ℕ) (i : ℕ) with hji | hij
      · have hle := hb_mono.monotone
          (show j ≤ ⟨(i : ℕ) - 1, hi1⟩ from Fin.le_def.mpr (by dsimp; omega))
        linarith [hx.1, hjx.2, min_le_right (b i - a i) (a i - b ⟨(i : ℕ) - 1, hi1⟩)]
      · have hle := ha_mono.monotone (show i ≤ j from Fin.le_def.mpr hij)
        linarith [hx.2, hjx.1]
  -- Right endpoint `b i`: interior left neighborhood inside `U`, gap on the right.
  · have hL : Ioo (b i - (b i - a i)) (b i) ⊆ ⋃ j, Ioo (a j) (b j) :=
      fun x hx ↦ mem_iUnion.mpr ⟨i, by linarith [hx.1], hx.2⟩
    by_cases him : (i : ℕ) + 1 = m
    · refine ⟨b i - a i, sub_pos.mpr (hab i), Set.disjoint_left.mpr fun x hx hxC ↦ ?_, hL⟩
      obtain ⟨j, hjx⟩ := mem_iUnion.mp hxC
      linarith [hx.1, hjx.2, hb_mono.monotone
        (show j ≤ i from Fin.le_def.mpr (by have := j.isLt; omega))]
    · have hi1 : (i : ℕ) + 1 < m := by have := i.isLt; omega
      have hsub_l : b i - (b i - a i) ≤
          b i - min (b i - a i) (a ⟨(i : ℕ) + 1, hi1⟩ - b i) := by
        linarith [min_le_left (b i - a i) (a ⟨(i : ℕ) + 1, hi1⟩ - b i)]
      refine ⟨min (b i - a i) (a ⟨(i : ℕ) + 1, hi1⟩ - b i),
        lt_min (sub_pos.mpr (hab i)) (sub_pos.mpr (hba i ⟨(i : ℕ) + 1, hi1⟩
          (Fin.lt_def.mpr (by simp)))), Set.disjoint_left.mpr fun x hx hxC ↦ ?_,
        (Ioo_subset_Ioo_left hsub_l).trans hL⟩
      obtain ⟨j, hjx⟩ := mem_iUnion.mp hxC
      rcases le_or_gt (j : ℕ) (i : ℕ) with hji | hij
      · have hle := hb_mono.monotone (show j ≤ i from Fin.le_def.mpr hji)
        linarith [hx.1, hjx.2]
      · have hle := ha_mono.monotone
          (show ⟨(i : ℕ) + 1, hi1⟩ ≤ j from Fin.le_def.mpr (by dsimp; omega))
        linarith [hx.2, hjx.1, min_le_right (b i - a i) (a ⟨(i : ℕ) + 1, hi1⟩ - b i)]

private lemma side_one_of_Ioo_subset {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) {y δ : ℝ} (hδ : 0 < δ) :
    (Ioo y (y + δ) ⊆ (⋃ i : Fin m, Ioo (a i) (b i)) →
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 1)) ∧
    (Ioo (y - δ) y ⊆ (⋃ i : Fin m, Ioo (a i) (b i)) →
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 1)) := by
  let U := ⋃ i : Fin m, Ioo (a i) (b i)
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hpr : TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)) =
      TauCeti.MeasureTheory.preciseRepresentative volume (U.indicator (1 : ℝ → ℝ)) :=
    TauCeti.MeasureTheory.preciseRepresentative_congr_ae (indicator_ae_eq_of_ae_eq_set hE)
  have hpt {η : ℝ} (hη : η ∈ U) :
      TauCeti.MeasureTheory.preciseRepresentative volume (U.indicator (1 : ℝ → ℝ)) η = 1 := by
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt (hU_open.mem_nhds hη)
      (((locallyIntegrable_const 1).indicator hU_open.measurableSet) η)
      (g := fun _ ↦ 1) ?_ continuousAt_const
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
    simp [hz]
  refine ⟨fun hsub ↦ ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩,
    fun hsub ↦ ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    rw [measure_congr (EventuallyEqSet.inter hE EventuallyEqSet.rfl),
      inter_eq_right.mpr ((Ioo_subset_Ioo_right (by linarith [hh.2])).trans hsub),
      Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr hh.1).ne' ENNReal.ofReal_ne_top]
  · rw [hpr]
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right y hδ)] with η hη
    exact (hpt (hsub hη)).symm
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    rw [measure_congr (EventuallyEqSet.inter hE EventuallyEqSet.rfl),
      inter_eq_right.mpr ((Ioo_subset_Ioo_left (by linarith [hh.2])).trans hsub),
      Real.volume_Ioo, sub_sub_cancel,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr hh.1).ne' ENNReal.ofReal_ne_top]
  · rw [hpr]
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self y hδ)] with η hη
    exact (hpt (hsub hη)).symm

private lemma side_zero_of_disjoint_Icc {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) {y δ : ℝ} (hδ : 0 < δ) :
    (Disjoint (Ioo y (y + δ)) (⋃ i : Fin m, Icc (a i) (b i)) →
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 0)) ∧
    (Disjoint (Ioo (y - δ) y) (⋃ i : Fin m, Icc (a i) (b i)) →
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 0)) := by
  let U := ⋃ i : Fin m, Ioo (a i) (b i)
  let C := ⋃ i : Fin m, Icc (a i) (b i)
  have hU_meas : MeasurableSet U := (isOpen_iUnion fun _ ↦ isOpen_Ioo).measurableSet
  have hC_closed : IsClosed C := isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
  have hpr : TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)) =
      TauCeti.MeasureTheory.preciseRepresentative volume (U.indicator (1 : ℝ → ℝ)) :=
    TauCeti.MeasureTheory.preciseRepresentative_congr_ae (indicator_ae_eq_of_ae_eq_set hE)
  have hpt {η : ℝ} (hη : η ∉ C) :
      TauCeti.MeasureTheory.preciseRepresentative volume (U.indicator (1 : ℝ → ℝ)) η = 0 := by
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt
      (hC_closed.isOpen_compl.mem_nhds hη) (((locallyIntegrable_const 1).indicator hU_meas) η)
      (g := fun _ ↦ 0) ?_ continuousAt_const
    filter_upwards [ae_restrict_mem hC_closed.isOpen_compl.measurableSet] with z hz
    simp [show z ∉ U from fun h ↦ hz (iUnion_mono (fun _ ↦ Ioo_subset_Icc_self) h)]
  refine ⟨fun hdisj ↦ ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩,
    fun hdisj ↦ ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hd : Disjoint U (Ioo y (y + h)) := ((hdisj.mono_left (Ioo_subset_Ioo_right
      (by linarith [hh.2]))).mono_right (iUnion_mono fun _ ↦ Ioo_subset_Icc_self)).symm
    rw [measure_congr (EventuallyEqSet.inter hE EventuallyEqSet.rfl), hd.inter_eq,
      measure_empty, ENNReal.zero_div]
  · rw [hpr]
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right y hδ)] with η hη
    exact (hpt (Set.disjoint_left.mp hdisj hη)).symm
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hd : Disjoint U (Ioo (y - h) y) := ((hdisj.mono_left (Ioo_subset_Ioo_left
      (by linarith [hh.2]))).mono_right (iUnion_mono fun _ ↦ Ioo_subset_Icc_self)).symm
    rw [measure_congr (EventuallyEqSet.inter hE EventuallyEqSet.rfl), hd.inter_eq,
      measure_empty, ENNReal.zero_div]
  · rw [hpr]
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self y hδ)] with η hη
    exact (hpt (Set.disjoint_left.mp hdisj hη)).symm

private lemma hasDensityAt_of_left_right_density {E : Set ℝ} (hEm : NullMeasurableSet E volume)
    {y : ℝ} {dL dR : ℝ≥0∞}
    (hL : Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 dL))
    (hR : Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 dR)) :
    HasDensityAt volume E y ((dL + dR) / 2) := by
  rw [hasDensityAt_volume_real_iff]
  refine (ENNReal.Tendsto.div_const (hL.add hR) (Or.inr (by norm_num))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsplit : E ∩ Ioo (y - h) (y + h) =ᵐ[volume] (E ∩ Ioo (y - h) y) ∪ (E ∩ Ioo y (y + h)) := by
    have h1 : (E ∩ Ioo (y - h) (y + h)) \ ((E ∩ Ioo (y - h) y) ∪ (E ∩ Ioo y (y + h))) ⊆ {y} :=
      fun z ⟨⟨hzE, hzI⟩, hzU⟩ ↦ by
        rcases lt_trichotomy z y with hlt | rfl | hgt
        · exact absurd (Or.inl ⟨hzE, hzI.1, hlt⟩) hzU
        · rfl
        · exact absurd (Or.inr ⟨hzE, hgt, hzI.2⟩) hzU
    have h2 : ((E ∩ Ioo (y - h) y) ∪ (E ∩ Ioo y (y + h))) \ (E ∩ Ioo (y - h) (y + h)) = ∅ := by
      ext z
      simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hzE, hz1, hz2⟩ | ⟨hzE, hz1, hz2⟩, hnot⟩
      · exact hnot ⟨hzE, hz1, hz2.trans (by linarith)⟩
      · exact hnot ⟨hzE, (by linarith : y - h < y).trans hz1, hz2⟩
    exact ae_eq_set.mpr ⟨measure_mono_null h1 (measure_singleton y), by simp [h2]⟩
  have hdisj : Disjoint (E ∩ Ioo (y - h) y) (E ∩ Ioo y (y + h)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2.2 h2.2.1
  rw [measure_congr hsplit,
    measure_union₀ (hEm.inter measurableSet_Ioo.nullMeasurableSet) hdisj.aedisjoint,
    ← ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hh).ne') (Or.inl (by norm_num)),
    mul_comm (ENNReal.ofReal h) 2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]

private lemma pointwise_density_classification {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    (y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = -1 ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 0) ∧ HasDensityAt volume E y 2⁻¹) ∨
    (y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = 1 ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 1) ∧ HasDensityAt volume E y 2⁻¹) ∨
    (y ∉ reducedBoundary volume (⊤ : Opens ℝ) E ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 1) ∧ HasDensityAt volume E y 1) ∨
    (y ∉ reducedBoundary volume (⊤ : Opens ℝ) E ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 0) ∧ HasDensityAt volume E y 0) := by
  obtain ⟨m, a, b, hab, hba, hae, hrb, _, _, hleft, hright⟩ :=
    exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top hEm hEvol hEper
  let C := ⋃ i : Fin m, Icc (a i) (b i)
  rcases trichotomy_iUnion_Ioo_point (a := a) (b := b) y with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hyU | hyC
  -- Case 1: `y = a i` is a left endpoint (`outerNormal = -1`).
  · obtain ⟨δ, hδ, hR, hL⟩ := (gap_at_endpoint hab hba i).1
    obtain ⟨hRd, hRp⟩ := (side_one_of_Ioo_subset hae hδ).1 hR
    obtain ⟨hLd, hLp⟩ := (side_zero_of_disjoint_Icc hae hδ).2 hL
    have hd := hasDensityAt_of_left_right_density hEm hLd hRd
    rw [zero_add, one_div] at hd
    exact Or.inl ⟨hrb ▸ Or.inl (mem_range_self i), hleft i, hRd, hLd, hRp, hLp, hd⟩
  -- Case 2: `y = b i` is a right endpoint (`outerNormal = 1`).
  · obtain ⟨δ, hδ, hR, hL⟩ := (gap_at_endpoint hab hba i).2
    obtain ⟨hRd, hRp⟩ := (side_zero_of_disjoint_Icc hae hδ).1 hR
    obtain ⟨hLd, hLp⟩ := (side_one_of_Ioo_subset hae hδ).2 hL
    have hd := hasDensityAt_of_left_right_density hEm hLd hRd
    rw [add_zero, one_div] at hd
    exact Or.inr (Or.inl ⟨hrb ▸ Or.inr (mem_range_self i), hright i, hRd, hLd, hRp, hLp, hd⟩)
  -- Case 3: `y ∈ ⋃ i, Ioo (a i) (b i)` lies in the interior (`density = 1`).
  · have hy_not : y ∉ reducedBoundary volume (⊤ : Opens ℝ) E := by
      rw [hrb]
      rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hyU
        rcases lt_trichotomy j i with hji | rfl | hij
        · linarith [hj.2, hba j i hji]
        · exact lt_irrefl _ hj.1
        · linarith [hj.1, (hab i).trans (hba i j hij)]
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hyU
        rcases lt_trichotomy j i with hji | rfl | hij
        · linarith [hj.2, (hba j i hji).trans (hab i)]
        · exact lt_irrefl _ hj.2
        · linarith [hj.1, hba i j hij]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_iUnion fun _ ↦ isOpen_Ioo) y hyU
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨hRd, hRp⟩ :=
      (side_one_of_Ioo_subset hae hδ).1 ((Ioo_subset_Ioo_left (by linarith)).trans hball)
    obtain ⟨hLd, hLp⟩ :=
      (side_one_of_Ioo_subset hae hδ).2 ((Ioo_subset_Ioo_right (by linarith)).trans hball)
    have hd := hasDensityAt_of_left_right_density hEm hLd hRd
    rw [show ((1 : ℝ≥0∞) + 1) / 2 = 1 by
      rw [one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]] at hd
    exact Or.inr (Or.inr (Or.inl ⟨hy_not, hRd, hLd, hRp, hLp, hd⟩))
  -- Case 4: `y ∉ ⋃ i, Icc (a i) (b i)` lies in the open exterior (`density = 0`).
  · have hy_not : y ∉ reducedBoundary volume (⊤ : Opens ℝ) E := by
      rw [hrb]
      rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hyC (mem_iUnion.mpr ⟨i, left_mem_Icc.mpr (hab i).le⟩)
      · exact hyC (mem_iUnion.mpr ⟨i, right_mem_Icc.mpr (hab i).le⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc : IsClosed C).isOpen_compl y hyC
    rw [Real.ball_eq_Ioo] at hball
    have hdisj : Disjoint (Ioo (y - δ) (y + δ)) C := Set.disjoint_left.mpr fun x hx ↦ hball hx
    obtain ⟨hRd, hRp⟩ :=
      (side_zero_of_disjoint_Icc hae hδ).1 (hdisj.mono_left (Ioo_subset_Ioo_left (by linarith)))
    obtain ⟨hLd, hLp⟩ :=
      (side_zero_of_disjoint_Icc hae hδ).2 (hdisj.mono_left (Ioo_subset_Ioo_right (by linarith)))
    have hd := hasDensityAt_of_left_right_density hEm hLd hRd
    simp only [add_zero, ENNReal.zero_div] at hd
    exact Or.inr (Or.inr (Or.inr ⟨hy_not, hRd, hLd, hRp, hLp, hd⟩))

private lemma iff_of_four_way {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] {F G : Filter ℝ} {P : Prop} {ν : ℝ}
    {f : ℝ → α} {g : ℝ → β} {a₁ b₁ a₂ b₂ : α} {c₁ d₁ c₂ d₂ : β}
    (ha : a₁ ≠ a₂) [NeBot F] [NeBot G]
    (hcase : (P ∧ ν = -1 ∧ Tendsto f F (𝓝 a₁) ∧ Tendsto g G (𝓝 c₁)) ∨
      (P ∧ ν = 1 ∧ Tendsto f F (𝓝 a₂) ∧ Tendsto g G (𝓝 c₂)) ∨
      (¬ P ∧ Tendsto f F (𝓝 b₁) ∧ Tendsto g G (𝓝 d₁)) ∨
      (¬ P ∧ Tendsto f F (𝓝 b₂) ∧ Tendsto g G (𝓝 d₂)))
    (hc1 : a₁ ≠ b₁ ∨ c₁ ≠ d₁) (hc2 : a₁ ≠ b₂ ∨ c₁ ≠ d₂)
    (hd1 : a₂ ≠ b₁ ∨ c₂ ≠ d₁) (hd2 : a₂ ≠ b₂ ∨ c₂ ≠ d₂) :
    ((P ∧ ν = -1) ↔ Tendsto f F (𝓝 a₁) ∧ Tendsto g G (𝓝 c₁)) ∧
    ((P ∧ ν = 1) ↔ Tendsto f F (𝓝 a₂) ∧ Tendsto g G (𝓝 c₂)) := by
  have kill {x y : α} {u v : β} (hxy : x ≠ y ∨ u ≠ v) (hf₁ : Tendsto f F (𝓝 x))
      (hf₂ : Tendsto f F (𝓝 y)) (hg₁ : Tendsto g G (𝓝 u)) (hg₂ : Tendsto g G (𝓝 v)) : False :=
    hxy.elim (fun h ↦ h (tendsto_nhds_unique hf₁ hf₂)) (fun h ↦ h (tendsto_nhds_unique hg₁ hg₂))
  rcases hcase with ⟨hP, hν, hf, hg⟩ | ⟨hP, hν, hf, hg⟩ | ⟨hP, hf, hg⟩ | ⟨hP, hf, hg⟩
  · exact ⟨⟨fun _ ↦ ⟨hf, hg⟩, fun _ ↦ ⟨hP, hν⟩⟩, ⟨fun h ↦ by rw [hν] at h; norm_num at h,
      fun ⟨hf', _⟩ ↦ absurd (tendsto_nhds_unique hf hf') ha⟩⟩
  · exact ⟨⟨fun h ↦ by rw [hν] at h; norm_num at h,
      fun ⟨hf', _⟩ ↦ absurd (tendsto_nhds_unique hf hf') ha.symm⟩,
      ⟨fun _ ↦ ⟨hf, hg⟩, fun _ ↦ ⟨hP, hν⟩⟩⟩
  · exact ⟨⟨fun h ↦ absurd h.1 hP, fun ⟨hf', hg'⟩ ↦ absurd (kill hc1 hf' hf hg' hg) id⟩,
      ⟨fun h ↦ absurd h.1 hP, fun ⟨hf', hg'⟩ ↦ absurd (kill hd1 hf' hf hg' hg) id⟩⟩
  · exact ⟨⟨fun h ↦ absurd h.1 hP, fun ⟨hf', hg'⟩ ↦ absurd (kill hc2 hf' hf hg' hg) id⟩,
      ⟨fun h ↦ absurd h.1 hP, fun ⟨hf', hg'⟩ ↦ absurd (kill hd2 hf' hf hg' hg) id⟩⟩

private lemma mem_reducedBoundary_outerNormal_iff_density_pair {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    ((y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = -1) ↔
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0)) ∧
    ((y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = 1) ↔
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1)) :=
  iff_of_four_way (α := ℝ≥0∞) (β := ℝ≥0∞) (a₁ := 1) (a₂ := 0) (b₁ := 1) (b₂ := 0) (c₁ := 0)
    (c₂ := 1) (d₁ := 1) (d₂ := 0) one_ne_zero (by
      rcases pointwise_density_classification hEm hEvol hEper y with h | h | h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1⟩)))
    (Or.inr zero_ne_one) (Or.inl one_ne_zero) (Or.inl zero_ne_one) (Or.inr one_ne_zero)

private lemma mem_reducedBoundary_outerNormal_iff_preciseRepresentative_pair {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    ((y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = -1) ↔
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 0)) ∧
    ((y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = 1) ↔
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 1)) :=
  iff_of_four_way (α := ℝ) (β := ℝ) (a₁ := 1) (a₂ := 0) (b₁ := 1) (b₂ := 0) (c₁ := 0) (c₂ := 1)
    (d₁ := 1) (d₂ := 0) one_ne_zero (by
      rcases pointwise_density_classification hEm hEvol hEper y with h | h | h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩)))
    (Or.inr zero_ne_one) (Or.inl one_ne_zero) (Or.inl zero_ne_one) (Or.inr one_ne_zero)

/-- At every point of the reduced boundary of a finite-volume finite-perimeter set `E ⊆ ℝ`, the
outer unit normal is `-1` or `1`. -/
theorem outerNormal_eq_neg_one_or_one_of_mem_reducedBoundary {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) {y : ℝ}
    (hy : y ∈ reducedBoundary volume (⊤ : Opens ℝ) E) :
    outerNormal volume (⊤ : Opens ℝ) E y = -1 ∨ outerNormal volume (⊤ : Opens ℝ) E y = 1 := by
  rcases pointwise_density_classification hEm hEvol hEper y with h | h | h | h
  · exact Or.inl h.2.1
  · exact Or.inr h.2.1
  · exact absurd hy h.1
  · exact absurd hy h.1

/-- **Left-endpoint characterization via one-sided Lebesgue densities.** For a finite-volume
finite-perimeter set `E ⊆ ℝ` and any `y : ℝ`, `y ∈ ∂* E` with `outerNormal volume ⊤ E y = -1` if
and only if `E` has right Lebesgue density `1` and left Lebesgue density `0` at `y`. -/
theorem mem_reducedBoundary_outerNormal_eq_neg_one_iff_density {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    (y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = -1) ↔
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) :=
  (mem_reducedBoundary_outerNormal_iff_density_pair hEm hEvol hEper y).1

/-- **Right-endpoint characterization via one-sided Lebesgue densities.** For a finite-volume
finite-perimeter set `E ⊆ ℝ` and any `y : ℝ`, `y ∈ ∂* E` with `outerNormal volume ⊤ E y = 1` if
and only if `E` has right Lebesgue density `0` and left Lebesgue density `1` at `y`. -/
theorem mem_reducedBoundary_outerNormal_eq_one_iff_density {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    (y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = 1) ↔
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo y (y + h)) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) y) / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 1) :=
  (mem_reducedBoundary_outerNormal_iff_density_pair hEm hEvol hEper y).2

/-- **Left-endpoint characterization via one-sided limits of the precise representative.** For a
finite-volume finite-perimeter set `E ⊆ ℝ` and any `y : ℝ`, `y ∈ ∂* E` with
`outerNormal volume ⊤ E y = -1` if and only if the precise representative of `E.indicator 1` has
right limit `1` and left limit `0` at `y`. -/
theorem mem_reducedBoundary_outerNormal_eq_neg_one_iff_preciseRepresentative {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    (y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = -1) ↔
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 1) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 0) :=
  (mem_reducedBoundary_outerNormal_iff_preciseRepresentative_pair hEm hEvol hEper y).1

/-- **Right-endpoint characterization via one-sided limits of the precise representative.** For a
finite-volume finite-perimeter set `E ⊆ ℝ` and any `y : ℝ`, `y ∈ ∂* E` with
`outerNormal volume ⊤ E y = 1` if and only if the precise representative of `E.indicator 1` has
right limit `0` and left limit `1` at `y`. -/
theorem mem_reducedBoundary_outerNormal_eq_one_iff_preciseRepresentative {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) (y : ℝ) :
    (y ∈ reducedBoundary volume (⊤ : Opens ℝ) E ∧ outerNormal volume (⊤ : Opens ℝ) E y = 1) ↔
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[>] y) (𝓝 0) ∧
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative volume (E.indicator (1 : ℝ → ℝ)))
        (𝓝[<] y) (𝓝 1) :=
  (mem_reducedBoundary_outerNormal_iff_preciseRepresentative_pair hEm hEvol hEper y).2

/-- Every point outside `reducedBoundary volume ⊤ E` (when `volume E < ⊤` and
`perimeter volume ⊤ E < ⊤`) has Lebesgue density `0` or `1`. -/
theorem hasDensityAt_zero_or_one_of_notMem_reducedBoundary {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) {y : ℝ}
    (hy : y ∉ reducedBoundary volume (⊤ : Opens ℝ) E) :
    HasDensityAt volume E y 0 ∨ HasDensityAt volume E y 1 := by
  rcases pointwise_density_classification hEm hEvol hEper y with h | h | h | h
  · exact absurd h.1 hy
  · exact absurd h.1 hy
  · exact Or.inr h.2.2.2.2.2
  · exact Or.inl h.2.2.2.2.2

/-- Symmetric open-interval density form of `hasDensityAt_zero_or_one_of_notMem_reducedBoundary`. -/
theorem tendsto_symmetric_density_zero_or_one_of_notMem_reducedBoundary {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) {y : ℝ}
    (hy : y ∉ reducedBoundary volume (⊤ : Opens ℝ) E) :
    Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) (y + h)) / ENNReal.ofReal (2 * h))
        (𝓝[>] 0) (𝓝 0) ∨
      Tendsto (fun h : ℝ ↦ volume (E ∩ Ioo (y - h) (y + h)) / ENNReal.ofReal (2 * h))
        (𝓝[>] 0) (𝓝 1) :=
  (hasDensityAt_zero_or_one_of_notMem_reducedBoundary hEm hEvol hEper hy).imp
    hasDensityAt_volume_real_iff.mp hasDensityAt_volume_real_iff.mp

/-- Every point of `reducedBoundary volume ⊤ E` (when `volume E < ⊤` and
`perimeter volume ⊤ E < ⊤`) has Lebesgue density `2⁻¹`. -/
theorem hasDensityAt_half_of_mem_reducedBoundary {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) {y : ℝ}
    (hy : y ∈ reducedBoundary volume (⊤ : Opens ℝ) E) : HasDensityAt volume E y 2⁻¹ := by
  rcases pointwise_density_classification hEm hEvol hEper y with h | h | h | h
  · exact h.2.2.2.2.2.2
  · exact h.2.2.2.2.2.2
  · exact absurd hy h.1
  · exact absurd hy h.1

/-- For a finite-volume finite-perimeter subset `E ⊆ ℝ`, the reduced boundary coincides with the
essential boundary `TauCeti.essentialBoundary volume E`. -/
theorem reducedBoundary_eq_essentialBoundary_of_perimeter_lt_top {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    reducedBoundary volume (⊤ : Opens ℝ) E = essentialBoundary volume E := by
  ext y
  rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  refine ⟨fun hy ↦ ?_, fun ⟨h1, h0⟩ ↦ by_contra fun hy ↦ ?_⟩
  · have hhalf := hasDensityAt_half_of_mem_reducedBoundary hEm hEvol hEper hy
    exact ⟨fun h1 ↦ by have h := hhalf.unique h1; norm_num at h,
      fun h0 ↦ by have h := hhalf.unique h0; norm_num at h⟩
  · rcases hasDensityAt_zero_or_one_of_notMem_reducedBoundary hEm hEvol hEper hy with hd0 | hd1
    · exact h0 hd0
    · exact h1 hd1

end OneSidedDensity

/-! ### Sharpness Witnesses -/

section SharpnessWitnesses

private lemma integral_divergenceCLM_mul_indicator_Ioi (a : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, divergenceCLM φ x * (Ioi a).indicator 1 x = -φ a := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R := max (a + 1) (|M| + 1)
  have haR : a < R := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
  have hout {x : ℝ} (hx : R ≤ x) : x ∉ tsupport (φ : ℝ → ℝ) := fun hxK ↦ by
    have hxM : |x| ≤ M := by
      simpa [Real.closedBall_eq_Icc] using mem_closedBall_zero_iff.1 (hM hxK)
    linarith [(le_max_right (a + 1) (|M| + 1)).trans hx, le_abs_self x, le_abs_self M]
  have hpt : (fun x ↦ divergenceCLM φ x * (Ioi a).indicator 1 x) =
      fun x ↦ divergenceCLM φ x * (Ioo a R).indicator 1 x := by
    ext x
    rw [divergenceCLM_apply_eq_deriv]
    by_cases hxa : a < x
    · by_cases hxR : x < R
      · simp [hxa, show x ∈ Ioo a R from ⟨hxa, hxR⟩]
      · simp [hxa, show x ∉ Ioo a R from fun h ↦ hxR h.2,
          deriv_of_notMem_tsupport (hout (not_lt.1 hxR))]
    · simp [hxa, show x ∉ Ioo a R from fun h ↦ hxa h.1]
  rw [hpt]
  simp_rw [divergenceCLM_apply_eq_deriv, ← indicator_mul_right, Pi.one_apply, mul_one]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le haR.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ φ.contDiff.differentiable (by simp) x)
      ((φ.contDiff.continuous_deriv (by simp)).intervalIntegrable _ _),
    image_eq_zero_of_notMem_tsupport (hout le_rfl), zero_sub]

private lemma totalVariationOn_opens_Ioi (a : ℝ) (V : Opens ℝ) :
    totalVariationOn volume V ((Ioi a).indicator 1) =
      (Measure.dirac (⟨a, trivial⟩ : (⊤ : Opens ℝ))) ((↑) ⁻¹' (V : Set ℝ)) := by
  by_cases haV : a ∈ (V : Set ℝ)
  · rw [show (Measure.dirac (⟨a, trivial⟩ : (⊤ : Opens ℝ))) ((↑) ⁻¹' (V : Set ℝ)) = 1 by
      rw [Measure.dirac_apply' _ (V.isOpen.measurableSet.preimage measurable_subtype_coe)]
      simp [haV]]
    refine le_antisymm ?_ ?_
    · rw [totalVariationOn_le_iff]
      intro φ hφ
      let φtop : 𝓓((⊤ : Opens ℝ), ℝ) := monoCLM ℝ φ
      have hdiv (t : ℝ) : divergenceCLM φ t = divergenceCLM φtop t := by simp [φtop]
      simp_rw [hdiv]
      rw [integral_divergenceCLM_mul_indicator_Ioi a φtop, ← ENNReal.ofReal_one]
      have ha := hφ a
      rw [Real.norm_eq_abs, abs_le] at ha
      exact ENNReal.ofReal_le_ofReal
        (by rw [show φtop a = φ a by simp [φtop]]; linarith [ha.1, ha.2])
    · obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_testFunction_eq_on_finset {a} (by simpa using haV)
        (fun _ ↦ -1) (by simp)
      let φtop : 𝓓((⊤ : Opens ℝ), ℝ) := monoCLM ℝ φ
      have hdiv (t : ℝ) : divergenceCLM φ t = divergenceCLM φtop t := by simp [φtop]
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (∫ x, divergenceCLM φ x * (Ioi a).indicator 1 x) by
        simp_rw [hdiv]
        rw [integral_divergenceCLM_mul_indicator_Ioi a φtop,
          show φtop a = -1 by simpa [φtop] using hφ_eq a (Finset.mem_singleton_self a),
          neg_neg, ENNReal.ofReal_one]]
      exact ofReal_integral_le_totalVariationOn (μ := volume) (u := (Ioi a).indicator 1) φ hφ_norm
  · rw [show (Measure.dirac (⟨a, trivial⟩ : (⊤ : Opens ℝ))) ((↑) ⁻¹' (V : Set ℝ)) = 0 by
      rw [Measure.dirac_apply' _ (V.isOpen.measurableSet.preimage measurable_subtype_coe)]
      simp [haV],
      ← nonpos_iff_eq_zero, totalVariationOn_le_iff]
    intro φ _
    let φtop : 𝓓((⊤ : Opens ℝ), ℝ) := monoCLM ℝ φ
    have hdiv (t : ℝ) : divergenceCLM φ t = divergenceCLM φtop t := by simp [φtop]
    simp_rw [hdiv]
    rw [integral_divergenceCLM_mul_indicator_Ioi a φtop, show φtop a = 0 by
      simpa [φtop] using image_eq_zero_of_notMem_tsupport (fun h ↦ haV (φ.tsupport_subset h))]
    simp

/-- Exact variation measure of the indicator of an open ray `Set.Ioi a`. -/
theorem variationMeasure_Ioi (a : ℝ) :
    variationMeasure volume (⊤ : Opens ℝ) ((Ioi a).indicator 1) =
      Measure.dirac (⟨a, trivial⟩ : (⊤ : Opens ℝ)) := by
  have hu : LocallyIntegrableOn ((Ioi a).indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    ((locallyIntegrable_const 1).indicator measurableSet_Ioi).locallyIntegrableOn _
  exact (eq_variationMeasure hu (fun K _ hK ↦ ⟨⊤, hK, by
    rw [totalVariationOn_opens_Ioi]; exact measure_ne_top _ _⟩)
    fun V _ ↦ (totalVariationOn_opens_Ioi a V).symm).symm

private lemma perimeter_Ioi (a : ℝ) : perimeter volume (⊤ : Opens ℝ) (Ioi a) = 1 := by
  rw [perimeter_def, totalVariationOn_opens_Ioi]
  simp

private lemma tendsto_setAverage_polarDensity_Ioi (a : ℝ) :
    Tendsto (fun r ↦ ⨍ y in ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall a r,
      polarDensity volume (⊤ : Opens ℝ) ((Ioi a).indicator 1) y
        ∂variationMeasure volume (⊤ : Opens ℝ) ((Ioi a).indicator 1)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hu : LocallyIntegrableOn ((Ioi a).indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    ((locallyIntegrable_const 1).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
      ∃ V : Opens ℝ, K ⊆ (V : Set ℝ) ∧ totalVariationOn volume V ((Ioi a).indicator 1) ≠ ∞ :=
    fun K _ hK ↦ ⟨⊤, hK, by rw [totalVariationOn_opens_Ioi]; exact measure_ne_top _ _⟩
  have hσ : (fun _ : (⊤ : Opens ℝ) ↦ (1 : ℝ)) =ᵐ[
      variationMeasure volume (⊤ : Opens ℝ) ((Ioi a).indicator 1)]
      polarDensity volume (⊤ : Opens ℝ) ((Ioi a).indicator 1) := by
    refine ae_eq_polarDensity hu hfin
      (by rw [variationMeasure_Ioi]; exact locallyIntegrable_const 1) fun φ ↦ ?_
    rw [variationMeasure_Ioi, integral_divergenceCLM_mul_indicator_Ioi, integral_dirac]
    simp [inner]
  refine tendsto_setAverage_isolated_atom hσ ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hmem : (⟨a, trivial⟩ : (⊤ : Opens ℝ)) ∈ ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall a r :=
    mem_closedBall_self hr.le
  have hS_m : MeasurableSet (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall a r) :=
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  exact ⟨by
    rw [variationMeasure_Ioi, Measure.dirac_apply' _ hS_m, indicator_of_mem hmem, Pi.one_apply],
    by rw [← integral_indicator hS_m, variationMeasure_Ioi, integral_dirac, indicator_of_mem hmem]⟩

/-- The reduced boundary of `Set.Ioi a` is `{a}`. -/
theorem reducedBoundary_Ioi (a : ℝ) : reducedBoundary volume (⊤ : Opens ℝ) (Ioi a) = {a} := by
  ext x
  refine ⟨fun hx ↦ by_contra fun hxa ↦ ?_, fun hx ↦ ?_⟩
  · have h0 : variationMeasure volume (⊤ : Opens ℝ) ((Ioi a).indicator 1)
        (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x (dist x a / 2)) = 0 := by
      rw [variationMeasure_Ioi, Measure.dirac_apply' _
        (isClosed_closedBall.preimage continuous_subtype_val).measurableSet]
      have hnot : (⟨a, trivial⟩ : (⊤ : Opens ℝ)) ∉
          ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x (dist x a / 2) := by
        simp only [mem_preimage, mem_closedBall]
        rw [dist_comm]
        linarith [dist_pos.mpr hxa]
      simp [hnot]
    exact variationMeasure_preimage_closedBall_ne_zero hx (half_pos (dist_pos.mpr hxa)) h0
  · rw [mem_singleton_iff.mp hx]
    exact mem_reducedBoundary.mpr ⟨trivial, 1, by simp, tendsto_setAverage_polarDensity_Ioi a⟩

/-- At the boundary point `a`, the measure-theoretic outer unit normal of `Set.Ioi a` is `-1`. -/
theorem outerNormal_Ioi (a : ℝ) : outerNormal volume (⊤ : Opens ℝ) (Ioi a) a = -1 :=
  outerNormal_eq_of_tendsto (tendsto_setAverage_polarDensity_Ioi a)

/-- **Ray sharpness witness.** The open ray `Set.Ioi (0 : ℝ)` is Borel measurable with infinite
volume `⊤`, finite perimeter `1`, odd reduced boundary `{0}` (`ncard = 1`), and outer unit normal
`-1` at `0`. -/
theorem sharpness_witness_Ioi_zero :
    MeasurableSet (Ioi (0 : ℝ)) ∧ volume (Ioi (0 : ℝ)) = ⊤ ∧
      perimeter volume (⊤ : Opens ℝ) (Ioi (0 : ℝ)) = 1 ∧
      reducedBoundary volume (⊤ : Opens ℝ) (Ioi (0 : ℝ)) = {0} ∧
      (reducedBoundary volume (⊤ : Opens ℝ) (Ioi (0 : ℝ))).ncard = 1 ∧
      outerNormal volume (⊤ : Opens ℝ) (Ioi (0 : ℝ)) 0 = -1 :=
  ⟨measurableSet_Ioi, Real.volume_Ioi, perimeter_Ioi 0, reducedBoundary_Ioi 0,
    by rw [reducedBoundary_Ioi]; simp, outerNormal_Ioi 0⟩

/-- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` lies inside `Set.Ioo 0 1`. -/
theorem harmonicAlternatingIntervals_subset_Ioo :
    harmonicAlternatingIntervals ⊆ Ioo 0 1 := fun _ hx ↦ by
  obtain ⟨n, h1, h2⟩ := mem_harmonicAlternatingIntervals.mp hx
  exact ⟨lt_trans (by positivity) h1,
    h2.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))⟩

/-- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` has finite Lebesgue measure
(`≤ 1`). -/
theorem volume_harmonicAlternatingIntervals_lt_top : volume harmonicAlternatingIntervals < ⊤ :=
  (measure_mono harmonicAlternatingIntervals_subset_Ioo).trans_lt (by simp)

/-- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` has infinite perimeter `⊤`. -/
theorem perimeter_harmonicAlternatingIntervals :
    perimeter volume (⊤ : Opens ℝ) harmonicAlternatingIntervals = ⊤ := by
  by_contra hne
  exact not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals
    (HasLocallyFinitePerimeterOn.of_perimeter_ne_top
      (measurableSet_harmonicAlternatingIntervals.nullMeasurableSet.mono
        Measure.restrict_le_self) hne)

/-- The harmonic squared-gap interval union
`⋃ k : ℕ, Set.Ioo (1 / (k + 1) - 1 / (4 * (k + 1)^2)) (1 / (k + 1))` inside `(0, 1)`. -/
noncomputable def harmonicSquaredIntervals : Set ℝ :=
  ⋃ k : ℕ, Ioo (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2)) (1 / ((k : ℝ) + 1))

/-- Unfolding definition of `PaperLib.MeasureTheory.harmonicSquaredIntervals`. -/
theorem harmonicSquaredIntervals_def :
    harmonicSquaredIntervals =
      ⋃ k : ℕ, Ioo (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2)) (1 / ((k : ℝ) + 1)) := by
  rfl

/-- Membership characterization of `PaperLib.MeasureTheory.harmonicSquaredIntervals`. -/
@[simp, grind =] theorem mem_harmonicSquaredIntervals {x : ℝ} :
    x ∈ harmonicSquaredIntervals ↔
      ∃ k : ℕ, 1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2) < x ∧ x < 1 / ((k : ℝ) + 1) := by
  simp [harmonicSquaredIntervals]

/-- `PaperLib.MeasureTheory.harmonicSquaredIntervals` is open in `ℝ`. -/
theorem isOpen_harmonicSquaredIntervals : IsOpen harmonicSquaredIntervals :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- `PaperLib.MeasureTheory.harmonicSquaredIntervals` is Borel measurable in `ℝ`. -/
@[measurability]
theorem measurableSet_harmonicSquaredIntervals : MeasurableSet harmonicSquaredIntervals :=
  isOpen_harmonicSquaredIntervals.measurableSet

/-- `PaperLib.MeasureTheory.harmonicSquaredIntervals` is bounded inside `Set.Ioo 0 1`. -/
theorem harmonicSquaredIntervals_subset_Ioo : harmonicSquaredIntervals ⊆ Ioo 0 1 := fun _ hx ↦ by
  obtain ⟨k, h1, h2⟩ := mem_harmonicSquaredIntervals.mp hx
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hpos : 0 < 1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2) := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact ⟨hpos.trans h1, h2.trans_le (div_le_one_of_le₀ hk (by positivity))⟩

private lemma harmonicSquaredIntervals_gap (k : ℕ) :
    1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2) := by
  have hdiff : 1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2) - 1 / ((k : ℝ) + 2) =
      (3 * ((k : ℝ) + 1) - 1) / (4 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) := by
    field_simp
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (by linarith) (by positivity)

private lemma pairwiseDisjoint_harmonicSquaredIntervals :
    Pairwise fun j k : ℕ ↦
      Disjoint (Ioo (1 / ((j : ℝ) + 1) - 1 / (4 * ((j : ℝ) + 1) ^ 2)) (1 / ((j : ℝ) + 1)))
        (Ioo (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2)) (1 / ((k : ℝ) + 1))) := by
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hlt | hgt <;> rw [Set.disjoint_left] <;> intro x hxj hxk
  · have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : j + 2 ≤ k + 1))
    linarith [hxj.1, hxk.2, harmonicSquaredIntervals_gap j, hle]
  · have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ j + 1))
    linarith [hxk.1, hxj.2, harmonicSquaredIntervals_gap k, hle]

/-- Exact Lebesgue measure `ENNReal.ofReal (Real.pi ^ 2 / 24)` of
`PaperLib.MeasureTheory.harmonicSquaredIntervals`. -/
theorem volume_harmonicSquaredIntervals :
    volume harmonicSquaredIntervals = ENNReal.ofReal (Real.pi ^ 2 / 24) := by
  rw [harmonicSquaredIntervals_def,
    measure_iUnion pairwiseDisjoint_harmonicSquaredIntervals fun _ ↦ measurableSet_Ioo]
  have hlen (k : ℕ) : volume (Ioo (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2))
      (1 / ((k : ℝ) + 1))) = ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  simp_rw [hlen]
  have hsum : HasSum (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 24) := by
    have hz : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, show (24 : ℝ) = 4 * 6 by norm_num]
      using hz.div_const 4
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable).symm.trans
    (congrArg ENNReal.ofReal hsum.tsum_eq)

/-- `PaperLib.MeasureTheory.harmonicSquaredIntervals` has finite Lebesgue measure. -/
theorem volume_harmonicSquaredIntervals_lt_top : volume harmonicSquaredIntervals < ⊤ := by
  rw [volume_harmonicSquaredIntervals]
  exact ENNReal.ofReal_lt_top

private lemma disjoint_gap_harmonicSquaredIntervals (k : ℕ) :
    Disjoint (Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2)))
      harmonicSquaredIntervals := by
  rw [harmonicSquaredIntervals_def, disjoint_iUnion_right]
  intro n
  rw [Set.disjoint_left]
  intro z hzG hzI
  rcases le_or_gt n k with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hzG.2, hzI.1]
    · have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ k + 1))
      have h2 := harmonicSquaredIntervals_gap n
      have h3 : (0 : ℝ) < 1 / (4 * ((k : ℝ) + 1) ^ 2) := by positivity
      linarith [hzG.2, hzI.1]
  · have hle' : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ n + 1))
    linarith [hzG.1, hzI.2]

private lemma two_mul_le_perimeter_harmonicSquaredIntervals (M : ℕ) :
    (2 * M : ℝ≥0∞) ≤ perimeter volume (⊤ : Opens ℝ) harmonicSquaredIntervals := by
  let I (k : ℕ) : Set ℝ :=
    Ioo (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2)) (1 / ((k : ℝ) + 1))
  let G (k : ℕ) : Set ℝ :=
    Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2))
  let mpt (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) - 1 / (8 * ((k : ℝ) + 1) ^ 2)
  let gpt (k : ℕ) : ℝ :=
    (1 / ((k : ℝ) + 2) + (1 / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1) ^ 2))) / 2
  let pt : Fin (2 * M + 1) → ℝ := fun j ↦
    if Even (j : ℕ) then mpt (M - (j : ℕ) / 2) else gpt (M - 1 - ((j : ℕ) - 1) / 2)
  -- Step 1: midpoints `mpt k` and gap midpoints `gpt k` lie in `I k` and `G k`, respectively.
  have hm_in (k : ℕ) : mpt k ∈ I k := by
    have hsq : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hdiv : 1 / (8 * ((k : ℝ) + 1) ^ 2) < 1 / (4 * ((k : ℝ) + 1) ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    have hpos8 : (0 : ℝ) < 1 / (8 * ((k : ℝ) + 1) ^ 2) := by positivity
    exact ⟨by dsimp [mpt]; linarith, by dsimp [mpt]; linarith⟩
  have hg_in (k : ℕ) : gpt k ∈ G k := by
    have hgap := harmonicSquaredIntervals_gap k
    exact ⟨by dsimp [gpt]; linarith, by dsimp [gpt]; linarith⟩
  -- Step 2: `pt : Fin (2 * M + 1) → ℝ` is monotone.
  have hpt_mono : Monotone pt := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    rcases Nat.even_or_odd (j : ℕ) with hev | hodd
    · have hqm : (j : ℕ) / 2 < M := by
        have := j.isLt
        obtain ⟨q, hq⟩ := hev
        omega
      have hev' : Even (j.castSucc : ℕ) := by simpa using hev
      have hodd' : ¬ Even (j.succ : ℕ) :=
        Nat.not_even_iff_odd.mpr (by rw [Fin.val_succ]; exact hev.add_one)
      have h1 := (hm_in (M - (j : ℕ) / 2)).2
      have h2 := (hg_in (M - 1 - (j : ℕ) / 2)).1
      have heq1 : M - (j.castSucc : ℕ) / 2 = M - (j : ℕ) / 2 := by simp [Fin.val_castSucc]
      have heq2 : M - 1 - ((j.succ : ℕ) - 1) / 2 = M - 1 - (j : ℕ) / 2 := by simp [Fin.val_succ]
      have hcast : ((M - 1 - (j : ℕ) / 2 : ℕ) : ℝ) + 2 = ((M - (j : ℕ) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : M - 1 - (j : ℕ) / 2 + 2 = M - (j : ℕ) / 2 + 1)
      dsimp only [pt]
      rw [ite_eq_left hev', ite_eq_right hodd', heq1, heq2]
      rw [hcast] at h2
      exact (h1.trans h2).le
    · have hodd' : ¬ Even (j.castSucc : ℕ) := Nat.not_even_iff_odd.mpr (by simpa using hodd)
      have hev' : Even (j.succ : ℕ) := by rw [Fin.val_succ]; exact hodd.add_one
      have h1 := (hg_in (M - 1 - ((j : ℕ) - 1) / 2)).2
      have h2 := (hm_in (M - ((j.succ : ℕ) / 2))).1
      have heq1 : M - 1 - ((j.castSucc : ℕ) - 1) / 2 = M - 1 - ((j : ℕ) - 1) / 2 := by
        simp [Fin.val_castSucc]
      have heq_sub : M - 1 - ((j : ℕ) - 1) / 2 = M - ((j.succ : ℕ) / 2) := by
        obtain ⟨q, hq⟩ := hodd
        simp [Fin.val_succ]
        omega
      dsimp only [pt]
      rw [ite_eq_right hodd', ite_eq_left hev', heq1, heq_sub]
      rw [heq_sub] at h1
      exact (h1.trans h2).le
  -- Step 3: each `pt j` is a Lebesgue point of `harmonicSquaredIntervals.indicator 1`.
  let u : ℝ → ℝ := harmonicSquaredIntervals.indicator 1
  have hu_loc : LocallyIntegrableOn u (⊤ : Opens ℝ) volume :=
    ((locallyIntegrable_const 1).indicator
      measurableSet_harmonicSquaredIntervals).locallyIntegrableOn _
  have hleb (j : Fin (2 * M + 1)) :
      (Even (j : ℕ) → pt j ∈ harmonicSquaredIntervals) ∧
      (Odd (j : ℕ) → pt j ∉ harmonicSquaredIntervals) ∧
      Tendsto (fun r ↦ ⨍ y in closedBall (pt j) r, ‖u y - u (pt j)‖) (𝓝[>] 0) (𝓝 0) := by
    rcases Nat.even_or_odd (j : ℕ) with hev | hodd
    · have hsub_s : I (M - (j : ℕ) / 2) ⊆ harmonicSquaredIntervals := by
        rw [harmonicSquaredIntervals_def]
        exact subset_iUnion I (M - (j : ℕ) / 2)
      have hmem : pt j ∈ I (M - (j : ℕ) / 2) := by
        dsimp [pt]
        rw [ite_eq_left hev]
        exact hm_in _
      refine ⟨fun _ ↦ hsub_s hmem, fun ho ↦ (Nat.not_even_iff_odd.mpr ho hev).elim,
        tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_closedBall_subset (isOpen_Ioo.mem_nhds hmem))] with r hr
      rw [setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun y hy ↦ by
        rw [show u y = 1 from indicator_of_mem (hsub_s (hr hy)) 1,
          show u (pt j) = 1 from indicator_of_mem (hsub_s hmem) 1, sub_self, norm_zero]),
        average_zero]
    · have hdisj := disjoint_gap_harmonicSquaredIntervals (M - 1 - ((j : ℕ) - 1) / 2)
      have hmem : pt j ∈ G (M - 1 - ((j : ℕ) - 1) / 2) := by
        dsimp [pt]
        rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
        exact hg_in _
      have hnot := Set.disjoint_left.mp hdisj hmem
      refine ⟨fun he ↦ (Nat.not_even_iff_odd.mpr hodd he).elim, fun _ ↦ hnot,
        tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_closedBall_subset (isOpen_Ioo.mem_nhds hmem))] with r hr
      rw [setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun y hy ↦ by
        rw [show u y = 0 from indicator_of_notMem (Set.disjoint_left.mp hdisj (hr hy)) 1,
          show u (pt j) = 0 from indicator_of_notMem hnot 1, sub_self, norm_zero]), average_zero]
  -- Step 4: sum unit oscillations along `pt` via
  -- `TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn`.
  have hsum_le := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn hu_loc hpt_mono
    (by simp) (fun j ↦ (hleb j).2.2)
  have hterm (i : Fin (2 * M)) : |u (pt i.succ) - u (pt i.castSucc)| = 1 := by
    rcases Nat.even_or_odd (i : ℕ) with he | ho
    · simp only [u, indicator_of_mem ((hleb i.castSucc).1 (by simpa using he)),
        indicator_of_notMem ((hleb i.succ).2.1 (by rw [Fin.val_succ]; exact he.add_one)),
        Pi.one_apply, zero_sub, abs_neg, abs_one]
    · simp only [u, indicator_of_notMem ((hleb i.castSucc).2.1 (by simpa using ho)),
        indicator_of_mem ((hleb i.succ).1 (by rw [Fin.val_succ]; exact ho.add_one)),
        Pi.one_apply, sub_zero, abs_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at hsum_le
  dsimp only [u] at hsum_le
  rw [← perimeter_def] at hsum_le
  simpa [Nat.cast_mul, ENNReal.ofReal_mul zero_le_two] using hsum_le

/-- `PaperLib.MeasureTheory.harmonicSquaredIntervals` has infinite perimeter `⊤`. -/
theorem perimeter_harmonicSquaredIntervals :
    perimeter volume (⊤ : Opens ℝ) harmonicSquaredIntervals = ⊤ := by
  rw [eq_top_iff, ← not_lt]
  intro hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (perimeter volume (⊤ : Opens ℝ) harmonicSquaredIntervals).toReal
  have hle := ENNReal.toReal_mono hlt.ne (two_mul_le_perimeter_harmonicSquaredIntervals N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hle
  linarith

end SharpnessWitnesses

end PaperLib.MeasureTheory
