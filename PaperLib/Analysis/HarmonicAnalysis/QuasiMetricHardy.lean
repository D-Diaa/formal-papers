module

public import PaperLib.Analysis.HarmonicAnalysis.AtomicHardy
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General-Family Countable Atomic Hardy Spaces and Bochner Integral Closure

This module develops real-variable `(1, ∞)`-atoms, countable atomic decompositions, membership
`MemFamilyAtomicHardy`, and the extended atomic Hardy norm `eFamilyAtomicHardyNorm` with respect
to an arbitrary family `ℬ : Set (Set X)` of admissible supporting sets (such as quasi-metric balls
on spaces of homogeneous type or open metric balls on pseudometric spaces) for functions taking
values in a real normed space `F` (including `ℝ`, `ℂ`, and general Banach spaces).

It establishes:
1. Complete predicate/norm API, `L¹` embedding, cancellation, almost-everywhere and `L¹` series
   convergence, monotonicity in `ℬ`, seminorm laws, and exact equivalence with `AtomicHardy.lean`
   at `q = ∞` when `ℬ` is the family of positive-radius open metric balls.
2. Countable `ℓ¹`-series completeness (`memFamilyAtomicHardy_tsum_of_summable` and its `L¹`-limit
   telescoping corollary `memFamilyAtomicHardy_of_tendsto_eLpNorm_one`), together with common-set
   parametric integral closure (`memFamilyAtomicHardy_integral_of_common_set`) and measurable
   approximation closure (`memFamilyAtomicHardy_integral_of_approx`).
3. Pointwise almost-everywhere evaluation of `L¹`-valued Bochner integrals and Banach-space
   Bochner integrals embedded continuously into `Lp F 1 μ` (`ae_eval_integral_toLp` and
   `ae_eval_integral_of_continuousLinearMap_toLp`).
4. Nontrivial positive and negative witnesses on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.IsFamilyHardyAtom`, `MeasureTheory.IsFamilyAtomicDecomp`,
  `MeasureTheory.MemFamilyAtomicHardy`, `MeasureTheory.eFamilyAtomicHardyNorm`,
  `MeasureTheory.familyAtomicHardySubmodule`.
* `MeasureTheory.isBallHardyAtom_top_iff_isFamilyHardyAtom`,
  `MeasureTheory.memAtomicHardy_top_iff_memFamilyAtomicHardy`,
  `MeasureTheory.eAtomicHardyNorm_top_eq_eFamilyAtomicHardyNorm`.
* `MeasureTheory.IsFamilyHardyAtom.eLpNorm_one_le`,
  `MeasureTheory.IsFamilyHardyAtom.memFamilyAtomicHardy`,
  `MeasureTheory.IsFamilyHardyAtom.eFamilyAtomicHardyNorm_le_one`,
  `MeasureTheory.IsFamilyAtomicDecomp.hasSum_ae`,
  `MeasureTheory.IsFamilyAtomicDecomp.tendsto_eLpNorm_one_sub_sum`,
  `MeasureTheory.MemFamilyAtomicHardy.integrable`,
  `MeasureTheory.eLpNorm_one_le_eFamilyAtomicHardyNorm`,
  `MeasureTheory.MemFamilyAtomicHardy.integral_eq_zero`,
  `MeasureTheory.not_memFamilyAtomicHardy_of_integral_ne_zero`.
* `MeasureTheory.MemFamilyAtomicHardy.congr_ae`, `MeasureTheory.eFamilyAtomicHardyNorm_congr_ae`,
  `MeasureTheory.MemFamilyAtomicHardy.const_smul`, `MeasureTheory.MemFamilyAtomicHardy.neg`,
  `MeasureTheory.MemFamilyAtomicHardy.add`, `MeasureTheory.MemFamilyAtomicHardy.sub`,
  `MeasureTheory.eFamilyAtomicHardyNorm_add_le`,
  `MeasureTheory.eFamilyAtomicHardyNorm_const_smul_of_ne_zero`,
  `MeasureTheory.eFamilyAtomicHardyNorm_const_smul_of_exists_mem`,
  `MeasureTheory.MemFamilyAtomicHardy.mono_family`,
  `MeasureTheory.eFamilyAtomicHardyNorm_anti_family`.
* `MeasureTheory.memFamilyAtomicHardy_tsum_of_summable`,
  `MeasureTheory.memFamilyAtomicHardy_of_tendsto_eLpNorm_one`,
  `MeasureTheory.memFamilyAtomicHardy_integral_of_common_set`,
  `MeasureTheory.memFamilyAtomicHardy_integral_of_approx`.
* `MeasureTheory.ae_eval_integral_toLp`,
  `MeasureTheory.ae_eval_integral_of_continuousLinearMap_toLp`,
  `MeasureTheory.ae_eval_integral_of_continuousLinearMap_toLp_restrict`.
* `MeasureTheory.FamilyAtomicHardy`, `MeasureTheory.FamilyAtomicHardy.toLpCLM`,
  `MeasureTheory.FamilyAtomicHardy.completeSpace_familyAtomicHardy`.
* `MeasureTheory.exists_memFamilyAtomicHardy_real`,
  `MeasureTheory.exists_integrable_not_memFamilyAtomicHardy_real`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private lemma tsum_enorm_ne_top_of_summable_abs {lam : ℕ → ℝ} (h : Summable fun k ↦ |lam k|) :
    ∑' k, ‖lam k‖ₑ ≠ ∞ := by
  have hnn : Summable fun k ↦ ‖lam k‖₊ :=
    NNReal.summable_coe.1 (by simpa only [coe_nnNorm, Real.norm_eq_abs] using h)
  simpa only [eNorm_eq_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable.2 hnn

private lemma summable_abs_of_tsum_enorm_ne_top {lam : ℕ → ℝ} (h : ∑' k, ‖lam k‖ₑ ≠ ∞) :
    Summable fun k ↦ |lam k| := by
  have hnn : Summable fun k ↦ ‖lam k‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using h)
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.summable_coe.2 hnn

/-! ### 1. General-Family `(1, ∞)`-Atoms and Hardy Space (`def:ha-family-atomic-hardy`) -/

section Defs
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `a : X → F` is a `(1, ∞)`-atom with respect to `(μ, ℬ)` if `a` is Bochner integrable and
supported in some set `B ∈ ℬ` of positive finite `μ`-measure with zero integral and
`eLpNorm a ∞ μ ≤ (μ B)⁻¹`. -/
def IsFamilyHardyAtom (μ : Measure X) (ℬ : Set (Set X)) (a : X → F) : Prop :=
  Integrable a μ ∧ ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞ ∧
    (∀ x ∉ B, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧ eLpNorm a ∞ μ ≤ (μ B)⁻¹

theorem isFamilyHardyAtom_def (μ : Measure X) (ℬ : Set (Set X)) (a : X → F) :
    IsFamilyHardyAtom μ ℬ a = (Integrable a μ ∧ ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞ ∧
      (∀ x ∉ B, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧ eLpNorm a ∞ μ ≤ (μ B)⁻¹) := rfl

@[simp, grind =] theorem isFamilyHardyAtom_iff {μ : Measure X} {ℬ : Set (Set X)} {a : X → F} :
    IsFamilyHardyAtom μ ℬ a ↔ Integrable a μ ∧ ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞ ∧
      (∀ x ∉ B, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧ eLpNorm a ∞ μ ≤ (μ B)⁻¹ := Iff.rfl

/-- Extraction of Bochner integrability from `IsFamilyHardyAtom`. -/
theorem IsFamilyHardyAtom.integrable {μ : Measure X} {ℬ : Set (Set X)} {a : X → F}
    (h : IsFamilyHardyAtom μ ℬ a) : Integrable a μ := h.1

/-- Extraction of vanishing Bochner integral from `IsFamilyHardyAtom`. -/
theorem IsFamilyHardyAtom.integral_eq_zero {μ : Measure X} {ℬ : Set (Set X)} {a : X → F}
    (h : IsFamilyHardyAtom μ ℬ a) : ∫ x, a x ∂μ = 0 :=
  let ⟨_, _, _, _, _, _, hmean, _⟩ := h; hmean

omit [NormedSpace ℝ F] in
private lemma eLpNorm_one_le_eLpNorm_top_mul_of_supp {μ : Measure X} {a : X → F} {B : Set X}
    (ha_meas : AEStronglyMeasurable a μ) (hsupp : ∀ x ∉ B, a x = 0) :
    eLpNorm a 1 μ ≤ eLpNorm a ∞ μ * μ B := by
  have hsub : Function.support a ⊆ B := fun x hx ↦ by by_contra hxB; exact hx (hsupp x hxB)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ.restrict B)
    (f := a) (p := 1) (q := ∞) le_top zero_lt_one
  rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset (p := ∞) ha_meas hsub,
    eLpNorm_restrict_eq_of_support_subset (p := 1) ha_meas hsub] at hcmp
  simpa only [ENNReal.toReal_one, ENNReal.toReal_top, div_self one_ne_zero, div_zero, sub_zero,
    ENNReal.rpow_one] using hcmp

/-- Every general-family `(1, ∞)`-atom satisfies the uniform `L¹` bound `eLpNorm a 1 μ ≤ 1`. -/
theorem IsFamilyHardyAtom.eLpNorm_one_le {μ : Measure X} {ℬ : Set (Set X)} {a : X → F}
    (ha : IsFamilyHardyAtom μ ℬ a) : eLpNorm a 1 μ ≤ 1 := by
  obtain ⟨ha_int, B, _, hB0, hBtop, hsupp, _, hnorm⟩ := ha
  calc eLpNorm a 1 μ ≤ eLpNorm a ∞ μ * μ B := eLpNorm_one_le_eLpNorm_top_mul_of_supp ha_int.1 hsupp
    _ ≤ (μ B)⁻¹ * μ B := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel hB0.ne' hBtop.ne

/-- Negation preserves general-family `(1, ∞)`-atoms. -/
theorem IsFamilyHardyAtom.neg {μ : Measure X} {ℬ : Set (Set X)} {a : X → F}
    (h : IsFamilyHardyAtom μ ℬ a) : IsFamilyHardyAtom μ ℬ (-a) := by
  obtain ⟨ha, B, hB, hB0, hBtop, hsupp, hmean, hnorm⟩ := h
  exact ⟨ha.neg, B, hB, hB0, hBtop, fun x hx ↦ by simp [hsupp x hx],
    by simp [integral_neg, hmean], by simpa only [eLpNorm_neg] using hnorm⟩

/-- Monotonicity of `IsFamilyHardyAtom` under enlarging the family `ℬ`. -/
theorem IsFamilyHardyAtom.mono_family {μ : Measure X} {ℬ₁ ℬ₂ : Set (Set X)} (hℬ : ℬ₁ ⊆ ℬ₂)
    {a : X → F} (h : IsFamilyHardyAtom μ ℬ₁ a) : IsFamilyHardyAtom μ ℬ₂ a :=
  let ⟨ha, B, hB, hrest⟩ := h; ⟨ha, B, hℬ hB, hrest⟩

/-- Whenever `ℬ` contains a set of positive finite `μ`-measure, `0` is a `(1, ∞)`-atom. -/
theorem isFamilyHardyAtom_zero_of_exists_mem {μ : Measure X} {ℬ : Set (Set X)}
    (hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞) : IsFamilyHardyAtom μ ℬ (0 : X → F) := by
  obtain ⟨B, hB, hB0, hBtop⟩ := hmem
  exact ⟨integrable_zero _ _ _, B, hB, hB0, hBtop, fun _ _ ↦ rfl, integral_zero _ _, by simp⟩

/-- A pair `(lam, a)` is a countable atomic Hardy decomposition of `f : X → F` with respect to
`(μ, ℬ)` if `lam ∈ ℓ¹(ℕ; ℝ)`, every `a k` is a `(μ, ℬ)`-atom, and
`f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x`. -/
def IsFamilyAtomicDecomp (μ : Measure X) (ℬ : Set (Set X)) (f : X → F) (lam : ℕ → ℝ)
    (a : ℕ → X → F) : Prop :=
  Summable (fun k ↦ |lam k|) ∧ (∀ k, IsFamilyHardyAtom μ ℬ (a k)) ∧
    (f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x)

theorem isFamilyAtomicDecomp_def (μ : Measure X) (ℬ : Set (Set X)) (f : X → F) (lam : ℕ → ℝ)
    (a : ℕ → X → F) : IsFamilyAtomicDecomp μ ℬ f lam a = (Summable (fun k ↦ |lam k|) ∧
      (∀ k, IsFamilyHardyAtom μ ℬ (a k)) ∧ (f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x)) := rfl

@[simp, grind =] theorem isFamilyAtomicDecomp_iff {μ : Measure X} {ℬ : Set (Set X)} {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} : IsFamilyAtomicDecomp μ ℬ f lam a ↔ Summable (fun k ↦ |lam k|) ∧
      (∀ k, IsFamilyHardyAtom μ ℬ (a k)) ∧ (f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x) := Iff.rfl

/-- Membership in the general-family countable atomic Hardy space `H¹(μ, ℬ)`. -/
def MemFamilyAtomicHardy (μ : Measure X) (ℬ : Set (Set X)) (f : X → F) : Prop :=
  ∃ (lam : ℕ → ℝ) (a : ℕ → X → F), IsFamilyAtomicDecomp μ ℬ f lam a

theorem memFamilyAtomicHardy_def (μ : Measure X) (ℬ : Set (Set X)) (f : X → F) :
    MemFamilyAtomicHardy μ ℬ f = ∃ lam a, IsFamilyAtomicDecomp μ ℬ f lam a := rfl

@[simp, grind =] theorem memFamilyAtomicHardy_iff {μ : Measure X} {ℬ : Set (Set X)} {f : X → F} :
    MemFamilyAtomicHardy μ ℬ f ↔ ∃ lam a, IsFamilyAtomicDecomp μ ℬ f lam a := Iff.rfl

/-- Extended atomic Hardy norm in `[0, ∞]` for `(μ, ℬ)`, defined as the infimum of
`∑' k, ‖lam k‖ₑ` over all countable `(μ, ℬ)`-atomic decompositions of `f` (`∞` when none exist). -/
noncomputable def eFamilyAtomicHardyNorm (μ : Measure X) (ℬ : Set (Set X)) (f : X → F) : ℝ≥0∞ :=
  sInf {S : ℝ≥0∞ | ∃ (lam : ℕ → ℝ) (a : ℕ → X → F),
    IsFamilyAtomicDecomp μ ℬ f lam a ∧ S = ∑' k, ‖lam k‖ₑ}

theorem eFamilyAtomicHardyNorm_def (μ : Measure X) (ℬ : Set (Set X)) (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ f = sInf {S : ℝ≥0∞ | ∃ (lam : ℕ → ℝ) (a : ℕ → X → F),
      IsFamilyAtomicDecomp μ ℬ f lam a ∧ S = ∑' k, ‖lam k‖ₑ} := rfl

/-- Any countable `(μ, ℬ)`-atomic decomposition bounds `eFamilyAtomicHardyNorm` by its `ℓ¹` sum. -/
theorem IsFamilyAtomicDecomp.eFamilyAtomicHardyNorm_le {μ : Measure X} {ℬ : Set (Set X)}
    {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsFamilyAtomicDecomp μ ℬ f lam a) :
    eFamilyAtomicHardyNorm μ ℬ f ≤ ∑' k, ‖lam k‖ₑ := sInf_le ⟨lam, a, h, rfl⟩

/-- `eFamilyAtomicHardyNorm μ ℬ f < ∞` holds if and only if `MemFamilyAtomicHardy μ ℬ f`. -/
theorem eFamilyAtomicHardyNorm_lt_top_iff {μ : Measure X} {ℬ : Set (Set X)} {f : X → F} :
    eFamilyAtomicHardyNorm μ ℬ f < ∞ ↔ MemFamilyAtomicHardy μ ℬ f := by
  rw [eFamilyAtomicHardyNorm_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨lam, a, h, _⟩, _⟩ ↦ ⟨lam, a, h⟩, fun ⟨lam, a, h⟩ ↦
    ⟨∑' k, ‖lam k‖ₑ, ⟨lam, a, h, rfl⟩, (tsum_enorm_ne_top_of_summable_abs h.1).lt_top⟩⟩

/-- `eFamilyAtomicHardyNorm μ ℬ f = ∞` holds if and only if `¬ MemFamilyAtomicHardy μ ℬ f`. -/
theorem eFamilyAtomicHardyNorm_eq_top_iff {μ : Measure X} {ℬ : Set (Set X)} {f : X → F} :
    eFamilyAtomicHardyNorm μ ℬ f = ∞ ↔ ¬ MemFamilyAtomicHardy μ ℬ f := by
  rw [← eFamilyAtomicHardyNorm_lt_top_iff, not_lt, top_le_iff]

end Defs

/-! ### 2. Exact Equivalence with Metric-Ball `(1, ∞)`-Atomic Hardy Space -/

section MetricBallBridge
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Metric-ball `(1, ∞)`-atoms coincide with general-family atoms for the family of positive-radius
open metric balls. -/
theorem isBallHardyAtom_top_iff_isFamilyHardyAtom {μ : Measure X} {a : X → F} :
    IsBallHardyAtom μ ∞ a ↔
      IsFamilyHardyAtom μ {B : Set X | ∃ (c : X) (r : ℝ), 0 < r ∧ B = Metric.ball c r} a := by
  rw [isBallHardyAtom_top_iff, isFamilyHardyAtom_iff]
  exact ⟨fun ⟨ha, c, r, hr, hrest⟩ ↦ ⟨ha, Metric.ball c r, ⟨c, r, hr, rfl⟩, hrest⟩,
    fun ⟨ha, _, ⟨c, r, hr, rfl⟩, hrest⟩ ↦ ⟨ha, c, r, hr, hrest⟩⟩

/-- Metric-ball `(1, ∞)`-atomic decompositions coincide with general-family decompositions for
positive-radius open metric balls. -/
theorem isAtomicHardyDecomp_top_iff_isFamilyAtomicDecomp {μ : Measure X} {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} :
    IsAtomicHardyDecomp μ ∞ f lam a ↔
      IsFamilyAtomicDecomp μ {B : Set X | ∃ (c : X) (r : ℝ), 0 < r ∧ B = Metric.ball c r}
        f lam a := by
  simp only [isAtomicHardyDecomp_iff, isFamilyAtomicDecomp_iff,
    isBallHardyAtom_top_iff_isFamilyHardyAtom]

/-- Metric-ball `MemAtomicHardy μ ∞` coincides with `MemFamilyAtomicHardy` for positive-radius open
metric balls. -/
theorem memAtomicHardy_top_iff_memFamilyAtomicHardy {μ : Measure X} {f : X → F} :
    MemAtomicHardy μ ∞ f ↔
      MemFamilyAtomicHardy μ {B : Set X | ∃ (c : X) (r : ℝ), 0 < r ∧ B = Metric.ball c r} f := by
  simp only [memAtomicHardy_iff, memFamilyAtomicHardy_iff,
    isAtomicHardyDecomp_top_iff_isFamilyAtomicDecomp]

/-- Metric-ball `eAtomicHardyNorm μ ∞` equals `eFamilyAtomicHardyNorm` for positive-radius open
metric balls. -/
theorem eAtomicHardyNorm_top_eq_eFamilyAtomicHardyNorm (μ : Measure X) (f : X → F) :
    eAtomicHardyNorm μ ∞ f =
      eFamilyAtomicHardyNorm μ {B : Set X | ∃ (c : X) (r : ℝ), 0 < r ∧ B = Metric.ball c r} f := by
  simp only [eAtomicHardyNorm_def, eFamilyAtomicHardyNorm_def,
    isAtomicHardyDecomp_top_iff_isFamilyAtomicDecomp]

end MetricBallBridge

/-! ### 3. `L¹` Embedding, Cancellation, and Seminorm Laws (`prop:ha-family-atomic-hardy-basic`) -/

section BasicProperties
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {ℬ : Set (Set X)}

private lemma isFamilyAtomicDecomp_single {a : X → F} (ha : IsFamilyHardyAtom μ ℬ a) :
    IsFamilyAtomicDecomp μ ℬ a (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ a) :=
  ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [show k ≠ 0 by simpa using hk],
    fun _ ↦ ha, Filter.EventuallyEq.of_eq (funext fun _ ↦ by
      rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp)⟩

/-- Every `(μ, ℬ)`-atom belongs to `MemFamilyAtomicHardy μ ℬ` via a single-term decomposition. -/
theorem IsFamilyHardyAtom.memFamilyAtomicHardy {a : X → F} (ha : IsFamilyHardyAtom μ ℬ a) :
    MemFamilyAtomicHardy μ ℬ a := ⟨_, _, isFamilyAtomicDecomp_single ha⟩

/-- Every `(μ, ℬ)`-atom has extended atomic Hardy norm at most `1`. -/
theorem IsFamilyHardyAtom.eFamilyAtomicHardyNorm_le_one {a : X → F}
    (ha : IsFamilyHardyAtom μ ℬ a) : eFamilyAtomicHardyNorm μ ℬ a ≤ 1 :=
  (isFamilyAtomicDecomp_single ha).eFamilyAtomicHardyNorm_le.trans_eq
    (by rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp)

/-- Monotonicity of `IsFamilyAtomicDecomp` under enlarging the family `ℬ`. -/
theorem IsFamilyAtomicDecomp.mono_family {ℬ₁ ℬ₂ : Set (Set X)} (hℬ : ℬ₁ ⊆ ℬ₂) {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsFamilyAtomicDecomp μ ℬ₁ f lam a) :
    IsFamilyAtomicDecomp μ ℬ₂ f lam a := ⟨h.1, fun k ↦ (h.2.1 k).mono_family hℬ, h.2.2⟩

/-- Monotonicity of `MemFamilyAtomicHardy` under enlarging the family `ℬ`. -/
theorem MemFamilyAtomicHardy.mono_family {ℬ₁ ℬ₂ : Set (Set X)} (hℬ : ℬ₁ ⊆ ℬ₂) {f : X → F}
    (hf : MemFamilyAtomicHardy μ ℬ₁ f) : MemFamilyAtomicHardy μ ℬ₂ f :=
  let ⟨lam, a, h⟩ := hf; ⟨lam, a, h.mono_family hℬ⟩

/-- Antitonicity of `eFamilyAtomicHardyNorm` under enlarging the family `ℬ`. -/
theorem eFamilyAtomicHardyNorm_anti_family {ℬ₁ ℬ₂ : Set (Set X)} (hℬ : ℬ₁ ⊆ ℬ₂) (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ₂ f ≤ eFamilyAtomicHardyNorm μ ℬ₁ f :=
  sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.mono_family hℬ, hS⟩

private lemma IsFamilyAtomicDecomp.tsum_eLpNorm_one_le {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) :
    ∑' k, eLpNorm (fun x ↦ lam k • a k x) 1 μ ≤ ∑' k, ‖lam k‖ₑ :=
  _root_.tsum_le_tsum fun k ↦ by
    rw [show (fun x ↦ lam k • a k x) = lam k • a k from rfl, eLpNorm_const_smul]
    exact mul_le_of_le_one_right zero_le (h.2.1 k).eLpNorm_one_le

private lemma IsFamilyAtomicDecomp.tsum_eLpNorm_one_ne_top {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsFamilyAtomicDecomp μ ℬ f lam a) :
    ∑' k, eLpNorm (fun x ↦ lam k • a k x) 1 μ ≠ ∞ :=
  ne_top_of_le_ne_top (tsum_enorm_ne_top_of_summable_abs h.1) h.tsum_eLpNorm_one_le

/-- Cancellation property: every `f ∈ MemFamilyAtomicHardy μ ℬ` has vanishing Bochner integral. -/
theorem MemFamilyAtomicHardy.integral_eq_zero {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) :
    ∫ x, f x ∂μ = 0 := by
  obtain ⟨lam, a, h⟩ := hf
  have hg : ∀ k, Integrable (fun x ↦ lam k • a k x) μ := fun k ↦ (h.2.1 k).integrable.smul (lam k)
  have hsum_norm : Summable fun k ↦ ∫ x, ‖lam k • a k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h.1
    rw [← ENNReal.ofReal_le_ofReal_iff (abs_nonneg _),
      ofReal_integral_norm_eq_lintegral_eNorm (hg k), ← eLpNorm_one_eq_lintegral_eNorm (hg k).1,
      show (fun x ↦ lam k • a k x) = lam k • a k from rfl, eLpNorm_const_smul,
      ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_of_le_one_right zero_le (h.2.1 k).eLpNorm_one_le
  have hterm : ∀ k, ∫ x, lam k • a k x ∂μ = 0 := fun k ↦ by
    rw [integral_smul, (h.2.1 k).integral_eq_zero, smul_zero]
  rw [integral_congr_ae h.2.2, ← integral_tsum_of_summable_integral_norm hg hsum_norm]; simp [hterm]

/-- No function with nonzero Bochner integral belongs to `MemFamilyAtomicHardy μ ℬ`. -/
theorem not_memFamilyAtomicHardy_of_integral_ne_zero {f : X → F} (hint : ∫ x, f x ∂μ ≠ 0) :
    ¬ MemFamilyAtomicHardy μ ℬ f := fun hf ↦ hint hf.integral_eq_zero

/-- Almost-everywhere congruence of `IsFamilyAtomicDecomp`. -/
theorem IsFamilyAtomicDecomp.congr_ae {f g : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) (hfg : f =ᵐ[μ] g) :
    IsFamilyAtomicDecomp μ ℬ g lam a := ⟨h.1, h.2.1, hfg.symm.trans h.2.2⟩

/-- Almost-everywhere congruence of `MemFamilyAtomicHardy`. -/
theorem MemFamilyAtomicHardy.congr_ae {f g : X → F} (hf : MemFamilyAtomicHardy μ ℬ f)
    (hfg : f =ᵐ[μ] g) : MemFamilyAtomicHardy μ ℬ g :=
  let ⟨lam, a, h⟩ := hf; ⟨lam, a, h.congr_ae hfg⟩

/-- Almost-everywhere invariance of `eFamilyAtomicHardyNorm`. -/
theorem eFamilyAtomicHardyNorm_congr_ae {f g : X → F} (hfg : f =ᵐ[μ] g) :
    eFamilyAtomicHardyNorm μ ℬ f = eFamilyAtomicHardyNorm μ ℬ g :=
  le_antisymm (sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.congr_ae hfg.symm, hS⟩)
    (sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.congr_ae hfg, hS⟩)

/-- Scalar multiplication of a general-family atomic decomposition by `c : ℝ`. -/
theorem IsFamilyAtomicDecomp.const_smul {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) (c : ℝ) :
    IsFamilyAtomicDecomp μ ℬ (c • f) (fun k ↦ c * lam k) a := by
  refine ⟨by simpa only [abs_mul] using h.1.mul_left |c|, h.2.1, ?_⟩
  filter_upwards [h.2.2] with x hx
  simp only [Pi.smul_apply, hx, mul_smul, tsum_const_smul'' c]

/-- Closure of `MemFamilyAtomicHardy` under real scalar multiplication. -/
theorem MemFamilyAtomicHardy.const_smul {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) (c : ℝ) :
    MemFamilyAtomicHardy μ ℬ (c • f) :=
  let ⟨lam, a, h⟩ := hf; ⟨fun k ↦ c * lam k, a, h.const_smul c⟩

/-- Closure of `MemFamilyAtomicHardy` under negation. -/
theorem MemFamilyAtomicHardy.neg {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) :
    MemFamilyAtomicHardy μ ℬ (-f) := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℝ)

private lemma eFamilyAtomicHardyNorm_const_smul_le_of_ne_zero {c : ℝ} (hc : c ≠ 0) (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (c • f) ≤ ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f := by
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top)]
  refine le_sInf fun S ⟨lam, a, hdecomp, hS⟩ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top), mul_comm, hS,
    ← ENNReal.tsum_mul_left]
  exact sInf_le ⟨fun k ↦ c * lam k, a, hdecomp.const_smul c, by simp_rw [eNorm_mul]⟩

/-- Symmetry under negation: `eFamilyAtomicHardyNorm μ ℬ (-f) = eFamilyAtomicHardyNorm μ ℬ f`. -/
@[simp] theorem eFamilyAtomicHardyNorm_neg (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (-f) = eFamilyAtomicHardyNorm μ ℬ f := by
  refine le_antisymm ?_ ?_
  · rw [show (-f) = (-1 : ℝ) • f from (neg_one_smul ℝ f).symm]
    simpa using eFamilyAtomicHardyNorm_const_smul_le_of_ne_zero (c := -1) (by norm_num) f
  · conv_lhs => rw [show f = (-1 : ℝ) • (-f) by simp]
    simpa using eFamilyAtomicHardyNorm_const_smul_le_of_ne_zero (c := -1) (by norm_num) (-f)

/-- Unconditional nonzero scalar homogeneity: for `c ≠ 0`,
`eFamilyAtomicHardyNorm μ ℬ (c • f) = ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f`. -/
theorem eFamilyAtomicHardyNorm_const_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (c • f) = ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f := by
  refine le_antisymm (eFamilyAtomicHardyNorm_const_smul_le_of_ne_zero hc f) ?_
  have hinv := eFamilyAtomicHardyNorm_const_smul_le_of_ne_zero (μ := μ) (ℬ := ℬ)
    (inv_ne_zero hc) (c • f)
  rwa [inv_smul_smul₀ hc, eNorm_inv hc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (eNorm_ne_zero.2 hc)) (.inl eNorm_ne_top), mul_comm] at hinv

/-- Whenever `ℬ` contains a set of positive finite `μ`-measure, `0 ∈ MemFamilyAtomicHardy μ ℬ`. -/
theorem memFamilyAtomicHardy_zero_of_exists_mem (hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞) :
    MemFamilyAtomicHardy μ ℬ (0 : X → F) :=
  ⟨0, fun _ ↦ 0, by simp, fun _ ↦ isFamilyHardyAtom_zero_of_exists_mem hmem,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩

/-- Whenever `ℬ` contains a set of positive finite `μ`-measure,
`eFamilyAtomicHardyNorm μ ℬ 0 = 0`. -/
theorem eFamilyAtomicHardyNorm_zero_of_exists_mem (hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞) :
    eFamilyAtomicHardyNorm μ ℬ (0 : X → F) = 0 :=
  le_antisymm (sInf_le ⟨0, fun _ ↦ 0, ⟨by simp, fun _ ↦ isFamilyHardyAtom_zero_of_exists_mem hmem,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩, by simp⟩) zero_le

/-- Positive homogeneity `eFamilyAtomicHardyNorm μ ℬ (c • f) = ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f`
for all `c : ℝ` whenever `ℬ` contains a set of positive finite `μ`-measure. -/
theorem eFamilyAtomicHardyNorm_const_smul_of_exists_mem (hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞)
    (c : ℝ) (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (c • f) = ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eFamilyAtomicHardyNorm_zero_of_exists_mem hmem]
  · exact eFamilyAtomicHardyNorm_const_smul_of_ne_zero hc f

section RCLikeSmul
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- Multiplying a `(μ, ℬ)`-atom by a unit-modulus scalar `u : 𝕜` preserves atomicity. -/
theorem IsFamilyHardyAtom.smul_of_norm_eq_one {a : X → F} (ha : IsFamilyHardyAtom μ ℬ a)
    {u : 𝕜} (hu : ‖u‖ = 1) : IsFamilyHardyAtom μ ℬ (u • a) := by
  obtain ⟨hint, B, hB, hB0, hBtop, hsupp, hmean, htop⟩ := ha
  refine ⟨hint.smul u, B, hB, hB0, hBtop, fun x hx ↦ by simp [hsupp x hx], ?_, ?_⟩
  · have : ∫ x, (u • a) x ∂μ = u • ∫ x, a x ∂μ := integral_smul u a
    rw [this, hmean, smul_zero]
  · rw [eLpNorm_const_smul, ← ofReal_norm, hu, ENNReal.ofReal_one, one_mul]
    exact htop

/-- Scalar multiplication of a general-family atomic decomposition by `c : 𝕜` (`[RCLike 𝕜]`). -/
theorem IsFamilyAtomicDecomp.const_smul_rclike {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) (c : 𝕜) :
    ∃ (lam' : ℕ → ℝ) (a' : ℕ → X → F),
      IsFamilyAtomicDecomp μ ℬ (c • f) lam' a' ∧
        (∑' k, ‖lam' k‖ₑ) = ‖c‖ₑ * ∑' k, ‖lam k‖ₑ := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, a, ⟨by simp, h.2.1, Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩, by simp⟩
  · let u : 𝕜 := (‖c‖ : 𝕜)⁻¹ * c
    have hu : ‖u‖ = 1 := by
      simp [u, norm_mul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
    refine ⟨fun k ↦ ‖c‖ * lam k, fun k ↦ u • a k, ⟨?_, fun k ↦ (h.2.1 k).smul_of_norm_eq_one hu,
      ?_⟩, ?_⟩
    · simpa only [abs_mul, abs_norm] using h.1.mul_left ‖c‖
    · filter_upwards [h.2.2] with x hx
      have hc_eq : (‖c‖ : ℝ) • u = c := by
        rw [RCLike.real_smul_eq_coe_mul]
        dsimp only [u]
        rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hc), one_mul]
      have hterm : ∀ k, (‖c‖ * lam k) • (u • a k) x = c • (lam k • a k x) := fun k ↦ by
        simp only [Pi.smul_apply, mul_smul]
        rw [smul_comm (lam k) u, ← smul_assoc, hc_eq]
      simp_rw [hterm, Pi.smul_apply, hx]
      exact (tsum_const_smul'' c).symm
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [eNorm_mul, Real.eNorm_eq_ofReal (norm_nonneg c), ofReal_norm]

/-- Closure of `MemFamilyAtomicHardy` under scalar multiplication by `c : 𝕜` (`[RCLike 𝕜]`). -/
theorem MemFamilyAtomicHardy.const_smul_rclike {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f)
    (c : 𝕜) : MemFamilyAtomicHardy μ ℬ (c • f) := by
  obtain ⟨lam, a, h⟩ := hf
  obtain ⟨lam', a', h', _⟩ := h.const_smul_rclike c
  exact ⟨lam', a', h'⟩

private lemma eFamilyAtomicHardyNorm_const_smul_rclike_le_of_ne_zero {c : 𝕜} (hc : c ≠ 0)
    (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (c • f) ≤ ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f := by
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top)]
  refine le_sInf fun S ⟨lam, a, hdecomp, hS⟩ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top), mul_comm, hS]
  obtain ⟨lam', a', h', hsum⟩ := hdecomp.const_smul_rclike c
  exact sInf_le ⟨lam', a', h', hsum.symm⟩

/-- Unconditional nonzero scalar homogeneity over `[RCLike 𝕜]`: for `c ≠ 0`,
`eFamilyAtomicHardyNorm μ ℬ (c • f) = ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f`. -/
theorem eFamilyAtomicHardyNorm_const_smul_rclike_of_ne_zero {c : 𝕜} (hc : c ≠ 0) (f : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (c • f) = ‖c‖ₑ * eFamilyAtomicHardyNorm μ ℬ f := by
  refine le_antisymm (eFamilyAtomicHardyNorm_const_smul_rclike_le_of_ne_zero hc f) ?_
  have hinv := eFamilyAtomicHardyNorm_const_smul_rclike_le_of_ne_zero (μ := μ) (ℬ := ℬ)
    (inv_ne_zero hc) (c • f)
  rwa [inv_smul_smul₀ hc, eNorm_inv hc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (eNorm_ne_zero.2 hc)) (.inl eNorm_ne_top), mul_comm] at hinv

end RCLikeSmul

section CompleteSpace
variable [CompleteSpace F]

/-- Almost-everywhere unconditional summability of a general-family atomic decomposition. -/
theorem IsFamilyAtomicDecomp.summable_ae {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) : ∀ᵐ x ∂μ, Summable (fun k ↦ lam k • a k x) := by
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl h.tsum_eLpNorm_one_ne_top]
    with x hx using hx.of_norm

/-- Almost-everywhere `HasSum` convergence of a general-family atomic decomposition to `f`. -/
theorem IsFamilyAtomicDecomp.hasSum_ae {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) : ∀ᵐ x ∂μ, HasSum (fun k ↦ lam k • a k x) (f x) := by
  filter_upwards [h.summable_ae, h.2.2] with x hsx hfx using hfx ▸ hsx.hasSum

private lemma IsFamilyAtomicDecomp.exists_lp_sum {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) :
    ∃ L : ℕ → Lp F 1 μ, Summable L ∧ (∀ k, ‖L k‖ₑ = eLpNorm (fun x ↦ lam k • a k x) 1 μ) ∧
      (∀ᵐ x ∂μ, ∀ k, (L k) x = lam k • a k x) ∧ (⇑(∑' k, L k) =ᵐ[μ] f) := by
  have hg : ∀ k, Integrable (fun x ↦ lam k • a k x) μ := fun k ↦ (h.2.1 k).integrable.smul (lam k)
  let L : ℕ → Lp F 1 μ := fun k ↦ (memLp_one_iff_integrable.2 (hg k)).toLp _
  have hLn : ∀ k, ‖L k‖ₑ = eLpNorm (fun x ↦ lam k • a k x) 1 μ := fun k ↦
    Lp.eNorm_toLp (memLp_one_iff_integrable.2 (hg k))
  have hL_norm : ∑' k, ‖L k‖ₑ ≠ ∞ := by simpa only [hLn] using h.tsum_eLpNorm_one_ne_top
  have hLk : ∀ᵐ x ∂μ, ∀ k, (L k) x = lam k • a k x :=
    ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hg k))
  refine ⟨L, Summable.of_eNorm hL_norm, hLn, hLk, ?_⟩
  filter_upwards [Lp.coeFn_tsum hL_norm, hLk, h.2.2] with x hx hxk hfx
  rw [hx, hfx]; exact tsum_congr hxk

/-- Unconditional `L¹` convergence along `Finset ℕ` for general-family atomic decompositions. -/
theorem IsFamilyAtomicDecomp.tendsto_eLpNorm_one_sub_sum {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsFamilyAtomicDecomp μ ℬ f lam a) :
    Tendsto (fun s : Finset ℕ ↦ eLpNorm (fun x ↦ f x - ∑ k ∈ s, lam k • a k x) 1 μ)
      atTop (𝓝 0) := by
  obtain ⟨L, hL_sum, _, hLk, hcoe_tsum⟩ := h.exists_lp_sum
  have hh : Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, L k) atTop (𝓝 (∑' k, L k)) := hL_sum.hasSum
  have htend0 : Tendsto (fun s : Finset ℕ ↦ (∑' k, L k) - ∑ k ∈ s, L k) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, L k)).sub hh
  have htend1 : Tendsto (fun s : Finset ℕ ↦ ‖(∑' k, L k) - ∑ k ∈ s, L k‖ₑ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp F 1 μ)).comp htend0
  refine htend1.congr fun s ↦ ?_
  rw [Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (∑' k, L k) (∑ k ∈ s, L k), hcoe_tsum,
    Lp.coeFn_fun_finsetSum s L, hLk] with x hsub hxf hfin hxk
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hxf, hfin]; exact congrArg (f x - ·) (Finset.sum_congr rfl fun k _ ↦ hxk k)

/-- Bochner integrability of a function admitting a general-family atomic decomposition. -/
theorem IsFamilyAtomicDecomp.integrable {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) : Integrable f μ := by
  obtain ⟨L, _, _, _, hcoe_tsum⟩ := h.exists_lp_sum
  exact (memLp_one_iff_integrable.1 (Lp.memLp (∑' k, L k))).congr hcoe_tsum

/-- `L¹` norm bound `eLpNorm f 1 μ ≤ ∑' k, ‖lam k‖ₑ` for general-family atomic decompositions. -/
theorem IsFamilyAtomicDecomp.eLpNorm_one_le {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsFamilyAtomicDecomp μ ℬ f lam a) : eLpNorm f 1 μ ≤ ∑' k, ‖lam k‖ₑ := by
  obtain ⟨L, _, hLn, _, hcoe_tsum⟩ := h.exists_lp_sum
  rw [← eLpNorm_congr_ae hcoe_tsum, ← Lp.eNorm_def]
  exact eNorm_tsum_le_tsum_eNorm.trans (by simpa only [hLn] using h.tsum_eLpNorm_one_le)

/-- Every function in `MemFamilyAtomicHardy μ ℬ` is Bochner integrable. -/
theorem MemFamilyAtomicHardy.integrable {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) :
    Integrable f μ := let ⟨_, _, h⟩ := hf; h.integrable

/-- Unconditional `L¹` embedding inequality `eLpNorm f 1 μ ≤ eFamilyAtomicHardyNorm μ ℬ f`. -/
theorem eLpNorm_one_le_eFamilyAtomicHardyNorm (f : X → F) :
    eLpNorm f 1 μ ≤ eFamilyAtomicHardyNorm μ ℬ f :=
  le_sInf fun _ ⟨_, _, h, hS⟩ ↦ hS ▸ h.eLpNorm_one_le

/-- Subadditivity (triangle inequality) of `eFamilyAtomicHardyNorm`. -/
theorem eFamilyAtomicHardyNorm_add_le (f g : X → F) :
    eFamilyAtomicHardyNorm μ ℬ (f + g) ≤
      eFamilyAtomicHardyNorm μ ℬ f + eFamilyAtomicHardyNorm μ ℬ g := by
  rw [eFamilyAtomicHardyNorm_def, eFamilyAtomicHardyNorm_def, eFamilyAtomicHardyNorm_def,
    ENNReal.sInf_add]
  refine le_iInf₂ fun S₁ ⟨lam₁, a₁, hf, hS₁⟩ ↦ ?_
  rw [ENNReal.add_sInf]; refine le_iInf₂ fun S₂ ⟨lam₂, a₂, hg, hS₂⟩ ↦ ?_
  let lam : ℕ → ℝ := fun n ↦ if n % 2 = 0 then lam₁ (n / 2) else lam₂ (n / 2)
  let a : ℕ → X → F := fun n ↦ if n % 2 = 0 then a₁ (n / 2) else a₂ (n / 2)
  have hlam_even (k : ℕ) : lam (2 * k) = lam₁ k := by
    simp [lam, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have hlam_odd (k : ℕ) : lam (2 * k + 1) = lam₂ k := by
    simp [lam, show (2 * k + 1) / 2 = k by omega]
  have ha_even (k : ℕ) : a (2 * k) = a₁ k := by
    simp [a, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have ha_odd (k : ℕ) : a (2 * k + 1) = a₂ k := by simp [a, show (2 * k + 1) / 2 = k by omega]
  have hsum_lam : Summable (fun n ↦ |lam n|) :=
    Summable.even_add_odd (by simpa only [hlam_even] using hf.1)
      (by simpa only [hlam_odd] using hg.1)
  have hatom : ∀ n, IsFamilyHardyAtom μ ℬ (a n) := fun n ↦ by
    dsimp [a]; split_ifs <;> [exact hf.2.1 _; exact hg.2.1 _]
  have hae : f + g =ᵐ[μ] fun x ↦ ∑' n, lam n • a n x := by
    filter_upwards [hf.2.2, hg.2.2, hf.summable_ae, hg.summable_ae] with x hfx hgx hs₁ hs₂
    simp only [Pi.add_apply, hfx, hgx]
    rw [← tsum_even_add_odd (f := fun n ↦ lam n • a n x)
      (by simpa only [hlam_even, ha_even] using hs₁) (by simpa only [hlam_odd, ha_odd] using hs₂)]
    simp_rw [hlam_even, ha_even, hlam_odd, ha_odd]
  refine sInf_le ⟨lam, a, ⟨hsum_lam, hatom, hae⟩, ?_⟩
  rw [hS₁, hS₂, ← tsum_even_add_odd (f := fun n ↦ ‖lam n‖ₑ)
    CompleteLattice.summable CompleteLattice.summable]
  simp_rw [hlam_even, hlam_odd]

/-- Closure of `MemFamilyAtomicHardy` under addition. -/
theorem MemFamilyAtomicHardy.add {f g : X → F} (hf : MemFamilyAtomicHardy μ ℬ f)
    (hg : MemFamilyAtomicHardy μ ℬ g) : MemFamilyAtomicHardy μ ℬ (f + g) := by
  rw [← eFamilyAtomicHardyNorm_lt_top_iff] at hf hg ⊢
  exact (eFamilyAtomicHardyNorm_add_le f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)

/-- Closure of `MemFamilyAtomicHardy` under subtraction. -/
theorem MemFamilyAtomicHardy.sub {f g : X → F} (hf : MemFamilyAtomicHardy μ ℬ f)
    (hg : MemFamilyAtomicHardy μ ℬ g) : MemFamilyAtomicHardy μ ℬ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable (F μ ℬ) in
/-- The `ℝ`-submodule of countable `(μ, ℬ)`-atomic Hardy functions whenever `ℬ` contains a set of
positive finite `μ`-measure. -/
noncomputable def familyAtomicHardySubmodule (hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞) :
    Submodule ℝ (X → F) where
  carrier := {f | MemFamilyAtomicHardy μ ℬ f}
  zero_mem' := memFamilyAtomicHardy_zero_of_exists_mem hmem
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =] theorem mem_familyAtomicHardySubmodule_iff {hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞}
    {f : X → F} :
    f ∈ familyAtomicHardySubmodule F μ ℬ hmem ↔ MemFamilyAtomicHardy μ ℬ f := Iff.rfl

end CompleteSpace
end BasicProperties

/-! ### 4. Countable `ℓ¹`-Series Completeness and Integral Closure (`thm:ha-family-hardy-tsum`) -/

section CompletenessAndIntegralClosure
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {ℬ : Set (Set X)}

private lemma exists_decomp_tsum_le_add {f : X → F} (hf : eFamilyAtomicHardyNorm μ ℬ f < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (lam : ℕ → ℝ) (a : ℕ → X → F), IsFamilyAtomicDecomp μ ℬ f lam a ∧
      ∑' k, ‖lam k‖ₑ ≤ eFamilyAtomicHardyNorm μ ℬ f + ε := by
  have hlt : eFamilyAtomicHardyNorm μ ℬ f < eFamilyAtomicHardyNorm μ ℬ f + ε :=
    ENNReal.lt_add_right hf.ne hε.ne'
  rw [eFamilyAtomicHardyNorm_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨lam, a, hdec, rfl⟩, hle⟩ := hlt
  exact ⟨lam, a, hdec, hle.le⟩

private lemma ennreal_le_of_forall_pos_add {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → a ≤ b + ε) : a ≤ b := by
  by_contra hgt
  rw [not_le] at hgt
  rcases eq_or_ne a ∞ with rfl | ha
  · exact (ENNReal.add_lt_top.2 ⟨hb.lt_top, ENNReal.one_lt_top⟩).not_ge
      (h 1 one_pos ENNReal.one_ne_top)
  · have hpos : 0 < a - b := tsub_pos_of_lt hgt
    have hlt_sub : (a - b) / 2 < a - b :=
      ENNReal.half_lt_self hpos.ne' (tsub_le_self.trans_lt ha.lt_top).ne
    have hε0 : 0 < (a - b) / 2 := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
    have hεtop : (a - b) / 2 ≠ ∞ :=
      ((hlt_sub.le.trans tsub_le_self).trans_lt ha.lt_top).ne
    have hle := h ((a - b) / 2) hε0 hεtop
    have hlt' : b + (a - b) / 2 < a := by
      calc b + (a - b) / 2 < b + (a - b) := ENNReal.add_lt_add_left hb hlt_sub
        _ = a := add_tsub_cancel_of_le hgt.le
    exact hlt'.not_ge hle

variable [CompleteSpace F]

/-- Countable `ℓ¹`-series completeness of `H¹(μ, ℬ)`: if
`∑' n, eFamilyAtomicHardyNorm μ ℬ (f n) < ∞` and `g =ᵐ[μ] fun x ↦ ∑' n, f n x`, then
`g ∈ MemFamilyAtomicHardy μ ℬ` with subadditive norm bound
`eFamilyAtomicHardyNorm μ ℬ g ≤ ∑' n, eFamilyAtomicHardyNorm μ ℬ (f n)`. -/
theorem memFamilyAtomicHardy_tsum_of_summable {f : ℕ → X → F} {g : X → F}
    (hsum : ∑' n, eFamilyAtomicHardyNorm μ ℬ (f n) < ∞)
    (hg : g =ᵐ[μ] fun x ↦ ∑' n, f n x) :
    MemFamilyAtomicHardy μ ℬ g ∧
      eFamilyAtomicHardyNorm μ ℬ g ≤ ∑' n, eFamilyAtomicHardyNorm μ ℬ (f n) := by
  have hfn_lt : ∀ n, eFamilyAtomicHardyNorm μ ℬ (f n) < ∞ := fun n ↦
    (le_tsum (fun k ↦ eFamilyAtomicHardyNorm μ ℬ (f k)) n).trans_lt hsum
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      MemFamilyAtomicHardy μ ℬ g ∧
        eFamilyAtomicHardyNorm μ ℬ g ≤ (∑' n, eFamilyAtomicHardyNorm μ ℬ (f n)) + ε := by
    intro ε hε hε_top
    have hεn_pos : ∀ n : ℕ, 0 < ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦
      ENNReal.mul_pos hε.ne' (ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) _)
    have hchoice : ∀ n, ∃ (lam : ℕ → ℝ) (a : ℕ → X → F),
        IsFamilyAtomicDecomp μ ℬ (f n) lam a ∧
          ∑' k, ‖lam k‖ₑ ≤ eFamilyAtomicHardyNorm μ ℬ (f n) + ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      fun n ↦ exists_decomp_tsum_le_add (hfn_lt n) (hεn_pos n)
    choose lam a hdec hcost using hchoice
    let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
    let lam' : ℕ → ℝ := fun m ↦ lam (e.symm m).1 (e.symm m).2
    let a' : ℕ → X → F := fun m ↦ a (e.symm m).1 (e.symm m).2
    have htsum_eq : ∑' m, ‖lam' m‖ₑ = ∑' n, ∑' k, ‖lam n k‖ₑ := by
      rw [← e.tsum_eq (fun m ↦ ‖lam' m‖ₑ)]
      simpa only [lam', e.symm_apply_apply] using tsum_prod (f := fun n k ↦ ‖lam n k‖ₑ)
    have htsum_le : ∑' m, ‖lam' m‖ₑ ≤ (∑' n, eFamilyAtomicHardyNorm μ ℬ (f n)) + ε := by
      rw [htsum_eq]
      calc ∑' n, ∑' k, ‖lam n k‖ₑ
          ≤ ∑' n, (eFamilyAtomicHardyNorm μ ℬ (f n) + ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :=
            _root_.tsum_le_tsum hcost
        _ = (∑' n, eFamilyAtomicHardyNorm μ ℬ (f n)) + ∑' n, ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
            tsum_add
        _ = (∑' n, eFamilyAtomicHardyNorm μ ℬ (f n)) + ε := by
            congr 1
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
              ENNReal.one_sub_inv_two, inv_inv,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    have htsum_ne_top : ∑' m, ‖lam' m‖ₑ ≠ ∞ :=
      (htsum_le.trans_lt (ENNReal.add_lt_top.2 ⟨hsum, hε_top.lt_top⟩)).ne
    have hlam'_sum : Summable fun m ↦ |lam' m| := summable_abs_of_tsum_enorm_ne_top htsum_ne_top
    have ha'_atom : ∀ m, IsFamilyHardyAtom μ ℬ (a' m) := fun m ↦ (hdec _).2.1 _
    have htsum_eLp_ne_top : ∑' m, eLpNorm (fun x ↦ lam' m • a' m x) 1 μ ≠ ∞ := by
      refine ne_top_of_le_ne_top htsum_ne_top (_root_.tsum_le_tsum fun m ↦ ?_)
      rw [show (fun x ↦ lam' m • a' m x) = lam' m • a' m from rfl, eLpNorm_const_smul]
      exact mul_le_of_le_one_right zero_le (ha'_atom m).eLpNorm_one_le
    have hae_sum_m : ∀ᵐ x ∂μ, Summable fun m ↦ lam' m • a' m x := by
      filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl htsum_eLp_ne_top]
        with x hx using hx.of_norm
    have hae_all_f : ∀ᵐ x ∂μ, ∀ n, f n x = ∑' k, lam n k • a n k x :=
      ae_all_iff.2 fun n ↦ (hdec n).2.2
    have hae_all_sum : ∀ᵐ x ∂μ, ∀ n, Summable fun k ↦ lam n k • a n k x :=
      ae_all_iff.2 fun n ↦ (hdec n).summable_ae
    have hae_g : g =ᵐ[μ] fun x ↦ ∑' m, lam' m • a' m x := by
      filter_upwards [hg, hae_sum_m, hae_all_f, hae_all_sum] with x hgx hsm hf_eq hsk
      rw [hgx, ← e.tsum_eq (fun m ↦ lam' m • a' m x)]
      have hprod_sum : Summable (fun p : ℕ × ℕ ↦ lam p.1 p.2 • a p.1 p.2 x) := by
        simpa only [Function.comp_def, lam', a', e.symm_apply_apply] using
          (e.summable_iff (f := fun m ↦ lam' m • a' m x)).2 hsm
      have hprod_eq : (∑' p : ℕ × ℕ, lam p.1 p.2 • a p.1 p.2 x) =
          ∑' n, ∑' k, lam n k • a n k x := hprod_sum.tsum_prod' hsk
      simp only [lam', a', e.symm_apply_apply]
      rw [hprod_eq]
      exact tsum_congr hf_eq
    have hdec_g : IsFamilyAtomicDecomp μ ℬ g lam' a' := ⟨hlam'_sum, ha'_atom, hae_g⟩
    exact ⟨⟨lam', a', hdec_g⟩, hdec_g.eFamilyAtomicHardyNorm_le.trans htsum_le⟩
  exact ⟨(hbound 1 one_pos ENNReal.one_ne_top).1,
    ennreal_le_of_forall_pos_add hsum.ne fun ε hε hε_top ↦ (hbound ε hε hε_top).2⟩

/-- `L¹`-limit telescoping completeness of `H¹(μ, ℬ)`: if `g_seq n → g` in `L¹(μ)`,
`g_seq 0 ∈ MemFamilyAtomicHardy μ ℬ`, and
`∑' n, eFamilyAtomicHardyNorm μ ℬ (g_seq (n + 1) - g_seq n) < ∞`, then
`g ∈ MemFamilyAtomicHardy μ ℬ` with norm bound
`eFamilyAtomicHardyNorm μ ℬ g ≤ eFamilyAtomicHardyNorm μ ℬ (g_seq 0) + ∑' n, ...`. -/
theorem memFamilyAtomicHardy_of_tendsto_eLpNorm_one {g_seq : ℕ → X → F} {g : X → F}
    (hg0 : MemFamilyAtomicHardy μ ℬ (g_seq 0))
    (hdiff : ∑' n, eFamilyAtomicHardyNorm μ ℬ (fun x ↦ g_seq (n + 1) x - g_seq n x) < ∞)
    (htend : Tendsto (fun n ↦ eLpNorm (fun x ↦ g_seq n x - g x) 1 μ) atTop (𝓝 0)) :
    MemFamilyAtomicHardy μ ℬ g ∧
      eFamilyAtomicHardyNorm μ ℬ g ≤
        eFamilyAtomicHardyNorm μ ℬ (g_seq 0) +
          ∑' n, eFamilyAtomicHardyNorm μ ℬ (fun x ↦ g_seq (n + 1) x - g_seq n x) := by
  let d : ℕ → X → F := fun n ↦
    match n with
    | 0 => g_seq 0
    | k + 1 => fun x ↦ g_seq (k + 1) x - g_seq k x
  have hsum_d_eq : ∑' n, eFamilyAtomicHardyNorm μ ℬ (d n) =
      eFamilyAtomicHardyNorm μ ℬ (g_seq 0) +
        ∑' n, eFamilyAtomicHardyNorm μ ℬ (fun x ↦ g_seq (n + 1) x - g_seq n x) :=
    tsum_eq_zero_add' CompleteLattice.summable
  have hsum_d : ∑' n, eFamilyAtomicHardyNorm μ ℬ (d n) < ∞ := by
    rw [hsum_d_eq]
    exact ENNReal.add_lt_top.2 ⟨eFamilyAtomicHardyNorm_lt_top_iff.2 hg0, hdiff⟩
  have hd_int : ∀ n, Integrable (d n) μ := fun n ↦
    (eFamilyAtomicHardyNorm_lt_top_iff.1
      ((le_tsum (fun k ↦ eFamilyAtomicHardyNorm μ ℬ (d k)) n).trans_lt hsum_d)).integrable
  let D : ℕ → Lp F 1 μ := fun n ↦ (memLp_one_iff_integrable.2 (hd_int n)).toLp (d n)
  have hD_norm : ∑' n, ‖D n‖ₑ ≠ ∞ := by
    have hle : ∑' n, ‖D n‖ₑ ≤ ∑' n, eFamilyAtomicHardyNorm μ ℬ (d n) :=
      _root_.tsum_le_tsum fun n ↦ by
        rw [Lp.eNorm_toLp (memLp_one_iff_integrable.2 (hd_int n))]
        exact eLpNorm_one_le_eFamilyAtomicHardyNorm (d n)
    exact (hle.trans_lt hsum_d).ne
  have hD_sum : Summable D := Summable.of_eNorm hD_norm
  have hD_coe : ∀ᵐ x ∂μ, ∀ n, (D n) x = d n x :=
    ae_all_iff.2 fun n ↦ MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hd_int n))
  have htsum_coe : ⇑(∑' n, D n) =ᵐ[μ] fun x ↦ ∑' n, d n x := by
    filter_upwards [Lp.coeFn_tsum hD_norm, hD_coe] with x hx hxn
    rw [hx]; exact tsum_congr hxn
  have htele : ∀ N x, ∑ n ∈ range (N + 1), d n x = g_seq N x := fun N x ↦ by
    induction N with
    | zero => simp [d]
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [d]; abel
  have hpartial_ae : ∀ N, (⇑(∑ n ∈ range (N + 1), D n) : X → F) =ᵐ[μ] g_seq N := fun N ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum (range (N + 1)) D, hD_coe] with x hfin hxn
    rw [hfin, Finset.sum_congr rfl fun n _ ↦ hxn n, htele]
  have hgseq_meas : ∀ N, AEStronglyMeasurable (g_seq N) μ := fun N ↦
    (Lp.aestronglyMeasurable _).congr (hpartial_ae N)
  have hg_meas : AEStronglyMeasurable g μ := by
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
    have hsub_meas : AEStronglyMeasurable (fun x ↦ g_seq N x - g x) μ := by
      by_contra hnm
      have htop : eLpNorm (fun x ↦ g_seq N x - g x) 1 μ = ∞ :=
        eLpNorm_of_not_aestronglyMeasurable hnm
      exact (htop ▸ hN).not_ge le_top
    have hrew : g = fun x ↦ g_seq N x - (g_seq N x - g x) := by ext x; abel
    rw [hrew]
    exact (hgseq_meas N).sub hsub_meas
  have hD_tend : Tendsto (fun N ↦ eLpNorm (fun x ↦ g_seq N x - (∑' n, D n) x) 1 μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ (∑ n ∈ range (N + 1), D n) - ∑' n, D n) atTop (𝓝 0) := by
      have h0 := hD_sum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
      simpa [sub_self] using h0.sub (tendsto_const_nhds (x := ∑' n, D n))
    have h2 : Tendsto (fun N ↦ ‖(∑ n ∈ range (N + 1), D n) - ∑' n, D n‖ₑ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp F 1 μ)).comp h1
    refine h2.congr fun N ↦ ?_
    rw [Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ n ∈ range (N + 1), D n) (∑' n, D n), hpartial_ae N]
      with x hsub hp
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, hp]
  have hdiff_zero : eLpNorm (fun x ↦ g x - (∑' n, D n) x) 1 μ = 0 := by
    have hle : ∀ N, eLpNorm (fun x ↦ g x - (∑' n, D n) x) 1 μ ≤
        eLpNorm (fun x ↦ g_seq N x - g x) 1 μ +
          eLpNorm (fun x ↦ g_seq N x - (∑' n, D n) x) 1 μ := fun N ↦ by
      have hrew : (fun x ↦ g x - (∑' n, D n) x) =
          (fun x ↦ -(g_seq N x - g x)) + (fun x ↦ g_seq N x - (∑' n, D n) x) := by
        ext x; simp only [Pi.add_apply]; abel
      rw [hrew]
      refine (eLpNorm_add_le (f := fun x ↦ -(g_seq N x - g x))
        (g := fun x ↦ g_seq N x - (∑' n, D n) x) (p := 1) (μ := μ) le_rfl).trans_eq ?_
      rw [show (fun x ↦ -(g_seq N x - g x)) = -(fun x ↦ g_seq N x - g x) from rfl, eLpNorm_neg]
    have hlim_sum : Tendsto (fun N ↦ eLpNorm (fun x ↦ g_seq N x - g x) 1 μ +
        eLpNorm (fun x ↦ g_seq N x - (∑' n, D n) x) 1 μ) atTop (𝓝 0) := by
      simpa only [add_zero] using htend.add hD_tend
    exact le_antisymm (ge_of_tendsto hlim_sum (Eventually.of_forall hle)) zero_le
  have hg_ae_D : g =ᵐ[μ] ⇑(∑' n, D n) := by
    have h0 := (eLpNorm_eq_zero_iff one_ne_zero).1 hdiff_zero
    filter_upwards [h0] with x hx
    exact sub_eq_zero.1 hx
  simpa only [hsum_d_eq] using
    memFamilyAtomicHardy_tsum_of_summable hsum_d (hg_ae_D.trans htsum_coe)

/-- Measurable-approximation integral closure in `H¹(μ, ℬ)`: if a sequence `S : ℕ → X → F` converges
to `x ↦ ∫ u, K u x ∂μ_Ω` in `L¹(μ)` with `S 0 ∈ MemFamilyAtomicHardy μ ℬ` and summable
`H¹`-increments `∑' n, eFamilyAtomicHardyNorm μ ℬ (S (n + 1) - S n) < ∞`, then
`x ↦ ∫ u, K u x ∂μ_Ω` belongs to `MemFamilyAtomicHardy μ ℬ` with the telescoping norm bound. -/
theorem memFamilyAtomicHardy_integral_of_approx {Ω : Type*} [MeasurableSpace Ω]
    {μ_Ω : Measure Ω} {K : Ω → X → F} {S : ℕ → X → F}
    (hS0 : MemFamilyAtomicHardy μ ℬ (S 0))
    (hdiff : ∑' n, eFamilyAtomicHardyNorm μ ℬ (fun x ↦ S (n + 1) x - S n x) < ∞)
    (htend : Tendsto (fun n ↦ eLpNorm (fun x ↦ S n x - ∫ u, K u x ∂μ_Ω) 1 μ) atTop (𝓝 0)) :
    MemFamilyAtomicHardy μ ℬ (fun x ↦ ∫ u, K u x ∂μ_Ω) ∧
      eFamilyAtomicHardyNorm μ ℬ (fun x ↦ ∫ u, K u x ∂μ_Ω) ≤
        eFamilyAtomicHardyNorm μ ℬ (S 0) +
          ∑' n, eFamilyAtomicHardyNorm μ ℬ (fun x ↦ S (n + 1) x - S n x) :=
  memFamilyAtomicHardy_of_tendsto_eLpNorm_one hS0 hdiff htend

end CompletenessAndIntegralClosure

section CommonSetIntegralClosure
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {ℬ : Set (Set X)}

/-- Integral closure of a measurable family of `(μ, ℬ)`-scaled atoms supported in a **common**
admissible set `B ∈ ℬ`: if `a : Ω → X → F` is jointly `AEStronglyMeasurable` on `μ_Ω.prod μ`,
supported in `B ∈ ℬ` (`0 < μ B < ∞`), has vanishing `μ`-integral for `μ_Ω`-a.e. `u`, and satisfies
`∀ᵐ u ∂μ_Ω, eLpNorm (a u) ∞ μ ≤ M u * (μ B)⁻¹` with `∫⁻ u, M u ∂μ_Ω < ∞`, then
`fun x ↦ ∫ u, a u x ∂μ_Ω` belongs to `MemFamilyAtomicHardy μ ℬ` with extended norm at most
`∫⁻ u, M u ∂μ_Ω`. -/
theorem memFamilyAtomicHardy_integral_of_common_set {Ω : Type*} [MeasurableSpace Ω]
    {μ_Ω : Measure Ω} [SFinite μ_Ω] [SFinite μ] {a : Ω → X → F} {B : Set X} {M : Ω → ℝ≥0∞}
    (hB : B ∈ ℬ) (hB0 : 0 < μ B) (hBtop : μ B < ∞)
    (ha_meas : AEStronglyMeasurable (Function.uncurry a) (μ_Ω.prod μ))
    (ha_supp : ∀ u, ∀ x ∉ B, a u x = 0)
    (ha_mean : ∀ᵐ u ∂μ_Ω, ∫ x, a u x ∂μ = 0)
    (hM_meas : AEMeasurable M μ_Ω) (hM_int : ∫⁻ u, M u ∂μ_Ω < ∞)
    (ha_bound : ∀ᵐ u ∂μ_Ω, eLpNorm (a u) ∞ μ ≤ M u * (μ B)⁻¹) :
    MemFamilyAtomicHardy μ ℬ (fun x ↦ ∫ u, a u x ∂μ_Ω) ∧
      eFamilyAtomicHardyNorm μ ℬ (fun x ↦ ∫ u, a u x ∂μ_Ω) ≤ ∫⁻ u, M u ∂μ_Ω := by
  let g : X → F := fun x ↦ ∫ u, a u x ∂μ_Ω
  let C : ℝ≥0∞ := ∫⁻ u, M u ∂μ_Ω
  have hg_supp : ∀ x ∉ B, g x = 0 := fun x hx ↦
    integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ha_supp u x hx)
  have hslice_eLp1 : ∀ᵐ u ∂μ_Ω, ∫⁻ x, ‖a u x‖ₑ ∂μ ≤ M u := by
    filter_upwards [ha_meas.prodMk_left, ha_bound] with u hum hub
    rw [← eLpNorm_one_eq_lintegral_eNorm (f := a u) hum]
    calc eLpNorm (a u) 1 μ ≤ eLpNorm (a u) ∞ μ * μ B :=
          eLpNorm_one_le_eLpNorm_top_mul_of_supp hum (ha_supp u)
      _ ≤ (M u * (μ B)⁻¹) * μ B := by gcongr
      _ = M u * ((μ B)⁻¹ * μ B) := mul_assoc _ _ _
      _ = M u := by rw [ENNReal.inv_mul_cancel hB0.ne' hBtop.ne, mul_one]
  have hprod_int : Integrable (Function.uncurry a) (μ_Ω.prod μ) := by
    refine ⟨ha_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ ha_meas.eNorm]
    exact (lintegral_mono_ae hslice_eLp1).trans_lt hM_int
  have hg_int : Integrable g μ := hprod_int.integral_prod_right
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    rw [← integral_integral_swap hprod_int]; exact integral_eq_zero_of_ae ha_mean
  have hae_pt_bound : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ C * (μ B)⁻¹ := by
    have h_ae_prod : ∀ᵐ p ∂(μ_Ω.prod μ), ‖a p.1 p.2‖ₑ ≤ M p.1 * (μ B)⁻¹ := by
      let M' : Ω → ℝ≥0∞ := hM_meas.mk M
      let f' : Ω × X → F := ha_meas.mk (Function.uncurry a)
      have hS_meas : MeasurableSet {p : Ω × X | ‖f' p‖ₑ ≤ M' p.1 * (μ B)⁻¹} :=
        measurableSet_le ha_meas.stronglyMeasurable_mk.eNorm
          ((hM_meas.measurable_mk.comp measurable_fst).mul measurable_const)
      have hS_ae : ∀ᵐ p ∂(μ_Ω.prod μ), ‖f' p‖ₑ ≤ M' p.1 * (μ B)⁻¹ := by
        rw [Measure.ae_prod_iff_ae_ae hS_meas]
        filter_upwards [Measure.ae_ae_of_ae_prod ha_meas.ae_eq_mk, hM_meas.ae_eq_mk, ha_bound]
          with u hfu hMu hub
        filter_upwards [hfu, ae_le_eLpNormEssSup (f := a u) (μ := μ)] with x hfx hx_ess
        dsimp only [f', M']; rw [← hfx, ← hMu]
        exact (hx_ess.trans eLpNormEssSup_le_eLpNorm_top).trans hub
      filter_upwards [hS_ae, ha_meas.ae_eq_mk,
        Measure.quasiMeasurePreserving_fst.ae hM_meas.ae_eq_mk] with p hp hfp hMp
      change ‖Function.uncurry a p‖ₑ ≤ M p.1 * (μ B)⁻¹
      rw [hfp, hMp]; exact hp
    have h_ae_swap : ∀ᵐ x ∂μ, ∀ᵐ u ∂μ_Ω, ‖a u x‖ₑ ≤ M u * (μ B)⁻¹ :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_ae_prod)
    filter_upwards [h_ae_swap] with x hx
    calc ‖g x‖ₑ ≤ ∫⁻ u, ‖a u x‖ₑ ∂μ_Ω := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u, M u * (μ B)⁻¹ ∂μ_Ω := lintegral_mono_ae hx
      _ = C * (μ B)⁻¹ := lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hB0.ne')
  have hg_eLp_top : eLpNorm g ∞ μ ≤ C * (μ B)⁻¹ :=
    (eLpNorm_exponent_top hg_int.1).symm ▸ essSup_le_of_ae_le _ hae_pt_bound
  rcases eq_or_ne C 0 with hC0 | hC0
  · have hg_zero : g =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1
      (le_antisymm (by simpa [hC0] using hg_eLp_top) zero_le)
    have hmem : ∃ B' ∈ ℬ, 0 < μ B' ∧ μ B' < ∞ := ⟨B, hB, hB0, hBtop⟩
    exact ⟨(memFamilyAtomicHardy_zero_of_exists_mem hmem).congr_ae hg_zero.symm,
      (eFamilyAtomicHardyNorm_congr_ae hg_zero).trans_le
        (by simp [eFamilyAtomicHardyNorm_zero_of_exists_mem hmem])⟩
  · have hC_pos : 0 < C.toReal := ENNReal.toReal_pos hC0 hM_int.ne
    let a₀ : X → F := (C.toReal)⁻¹ • g
    have ha₀_atom : IsFamilyHardyAtom μ ℬ a₀ := by
      refine ⟨hg_int.smul _, B, hB, hB0, hBtop, fun x hx ↦ by simp [a₀, hg_supp x hx],
        by simp [a₀, integral_smul, hg_mean], ?_⟩
      rw [eLpNorm_const_smul]
      have hinv_enorm : ‖(C.toReal)⁻¹‖ₑ = C⁻¹ := by
        rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hC_pos.le),
          ENNReal.ofReal_inv_of_pos hC_pos, ENNReal.ofReal_toReal hM_int.ne]
      rw [hinv_enorm]
      calc C⁻¹ * eLpNorm g ∞ μ ≤ C⁻¹ * (C * (μ B)⁻¹) := by gcongr
        _ = (C⁻¹ * C) * (μ B)⁻¹ := (mul_assoc _ _ _).symm
        _ = (μ B)⁻¹ := by rw [ENNReal.inv_mul_cancel hC0 hM_int.ne, one_mul]
    have hg_eq : g = C.toReal • a₀ := by
      ext x; simp [a₀, smul_smul, mul_inv_cancel₀ hC_pos.ne']
    have hC_enorm : ‖C.toReal‖ₑ = C := by
      rw [Real.eNorm_eq_ofReal hC_pos.le, ENNReal.ofReal_toReal hM_int.ne]
    change MemFamilyAtomicHardy μ ℬ g ∧ eFamilyAtomicHardyNorm μ ℬ g ≤ C
    refine ⟨hg_eq ▸ ha₀_atom.memFamilyAtomicHardy.const_smul C.toReal, ?_⟩
    rw [hg_eq, eFamilyAtomicHardyNorm_const_smul_of_ne_zero hC_pos.ne', hC_enorm]
    exact mul_le_of_le_one_right zero_le ha₀_atom.eFamilyAtomicHardyNorm_le_one

end CommonSetIntegralClosure

/-! ### 5. Pointwise Evaluation of `L¹`-Valued Bochner Integrals (`thm:ha-bochner-ae-eval`) -/

section BochnerEval
variable {Ω X F : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Pointwise almost-everywhere evaluation of an `Lp F 1 μ`-valued Bochner integral: if
`G : Ω → Lp F 1 μ` is Bochner integrable and `K : Ω → X → F` is jointly `AEStronglyMeasurable` on
`μ_Ω.prod μ` with `∀ᵐ u ∂μ_Ω, (G u : X → F) =ᵐ[μ] K u`, then:
1. `∀ᵐ x ∂μ, Integrable (fun u ↦ K u x) μ_Ω`, and
2. `((∫ u, G u ∂μ_Ω : Lp F 1 μ) : X → F) =ᵐ[μ] fun x ↦ ∫ u, K u x ∂μ_Ω`. -/
theorem ae_eval_integral_toLp {μ_Ω : Measure Ω} {μ : Measure X} [SFinite μ_Ω] [SFinite μ]
    {G : Ω → Lp F 1 μ} {K : Ω → X → F} (hG : Integrable G μ_Ω)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ_Ω.prod μ))
    (hGK : ∀ᵐ u ∂μ_Ω, (G u : X → F) =ᵐ[μ] K u) :
    (∀ᵐ x ∂μ, Integrable (fun u ↦ K u x) μ_Ω) ∧
      ((∫ u, G u ∂μ_Ω : Lp F 1 μ) : X → F) =ᵐ[μ] fun x ↦ ∫ u, K u x ∂μ_Ω := by
  have hK_slice_int : ∀ᵐ u ∂μ_Ω, Integrable (K u) μ := by
    filter_upwards [hGK] with u hu
    exact (L1.integrable_coeFn (G u)).congr hu
  have hK_norm_eq : (fun u ↦ ∫ x, ‖K u x‖ ∂μ) =ᵐ[μ_Ω] fun u ↦ ‖G u‖ := by
    filter_upwards [hGK] with u hu
    rw [L1.norm_eq_integral_norm (G u)]
    exact integral_congr_ae (hu.symm.fun_comp norm)
  have hK_prod_int : Integrable (Function.uncurry K) (μ_Ω.prod μ) := by
    rw [integrable_prod_iff hK_meas]
    exact ⟨hK_slice_int, hG.norm.congr hK_norm_eq.symm⟩
  refine ⟨hK_prod_int.prod_left_ae, ?_⟩
  have hL1_int : Integrable (⇑(∫ u, G u ∂μ_Ω)) μ := L1.integrable_coeFn _
  have hRHS_int : Integrable (fun x ↦ ∫ u, K u x ∂μ_Ω) μ := hK_prod_int.integral_prod_right
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hL1_int hRHS_int fun s hs _ ↦ ?_
  let T : Lp F 1 μ →L[ℝ] F :=
    (L1.integralCLM (α := X) (E := F) (μ := μ.restrict s)).comp
      (LpToLpRestrictCLM X F ℝ μ 1 s)
  have hT_apply : ∀ f : Lp F 1 μ, T f = ∫ x in s, f x ∂μ := fun f ↦ by
    change L1.integralCLM (LpToLpRestrictCLM X F ℝ μ 1 s f) = ∫ x in s, f x ∂μ
    rw [← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s f)
  calc ∫ x in s, (∫ u, G u ∂μ_Ω : Lp F 1 μ) x ∂μ
      = T (∫ u, G u ∂μ_Ω) := (hT_apply _).symm
    _ = ∫ u, T (G u) ∂μ_Ω := (T.integral_comp_comm hG).symm
    _ = ∫ u, ∫ x in s, (G u) x ∂μ ∂μ_Ω := by simp_rw [hT_apply]
    _ = ∫ u, ∫ x in s, K u x ∂μ ∂μ_Ω := by
        refine integral_congr_ae ?_
        filter_upwards [hGK] with u hu
        exact setIntegral_congr_ae hs (hu.mono fun _ hx _ ↦ hx)
    _ = ∫ x in s, ∫ u, K u x ∂μ_Ω ∂μ := by
        have hK_on : Integrable (Function.uncurry K) (μ_Ω.prod (μ.restrict s)) := by
          have heq : μ_Ω.prod (μ.restrict s) = (μ_Ω.prod μ).restrict (univ ×ˢ s) := by
            rw [← Measure.prod_restrict univ s, Measure.restrict_univ]
          rw [heq]
          exact hK_prod_int.integrableOn
        exact integral_integral_swap hK_on

/-- Pointwise almost-everywhere evaluation of a Banach-space Bochner integral mapped continuously
into `Lp F 1 μ`: for any Banach space `E`, continuous linear map `ι : E →L[ℝ] Lp F 1 μ`, integrable
`H : Ω → E`, and jointly `AEStronglyMeasurable` kernel `K : Ω → X → F` satisfying
`∀ᵐ u ∂μ_Ω, (ι (H u) : X → F) =ᵐ[μ] K u`, we have
`(ι (∫ u, H u ∂μ_Ω) : X → F) =ᵐ[μ] fun x ↦ ∫ u, K u x ∂μ_Ω`. -/
theorem ae_eval_integral_of_continuousLinearMap_toLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ_Ω : Measure Ω} {μ : Measure X} [SFinite μ_Ω] [SFinite μ]
    (ι : E →L[ℝ] Lp F 1 μ) {H : Ω → E} {K : Ω → X → F} (hH : Integrable H μ_Ω)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ_Ω.prod μ))
    (hHK : ∀ᵐ u ∂μ_Ω, (ι (H u) : X → F) =ᵐ[μ] K u) :
    (∀ᵐ x ∂μ, Integrable (fun u ↦ K u x) μ_Ω) ∧
      ((ι (∫ u, H u ∂μ_Ω) : Lp F 1 μ) : X → F) =ᵐ[μ] fun x ↦ ∫ u, K u x ∂μ_Ω := by
  have h1 := ae_eval_integral_toLp (ι.integrable_comp hH) hK_meas hHK
  rw [ι.integral_comp_comm hH] at h1
  exact h1

/-- Local `L¹`-exhaustion pointwise evaluation of a Banach-space Bochner integral: if
`s : ℕ → Set X` is a countable measurable cover of `X`, `ι n : E →L[ℝ] Lp F 1 (μ.restrict (s n))`
linear local embedding for each `n`, `H : Ω → E` is Bochner integrable, and `K : Ω → X → F` is
jointly `AEStronglyMeasurable` with `∀ᵐ u ∂μ_Ω, (ι n (H u) : X → F) =ᵐ[μ.restrict (s n)] K u`,
then `u ↦ K u x` is integrable for `μ`-a.e. `x` and any function `g` agreeing with
`ι n (∫ u, H u ∂μ_Ω)` on each `s n` satisfies `g =ᵐ[μ] fun x ↦ ∫ u, K u x ∂μ_Ω`. -/
theorem ae_eval_integral_of_continuousLinearMap_toLp_restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ_Ω : Measure Ω} {μ : Measure X} [SFinite μ_Ω] [SFinite μ]
    {s : ℕ → Set X} (hs_meas : ∀ n, MeasurableSet (s n)) (hs_cover : ⋃ n, s n = Set.univ)
    (ι : ∀ n, E →L[ℝ] Lp F 1 (μ.restrict (s n))) {H : Ω → E} {K : Ω → X → F} (hH : Integrable H μ_Ω)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ_Ω.prod μ))
    (hHK : ∀ n, ∀ᵐ u ∂μ_Ω, (ι n (H u) : X → F) =ᵐ[μ.restrict (s n)] K u)
    {g : X → F} (hg : ∀ n, (ι n (∫ u, H u ∂μ_Ω) : X → F) =ᵐ[μ.restrict (s n)] g) :
    (∀ᵐ x ∂μ, Integrable (fun u ↦ K u x) μ_Ω) ∧ g =ᵐ[μ] fun x ↦ ∫ u, K u x ∂μ_Ω := by
  have hpiece : ∀ n, (∀ᵐ x ∂(μ.restrict (s n)), Integrable (fun u ↦ K u x) μ_Ω) ∧
      g =ᵐ[μ.restrict (s n)] fun x ↦ ∫ u, K u x ∂μ_Ω := fun n ↦ by
    have hKm : AEStronglyMeasurable (Function.uncurry K) (μ_Ω.prod (μ.restrict (s n))) := by
      have heq : μ_Ω.prod (μ.restrict (s n)) = (μ_Ω.prod μ).restrict (univ ×ˢ s n) := by
        rw [← Measure.prod_restrict univ (s n), Measure.restrict_univ]
      rw [heq]; exact hK_meas.restrict
    have h1 := ae_eval_integral_of_continuousLinearMap_toLp (ι n) hH hKm (hHK n)
    exact ⟨h1.1, (hg n).symm.trans h1.2⟩
  have hae_of : ∀ {P : X → Prop}, (∀ n, ∀ᵐ x ∂(μ.restrict (s n)), P x) → ∀ᵐ x ∂μ, P x := by
    intro P hP
    have hall : ∀ᵐ x ∂μ, ∀ n, x ∈ s n → P x :=
      ae_all_iff.2 fun n ↦ (ae_restrict_iff' (hs_meas n)).1 (hP n)
    filter_upwards [hall] with x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hs_cover ▸ Set.mem_univ x)
    exact hx n hn
  exact ⟨hae_of fun n ↦ (hpiece n).1, hae_of fun n ↦ (hpiece n).2⟩

end BochnerEval

/-! ### 6. The Banach Space `FamilyAtomicHardy` -/

section BanachSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ℬ : Set (Set X)}

/-- The atomic Hardy Banach space `H¹(X, μ, ℬ; F)`, realized as the subspace of `Lp F 1 μ`
consisting of `L¹` equivalence classes whose representatives belong to `MemFamilyAtomicHardy μ ℬ`,
equipped with the atomic norm `‖f‖ = (eFamilyAtomicHardyNorm μ ℬ (f : X → F)).toReal`. -/
structure FamilyAtomicHardy (μ : Measure X) (ℬ : Set (Set X)) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞) where
  /-- The underlying `L¹` equivalence class. -/
  toLp : Lp F 1 μ
  /-- Membership of the `L¹` representative in `MemFamilyAtomicHardy μ ℬ`. -/
  mem : MemFamilyAtomicHardy μ ℬ (toLp : X → F)

namespace FamilyAtomicHardy
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {hmem : ∃ B ∈ ℬ, 0 < μ B ∧ μ B < ∞}

@[ext]
theorem ext {f g : FamilyAtomicHardy μ ℬ F hmem} (h : f.toLp = g.toLp) : f = g := by
  cases f; cases g; congr

/-- Construct an element of `FamilyAtomicHardy` from a function satisfying
`MemFamilyAtomicHardy μ ℬ f`. -/
noncomputable def ofMem [CompleteSpace F] {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) :
    FamilyAtomicHardy μ ℬ F hmem :=
  ⟨(memLp_one_iff_integrable.2 hf.integrable).toLp f,
    hf.congr_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hf.integrable)).symm⟩

theorem coeFn_ofMem [CompleteSpace F] {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) :
    ((ofMem (hmem := hmem) hf).toLp : X → F) =ᵐ[μ] f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hf.integrable)

noncomputable instance : Zero (FamilyAtomicHardy μ ℬ F hmem) :=
  ⟨⟨0, (memFamilyAtomicHardy_zero_of_exists_mem hmem).congr_ae (Lp.coeFn_zero F 1 μ).symm⟩⟩

noncomputable instance [CompleteSpace F] : Add (FamilyAtomicHardy μ ℬ F hmem) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, (f.mem.add g.mem).congr_ae (Lp.coeFn_add f.toLp g.toLp).symm⟩⟩

noncomputable instance : Neg (FamilyAtomicHardy μ ℬ F hmem) :=
  ⟨fun f ↦ ⟨-f.toLp, f.mem.neg.congr_ae (Lp.coeFn_neg f.toLp).symm⟩⟩

noncomputable instance [CompleteSpace F] : Sub (FamilyAtomicHardy μ ℬ F hmem) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, (f.mem.sub g.mem).congr_ae (Lp.coeFn_sub f.toLp g.toLp).symm⟩⟩

noncomputable instance : SMul ℝ (FamilyAtomicHardy μ ℬ F hmem) :=
  ⟨fun c f ↦ ⟨c • f.toLp, (f.mem.const_smul c).congr_ae (Lp.coeFn_smul c f.toLp).symm⟩⟩

@[simp] theorem toLp_zero : (0 : FamilyAtomicHardy μ ℬ F hmem).toLp = 0 := rfl

@[simp] theorem toLp_add [CompleteSpace F] (f g : FamilyAtomicHardy μ ℬ F hmem) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp] theorem toLp_neg (f : FamilyAtomicHardy μ ℬ F hmem) : (-f).toLp = -f.toLp := rfl

@[simp] theorem toLp_sub [CompleteSpace F] (f g : FamilyAtomicHardy μ ℬ F hmem) :
    (f - g).toLp = f.toLp - g.toLp := rfl

@[simp] theorem toLp_smul (c : ℝ) (f : FamilyAtomicHardy μ ℬ F hmem) :
    (c • f).toLp = c • f.toLp := rfl

noncomputable instance [CompleteSpace F] : AddCommGroup (FamilyAtomicHardy μ ℬ F hmem) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)

noncomputable instance [CompleteSpace F] : Module ℝ (FamilyAtomicHardy μ ℬ F hmem) where
  one_smul f := ext (one_smul ℝ f.toLp)
  mul_smul a b f := ext (mul_smul a b f.toLp)
  smul_zero a := ext (smul_zero a)
  smul_add a f g := ext (smul_add a f.toLp g.toLp)
  add_smul a b f := ext (add_smul a b f.toLp)
  zero_smul f := ext (zero_smul ℝ f.toLp)

noncomputable instance : Norm (FamilyAtomicHardy μ ℬ F hmem) :=
  ⟨fun f ↦ (eFamilyAtomicHardyNorm μ ℬ (f.toLp : X → F)).toReal⟩

theorem norm_def (f : FamilyAtomicHardy μ ℬ F hmem) :
    ‖f‖ = (eFamilyAtomicHardyNorm μ ℬ (f.toLp : X → F)).toReal := rfl

theorem ofReal_norm_eq (f : FamilyAtomicHardy μ ℬ F hmem) :
    ENNReal.ofReal ‖f‖ = eFamilyAtomicHardyNorm μ ℬ (f.toLp : X → F) :=
  ENNReal.ofReal_toReal (eFamilyAtomicHardyNorm_lt_top_iff.2 f.mem).ne

theorem norm_ofMem [CompleteSpace F] {f : X → F} (hf : MemFamilyAtomicHardy μ ℬ f) :
    ‖ofMem (hmem := hmem) hf‖ = (eFamilyAtomicHardyNorm μ ℬ f).toReal := by
  rw [norm_def, eFamilyAtomicHardyNorm_congr_ae (coeFn_ofMem hf)]

theorem norm_toLp_le [CompleteSpace F] (f : FamilyAtomicHardy μ ℬ F hmem) : ‖f.toLp‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, norm_def]
  exact ENNReal.toReal_mono (eFamilyAtomicHardyNorm_lt_top_iff.2 f.mem).ne
    (eLpNorm_one_le_eFamilyAtomicHardyNorm _)

private theorem norm_add_le_aux [CompleteSpace F] (f g : FamilyAtomicHardy μ ℬ F hmem) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, toLp_add,
    eFamilyAtomicHardyNorm_congr_ae (Lp.coeFn_add f.toLp g.toLp)]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(eFamilyAtomicHardyNorm_lt_top_iff.2 f.mem).ne,
      (eFamilyAtomicHardyNorm_lt_top_iff.2 g.mem).ne⟩)
    (eFamilyAtomicHardyNorm_add_le _ _)).trans_eq
    (ENNReal.toReal_add (eFamilyAtomicHardyNorm_lt_top_iff.2 f.mem).ne
      (eFamilyAtomicHardyNorm_lt_top_iff.2 g.mem).ne)

noncomputable instance [CompleteSpace F] : NormedAddCommGroup (FamilyAtomicHardy μ ℬ F hmem) where
  dist f g := ‖f - g‖
  dist_self f := by
    rw [sub_self, norm_def, toLp_zero, eFamilyAtomicHardyNorm_congr_ae (Lp.coeFn_zero F 1 μ),
      eFamilyAtomicHardyNorm_zero_of_exists_mem hmem, ENNReal.toReal_zero]
  dist_comm f g := by
    have h : g - f = -(f - g) := (neg_sub f g).symm
    rw [h, norm_def, norm_def, toLp_neg, eFamilyAtomicHardyNorm_congr_ae (Lp.coeFn_neg _),
      eFamilyAtomicHardyNorm_neg]
  dist_triangle f g h := by
    have heq : f - h = (f - g) + (g - h) := by abel
    rw [heq]; exact norm_add_le_aux _ _
  dist_eq x y := by
    have h : -x + y = -(x - y) := by abel
    rw [h, norm_def, norm_def, toLp_neg, eFamilyAtomicHardyNorm_congr_ae (Lp.coeFn_neg _),
      eFamilyAtomicHardyNorm_neg]
  eq_of_dist_eq_zero := fun {f g} h0 ↦ by
    have hlp : ‖(f - g).toLp‖ ≤ 0 := h0 ▸ norm_toLp_le (f - g)
    have hz : (f - g).toLp = 0 := norm_eq_zero.1 (le_antisymm hlp (norm_nonneg _))
    rw [toLp_sub, sub_eq_zero] at hz
    exact ext hz

noncomputable instance [CompleteSpace F] : NormedSpace ℝ (FamilyAtomicHardy μ ℬ F hmem) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toLp_smul, eFamilyAtomicHardyNorm_congr_ae (Lp.coeFn_smul c f.toLp),
      eFamilyAtomicHardyNorm_const_smul_of_exists_mem hmem c _, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs]

/-- Continuous linear inclusion `FamilyAtomicHardy μ ℬ F hmem →L[ℝ] Lp F 1 μ` of operator norm
at most `1`. -/
noncomputable def toLpCLM [CompleteSpace F] : FamilyAtomicHardy μ ℬ F hmem →L[ℝ] Lp F 1 μ :=
  LinearMap.mkContinuous
    { toFun := FamilyAtomicHardy.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using norm_toLp_le f)

@[simp] theorem toLpCLM_apply [CompleteSpace F] (f : FamilyAtomicHardy μ ℬ F hmem) :
    toLpCLM f = f.toLp := rfl

/-- Completeness of `FamilyAtomicHardy μ ℬ F hmem` (Banach space structure). -/
theorem completeSpace_familyAtomicHardy [CompleteSpace F] :
    CompleteSpace (FamilyAtomicHardy μ ℬ F hmem) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun f hf ↦ ?_
  have hsum_en : (∑' n, eFamilyAtomicHardyNorm μ ℬ ((f n).toLp : X → F)) < ∞ := by
    have heq : (fun n ↦ eFamilyAtomicHardyNorm μ ℬ ((f n).toLp : X → F)) =
        fun n ↦ ENNReal.ofReal ‖f n‖ := funext fun n ↦ (ofReal_norm_eq (f n)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg (f n)) hf]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hg_mem, _⟩ := memFamilyAtomicHardy_tsum_of_summable hsum_en EventuallyEq.rfl
  let S : FamilyAtomicHardy μ ℬ F hmem := ofMem hg_mem
  refine ⟨S, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N ↦ ∑' n, ‖f (n + N)‖) atTop (𝓝 0) := by
    have h1 := hf.hasSum.tendsto_sum_nat.const_sub (∑' n, ‖f n‖)
    rw [sub_self] at h1
    refine h1.congr fun N ↦ ?_
    linarith [hf.sum_add_tsum_nat_add N]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have htsum_ae : ∀ᵐ x ∂μ, Summable (fun n ↦ (f n).toLp x) :=
    (summable_norm_of_tsum_eLpNorm_ne_top le_rfl (ne_top_of_le_ne_top hsum_en.ne
      (tsum_le_tsum fun n ↦ eLpNorm_one_le_eFamilyAtomicHardyNorm _))).mono fun _ hx ↦ hx.of_norm
  have hfin_ae : ∀ m, ((∑ k ∈ Finset.range m, f k).toLp : X → F) =ᵐ[μ]
      ∑ k ∈ Finset.range m, ((f k).toLp : X → F) := by
    intro m; induction m with
    | zero => simpa using Lp.coeFn_zero F 1 μ
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, toLp_add]
      filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range k, f i).toLp (f k).toLp, ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply]
  have hsub_ae : ((S - ∑ k ∈ Finset.range N, f k).toLp : X → F) =ᵐ[μ]
      fun x ↦ ∑' n, (f (n + N)).toLp x := by
    filter_upwards [Lp.coeFn_sub S.toLp (∑ k ∈ Finset.range N, f k).toLp, coeFn_ofMem hg_mem,
      hfin_ae N, htsum_ae] with x hsub hS hsum hsm
    change (S.toLp - (∑ k ∈ Finset.range N, f k).toLp : Lp F 1 μ) x = _
    rw [hsub, Pi.sub_apply, hS, hsum, Finset.sum_apply, ← hsm.sum_add_tsum_nat_add N]
    abel
  have htail_en : (∑' n, eFamilyAtomicHardyNorm μ ℬ ((f (n + N)).toLp : X → F)) < ∞ := by
    have heq : (fun n ↦ eFamilyAtomicHardyNorm μ ℬ ((f (n + N)).toLp : X → F)) =
        fun n ↦ ENNReal.ofReal ‖f (n + N)‖ := funext fun n ↦ (ofReal_norm_eq (f (n + N))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _)
      ((summable_nat_add_iff N).2 hf)]
    exact ENNReal.ofReal_lt_top
  have hnorm_le : ‖S - ∑ k ∈ Finset.range N, f k‖ ≤ ∑' n, ‖f (n + N)‖ := by
    rw [norm_def, eFamilyAtomicHardyNorm_congr_ae hsub_ae]
    have hle := (memFamilyAtomicHardy_tsum_of_summable htail_en EventuallyEq.rfl).2
    have heq : (∑' n, eFamilyAtomicHardyNorm μ ℬ ((f (n + N)).toLp : X → F)) =
        ENNReal.ofReal (∑' n, ‖f (n + N)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) ((summable_nat_add_iff N).2 hf)]
      exact tsum_congr fun n ↦ (ofReal_norm_eq (f (n + N))).symm
    rw [heq] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ norm_nonneg _))
  rw [dist_comm, dist_eq_norm]
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ norm_nonneg _)] at hlt
  exact hnorm_le.trans_lt hlt

noncomputable instance [CompleteSpace F] : CompleteSpace (FamilyAtomicHardy μ ℬ F hmem) :=
  completeSpace_familyAtomicHardy

end FamilyAtomicHardy

end BanachSpace

/-! ### 7. Nontrivial Witnesses on `(ℝ, volume)` (`ex:ha-family-hardy-witnesses`) -/

section RealWitnesses

/-- Non-vacuity witness: `realHaarAtom` belongs to `MemFamilyAtomicHardy volume` for open balls on
`ℝ` with strictly positive finite extended atomic Hardy norm. -/
theorem exists_memFamilyAtomicHardy_real :
    ∃ f : ℝ → ℝ, MemFamilyAtomicHardy volume
      {B : Set ℝ | ∃ (c r : ℝ), 0 < r ∧ B = Metric.ball c r} f ∧
      0 < eFamilyAtomicHardyNorm volume
        {B : Set ℝ | ∃ (c r : ℝ), 0 < r ∧ B = Metric.ball c r} f ∧
      eFamilyAtomicHardyNorm volume
        {B : Set ℝ | ∃ (c r : ℝ), 0 < r ∧ B = Metric.ball c r} f < ∞ := by
  refine ⟨realHaarAtom, ?_, ?_, ?_⟩
  · exact memAtomicHardy_top_iff_memFamilyAtomicHardy.1 (memAtomicHardy_realHaarAtom le_top)
  · rw [← eAtomicHardyNorm_top_eq_eFamilyAtomicHardyNorm]
    exact eAtomicHardyNorm_realHaarAtom_pos le_top
  · rw [← eAtomicHardyNorm_top_eq_eFamilyAtomicHardyNorm]
    exact eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 (memAtomicHardy_realHaarAtom le_top)

/-- Separating witness: `Set.indicator (Ioo (-1 : ℝ) 1) 1` is Bochner integrable on `(ℝ, volume)`
but does not belong to `MemFamilyAtomicHardy volume ℬ` for any family `ℬ`. -/
theorem exists_integrable_not_memFamilyAtomicHardy_real (ℬ : Set (Set ℝ)) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ ¬ MemFamilyAtomicHardy volume ℬ f := by
  refine ⟨(Ioo (-1 : ℝ) 1).indicator 1, integrable_indicator_Ioo_neg_one_one_real, ?_⟩
  refine not_memFamilyAtomicHardy_of_integral_ne_zero ?_
  have heq : (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo]; norm_num

end RealWitnesses

end MeasureTheory
