/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Renormalized Integrals via Exhausting Approximating Families

This module develops renormalized (improper / conditionally convergent) Bochner integrals over an
exhausting monotone family `𝒜 : ApproximatingFamily α X` of measurable subsets of a measurable
target `X : Set α`, together with uniform convergence, Cauchy completeness, continuity of
parameter-dependent renormalized integrals, and explicit convergence/non-convergence witnesses:

1. **Exhausting approximating families (`PaperLib.MeasureTheory.ApproximatingFamily`)**:
   monotone families `τ ↦ 𝒜.sets τ ⊆ X` (`τ > 0`) of measurable subsets exhausting `X`, with
   canonical constructors `ApproximatingFamily.sublevel` (`{x ∈ X | g x < τ}`) and
   `ApproximatingFamily.halfLine` (`[0, τ)` on `Ici 0`), plus automatic measurability of `X` and
   countable exhaustion.
2. **Renormalized integrability and value (`PaperLib.MeasureTheory.RenormIntegrableOn`,
   `PaperLib.MeasureTheory.renormIntegral`)**: `RenormIntegrableOn μ 𝒜 f` requires both local
   Bochner integrability on every `𝒜.sets τ` (`τ > 0`, guarding totalized integral defaults) and
   convergence of `τ ↦ ∫ x in 𝒜.sets τ, f x ∂μ` as `τ → ∞`. We establish linearity (`add`,
   `neg`, `sub`, `smul`), monotonicity, norm bounds, full agreement with Lebesgue `IntegrableOn`
   for absolutely integrable functions, and equivalence with `IntegrableOn` for non-negative
   integrands.
3. **Uniform convergence, Cauchy criterion, and continuity
   (`PaperLib.MeasureTheory.RenormIntegrableUniformlyOn`,
   `PaperLib.MeasureTheory.renormIntegrableUniformlyOn_iff_cauchy`,
   `PaperLib.MeasureTheory.continuousOn_renormIntegral`,
   `PaperLib.MeasureTheory.continuous_renormIntegral_of_uniformOn`)**: Banach-space uniform
   Cauchy characterization on `𝒜.sets τ₂ \ 𝒜.sets τ₁` and preservation of continuity on
   compactly coherent and locally compact parameter spaces.
4. **Witnesses**: the alternating harmonic step function
   `PaperLib.MeasureTheory.altHarmonicStep` on `[0, ∞)`, which is renormalized integrable via
   `ApproximatingFamily.halfLine` yet fails to be Lebesgue integrable on `Ici 0`, and the bounded
   oscillatory function `x ↦ Complex.exp (I * x)` failing renormalized integrability on
   `ApproximatingFamily.halfLine`.

## Main declarations

* `PaperLib.MeasureTheory.ApproximatingFamily`,
  `PaperLib.MeasureTheory.ApproximatingFamily.sublevel`,
  `PaperLib.MeasureTheory.ApproximatingFamily.halfLine`: exhausting monotone families of
  measurable sets.
* `PaperLib.MeasureTheory.RenormIntegrableOn`, `PaperLib.MeasureTheory.renormIntegral`,
  `PaperLib.MeasureTheory.renormIntegral_def`,
  `PaperLib.MeasureTheory.tendsto_integral_of_renormIntegrableOn`,
  `PaperLib.MeasureTheory.renormIntegral_eq_of_tendsto`: renormalized Bochner integrability and
  value.
* `PaperLib.MeasureTheory.renormIntegral_add`, `PaperLib.MeasureTheory.renormIntegral_neg`,
  `PaperLib.MeasureTheory.renormIntegral_sub`, `PaperLib.MeasureTheory.renormIntegral_smul`,
  `PaperLib.MeasureTheory.renormIntegral_mono`, `PaperLib.MeasureTheory.norm_renormIntegral_le`:
  algebraic, order, and norm properties.
* `PaperLib.MeasureTheory.IntegrableOn.renormIntegrableOn`,
  `PaperLib.MeasureTheory.IntegrableOn.renormIntegral_eq`,
  `PaperLib.MeasureTheory.integrableOn_of_nonneg_of_renormIntegrableOn`,
  `PaperLib.MeasureTheory.renormIntegrableOn_iff_integrableOn_of_nonneg`: bridge to Lebesgue
  integrability.
* `PaperLib.MeasureTheory.RenormIntegrableUniformlyOn`,
  `PaperLib.MeasureTheory.renormIntegrableUniformlyOn_iff_cauchy`,
  `PaperLib.MeasureTheory.continuousOn_renormIntegral`,
  `PaperLib.MeasureTheory.continuous_renormIntegral_of_uniformOn`,
  `PaperLib.MeasureTheory.continuousOn_renormIntegral_of_compact_subset`: uniform Cauchy
  criterion and continuity of parameter-dependent renormalized integrals.
* `PaperLib.MeasureTheory.altHarmonicStep`,
  `PaperLib.MeasureTheory.renormIntegrableOn_halfLine_altHarmonicStep`,
  `PaperLib.MeasureTheory.not_integrableOn_Ici_altHarmonicStep`,
  `PaperLib.MeasureTheory.exists_renormIntegrableOn_not_integrableOn`,
  `PaperLib.MeasureTheory.not_renormIntegrableOn_halfLine_cexp_I_mul`: conditional convergence and
  bounded non-convergence witnesses.

## References

* J. Diestel and J. J. Uhl, *Vector Measures*, American Mathematical Society, 1977,
  doi:10.1090/surv/015.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Springer,
  2016, doi:10.1007/978-3-319-48520-1.
* A. Peterson and B. Thompson, *Henstock–Kurzweil delta and nabla integrals*, Journal of
  Mathematical Analysis and Applications, 2005, doi:10.1016/j.jmaa.2005.10.025.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Exhausting Approximating Families -/

/-- An exhausting monotone family of measurable subsets of `X : Set α` indexed by positive real
cutoffs `τ > 0`. -/
@[ext]
structure ApproximatingFamily (α : Type*) [MeasurableSpace α] (X : Set α) where
  /-- The approximating subset at cutoff `τ`. -/
  sets : ℝ → Set α
  /-- Monotonicity of `sets τ` for `0 < τ₁ ≤ τ₂`. -/
  sets_mono : ∀ ⦃τ₁ τ₂ : ℝ⦄, 0 < τ₁ → τ₁ ≤ τ₂ → sets τ₁ ⊆ sets τ₂
  /-- Containment of each `sets τ` (`τ > 0`) inside the target set `X`. -/
  sets_subset : ∀ ⦃τ : ℝ⦄, 0 < τ → sets τ ⊆ X
  /-- Measurability of each `sets τ` (`τ > 0`). -/
  measurableSet_sets : ∀ ⦃τ : ℝ⦄, 0 < τ → MeasurableSet (sets τ)
  /-- Exhaustion of `X`: every point of `X` enters `sets τ` for some `τ > 0`. -/
  exists_mem : ∀ x ∈ X, ∃ τ > 0, x ∈ sets τ

namespace ApproximatingFamily

section Generic

variable {α : Type*} [MeasurableSpace α] {X : Set α}

/-- Membership in an approximating family is monotone for positive cutoffs `0 < τ₁ ≤ τ₂`. -/
lemma mem_sets_of_le (𝒜 : ApproximatingFamily α X) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂)
    {x : α} (hx : x ∈ 𝒜.sets τ₁) : x ∈ 𝒜.sets τ₂ :=
  𝒜.sets_mono hτ₁ hle hx

/-- Every point of `X` belongs to `𝒜.sets ((n : ℝ) + 1)` for some `n : ℕ`. -/
lemma exists_mem_nat (𝒜 : ApproximatingFamily α X) {x : α} (hx : x ∈ X) :
    ∃ n : ℕ, x ∈ 𝒜.sets ((n : ℝ) + 1) := by
  obtain ⟨τ, hτ, hxτ⟩ := 𝒜.exists_mem x hx
  obtain ⟨n, hn⟩ := exists_nat_ge τ
  exact ⟨n, 𝒜.sets_mono hτ (le_trans hn (le_add_of_nonneg_right zero_le_one)) hxτ⟩

/-- The positive-index sets of `𝒜` cover `X`. -/
lemma biUnion_Ioi_sets_eq (𝒜 : ApproximatingFamily α X) :
    (⋃ τ ∈ Ioi (0 : ℝ), 𝒜.sets τ) = X := by
  ext x
  simp only [mem_iUnion, mem_Ioi, exists_prop]
  exact ⟨fun ⟨τ, hτ, hx⟩ ↦ 𝒜.sets_subset hτ hx, 𝒜.exists_mem x⟩

/-- The countable sequence `(𝒜.sets ((n : ℝ) + 1))_{n ∈ ℕ}` covers `X`. -/
lemma iUnion_nat_sets_eq (𝒜 : ApproximatingFamily α X) :
    (⋃ n : ℕ, 𝒜.sets ((n : ℝ) + 1)) = X := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨n, hx⟩ ↦ 𝒜.sets_subset (by positivity) hx, 𝒜.exists_mem_nat⟩

/-- Any set `X` admitting an approximating family is automatically measurable, as a countable union
of the measurable sets `𝒜.sets ((n : ℝ) + 1)`. -/
lemma measurableSet_target (𝒜 : ApproximatingFamily α X) : MeasurableSet X := by
  rw [← 𝒜.iUnion_nat_sets_eq]
  exact MeasurableSet.iUnion fun n ↦ 𝒜.measurableSet_sets (by positivity)

/-- Every point `x ∈ X` lies in `𝒜.sets τ` for all sufficiently large `τ`. -/
lemma eventually_mem (𝒜 : ApproximatingFamily α X) {x : α} (hx : x ∈ X) :
    ∀ᶠ τ : ℝ in atTop, x ∈ 𝒜.sets τ := by
  obtain ⟨τ₀, hτ₀, hx₀⟩ := 𝒜.exists_mem x hx
  filter_upwards [eventually_ge_atTop τ₀] with τ hτ
  exact 𝒜.sets_mono hτ₀ hτ hx₀

/-- Pointwise convergence of the indicators `(𝒜.sets τ).indicator f` to `X.indicator f`. -/
lemma tendsto_indicator {E : Type*} [Zero E] [TopologicalSpace E]
    (𝒜 : ApproximatingFamily α X) (f : α → E) (x : α) :
    Tendsto (fun τ : ℝ ↦ (𝒜.sets τ).indicator f x) atTop (𝓝 (X.indicator f x)) := by
  by_cases hx : x ∈ X
  · rw [indicator_of_mem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [𝒜.eventually_mem hx] with τ hτ
    rw [indicator_of_mem hτ]
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [indicator_of_notMem fun h ↦ hx (𝒜.sets_subset hτ h)]

end Generic

/-- The sublevel approximating family `{x ∈ X | g x < τ}` associated with a measurable set `X`
and a measurable real function `g : α → ℝ`. -/
def sublevel {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {g : α → ℝ} (hg : Measurable g) : ApproximatingFamily α X where
  sets τ := {x ∈ X | g x < τ}
  sets_mono _ _ _ hle x hx := ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
  sets_subset _ _ _ hx := hx.1
  measurableSet_sets _ _ := hX.inter (hg measurableSet_Iio)
  exists_mem x hx := ⟨max (g x) 0 + 1, by positivity, hx, lt_of_le_of_lt (le_max_left _ _)
    (lt_add_one _)⟩

/-- Definitional formula for `ApproximatingFamily.sublevel`. -/
lemma sublevel_def {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {g : α → ℝ} (hg : Measurable g) (τ : ℝ) :
    (sublevel hX hg).sets τ = {x ∈ X | g x < τ} := by
  rw [sublevel]

@[simp, grind =]
lemma sublevel_sets {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {g : α → ℝ} (hg : Measurable g) (τ : ℝ) :
    (sublevel hX hg).sets τ = {x ∈ X | g x < τ} := by
  rw [sublevel]

lemma mem_sublevel_sets {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {g : α → ℝ} (hg : Measurable g) (τ : ℝ) (x : α) :
    x ∈ (sublevel hX hg).sets τ ↔ x ∈ X ∧ g x < τ := Iff.rfl

/-- The canonical half-line approximating family `[0, τ)` exhausting `[0, ∞)` on `ℝ`. -/
def halfLine : ApproximatingFamily ℝ (Ici (0 : ℝ)) where
  sets τ := Ico (0 : ℝ) τ
  sets_mono _ _ _ hle := Ico_subset_Ico_right hle
  sets_subset _ _ := Ico_subset_Ici_self
  measurableSet_sets _ _ := measurableSet_Ico
  exists_mem x hx := ⟨x + 1, add_pos_of_nonneg_of_pos hx one_pos, hx, lt_add_one x⟩

/-- Definitional formula for `ApproximatingFamily.halfLine`. -/
lemma halfLine_def (τ : ℝ) : halfLine.sets τ = Ico (0 : ℝ) τ := by
  rw [halfLine]

@[simp, grind =]
lemma halfLine_sets (τ : ℝ) : halfLine.sets τ = Ico (0 : ℝ) τ := by
  rw [halfLine]

lemma mem_halfLine_sets (τ x : ℝ) : x ∈ halfLine.sets τ ↔ 0 ≤ x ∧ x < τ := Iff.rfl

/-- On `ApproximatingFamily.halfLine.sets τ` with `0 ≤ τ`, the Lebesgue set integral equals the
interval integral `∫ x in (0 : ℝ)..τ, f x`. -/
lemma integral_halfLine_sets_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ x in halfLine.sets τ, f x = ∫ x in (0 : ℝ)..τ, f x := by
  rw [halfLine_sets, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hτ]

/-- On `ApproximatingFamily.halfLine.sets τ` with `0 ≤ τ`, Lebesgue integrability equals interval
integrability on `0..τ`. -/
lemma integrableOn_halfLine_sets_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {τ : ℝ} (hτ : 0 ≤ τ) :
    IntegrableOn f (halfLine.sets τ) volume ↔ IntervalIntegrable f volume 0 τ := by
  rw [halfLine_sets, integrableOn_congr_set_ae Ico_ae_eq_Ioc,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]

end ApproximatingFamily

/-! ### 2. Renormalized Integrability and Value -/

section RenormIntegral

variable {α E : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
  {𝒜 : ApproximatingFamily α X} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : α → E` is **renormalized integrable** with respect to `μ` and an
approximating family `𝒜` if `f` is Bochner integrable on `𝒜.sets τ` for every `τ > 0` and the
cutoff integrals `∫ x in 𝒜.sets τ, f x ∂μ` converge in `E` as `τ → ∞`. -/
def RenormIntegrableOn (μ : Measure α) (𝒜 : ApproximatingFamily α X) (f : α → E) : Prop :=
  (∀ τ > 0, IntegrableOn f (𝒜.sets τ) μ) ∧
    ∃ I : E, Tendsto (fun τ : ℝ ↦ ∫ x in 𝒜.sets τ, f x ∂μ) atTop (𝓝 I)

/-- Characterization of `PaperLib.MeasureTheory.RenormIntegrableOn`. -/
lemma renormIntegrableOn_def (f : α → E) :
    RenormIntegrableOn μ 𝒜 f ↔
      (∀ τ > 0, IntegrableOn f (𝒜.sets τ) μ) ∧
        ∃ I : E, Tendsto (fun τ : ℝ ↦ ∫ x in 𝒜.sets τ, f x ∂μ) atTop (𝓝 I) :=
  Iff.rfl

lemma RenormIntegrableOn.integrableOn {f : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    {τ : ℝ} (hτ : 0 < τ) : IntegrableOn f (𝒜.sets τ) μ :=
  hf.1 τ hτ

lemma RenormIntegrableOn.exists_tendsto {f : α → E} (hf : RenormIntegrableOn μ 𝒜 f) :
    ∃ I : E, Tendsto (fun τ : ℝ ↦ ∫ x in 𝒜.sets τ, f x ∂μ) atTop (𝓝 I) :=
  hf.2

/-- The **renormalized integral** of `f : α → E` over `X` along the approximating family `𝒜`,
returning the limit `lim_{τ → ∞} ∫ x in 𝒜.sets τ, f x ∂μ` when `RenormIntegrableOn μ 𝒜 f` holds
and `0` otherwise. -/
noncomputable def renormIntegral (μ : Measure α) (𝒜 : ApproximatingFamily α X) (f : α → E) : E :=
  @dite E (RenormIntegrableOn μ 𝒜 f) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists_tendsto) (fun _ ↦ 0)

/-- Definitional formula for `PaperLib.MeasureTheory.renormIntegral`. -/
lemma renormIntegral_def (f : α → E) :
    renormIntegral μ 𝒜 f =
      @dite E (RenormIntegrableOn μ 𝒜 f) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists_tendsto) (fun _ ↦ 0) := by
  rw [renormIntegral]

/-- If `f` is renormalized integrable along `𝒜`, then the cutoff integrals
`∫ x in 𝒜.sets τ, f x ∂μ` converge to `renormIntegral μ 𝒜 f`. -/
theorem tendsto_integral_of_renormIntegrableOn {f : α → E} (hf : RenormIntegrableOn μ 𝒜 f) :
    Tendsto (fun τ : ℝ ↦ ∫ x in 𝒜.sets τ, f x ∂μ) atTop (𝓝 (renormIntegral μ 𝒜 f)) := by
  rw [renormIntegral_def]
  split_ifs
  exact Classical.choose_spec hf.exists_tendsto

alias RenormIntegrableOn.tendsto := tendsto_integral_of_renormIntegrableOn

/-- Evaluating `renormIntegral μ 𝒜 f` from local integrability on every `𝒜.sets τ` (`τ > 0`) and
convergence of the cutoff integrals to `I`. -/
theorem renormIntegral_eq_of_tendsto {f : α → E}
    (hf_int : ∀ τ > 0, IntegrableOn f (𝒜.sets τ) μ) {I : E}
    (hlim : Tendsto (fun τ : ℝ ↦ ∫ x in 𝒜.sets τ, f x ∂μ) atTop (𝓝 I)) :
    renormIntegral μ 𝒜 f = I :=
  tendsto_nhds_unique (tendsto_integral_of_renormIntegrableOn ⟨hf_int, I, hlim⟩) hlim

/-- When `f` is not renormalized integrable along `𝒜`, `renormIntegral μ 𝒜 f` defaults to `0`. -/
lemma renormIntegral_eq_of_not_renormIntegrableOn {f : α → E} (hf : ¬ RenormIntegrableOn μ 𝒜 f) :
    renormIntegral μ 𝒜 f = 0 := by
  rw [renormIntegral_def]
  split_ifs
  rfl

/-- Renormalized integrability is preserved under `μ.restrict X`-almost-everywhere equality. -/
lemma RenormIntegrableOn.congr_ae {f g : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    (hfg : f =ᵐ[μ.restrict X] g) : RenormIntegrableOn μ 𝒜 g := by
  have hτ_ae (τ : ℝ) (hτ : 0 < τ) : f =ᵐ[μ.restrict (𝒜.sets τ)] g :=
    ae_mono (Measure.restrict_mono (𝒜.sets_subset hτ) le_rfl) hfg
  refine ⟨fun τ hτ ↦ (hf.1 τ hτ).congr (hτ_ae τ hτ), renormIntegral μ 𝒜 f, ?_⟩
  refine hf.tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  exact integral_congr_ae (hτ_ae τ hτ)

/-- Renormalized integrals coincide for `μ.restrict X`-almost-everywhere equal functions. -/
lemma renormIntegral_congr_ae {f g : α → E} (hfg : f =ᵐ[μ.restrict X] g) :
    renormIntegral μ 𝒜 f = renormIntegral μ 𝒜 g := by
  by_cases hf : RenormIntegrableOn μ 𝒜 f
  · have hg := hf.congr_ae hfg
    refine tendsto_nhds_unique (hf.tendsto.congr' ?_) hg.tendsto
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (𝒜.sets_subset hτ) le_rfl) hfg)
  · have hg : ¬ RenormIntegrableOn μ 𝒜 g := fun h ↦ hf (h.congr_ae hfg.symm)
    rw [renormIntegral_eq_of_not_renormIntegrableOn hf,
      renormIntegral_eq_of_not_renormIntegrableOn hg]

/-- Renormalized integrals coincide for functions agreeing pointwise on `X`. -/
lemma renormIntegral_congr {f g : α → E} (hfg : EqOn f g X) :
    renormIntegral μ 𝒜 f = renormIntegral μ 𝒜 g :=
  renormIntegral_congr_ae
    ((ae_restrict_iff' 𝒜.measurableSet_target).mpr (Eventually.of_forall hfg))

/-- The zero function is renormalized integrable along any approximating family. -/
lemma renormIntegrableOn_zero : RenormIntegrableOn μ 𝒜 (0 : α → E) :=
  ⟨fun _ _ ↦ integrableOn_zero, 0, by simp⟩

/-- The renormalized integral of `0` is `0`. -/
@[simp, grind =]
lemma renormIntegral_zero : renormIntegral μ 𝒜 (0 : α → E) = 0 :=
  renormIntegral_eq_of_tendsto (fun _ _ ↦ integrableOn_zero) (by simp)

/-- Sum of renormalized integrable functions is renormalized integrable. -/
lemma RenormIntegrableOn.add {f g : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    (hg : RenormIntegrableOn μ 𝒜 g) : RenormIntegrableOn μ 𝒜 (f + g) := by
  refine ⟨fun τ hτ ↦ (hf.1 τ hτ).add (hg.1 τ hτ), renormIntegral μ 𝒜 f + renormIntegral μ 𝒜 g, ?_⟩
  refine (hf.tendsto.add hg.tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  exact (integral_add (hf.1 τ hτ) (hg.1 τ hτ)).symm

/-- Additivity of the renormalized integral. -/
theorem renormIntegral_add {f g : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    (hg : RenormIntegrableOn μ 𝒜 g) :
    renormIntegral μ 𝒜 (f + g) = renormIntegral μ 𝒜 f + renormIntegral μ 𝒜 g :=
  tendsto_nhds_unique (hf.add hg).tendsto <| by
    refine (hf.tendsto.add hg.tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact (integral_add (hf.1 τ hτ) (hg.1 τ hτ)).symm

/-- Negation preserves renormalized integrability. -/
lemma RenormIntegrableOn.neg {f : α → E} (hf : RenormIntegrableOn μ 𝒜 f) :
    RenormIntegrableOn μ 𝒜 (-f) := by
  refine ⟨fun τ hτ ↦ (hf.1 τ hτ).neg, -renormIntegral μ 𝒜 f, ?_⟩
  simpa only [Pi.neg_apply, integral_neg] using hf.tendsto.neg

@[simp]
lemma renormIntegrableOn_neg_iff {f : α → E} :
    RenormIntegrableOn μ 𝒜 (-f) ↔ RenormIntegrableOn μ 𝒜 f :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, RenormIntegrableOn.neg⟩

/-- Negation commutes unconditionally with the renormalized integral. -/
@[simp, grind =]
theorem renormIntegral_neg (f : α → E) :
    renormIntegral μ 𝒜 (-f) = -renormIntegral μ 𝒜 f := by
  by_cases hf : RenormIntegrableOn μ 𝒜 f
  · exact tendsto_nhds_unique hf.neg.tendsto
      (by simpa only [Pi.neg_apply, integral_neg] using hf.tendsto.neg)
  · have hnf : ¬ RenormIntegrableOn μ 𝒜 (-f) := by simpa using hf
    rw [renormIntegral_eq_of_not_renormIntegrableOn hnf,
      renormIntegral_eq_of_not_renormIntegrableOn hf, neg_zero]

/-- Difference of renormalized integrable functions is renormalized integrable. -/
lemma RenormIntegrableOn.sub {f g : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    (hg : RenormIntegrableOn μ 𝒜 g) : RenormIntegrableOn μ 𝒜 (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Linearity of the renormalized integral under subtraction. -/
theorem renormIntegral_sub {f g : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    (hg : RenormIntegrableOn μ 𝒜 g) :
    renormIntegral μ 𝒜 (f - g) = renormIntegral μ 𝒜 f - renormIntegral μ 𝒜 g := by
  rw [sub_eq_add_neg, renormIntegral_add hf hg.neg, renormIntegral_neg, sub_eq_add_neg]

/-- Scalar multiplication preserves renormalized integrability. -/
lemma RenormIntegrableOn.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) {f : α → E} (hf : RenormIntegrableOn μ 𝒜 f) :
    RenormIntegrableOn μ 𝒜 (c • f) := by
  refine ⟨fun τ hτ ↦ (hf.1 τ hτ).smul c, c • renormIntegral μ 𝒜 f, ?_⟩
  simpa only [Pi.smul_apply, integral_smul] using hf.tendsto.const_smul c

/-- Scalar multiplication commutes unconditionally with the renormalized integral. -/
theorem renormIntegral_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : α → E) :
    renormIntegral μ 𝒜 (c • f) = c • renormIntegral μ 𝒜 f := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : RenormIntegrableOn μ 𝒜 f
    · exact tendsto_nhds_unique (hf.smul c).tendsto
        (by simpa only [Pi.smul_apply, integral_smul] using hf.tendsto.const_smul c)
    · have hcf : ¬ RenormIntegrableOn μ 𝒜 (c • f) := by
        intro h
        have h' := h.smul c⁻¹
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
        exact hf h'
      rw [renormIntegral_eq_of_not_renormIntegrableOn hcf,
        renormIntegral_eq_of_not_renormIntegrableOn hf, smul_zero]

/-- Monotonicity of the renormalized integral for `μ.restrict X`-almost-everywhere ordered
real-valued renormalized integrable functions. -/
theorem renormIntegral_mono_ae {f g : α → ℝ} (hf : RenormIntegrableOn μ 𝒜 f)
    (hg : RenormIntegrableOn μ 𝒜 g) (hfg : ∀ᵐ x ∂μ.restrict X, f x ≤ g x) :
    renormIntegral μ 𝒜 f ≤ renormIntegral μ 𝒜 g := by
  refine le_of_tendsto_of_tendsto hf.tendsto hg.tendsto ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  exact setIntegral_mono_ae_restrict (hf.1 τ hτ) (hg.1 τ hτ)
    (ae_mono (Measure.restrict_mono (𝒜.sets_subset hτ) le_rfl) hfg)

/-- Monotonicity of the renormalized integral for real-valued renormalized integrable functions
ordered pointwise on `X`. -/
theorem renormIntegral_mono {f g : α → ℝ} (hf : RenormIntegrableOn μ 𝒜 f)
    (hg : RenormIntegrableOn μ 𝒜 g) (hfg : ∀ x ∈ X, f x ≤ g x) :
    renormIntegral μ 𝒜 f ≤ renormIntegral μ 𝒜 g :=
  renormIntegral_mono_ae hf hg
    ((ae_restrict_iff' 𝒜.measurableSet_target).mpr (Eventually.of_forall hfg))

/-- Non-negativity of the renormalized integral for functions non-negative `μ.restrict X`-a.e. -/
lemma renormIntegral_nonneg_ae {f : α → ℝ} (hf : ∀ᵐ x ∂μ.restrict X, 0 ≤ f x) :
    0 ≤ renormIntegral μ 𝒜 f := by
  by_cases hint : RenormIntegrableOn μ 𝒜 f
  · rw [← renormIntegral_zero (μ := μ) (𝒜 := 𝒜)]
    exact renormIntegral_mono_ae renormIntegrableOn_zero hint hf
  · rw [renormIntegral_eq_of_not_renormIntegrableOn hint]

/-- Non-negativity of the renormalized integral for functions non-negative on `X`. -/
lemma renormIntegral_nonneg {f : α → ℝ} (hf : ∀ x ∈ X, 0 ≤ f x) :
    0 ≤ renormIntegral μ 𝒜 f :=
  renormIntegral_nonneg_ae
    ((ae_restrict_iff' 𝒜.measurableSet_target).mpr (Eventually.of_forall hf))

/-- Uniform bound on cutoff $L^1$ norms bounds `‖renormIntegral μ 𝒜 f‖`. -/
lemma norm_renormIntegral_le_of_le {f : α → E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ τ : ℝ in atTop, ∫ x in 𝒜.sets τ, ‖f x‖ ∂μ ≤ C) :
    ‖renormIntegral μ 𝒜 f‖ ≤ C := by
  by_cases hf : RenormIntegrableOn μ 𝒜 f
  · refine le_of_tendsto hf.tendsto.norm ?_
    filter_upwards [hbound] with τ hτ
    exact (norm_integral_le_integral_norm _).trans hτ
  · rw [renormIntegral_eq_of_not_renormIntegrableOn hf, norm_zero]
    exact hC

/-- Triangle inequality for the renormalized integral when both `f` and `‖f ·‖` are renormalized
integrable along `𝒜`. -/
theorem norm_renormIntegral_le {f : α → E} (hf : RenormIntegrableOn μ 𝒜 f)
    (hfn : RenormIntegrableOn μ 𝒜 (fun x ↦ ‖f x‖)) :
    ‖renormIntegral μ 𝒜 f‖ ≤ renormIntegral μ 𝒜 (fun x ↦ ‖f x‖) := by
  refine le_of_tendsto_of_tendsto hf.tendsto.norm hfn.tendsto ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ _
  exact norm_integral_le_integral_norm _

end RenormIntegral

/-! ### 3. Bridge to Lebesgue Integrability and Half-Line Specialization -/

section LebesgueBridge

variable {α E : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
  {𝒜 : ApproximatingFamily α X} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is Lebesgue integrable on `X`, then the cutoff integrals `∫ x in 𝒜.sets τ, f x ∂μ`
converge to `∫ x in X, f x ∂μ` as `τ → ∞`. -/
theorem IntegrableOn.tendsto_integral_sets {f : α → E}
    (hf : IntegrableOn f X μ) :
    Tendsto (fun τ : ℝ ↦ ∫ x in 𝒜.sets τ, f x ∂μ) atTop (𝓝 (∫ x in X, f x ∂μ)) := by
  have hX : MeasurableSet X := 𝒜.measurableSet_target
  have h_lim : Tendsto (fun τ : ℝ ↦ ∫ x, (𝒜.sets τ).indicator f x ∂μ) atTop
      (𝓝 (∫ x, X.indicator f x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (X.indicator fun x ↦ ‖f x‖) ?_ ?_
      (_root_.MeasureTheory.IntegrableOn.integrable_indicator hf.norm hX)
      (Eventually.of_forall (𝒜.tendsto_indicator f))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      exact ((hf.mono_set (𝒜.sets_subset hτ)).integrable_indicator
        (𝒜.measurableSet_sets hτ)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hxτ : x ∈ 𝒜.sets τ
      · rw [indicator_of_mem hxτ, indicator_of_mem (𝒜.sets_subset hτ hxτ)]
      · rw [indicator_of_notMem hxτ, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  rw [integral_indicator hX] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  exact integral_indicator (𝒜.measurableSet_sets hτ)

/-- Every Lebesgue integrable function on `X` is renormalized integrable along any approximating
family `𝒜` exhausting `X`. -/
theorem IntegrableOn.renormIntegrableOn {f : α → E}
    (hf : IntegrableOn f X μ) : RenormIntegrableOn μ 𝒜 f :=
  ⟨fun _ hτ ↦ hf.mono_set (𝒜.sets_subset hτ), ∫ x in X, f x ∂μ,
    IntegrableOn.tendsto_integral_sets hf⟩

/-- For a Lebesgue integrable function on `X`, the renormalized integral agrees with the Lebesgue
integral `∫ x in X, f x ∂μ` independently of the choice of approximating family `𝒜`. -/
theorem IntegrableOn.renormIntegral_eq {f : α → E}
    (hf : IntegrableOn f X μ) : renormIntegral μ 𝒜 f = ∫ x in X, f x ∂μ :=
  renormIntegral_eq_of_tendsto (fun _ hτ ↦ hf.mono_set (𝒜.sets_subset hτ))
    (IntegrableOn.tendsto_integral_sets hf)

/-- Norm triangle inequality against the Lebesgue integral for `IntegrableOn f X μ`. -/
theorem norm_renormIntegral_le_integral_norm {f : α → E} (hf : IntegrableOn f X μ) :
    ‖renormIntegral μ 𝒜 f‖ ≤ ∫ x in X, ‖f x‖ ∂μ := by
  rw [IntegrableOn.renormIntegral_eq hf]
  exact norm_integral_le_integral_norm _

/-- For a non-negative real function (a.e. on `X`), renormalized integrability along `𝒜` implies
Lebesgue integrability on `X`. -/
theorem integrableOn_of_nonneg_of_renormIntegrableOn {f : α → ℝ}
    (hf_nonneg : ∀ᵐ x ∂μ.restrict X, 0 ≤ f x) (hf : RenormIntegrableOn μ 𝒜 f) :
    IntegrableOn f X μ := by
  have hX : MeasurableSet X := 𝒜.measurableSet_target
  have h_meas : AEStronglyMeasurable f (μ.restrict X) := by
    rw [← 𝒜.iUnion_nat_sets_eq]
    exact AEStronglyMeasurable.iUnion fun n ↦
      (hf.1 ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable
  let F : ℕ → α → ENNReal := fun n x ↦
    (𝒜.sets ((n : ℝ) + 1)).indicator (fun y ↦ ENNReal.ofReal (f y)) x
  have hF_meas (n : ℕ) : AEMeasurable (F n) (μ.restrict X) :=
    h_meas.aemeasurable.ennreal_ofReal.indicator (𝒜.measurableSet_sets (by positivity))
  have hF_mono : Monotone F := by
    intro m n hmn x
    by_cases hxm : x ∈ 𝒜.sets ((m : ℝ) + 1)
    · have hxn : x ∈ 𝒜.sets ((n : ℝ) + 1) :=
        𝒜.sets_mono (by positivity) (by gcongr) hxm
      simp [F, hxm, hxn]
    · simp only [F, indicator_of_notMem hxm]
      exact bot_le
  have hF_iSup : (fun x ↦ ⨆ n : ℕ, F n x) =ᵐ[μ.restrict X] fun x ↦ ENNReal.ofReal (f x) := by
    filter_upwards [ae_restrict_mem hX] with x hx
    obtain ⟨n₀, hn₀⟩ := 𝒜.exists_mem_nat hx
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le n₀ ?_)
    · by_cases hxn : x ∈ 𝒜.sets ((n : ℝ) + 1)
      · simp [F, hxn]
      · simp [F, hxn]
    · simp [F, hn₀]
  have hF_lint (n : ℕ) : ∫⁻ x in X, F n x ∂μ =
      ENNReal.ofReal (∫ x in 𝒜.sets ((n : ℝ) + 1), f x ∂μ) := by
    have hloc_nonneg : ∀ᵐ x ∂μ.restrict (𝒜.sets ((n : ℝ) + 1)), 0 ≤ f x :=
      ae_mono (Measure.restrict_mono (𝒜.sets_subset (by positivity)) le_rfl) hf_nonneg
    dsimp only [F]
    rw [setLIntegral_indicator (𝒜.measurableSet_sets (by positivity)),
      inter_eq_left.mpr (𝒜.sets_subset (by positivity)),
      ← ofReal_integral_eq_lintegral_ofReal (hf.1 ((n : ℝ) + 1) (by positivity)) hloc_nonneg]
  have h_mono_int : ∀ ⦃τ₁ τ₂ : ℝ⦄, 0 < τ₁ → τ₁ ≤ τ₂ →
      ∫ x in 𝒜.sets τ₁, f x ∂μ ≤ ∫ x in 𝒜.sets τ₂, f x ∂μ := by
    intro τ₁ τ₂ hτ₁ hle
    exact setIntegral_mono_set (hf.1 τ₂ (lt_of_lt_of_le hτ₁ hle))
      (ae_mono (Measure.restrict_mono (𝒜.sets_subset (lt_of_lt_of_le hτ₁ hle)) le_rfl) hf_nonneg)
      (𝒜.sets_mono hτ₁ hle).eventuallySubset
  have h_le_I (n : ℕ) : ∫ x in 𝒜.sets ((n : ℝ) + 1), f x ∂μ ≤ renormIntegral μ 𝒜 f := by
    refine ge_of_tendsto hf.tendsto ?_
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with τ hτ
    exact h_mono_int (by positivity) hτ
  have h_lint_lt : ∫⁻ x in X, ENNReal.ofReal (f x) ∂μ < ⊤ := by
    rw [← lintegral_congr_ae hF_iSup,
      lintegral_iSup' hF_meas (Eventually.of_forall fun x m n hmn ↦ hF_mono hmn x)]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
      (ENNReal.ofReal_lt_top (r := renormIntegral μ 𝒜 f))
    rw [hF_lint n]
    exact ENNReal.ofReal_le_ofReal (h_le_I n)
  exact ⟨h_meas, (hasFiniteIntegral_iff_ofReal hf_nonneg).mpr h_lint_lt⟩

/-- For a real function non-negative on `X`, renormalized integrability along `𝒜` is equivalent to
Lebesgue integrability on `X`. -/
theorem renormIntegrableOn_iff_integrableOn_of_nonneg {f : α → ℝ}
    (hf_nonneg : ∀ x ∈ X, 0 ≤ f x) :
    RenormIntegrableOn μ 𝒜 f ↔ IntegrableOn f X μ :=
  ⟨integrableOn_of_nonneg_of_renormIntegrableOn
    ((ae_restrict_iff' 𝒜.measurableSet_target).mpr (Eventually.of_forall hf_nonneg)),
    IntegrableOn.renormIntegrableOn⟩

/-- For a real function non-negative on `X`, the Lebesgue integral on `X` agrees with the
renormalized integral along `𝒜`. -/
theorem integral_eq_renormIntegral_of_nonneg {f : α → ℝ} (hf_nonneg : ∀ x ∈ X, 0 ≤ f x)
    (hf : RenormIntegrableOn μ 𝒜 f) :
    ∫ x in X, f x ∂μ = renormIntegral μ 𝒜 f :=
  (IntegrableOn.renormIntegral_eq
    (integrableOn_of_nonneg_of_renormIntegrableOn
      ((ae_restrict_iff' 𝒜.measurableSet_target).mpr (Eventually.of_forall hf_nonneg))
      hf)).symm

/-- Characterization of renormalized integrability along `ApproximatingFamily.halfLine` in terms of
interval integrals `∫ x in (0 : ℝ)..τ, f x`. -/
theorem renormIntegrableOn_halfLine_iff {f : ℝ → E} :
    RenormIntegrableOn volume ApproximatingFamily.halfLine f ↔
      (∀ τ > 0, IntervalIntegrable f volume 0 τ) ∧
        ∃ I : E, Tendsto (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..τ, f x) atTop (𝓝 I) := by
  constructor
  · rintro ⟨hint, I, hlim⟩
    refine ⟨fun τ hτ ↦ (ApproximatingFamily.integrableOn_halfLine_sets_iff_intervalIntegrable
      hτ.le).mp (hint τ hτ), I, hlim.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact ApproximatingFamily.integral_halfLine_sets_eq_intervalIntegral hτ
  · rintro ⟨hint, I, hlim⟩
    refine ⟨fun τ hτ ↦ (ApproximatingFamily.integrableOn_halfLine_sets_iff_intervalIntegrable
      hτ.le).mpr (hint τ hτ), I, hlim.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (ApproximatingFamily.integral_halfLine_sets_eq_intervalIntegral hτ).symm

/-- Evaluating the half-line renormalized integral from interval-integral convergence. -/
theorem renormIntegral_halfLine_eq_of_tendsto {f : ℝ → E}
    (hint : ∀ τ > 0, IntervalIntegrable f volume 0 τ) {I : E}
    (hlim : Tendsto (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..τ, f x) atTop (𝓝 I)) :
    renormIntegral volume ApproximatingFamily.halfLine f = I := by
  refine renormIntegral_eq_of_tendsto
    (fun τ hτ ↦ (ApproximatingFamily.integrableOn_halfLine_sets_iff_intervalIntegrable
      hτ.le).mpr (hint τ hτ)) (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (ApproximatingFamily.integral_halfLine_sets_eq_intervalIntegral hτ).symm

end LebesgueBridge

/-! ### 4. Uniform Convergence, Cauchy Criterion, and Continuity -/

section UniformAndContinuity

variable {α β E : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
  {𝒜 : ApproximatingFamily α X} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A parameterized family `g : β → α → E` is **uniformly renormalized integrable** on `Y : Set β`
along `𝒜` if `g y` is Bochner integrable on `𝒜.sets τ` for every `y ∈ Y` and `τ > 0`, and the
cutoff integrals `τ ↦ ∫ x in 𝒜.sets τ, g y x ∂μ` converge uniformly on `Y` as `τ → ∞`. -/
def RenormIntegrableUniformlyOn (μ : Measure α) (𝒜 : ApproximatingFamily α X)
    (Y : Set β) (g : β → α → E) : Prop :=
  (∀ y ∈ Y, ∀ τ > 0, IntegrableOn (g y) (𝒜.sets τ) μ) ∧
    ∃ I : β → E, TendstoUniformlyOn (fun τ y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ) I atTop Y

/-- Characterization of `PaperLib.MeasureTheory.RenormIntegrableUniformlyOn`. -/
lemma renormIntegrableUniformlyOn_def {Y : Set β} (g : β → α → E) :
    RenormIntegrableUniformlyOn μ 𝒜 Y g ↔
      (∀ y ∈ Y, ∀ τ > 0, IntegrableOn (g y) (𝒜.sets τ) μ) ∧
        ∃ I : β → E, TendstoUniformlyOn (fun τ y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ) I atTop Y :=
  Iff.rfl

/-- Uniform renormalized integrability on `Y` implies pointwise renormalized integrability for
every `y ∈ Y`. -/
lemma RenormIntegrableUniformlyOn.renormIntegrableOn {Y : Set β} {g : β → α → E}
    (hg : RenormIntegrableUniformlyOn μ 𝒜 Y g) {y : β} (hy : y ∈ Y) :
    RenormIntegrableOn μ 𝒜 (g y) := by
  obtain ⟨hloc, I, hI⟩ := hg
  exact ⟨hloc y hy, I y, hI.tendsto_at hy⟩

/-- Uniform renormalized integrability on `Y` yields uniform convergence of the cutoff integrals
to `fun y ↦ renormIntegral μ 𝒜 (g y)` on `Y`. -/
theorem RenormIntegrableUniformlyOn.tendstoUniformlyOn {Y : Set β} {g : β → α → E}
    (hg : RenormIntegrableUniformlyOn μ 𝒜 Y g) :
    TendstoUniformlyOn (fun τ y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ)
      (fun y ↦ renormIntegral μ 𝒜 (g y)) atTop Y := by
  obtain ⟨hloc, I, hI⟩ := hg
  refine hI.congr_right fun y hy ↦ ?_
  exact (renormIntegral_eq_of_tendsto (hloc y hy) (hI.tendsto_at hy)).symm

/-- Uniform renormalized integrability is inherited by subsets. -/
lemma RenormIntegrableUniformlyOn.mono {Y₁ Y₂ : Set β} {g : β → α → E} (hY : Y₁ ⊆ Y₂)
    (hg : RenormIntegrableUniformlyOn μ 𝒜 Y₂ g) : RenormIntegrableUniformlyOn μ 𝒜 Y₁ g :=
  ⟨fun y hy ↦ hg.1 y (hY hy), hg.2.imp fun _ hI ↦ hI.mono hY⟩

/-- Difference identity for cutoff integrals on `𝒜.sets τ₂ \ 𝒜.sets τ₁`. -/
private lemma setIntegral_sdiff_eq_sub {f : α → E} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂)
    (hf₂ : IntegrableOn f (𝒜.sets τ₂) μ) :
    ∫ x in 𝒜.sets τ₂ \ 𝒜.sets τ₁, f x ∂μ =
      (∫ x in 𝒜.sets τ₂, f x ∂μ) - ∫ x in 𝒜.sets τ₁, f x ∂μ :=
  setIntegral_sdiff (𝒜.measurableSet_sets hτ₁) hf₂ (𝒜.sets_mono hτ₁ hle)

/-- **Uniform Cauchy criterion** for renormalized integrability in a Banach space `E`: assuming
local integrability on each `𝒜.sets τ`, uniform convergence on `Y` holds if and only if the
difference integrals `∫ x in 𝒜.sets τ₂ \ 𝒜.sets τ₁, g y x ∂μ` are uniformly small. -/
theorem renormIntegrableUniformlyOn_iff_cauchy_of_integrableOn [CompleteSpace E]
    {Y : Set β} {g : β → α → E}
    (hg_int : ∀ y ∈ Y, ∀ τ > 0, IntegrableOn (g y) (𝒜.sets τ) μ) :
    RenormIntegrableUniformlyOn μ 𝒜 Y g ↔
      ∀ ε > 0, ∃ τ₀ > 0, ∀ y ∈ Y, ∀ τ₁ τ₂, τ₀ ≤ τ₁ → τ₁ ≤ τ₂ →
        ‖∫ x in 𝒜.sets τ₂ \ 𝒜.sets τ₁, g y x ∂μ‖ < ε := by
  let F : ℝ → β → E := fun τ y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ
  constructor
  · intro hg ε hε
    have hunif := Metric.tendstoUniformlyOn_iff.mp hg.tendstoUniformlyOn (ε / 2) (half_pos hε)
    obtain ⟨τ₀, hτ₀⟩ := eventually_atTop.mp hunif
    refine ⟨max τ₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro y hy τ₁ τ₂ h₁ h₁₂
    have hτ₁ : 0 < τ₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) h₁
    have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ h₁₂
    rw [setIntegral_sdiff_eq_sub hτ₁ h₁₂ (hg_int y hy τ₂ hτ₂)]
    have d₁ := hτ₀ τ₁ (le_trans (le_max_left _ _) h₁) y hy
    have d₂ := hτ₀ τ₂ (le_trans (le_max_left _ _) (le_trans h₁ h₁₂)) y hy
    rw [← dist_eq_norm]
    calc dist (F τ₂ y) (F τ₁ y)
        ≤ dist (F τ₂ y) (renormIntegral μ 𝒜 (g y)) +
            dist (renormIntegral μ 𝒜 (g y)) (F τ₁ y) := dist_triangle _ _ _
      _ = dist (renormIntegral μ 𝒜 (g y)) (F τ₂ y) +
            dist (renormIntegral μ 𝒜 (g y)) (F τ₁ y) := by rw [dist_comm (F τ₂ y)]
      _ < ε / 2 + ε / 2 := add_lt_add d₂ d₁
      _ = ε := add_halves ε
  · intro hcauchy
    have hlim (y : β) (hy : y ∈ Y) : ∃ L : E, Tendsto (fun τ ↦ F τ y) atTop (𝓝 L) := by
      refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
      obtain ⟨τ₀, hτ₀, hbound⟩ := hcauchy ε hε
      refine ⟨(fun τ ↦ F τ y) '' Ici τ₀, mem_map.mpr ?_, ?_⟩
      · filter_upwards [eventually_ge_atTop τ₀] with τ hτ
        exact ⟨τ, hτ, rfl⟩
      · rintro _ ⟨τ₁, h₁, rfl⟩ _ ⟨τ₂, h₂, rfl⟩
        rcases le_total τ₁ τ₂ with h₁₂ | h₂₁
        · have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₀ h₁
          have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ h₁₂
          rw [dist_comm, dist_eq_norm, ← setIntegral_sdiff_eq_sub hτ₁ h₁₂ (hg_int y hy τ₂ hτ₂)]
          exact hbound y hy τ₁ τ₂ h₁ h₁₂
        · have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₀ h₂
          have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₂ h₂₁
          rw [dist_eq_norm, ← setIntegral_sdiff_eq_sub hτ₂ h₂₁ (hg_int y hy τ₁ hτ₁)]
          exact hbound y hy τ₂ τ₁ h₂ h₂₁
    classical
    let I : β → E := fun y ↦ if hy : y ∈ Y then Classical.choose (hlim y hy) else 0
    refine ⟨hg_int, I, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨τ₀, hτ₀, hbound⟩ := hcauchy (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop τ₀] with τ₁ h₁ y hy
    have hI_lim : Tendsto (fun τ₂ ↦ F τ₂ y) atTop (𝓝 (I y)) := by
      dsimp only [I]
      split_ifs
      exact Classical.choose_spec (hlim y hy)
    have h_le : dist (I y) (F τ₁ y) ≤ ε / 2 := by
      refine le_of_tendsto (hI_lim.dist tendsto_const_nhds) ?_
      filter_upwards [eventually_ge_atTop τ₁] with τ₂ h₁₂
      have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₀ h₁
      have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ h₁₂
      rw [dist_eq_norm, ← setIntegral_sdiff_eq_sub hτ₁ h₁₂ (hg_int y hy τ₂ hτ₂)]
      exact (hbound y hy τ₁ τ₂ h₁ h₁₂).le
    exact lt_of_le_of_lt h_le (half_lt_self hε)

/-- Full **uniform Cauchy characterization** for `RenormIntegrableUniformlyOn`: uniform
renormalized integrability on `Y` is equivalent to local integrability on every `𝒜.sets τ` (`τ > 0`)
for each `y ∈ Y` together with the uniform Cauchy tail condition on `𝒜.sets τ₂ \ 𝒜.sets τ₁`. -/
theorem renormIntegrableUniformlyOn_iff_cauchy [CompleteSpace E] {Y : Set β} {g : β → α → E} :
    RenormIntegrableUniformlyOn μ 𝒜 Y g ↔
      (∀ y ∈ Y, ∀ τ > 0, IntegrableOn (g y) (𝒜.sets τ) μ) ∧
      ∀ ε > 0, ∃ τ₀ > 0, ∀ y ∈ Y, ∀ τ₁ τ₂, τ₀ ≤ τ₁ → τ₁ ≤ τ₂ →
        ‖∫ x in 𝒜.sets τ₂ \ 𝒜.sets τ₁, g y x ∂μ‖ < ε := by
  constructor
  · intro hg
    exact ⟨hg.1, (renormIntegrableUniformlyOn_iff_cauchy_of_integrableOn hg.1).mp hg⟩
  · rintro ⟨hg_int, hcauchy⟩
    exact (renormIntegrableUniformlyOn_iff_cauchy_of_integrableOn hg_int).mpr hcauchy

/-- Uniform limit of continuous cutoff integrals is `ContinuousOn Y`. -/
theorem continuousOn_renormIntegral [TopologicalSpace β] {Y : Set β} {g : β → α → E}
    (hg : RenormIntegrableUniformlyOn μ 𝒜 Y g)
    (hcont : ∀ τ > 0, ContinuousOn (fun y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ) Y) :
    ContinuousOn (fun y ↦ renormIntegral μ 𝒜 (g y)) Y := by
  refine hg.tendstoUniformlyOn.continuousOn ?_
  exact (eventually_gt_atTop (0 : ℝ)).frequently.mono hcont

/-- Continuity of parameter-dependent renormalized integrals on a compactly coherent space
(`CompactlyCoherentSpace β`, covering all locally compact and sequential/metric spaces) when
convergence is uniform on every compact subset. -/
theorem continuous_renormIntegral_of_uniformOn [TopologicalSpace β] [CompactlyCoherentSpace β]
    {g : β → α → E}
    (hg : ∀ K : Set β, IsCompact K → RenormIntegrableUniformlyOn μ 𝒜 K g)
    (hcont : ∀ τ > 0, Continuous (fun y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ)) :
    Continuous (fun y ↦ renormIntegral μ 𝒜 (g y)) :=
  CompactlyCoherentSpace.isCoherentWith.continuous_iff.mpr fun K hK ↦
    continuousOn_renormIntegral (hg K hK) fun τ hτ ↦ (hcont τ hτ).continuousOn

/-- Continuity on an open set `U` in a locally compact space when convergence is uniform on every
compact subset of `U`. -/
theorem continuousOn_renormIntegral_of_compact_subset [TopologicalSpace β] [LocallyCompactSpace β]
    {U : Set β} (hU : IsOpen U) {g : β → α → E}
    (hg : ∀ K : Set β, IsCompact K → K ⊆ U → RenormIntegrableUniformlyOn μ 𝒜 K g)
    (hcont : ∀ τ > 0, ContinuousOn (fun y ↦ ∫ x in 𝒜.sets τ, g y x ∂μ) U) :
    ContinuousOn (fun y ↦ renormIntegral μ 𝒜 (g y)) U := by
  intro y hy
  obtain ⟨K, hKy, hKU, hKc⟩ := local_compact_nhds (hU.mem_nhds hy)
  have hcontK : ContinuousOn (fun z ↦ renormIntegral μ 𝒜 (g z)) K :=
    continuousOn_renormIntegral (hg K hKc hKU) fun τ hτ ↦ (hcont τ hτ).mono hKU
  exact (hcontK.continuousAt hKy).continuousWithinAt

end UniformAndContinuity

/-! ### 5. Conditional Convergence and Non-Convergence Witnesses -/

section Witnesses

/-- Alternating harmonic step function `x ↦ (-1) ^ ⌊x⌋₊ / (⌊x⌋₊ + 1)` on `ℝ`. -/
noncomputable def altHarmonicStep (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ ⌊x⌋₊ / ((⌊x⌋₊ : ℝ) + 1)

/-- Definitional formula for `PaperLib.MeasureTheory.altHarmonicStep`. -/
lemma altHarmonicStep_def (x : ℝ) :
    altHarmonicStep x = (-1 : ℝ) ^ ⌊x⌋₊ / ((⌊x⌋₊ : ℝ) + 1) := by
  rw [altHarmonicStep]

private lemma measurable_altHarmonicStep : Measurable altHarmonicStep := by
  refine Measurable.div ?_ ?_
  · exact measurable_from_top.comp Nat.measurable_floor
  · exact (measurable_from_top.comp Nat.measurable_floor).add measurable_const

private lemma abs_altHarmonicStep_le_one (x : ℝ) : |altHarmonicStep x| ≤ 1 := by
  rw [altHarmonicStep_def, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hden : (1 : ℝ) ≤ |(⌊x⌋₊ : ℝ) + 1| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊]
  exact div_le_one_of_le₀ hden (abs_nonneg _)

private lemma intervalIntegrable_altHarmonicStep (a b : ℝ) :
    IntervalIntegrable altHarmonicStep volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    measurable_altHarmonicStep.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_altHarmonicStep_le_one x

private lemma integral_altHarmonicStep_unit (k : ℕ) :
    ∫ x in (k : ℝ)..((k : ℝ) + 1), altHarmonicStep x = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
    ← integral_Ico_eq_integral_Ioc]
  have heq : EqOn altHarmonicStep (fun _ ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1))
      (Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    have hfl : ⌊x⌋₊ = k := Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hx.1) |>.mpr hx
    simp [altHarmonicStep_def, hfl]
  rw [setIntegral_congr_fun measurableSet_Ico heq, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico, add_sub_cancel_left, max_eq_left zero_le_one, one_mul]

private lemma integral_altHarmonicStep_nat (N : ℕ) :
    ∫ x in (0 : ℝ)..(N : ℝ), altHarmonicStep x =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_altHarmonicStep 0 N)
      (intervalIntegrable_altHarmonicStep N ((N : ℝ) + 1)),
      ih, integral_altHarmonicStep_unit, Finset.sum_range_succ]

private lemma integral_abs_altHarmonicStep_nat (N : ℕ) :
    ∫ x in (0 : ℝ)..(N : ℝ), |altHarmonicStep x| =
      ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h_abs_unit : ∫ x in (N : ℝ)..((N : ℝ) + 1), |altHarmonicStep x| =
        1 / ((N : ℝ) + 1) := by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
        ← integral_Ico_eq_integral_Ioc]
      have heq : EqOn (fun x ↦ |altHarmonicStep x|) (fun _ ↦ 1 / ((N : ℝ) + 1))
          (Ico (N : ℝ) ((N : ℝ) + 1)) := by
        intro x hx
        have hfl : ⌊x⌋₊ = N := Nat.floor_eq_iff (Nat.cast_nonneg N |>.trans hx.1) |>.mpr hx
        dsimp only
        rw [altHarmonicStep_def, hfl, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      rw [setIntegral_congr_fun measurableSet_Ico heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico, add_sub_cancel_left, max_eq_left zero_le_one, one_mul]
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_altHarmonicStep 0 N).abs
      (intervalIntegrable_altHarmonicStep N ((N : ℝ) + 1)).abs,
      ih, h_abs_unit, Finset.sum_range_succ]

/-- The alternating harmonic step function is renormalized integrable along
`ApproximatingFamily.halfLine`. -/
theorem renormIntegrableOn_halfLine_altHarmonicStep :
    RenormIntegrableOn volume ApproximatingFamily.halfLine altHarmonicStep := by
  rw [renormIntegrableOn_halfLine_iff]
  refine ⟨fun τ _ ↦ intervalIntegrable_altHarmonicStep 0 τ, ?_⟩
  have h_antitone : Antitone (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro m n hmn
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨L, hL⟩ := h_antitone.tendsto_alternating_series_of_tendsto_zero h_zero
  have hL' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1))
      atTop (𝓝 L) := by
    simpa only [mul_one_div] using hL
  refine ⟨L, ?_⟩
  have h_floor_top : Tendsto (fun τ : ℝ ↦ ⌊τ⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun τ hτ ↦ Nat.le_floor hτ⟩
  have h_main : Tendsto (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..(⌊τ⌋₊ : ℝ), altHarmonicStep x)
      atTop (𝓝 L) := by
    simp_rw [integral_altHarmonicStep_nat]
    exact hL'.comp h_floor_top
  have h_rem : Tendsto (fun τ : ℝ ↦ ∫ x in (⌊τ⌋₊ : ℝ)..τ, altHarmonicStep x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h_zero.comp h_floor_top)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hfl_le : (⌊τ⌋₊ : ℝ) ≤ τ := Nat.floor_le hτ
    have hlt : τ < (⌊τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one τ
    have heq : EqOn altHarmonicStep (fun _ ↦ (-1 : ℝ) ^ ⌊τ⌋₊ / ((⌊τ⌋₊ : ℝ) + 1))
        (Ico (⌊τ⌋₊ : ℝ) τ) := by
      intro x hx
      have hfl : ⌊x⌋₊ = ⌊τ⌋₊ :=
        Nat.floor_eq_iff (Nat.cast_nonneg _ |>.trans hx.1) |>.mpr ⟨hx.1, lt_trans hx.2 hlt⟩
      simp [altHarmonicStep_def, hfl]
    rw [Real.norm_eq_abs, intervalIntegral.integral_of_le hfl_le, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hfl_le), abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hfl_le), abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (⌊τ⌋₊ : ℝ) + 1)]
    calc (τ - (⌊τ⌋₊ : ℝ)) * (1 / ((⌊τ⌋₊ : ℝ) + 1))
        ≤ 1 * (1 / ((⌊τ⌋₊ : ℝ) + 1)) := by gcongr; linarith
      _ = 1 / ((⌊τ⌋₊ : ℝ) + 1) := one_mul _
  simpa only [add_zero] using (h_main.add h_rem).congr (fun τ ↦
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_altHarmonicStep 0 ⌊τ⌋₊)
      (intervalIntegrable_altHarmonicStep ⌊τ⌋₊ τ))

/-- The alternating harmonic step function is not Lebesgue integrable on `[0, ∞)`. -/
theorem not_integrableOn_Ici_altHarmonicStep :
    ¬ IntegrableOn altHarmonicStep (Ici (0 : ℝ)) volume := by
  intro hint
  have h_bdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ≤
      ∫ x in Ici (0 : ℝ), |altHarmonicStep x| := by
    intro N
    rw [← integral_abs_altHarmonicStep_nat N,
      ← ApproximatingFamily.integral_halfLine_sets_eq_intervalIntegral (Nat.cast_nonneg N),
      ApproximatingFamily.halfLine_sets]
    exact setIntegral_mono_set hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      Ico_subset_Ici_self.eventuallySubset
  have h_top : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) atTop atTop := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ :=
    (h_top.eventually_gt_atTop (∫ x in Ici (0 : ℝ), |altHarmonicStep x|)).exists
  linarith [h_bdd N]

/-- Existence of a function on `[0, ∞)` that is renormalized integrable along
`ApproximatingFamily.halfLine` yet fails to be Lebesgue integrable on `[0, ∞)`. -/
theorem exists_renormIntegrableOn_not_integrableOn :
    ∃ f : ℝ → ℝ, RenormIntegrableOn volume ApproximatingFamily.halfLine f ∧
      ¬ IntegrableOn f (Ici (0 : ℝ)) volume :=
  ⟨altHarmonicStep, renormIntegrableOn_halfLine_altHarmonicStep,
    not_integrableOn_Ici_altHarmonicStep⟩

/-- Boundedness does not imply renormalized integrability: `x ↦ exp (i x)` is bounded (`‖·‖ = 1`)
and locally integrable, yet fails `RenormIntegrableOn` along `ApproximatingFamily.halfLine`. -/
theorem not_renormIntegrableOn_halfLine_cexp_I_mul :
    ¬ RenormIntegrableOn volume ApproximatingFamily.halfLine
      (fun x : ℝ ↦ Complex.exp (Complex.I * x)) := by
  intro h
  obtain ⟨_, L, hlim⟩ := renormIntegrableOn_halfLine_iff.mp h
  have h_eval (τ : ℝ) : ∫ x in (0 : ℝ)..τ, Complex.exp (Complex.I * x) =
      -Complex.I * (Complex.exp (Complex.I * τ) - 1) := by
    have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -Complex.I * Complex.exp (Complex.I * t))
        (Complex.exp (Complex.I * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          (hasDerivAt_id x).ofReal_comp.const_mul Complex.I
      have h2 := (Complex.hasDerivAt_exp (Complex.I * x)).comp x h1
      have h3 := h2.const_mul (-Complex.I)
      refine h3.congr_deriv ?_
      calc -Complex.I * (Complex.exp (Complex.I * x) * Complex.I)
          = (-Complex.I * Complex.I) * Complex.exp (Complex.I * x) := by ring
        _ = 1 * Complex.exp (Complex.I * x) := by simp
        _ = Complex.exp (Complex.I * x) := one_mul _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have h_even : Tendsto (fun n : ℕ ↦ (2 * Real.pi * n : ℝ)) atTop atTop := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hpos).congr fun n ↦ by ring
  have h_odd : Tendsto (fun n : ℕ ↦ (2 * Real.pi * n + Real.pi : ℝ)) atTop atTop :=
    h_even.atTop_add tendsto_const_nhds
  have h0 : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi * n), Complex.exp (Complex.I * x))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [h_eval]
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi * n : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi * n : ℝ) : ℂ) = ↑n * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I n
    rw [hexp, sub_self, mul_zero]
  have h2i : Tendsto
      (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi * n + Real.pi), Complex.exp (Complex.I * x))
      atTop (𝓝 (2 * Complex.I)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [h_eval]
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi * n + Real.pi : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * ((2 * Real.pi * n + Real.pi : ℝ) : ℂ) =
          ↑n * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    rw [hexp]
    ring
  have hL0 : L = 0 := tendsto_nhds_unique (hlim.comp h_even) h0
  have hL2i : L = 2 * Complex.I := tendsto_nhds_unique (hlim.comp h_odd) h2i
  rw [hL0] at hL2i
  exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) hL2i.symm

end Witnesses

end PaperLib.MeasureTheory
