module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Almost Increasing Quotients, Generalized Φ-Functions, and Extended Evaluation

This module develops the foundational calculus of power-quotient growth conditions `(aInc)_p` and
`(Inc)_p`, two-sided scale equivalence, non-degenerate `Φ`-prefunctions, weak `Φ`-functions
(`Φ_w`), convex `Φ`-functions (`Φ_c`), restricted essential extrema `φ_S^+` and `φ_S^-`, and
extended evaluation onto `[0, ∞]`.

## Main definitions

* `PaperLib.MeasureTheory.HasAlmostIncQuotientWith`, `PaperLib.MeasureTheory.HasAlmostIncQuotient`,
  `PaperLib.MeasureTheory.HasIncQuotient`, `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith`,
  `PaperLib.MeasureTheory.HasAlmostIncQuotientOn`, `PaperLib.MeasureTheory.HasIncQuotientOn`:
  single-variable and measure-space `(aInc)_p` and `(Inc)_p` conditions.
* `PaperLib.MeasureTheory.PhiScaleEquivWith`, `PaperLib.MeasureTheory.PhiScaleEquiv`,
  `PaperLib.MeasureTheory.PhiProfilePointwiseEquivWith`,
  `PaperLib.MeasureTheory.PhiProfilePointwiseEquiv`,
  `PaperLib.MeasureTheory.PhiProfileAEEquivWith`, `PaperLib.MeasureTheory.PhiProfileAEEquiv`:
  two-sided scale equivalence with quantitative constant `L ≥ 1` and its existential forms.
* `PaperLib.MeasureTheory.IsNondegeneratePhi`, `PaperLib.MeasureTheory.IsPhiPrefunction`,
  `PaperLib.MeasureTheory.IsWeakPhiFunctionWith`, `PaperLib.MeasureTheory.IsWeakPhiFunction`,
  `PaperLib.MeasureTheory.IsConvexPhiFunction`, `PaperLib.MeasureTheory.IsGenPhiPrefunction`,
  `PaperLib.MeasureTheory.IsGenWeakPhiFunctionWith`, `PaperLib.MeasureTheory.IsGenWeakPhiFunction`,
  `PaperLib.MeasureTheory.IsGenConvexPhiFunction`: single-variable and generalized `Φ`-classes.
* `PaperLib.MeasureTheory.phiSetEssSup`, `PaperLib.MeasureTheory.phiSetEssInf`,
  `PaperLib.MeasureTheory.extendPhi`, `PaperLib.MeasureTheory.extendGenPhi`: restricted essential
  extrema and extended evaluation onto `ℝ≥0∞`.

## Main results

* `PaperLib.MeasureTheory.HasAlmostIncQuotientWith.of_le_exponent`, `map_mul_le`,
  `le_map_mul_of_pos`, `le_map_mul`, `of_phiScaleEquivWith`,
  `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith.of_phiProfileAEEquivWith`: exponent
  antitonicity, dilation bounds, and `(aInc)_p` stability under scale equivalence.
* `PaperLib.MeasureTheory.isWeakPhiFunctionWith_iff_isNondegeneratePhi`,
  `PaperLib.MeasureTheory.IsGenPhiPrefunction.mono_ac`,
  `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith.phiSetEssSup`,
  `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith.phiSetEssInf`,
  `PaperLib.MeasureTheory.IsGenPhiPrefunction.aemeasurable_extendGenPhi`: non-degenerate `(aInc)_1`
  criterion, absolute-continuity transfer, essential extrema, and extended measurability.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, `doi:10.1007/978-3-030-15100-3`.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, `doi:10.1007/bfb0072210`.
* L. Diening, P. Harjulehto, P. Hästö, and M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, `doi:10.1007/978-3-642-18363-8`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section AlmostIncQuotient

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` satisfies `(aInc)_p` with constant `a ≥ 1` if `1 ≤ a` and
`ψ s / s ^ p ≤ a * (ψ t / t ^ p)` for all `0 < s < t`. -/
@[expose] def HasAlmostIncQuotientWith (p : ℝ) (a : ℝ≥0) (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ a ∧ ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t →
    ψ s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (ψ t / (t : ℝ≥0∞) ^ p)

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasAlmostIncQuotientWith`. -/
theorem hasAlmostIncQuotientWith_def (p : ℝ) (a : ℝ≥0) (ψ : ℝ≥0 → ℝ≥0∞) :
    HasAlmostIncQuotientWith p a ψ ↔
      1 ≤ a ∧ ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t →
        ψ s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (ψ t / (t : ℝ≥0∞) ^ p) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasAlmostIncQuotientWith`. -/
@[grind =] theorem hasAlmostIncQuotientWith_iff {p : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞} :
    HasAlmostIncQuotientWith p a ψ ↔
      1 ≤ a ∧ ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t →
        ψ s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (ψ t / (t : ℝ≥0∞) ^ p) := Iff.rfl

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` satisfies `(aInc)_p` if it satisfies `(aInc)_p` for some `a ≥ 1`. -/
@[expose] def HasAlmostIncQuotient (p : ℝ) (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ a : ℝ≥0, HasAlmostIncQuotientWith p a ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasAlmostIncQuotient`. -/
theorem hasAlmostIncQuotient_def (p : ℝ) (ψ : ℝ≥0 → ℝ≥0∞) :
    HasAlmostIncQuotient p ψ ↔ ∃ a : ℝ≥0, HasAlmostIncQuotientWith p a ψ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasAlmostIncQuotient`. -/
@[grind =] theorem hasAlmostIncQuotient_iff {p : ℝ} {ψ : ℝ≥0 → ℝ≥0∞} :
    HasAlmostIncQuotient p ψ ↔ ∃ a : ℝ≥0, HasAlmostIncQuotientWith p a ψ := Iff.rfl

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` satisfies `(Inc)_p` if `t ↦ ψ t / t ^ p` is nondecreasing on
`(0, ∞)`. -/
@[expose] def HasIncQuotient (p : ℝ) (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t → ψ s / (s : ℝ≥0∞) ^ p ≤ ψ t / (t : ℝ≥0∞) ^ p

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasIncQuotient`. -/
theorem hasIncQuotient_def (p : ℝ) (ψ : ℝ≥0 → ℝ≥0∞) :
    HasIncQuotient p ψ ↔
      ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t → ψ s / (s : ℝ≥0∞) ^ p ≤ ψ t / (t : ℝ≥0∞) ^ p := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasIncQuotient`. -/
@[grind =] theorem hasIncQuotient_iff {p : ℝ} {ψ : ℝ≥0 → ℝ≥0∞} :
    HasIncQuotient p ψ ↔
      ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t → ψ s / (s : ℝ≥0∞) ^ p ≤ ψ t / (t : ℝ≥0∞) ^ p := Iff.rfl

/-- `(Inc)_p` is equivalent to `(aInc)_p` with constant `a = 1`. -/
theorem hasIncQuotient_iff_hasAlmostIncQuotientWith_one {p : ℝ} {ψ : ℝ≥0 → ℝ≥0∞} :
    HasIncQuotient p ψ ↔ HasAlmostIncQuotientWith p 1 ψ := by
  simp [HasIncQuotient, HasAlmostIncQuotientWith]

/-- Every profile satisfying `(Inc)_p` satisfies `(aInc)_p` with constant `a = 1`. -/
theorem HasIncQuotient.hasAlmostIncQuotientWith {p : ℝ} {ψ : ℝ≥0 → ℝ≥0∞}
    (h : HasIncQuotient p ψ) : HasAlmostIncQuotientWith p 1 ψ :=
  hasIncQuotient_iff_hasAlmostIncQuotientWith_one.1 h

/-- Every profile satisfying `(Inc)_p` satisfies `(aInc)_p`. -/
theorem HasIncQuotient.hasAlmostIncQuotient {p : ℝ} {ψ : ℝ≥0 → ℝ≥0∞}
    (h : HasIncQuotient p ψ) : HasAlmostIncQuotient p ψ :=
  ⟨1, h.hasAlmostIncQuotientWith⟩

/-- If `HasAlmostIncQuotientWith p a ψ`, then `1 ≤ a`. -/
theorem HasAlmostIncQuotientWith.one_le {p : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (h : HasAlmostIncQuotientWith p a ψ) : 1 ≤ a := h.1

/-- Quotient inequality extracted from `HasAlmostIncQuotientWith p a ψ`. -/
theorem HasAlmostIncQuotientWith.div_le {p : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (h : HasAlmostIncQuotientWith p a ψ) {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    ψ s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (ψ t / (t : ℝ≥0∞) ^ p) := h.2 hs hst

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` satisfies `(aInc)_p` on `(α, μ)` with uniform
constant `a ≥ 1` if `1 ≤ a` and `μ`-almost every section satisfies `(aInc)_p` with constant `a`. -/
@[expose] def HasAlmostIncQuotientOnWith {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (a : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ a ∧ ∀ᵐ x ∂μ, ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t →
    φ x s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞) ^ p)

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith`. -/
theorem hasAlmostIncQuotientOnWith_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (a : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasAlmostIncQuotientOnWith μ p a φ ↔
      1 ≤ a ∧ ∀ᵐ x ∂μ, ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t →
        φ x s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞) ^ p) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith`. -/
@[grind =] theorem hasAlmostIncQuotientOnWith_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasAlmostIncQuotientOnWith μ p a φ ↔
      1 ≤ a ∧ ∀ᵐ x ∂μ, ∀ ⦃s t : ℝ≥0⦄, 0 < s → s < t →
        φ x s / (s : ℝ≥0∞) ^ p ≤ (a : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞) ^ p) := Iff.rfl

/-- Sectionwise characterization of `PaperLib.MeasureTheory.HasAlmostIncQuotientOnWith`. -/
theorem hasAlmostIncQuotientOnWith_iff_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasAlmostIncQuotientOnWith μ p a φ ↔
      1 ≤ a ∧ ∀ᵐ x ∂μ, HasAlmostIncQuotientWith p a (φ x) :=
  ⟨fun h ↦ ⟨h.1, h.2.mono fun _ hx ↦ ⟨h.1, hx⟩⟩, fun h ↦ ⟨h.1, h.2.mono fun _ hx ↦ hx.2⟩⟩

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` satisfies `(aInc)_p` on `(α, μ)` if there exists a
uniform constant `a ≥ 1` witnessing `HasAlmostIncQuotientOnWith μ p a φ`. -/
@[expose] def HasAlmostIncQuotientOn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ a : ℝ≥0, HasAlmostIncQuotientOnWith μ p a φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasAlmostIncQuotientOn`. -/
theorem hasAlmostIncQuotientOn_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasAlmostIncQuotientOn μ p φ ↔ ∃ a : ℝ≥0, HasAlmostIncQuotientOnWith μ p a φ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasAlmostIncQuotientOn`. -/
@[grind =] theorem hasAlmostIncQuotientOn_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasAlmostIncQuotientOn μ p φ ↔ ∃ a : ℝ≥0, HasAlmostIncQuotientOnWith μ p a φ := Iff.rfl

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` satisfies `(Inc)_p` on `(α, μ)` if `μ`-almost every
section satisfies `(Inc)_p`. -/
@[expose] def HasIncQuotientOn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ᵐ x ∂μ, HasIncQuotient p (φ x)

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasIncQuotientOn`. -/
theorem hasIncQuotientOn_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasIncQuotientOn μ p φ ↔ ∀ᵐ x ∂μ, HasIncQuotient p (φ x) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasIncQuotientOn`. -/
@[grind =] theorem hasIncQuotientOn_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasIncQuotientOn μ p φ ↔ ∀ᵐ x ∂μ, HasIncQuotient p (φ x) := Iff.rfl

/-- `(Inc)_p` on `(α, μ)` is equivalent to `(aInc)_p` on `(α, μ)` with constant `1`. -/
theorem hasIncQuotientOn_iff_hasAlmostIncQuotientOnWith_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasIncQuotientOn μ p φ ↔ HasAlmostIncQuotientOnWith μ p 1 φ := by
  refine ⟨fun h ↦ ⟨le_rfl, h.mono fun _ hx ⦃s t⦄ hs hst ↦ ?_⟩,
    fun h ↦ h.2.mono fun _ hx ⦃s t⦄ hs hst ↦ ?_⟩
  · simpa using hx hs hst
  · simpa using hx hs hst

/-- Every profile satisfying `(Inc)_p` on `(α, μ)` satisfies `(aInc)_p` on `(α, μ)` with
constant `1`. -/
theorem HasIncQuotientOn.hasAlmostIncQuotientOnWith {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasIncQuotientOn μ p φ) :
    HasAlmostIncQuotientOnWith μ p 1 φ :=
  hasIncQuotientOn_iff_hasAlmostIncQuotientOnWith_one.1 h

/-- Every profile satisfying `(Inc)_p` on `(α, μ)` satisfies `(aInc)_p` on `(α, μ)`. -/
theorem HasIncQuotientOn.hasAlmostIncQuotientOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasIncQuotientOn μ p φ) :
    HasAlmostIncQuotientOn μ p φ :=
  ⟨1, h.hasAlmostIncQuotientOnWith⟩

/-- Single-variable profiles `φ, ψ : ℝ≥0 → ℝ≥0∞` are two-sided scale equivalent with constant
`L ≥ 1` if `1 ≤ L` and `ψ (L⁻¹ * t) ≤ φ t ≤ ψ (L * t)` for all `t : ℝ≥0`. -/
@[expose] def PhiScaleEquivWith (L : ℝ≥0) (φ ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ L ∧ ∀ t : ℝ≥0, ψ (L⁻¹ * t) ≤ φ t ∧ φ t ≤ ψ (L * t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.PhiScaleEquivWith`. -/
theorem phiScaleEquivWith_def (L : ℝ≥0) (φ ψ : ℝ≥0 → ℝ≥0∞) :
    PhiScaleEquivWith L φ ψ ↔ 1 ≤ L ∧ ∀ t : ℝ≥0, ψ (L⁻¹ * t) ≤ φ t ∧ φ t ≤ ψ (L * t) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.PhiScaleEquivWith`. -/
@[grind =] theorem phiScaleEquivWith_iff {L : ℝ≥0} {φ ψ : ℝ≥0 → ℝ≥0∞} :
    PhiScaleEquivWith L φ ψ ↔ 1 ≤ L ∧ ∀ t : ℝ≥0, ψ (L⁻¹ * t) ≤ φ t ∧ φ t ≤ ψ (L * t) := Iff.rfl

/-- Two single-variable profiles `φ, ψ : ℝ≥0 → ℝ≥0∞` are two-sided scale equivalent if there
exists `L ≥ 1` with `PhiScaleEquivWith L φ ψ`. -/
@[expose] def PhiScaleEquiv (φ ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, PhiScaleEquivWith L φ ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.PhiScaleEquiv`. -/
theorem phiScaleEquiv_def (φ ψ : ℝ≥0 → ℝ≥0∞) :
    PhiScaleEquiv φ ψ ↔ ∃ L : ℝ≥0, PhiScaleEquivWith L φ ψ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.PhiScaleEquiv`. -/
@[grind =] theorem phiScaleEquiv_iff {φ ψ : ℝ≥0 → ℝ≥0∞} :
    PhiScaleEquiv φ ψ ↔ ∃ L : ℝ≥0, PhiScaleEquivWith L φ ψ := Iff.rfl

/-- Bivariate profiles `φ, ψ : α → ℝ≥0 → ℝ≥0∞` are pointwise scale equivalent with constant
`L ≥ 1` if `1 ≤ L` and `ψ x (L⁻¹ * t) ≤ φ x t ≤ ψ x (L * t)` for all `x` and `t`. -/
@[expose] def PhiProfilePointwiseEquivWith {α : Type*} (L : ℝ≥0) (φ ψ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ L ∧ ∀ (x : α) (t : ℝ≥0), ψ x (L⁻¹ * t) ≤ φ x t ∧ φ x t ≤ ψ x (L * t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.PhiProfilePointwiseEquivWith`. -/
theorem phiProfilePointwiseEquivWith_def {α : Type*} (L : ℝ≥0) (φ ψ : α → ℝ≥0 → ℝ≥0∞) :
    PhiProfilePointwiseEquivWith L φ ψ ↔
      1 ≤ L ∧ ∀ (x : α) (t : ℝ≥0), ψ x (L⁻¹ * t) ≤ φ x t ∧ φ x t ≤ ψ x (L * t) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.PhiProfilePointwiseEquivWith`. -/
@[grind =] theorem phiProfilePointwiseEquivWith_iff {α : Type*} {L : ℝ≥0}
    {φ ψ : α → ℝ≥0 → ℝ≥0∞} :
    PhiProfilePointwiseEquivWith L φ ψ ↔
      1 ≤ L ∧ ∀ (x : α) (t : ℝ≥0), ψ x (L⁻¹ * t) ≤ φ x t ∧ φ x t ≤ ψ x (L * t) := Iff.rfl

/-- Bivariate profiles `φ, ψ : α → ℝ≥0 → ℝ≥0∞` are pointwise scale equivalent if there exists
`L ≥ 1` with `PhiProfilePointwiseEquivWith L φ ψ`. -/
@[expose] def PhiProfilePointwiseEquiv {α : Type*} (φ ψ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, PhiProfilePointwiseEquivWith L φ ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.PhiProfilePointwiseEquiv`. -/
theorem phiProfilePointwiseEquiv_def {α : Type*} (φ ψ : α → ℝ≥0 → ℝ≥0∞) :
    PhiProfilePointwiseEquiv φ ψ ↔ ∃ L : ℝ≥0, PhiProfilePointwiseEquivWith L φ ψ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.PhiProfilePointwiseEquiv`. -/
@[grind =] theorem phiProfilePointwiseEquiv_iff {α : Type*} {φ ψ : α → ℝ≥0 → ℝ≥0∞} :
    PhiProfilePointwiseEquiv φ ψ ↔ ∃ L : ℝ≥0, PhiProfilePointwiseEquivWith L φ ψ := Iff.rfl

/-- Bivariate profiles `φ, ψ : α → ℝ≥0 → ℝ≥0∞` are `μ`-almost-everywhere scale equivalent with
uniform constant `L ≥ 1` if `1 ≤ L` and `ψ x (L⁻¹ * t) ≤ φ x t ≤ ψ x (L * t)` holds for all
`t : ℝ≥0` for `μ`-almost every `x`. -/
@[expose] def PhiProfileAEEquivWith {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (L : ℝ≥0) (φ ψ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ L ∧ ∀ᵐ x ∂μ, ∀ t : ℝ≥0, ψ x (L⁻¹ * t) ≤ φ x t ∧ φ x t ≤ ψ x (L * t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.PhiProfileAEEquivWith`. -/
theorem phiProfileAEEquivWith_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (L : ℝ≥0) (φ ψ : α → ℝ≥0 → ℝ≥0∞) :
    PhiProfileAEEquivWith μ L φ ψ ↔
      1 ≤ L ∧ ∀ᵐ x ∂μ, ∀ t : ℝ≥0, ψ x (L⁻¹ * t) ≤ φ x t ∧ φ x t ≤ ψ x (L * t) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.PhiProfileAEEquivWith`. -/
@[grind =] theorem phiProfileAEEquivWith_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞} :
    PhiProfileAEEquivWith μ L φ ψ ↔
      1 ≤ L ∧ ∀ᵐ x ∂μ, ∀ t : ℝ≥0, ψ x (L⁻¹ * t) ≤ φ x t ∧ φ x t ≤ ψ x (L * t) := Iff.rfl

/-- Bivariate profiles `φ, ψ : α → ℝ≥0 → ℝ≥0∞` are `μ`-almost-everywhere scale equivalent if there
exists `L ≥ 1` with `PhiProfileAEEquivWith μ L φ ψ`. -/
@[expose] def PhiProfileAEEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ ψ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, PhiProfileAEEquivWith μ L φ ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.PhiProfileAEEquiv`. -/
theorem phiProfileAEEquiv_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ ψ : α → ℝ≥0 → ℝ≥0∞) :
    PhiProfileAEEquiv μ φ ψ ↔ ∃ L : ℝ≥0, PhiProfileAEEquivWith μ L φ ψ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.PhiProfileAEEquiv`. -/
@[grind =] theorem phiProfileAEEquiv_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ ψ : α → ℝ≥0 → ℝ≥0∞} :
    PhiProfileAEEquiv μ φ ψ ↔ ∃ L : ℝ≥0, PhiProfileAEEquivWith μ L φ ψ := Iff.rfl

/-- Pointwise scale equivalence implies `μ`-almost-everywhere scale equivalence with the same
constant `L`. -/
theorem PhiProfilePointwiseEquivWith.phiProfileAEEquivWith {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (h : PhiProfilePointwiseEquivWith L φ ψ) : PhiProfileAEEquivWith μ L φ ψ :=
  ⟨h.1, Eventually.of_forall h.2⟩

/-- Pointwise scale equivalence implies `μ`-almost-everywhere scale equivalence. -/
theorem PhiProfilePointwiseEquiv.phiProfileAEEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ ψ : α → ℝ≥0 → ℝ≥0∞} (h : PhiProfilePointwiseEquiv φ ψ) :
    PhiProfileAEEquiv μ φ ψ :=
  let ⟨L, hL⟩ := h; ⟨L, hL.phiProfileAEEquivWith μ⟩

/-! ### Basic Properties of `(aInc)_p` and Two-Sided Scale Equivalence -/

/-- **Exponent antitonicity**: if `p ≤ q`, then `(aInc)_q` with constant `a` implies `(aInc)_p`
with the same constant `a`. -/
theorem HasAlmostIncQuotientWith.of_le_exponent {p q : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientWith q a ψ) (hpq : p ≤ q) :
    HasAlmostIncQuotientWith p a ψ := by
  refine ⟨hψ.1, fun {s t} hs hst ↦ ?_⟩
  have hqp : 0 ≤ q - p := sub_nonneg.2 hpq
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hs.trans hst).ne'
  have hpow : (s : ℝ≥0∞) ^ (q - p) ≤ (t : ℝ≥0∞) ^ (q - p) :=
    ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hst.le) hqp
  have hs_id : ψ s / (s : ℝ≥0∞) ^ p = (s : ℝ≥0∞) ^ (q - p) * (ψ s / (s : ℝ≥0∞) ^ q) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
      mul_left_comm, ← ENNReal.rpow_add _ _ hs0 ENNReal.coe_ne_top]
    ring_nf
  have ht_id : (t : ℝ≥0∞) ^ (q - p) * (ψ t / (t : ℝ≥0∞) ^ q) = ψ t / (t : ℝ≥0∞) ^ p := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
      mul_left_comm, ← ENNReal.rpow_add _ _ ht0 ENNReal.coe_ne_top]
    ring_nf
  calc ψ s / (s : ℝ≥0∞) ^ p
      = (s : ℝ≥0∞) ^ (q - p) * (ψ s / (s : ℝ≥0∞) ^ q) := hs_id
    _ ≤ (t : ℝ≥0∞) ^ (q - p) * ((a : ℝ≥0∞) * (ψ t / (t : ℝ≥0∞) ^ q)) :=
        mul_le_mul' hpow (hψ.2 hs hst)
    _ = (a : ℝ≥0∞) * ((t : ℝ≥0∞) ^ (q - p) * (ψ t / (t : ℝ≥0∞) ^ q)) := mul_left_comm _ _ _
    _ = (a : ℝ≥0∞) * (ψ t / (t : ℝ≥0∞) ^ p) := by rw [ht_id]

/-- Exponent antitonicity for `HasAlmostIncQuotient`. -/
theorem HasAlmostIncQuotient.of_le_exponent {p q : ℝ} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotient q ψ) (hpq : p ≤ q) : HasAlmostIncQuotient p ψ :=
  let ⟨a, ha⟩ := hψ; ⟨a, ha.of_le_exponent hpq⟩

/-- Exponent antitonicity for `HasIncQuotient`. -/
theorem HasIncQuotient.of_le_exponent {p q : ℝ} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasIncQuotient q ψ) (hpq : p ≤ q) : HasIncQuotient p ψ :=
  hasIncQuotient_iff_hasAlmostIncQuotientWith_one.2
    (hψ.hasAlmostIncQuotientWith.of_le_exponent hpq)

/-- Exponent antitonicity on `(α, μ)` for `HasAlmostIncQuotientOnWith`. -/
theorem HasAlmostIncQuotientOnWith.of_le_exponent {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : HasAlmostIncQuotientOnWith μ q a φ) (hpq : p ≤ q) :
    HasAlmostIncQuotientOnWith μ p a φ :=
  hasAlmostIncQuotientOnWith_iff_ae.2
    ⟨hφ.1, (hasAlmostIncQuotientOnWith_iff_ae.1 hφ).2.mono fun _ hx ↦ hx.of_le_exponent hpq⟩

/-- Exponent antitonicity on `(α, μ)` for `HasAlmostIncQuotientOn`. -/
theorem HasAlmostIncQuotientOn.of_le_exponent {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : HasAlmostIncQuotientOn μ q φ) (hpq : p ≤ q) : HasAlmostIncQuotientOn μ p φ :=
  let ⟨a, ha⟩ := hφ; ⟨a, ha.of_le_exponent hpq⟩

/-- Exponent antitonicity on `(α, μ)` for `HasIncQuotientOn`. -/
theorem HasIncQuotientOn.of_le_exponent {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : HasIncQuotientOn μ q φ) (hpq : p ≤ q) : HasIncQuotientOn μ p φ :=
  hφ.mono fun _ hx ↦ hx.of_le_exponent hpq

/-- **Sub-homogeneous dilation bound**: if `ψ` satisfies `(aInc)_p` with constant `a ≥ 1` and
`ψ 0 = 0`, then `ψ (lam * t) ≤ a * lam ^ p * ψ t` for all `lam ≤ 1` and `t : ℝ≥0`. -/
theorem HasAlmostIncQuotientWith.map_mul_le {p : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientWith p a ψ) (h0 : ψ 0 = 0)
    {lam : ℝ≥0} (hlam : lam ≤ 1) (t : ℝ≥0) :
    ψ (lam * t) ≤ (a : ℝ≥0∞) * (lam : ℝ≥0∞) ^ p * ψ t := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp [h0]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [h0]
  rcases eq_or_lt_of_le hlam with rfl | hlam_lt
  · simp only [one_mul, ENNReal.coe_one, ENNReal.one_rpow, mul_one]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_coe_iff.2 hψ.1)
  have hlam_pos : 0 < lam := pos_iff_ne_zero.2 hlam0
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
  have hlt : lam * t < t := by simpa using mul_lt_mul_of_pos_right hlam_lt ht_pos
  have hq := hψ.2 (mul_pos hlam_pos ht_pos) hlt
  have hp1 : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ p = (lam : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ p := by
    rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hlam0 ht0), NNReal.mul_rpow,
      ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hlam0, ENNReal.coe_rpow_of_ne_zero ht0]
  have hdenom_ne0 : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ p ≠ 0 := by
    rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hlam0 ht0)]
    exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos (mul_pos hlam_pos ht_pos)).ne'
  have hdenom_top : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ p ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hlam0 ht0)]
    exact ENNReal.coe_ne_top
  have htpow_ne0 : (t : ℝ≥0∞) ^ p ≠ 0 := by
    rw [← ENNReal.coe_rpow_of_ne_zero ht0]
    exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos ht_pos).ne'
  have htpow_top : (t : ℝ≥0∞) ^ p ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_ne_zero ht0]
    exact ENNReal.coe_ne_top
  rw [ENNReal.div_le_iff hdenom_ne0 hdenom_top] at hq
  refine hq.trans_eq ?_
  rw [hp1, div_eq_mul_inv]
  calc (a : ℝ≥0∞) * (ψ t * ((t : ℝ≥0∞) ^ p)⁻¹) * ((lam : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ p)
      = (a : ℝ≥0∞) * (lam : ℝ≥0∞) ^ p * (ψ t * (((t : ℝ≥0∞) ^ p)⁻¹ * (t : ℝ≥0∞) ^ p)) := by ring
    _ = (a : ℝ≥0∞) * (lam : ℝ≥0∞) ^ p * ψ t := by
        rw [ENNReal.inv_mul_cancel htpow_ne0 htpow_top, mul_one]

/-- **Super-homogeneous dilation bound on `(0, ∞)`**: if `ψ` satisfies `(aInc)_p` with constant
`a ≥ 1`, then `lam ^ p * ψ t ≤ a * ψ (lam * t)` for all `1 ≤ lam` and `0 < t` (without assuming
`ψ 0 = 0`). -/
theorem HasAlmostIncQuotientWith.le_map_mul_of_pos {p : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientWith p a ψ) {lam : ℝ≥0} (hlam : 1 ≤ lam)
    {t : ℝ≥0} (ht : 0 < t) :
    (lam : ℝ≥0∞) ^ p * ψ t ≤ (a : ℝ≥0∞) * ψ (lam * t) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  rcases eq_or_lt_of_le hlam with rfl | hlam_gt
  · simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_coe_iff.2 hψ.1)
  have hlt : t < lam * t := by simpa using mul_lt_mul_of_pos_right hlam_gt ht
  have hq := hψ.2 ht hlt
  have hp1 : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ p = (lam : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ p := by
    rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hlam_pos.ne' ht.ne'), NNReal.mul_rpow,
      ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hlam_pos.ne', ENNReal.coe_rpow_of_ne_zero ht.ne']
  have hdenom_ne0 : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ p ≠ 0 := by
    rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hlam_pos.ne' ht.ne')]
    exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos (mul_pos hlam_pos ht)).ne'
  have hdenom_top : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ p ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hlam_pos.ne' ht.ne')]
    exact ENNReal.coe_ne_top
  have htpow_ne0 : (t : ℝ≥0∞) ^ p ≠ 0 := by
    rw [← ENNReal.coe_rpow_of_ne_zero ht.ne']
    exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos ht).ne'
  have htpow_top : (t : ℝ≥0∞) ^ p ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_ne_zero ht.ne']
    exact ENNReal.coe_ne_top
  rw [div_eq_mul_inv (ψ t), div_eq_mul_inv (ψ (lam * t)), ← mul_assoc (a : ℝ≥0∞),
    ← div_eq_mul_inv ((a : ℝ≥0∞) * ψ (lam * t)),
    ENNReal.le_div_iff_mul_le (Or.inl hdenom_ne0) (Or.inl hdenom_top)] at hq
  refine (le_of_eq ?_).trans hq
  rw [hp1]
  calc (lam : ℝ≥0∞) ^ p * ψ t
      = (lam : ℝ≥0∞) ^ p * (ψ t * (((t : ℝ≥0∞) ^ p)⁻¹ * (t : ℝ≥0∞) ^ p)) := by
        rw [ENNReal.inv_mul_cancel htpow_ne0 htpow_top, mul_one]
    _ = ψ t * ((t : ℝ≥0∞) ^ p)⁻¹ * ((lam : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ p) := by ring

/-- **Super-homogeneous dilation bound on `[0, ∞)`**: if `ψ` satisfies `(aInc)_p` with constant
`a ≥ 1` and `ψ 0 = 0`, then `lam ^ p * ψ t ≤ a * ψ (lam * t)` for all `1 ≤ lam` and `t : ℝ≥0`. -/
theorem HasAlmostIncQuotientWith.le_map_mul {p : ℝ} {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientWith p a ψ) (h0 : ψ 0 = 0)
    {lam : ℝ≥0} (hlam : 1 ≤ lam) (t : ℝ≥0) :
    (lam : ℝ≥0∞) ^ p * ψ t ≤ (a : ℝ≥0∞) * ψ (lam * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [h0]
  · exact hψ.le_map_mul_of_pos hlam (pos_iff_ne_zero.2 ht)

/-- Reflexivity of `PhiScaleEquivWith` with constant `1`. -/
theorem PhiScaleEquivWith.refl (φ : ℝ≥0 → ℝ≥0∞) : PhiScaleEquivWith 1 φ φ :=
  ⟨le_rfl, fun t ↦ by simp⟩

/-- Symmetry of `PhiScaleEquivWith` preserving the constant `L`. -/
theorem PhiScaleEquivWith.symm {L : ℝ≥0} {φ ψ : ℝ≥0 → ℝ≥0∞} (h : PhiScaleEquivWith L φ ψ) :
    PhiScaleEquivWith L ψ φ := by
  have hL0 : L ≠ 0 := (zero_lt_one.trans_le h.1).ne'
  refine ⟨h.1, fun t ↦ ⟨?_, ?_⟩⟩
  · simpa [mul_inv_cancel_left₀ hL0] using (h.2 (L⁻¹ * t)).2
  · simpa [inv_mul_cancel_left₀ hL0] using (h.2 (L * t)).1

/-- Transitivity of `PhiScaleEquivWith` with constant `L₁ * L₂`. -/
theorem PhiScaleEquivWith.trans {L₁ L₂ : ℝ≥0} {φ ψ χ : ℝ≥0 → ℝ≥0∞}
    (h₁ : PhiScaleEquivWith L₁ φ ψ) (h₂ : PhiScaleEquivWith L₂ ψ χ) :
    PhiScaleEquivWith (L₁ * L₂) φ χ := by
  refine ⟨one_le_mul h₁.1 h₂.1, fun t ↦ ⟨?_, ?_⟩⟩
  · calc χ ((L₁ * L₂)⁻¹ * t)
        = χ (L₂⁻¹ * (L₁⁻¹ * t)) := by rw [mul_inv, mul_comm L₁⁻¹ L₂⁻¹, mul_assoc]
      _ ≤ ψ (L₁⁻¹ * t) := (h₂.2 (L₁⁻¹ * t)).1
      _ ≤ φ t := (h₁.2 t).1
  · calc φ t
        ≤ ψ (L₁ * t) := (h₁.2 t).2
      _ ≤ χ (L₂ * (L₁ * t)) := (h₂.2 (L₁ * t)).2
      _ = χ (L₁ * L₂ * t) := by rw [← mul_assoc, mul_comm L₂ L₁]

/-- Two-sided scale equivalence `PhiScaleEquiv` is an equivalence relation. -/
theorem equivalence_phiScaleEquiv : Equivalence PhiScaleEquiv where
  refl φ := ⟨1, PhiScaleEquivWith.refl φ⟩
  symm h := let ⟨L, hL⟩ := h; ⟨L, hL.symm⟩
  trans h₁ h₂ := let ⟨L₁, hL₁⟩ := h₁; let ⟨L₂, hL₂⟩ := h₂; ⟨L₁ * L₂, hL₁.trans hL₂⟩

/-- Reflexivity of `PhiProfilePointwiseEquivWith` with constant `1`. -/
theorem PhiProfilePointwiseEquivWith.refl {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) :
    PhiProfilePointwiseEquivWith 1 φ φ :=
  ⟨le_rfl, fun _ t ↦ by simp⟩

/-- Symmetry of `PhiProfilePointwiseEquivWith` preserving the constant `L`. -/
theorem PhiProfilePointwiseEquivWith.symm {α : Type*} {L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (h : PhiProfilePointwiseEquivWith L φ ψ) : PhiProfilePointwiseEquivWith L ψ φ :=
  ⟨h.1, fun x ↦ (PhiScaleEquivWith.symm ⟨h.1, h.2 x⟩).2⟩

/-- Transitivity of `PhiProfilePointwiseEquivWith` with constant `L₁ * L₂`. -/
theorem PhiProfilePointwiseEquivWith.trans {α : Type*} {L₁ L₂ : ℝ≥0}
    {φ ψ χ : α → ℝ≥0 → ℝ≥0∞}
    (h₁ : PhiProfilePointwiseEquivWith L₁ φ ψ) (h₂ : PhiProfilePointwiseEquivWith L₂ ψ χ) :
    PhiProfilePointwiseEquivWith (L₁ * L₂) φ χ :=
  ⟨one_le_mul h₁.1 h₂.1, fun x ↦
    (PhiScaleEquivWith.trans ⟨h₁.1, h₁.2 x⟩ ⟨h₂.1, h₂.2 x⟩).2⟩

/-- Pointwise scale equivalence `PhiProfilePointwiseEquiv` is an equivalence relation. -/
theorem equivalence_phiProfilePointwiseEquiv {α : Type*} :
    Equivalence (PhiProfilePointwiseEquiv (α := α)) where
  refl φ := ⟨1, PhiProfilePointwiseEquivWith.refl φ⟩
  symm h := let ⟨L, hL⟩ := h; ⟨L, hL.symm⟩
  trans h₁ h₂ := let ⟨L₁, hL₁⟩ := h₁; let ⟨L₂, hL₂⟩ := h₂; ⟨L₁ * L₂, hL₁.trans hL₂⟩

/-- Reflexivity of `PhiProfileAEEquivWith` with constant `1`. -/
theorem PhiProfileAEEquivWith.refl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) : PhiProfileAEEquivWith μ 1 φ φ :=
  ⟨le_rfl, Eventually.of_forall fun _ t ↦ by simp⟩

/-- Symmetry of `PhiProfileAEEquivWith` preserving the constant `L`. -/
theorem PhiProfileAEEquivWith.symm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞} (h : PhiProfileAEEquivWith μ L φ ψ) :
    PhiProfileAEEquivWith μ L ψ φ :=
  ⟨h.1, h.2.mono fun _ hx ↦ (PhiScaleEquivWith.symm ⟨h.1, hx⟩).2⟩

/-- Transitivity of `PhiProfileAEEquivWith` with constant `L₁ * L₂`. -/
theorem PhiProfileAEEquivWith.trans {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L₁ L₂ : ℝ≥0} {φ ψ χ : α → ℝ≥0 → ℝ≥0∞}
    (h₁ : PhiProfileAEEquivWith μ L₁ φ ψ) (h₂ : PhiProfileAEEquivWith μ L₂ ψ χ) :
    PhiProfileAEEquivWith μ (L₁ * L₂) φ χ :=
  ⟨one_le_mul h₁.1 h₂.1, (h₁.2.and h₂.2).mono fun _ ⟨hx₁, hx₂⟩ ↦
    (PhiScaleEquivWith.trans ⟨h₁.1, hx₁⟩ ⟨h₂.1, hx₂⟩).2⟩

/-- `μ`-almost-everywhere scale equivalence `PhiProfileAEEquiv` is an equivalence relation. -/
theorem equivalence_phiProfileAEEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Equivalence (PhiProfileAEEquiv μ) where
  refl φ := ⟨1, PhiProfileAEEquivWith.refl μ φ⟩
  symm h := let ⟨L, hL⟩ := h; ⟨L, hL.symm⟩
  trans h₁ h₂ := let ⟨L₁, hL₁⟩ := h₁; let ⟨L₂, hL₂⟩ := h₂; ⟨L₁ * L₂, hL₁.trans hL₂⟩

/-- **Stability of `(aInc)_p` under scale equivalence**: if `ψ` satisfies `(aInc)_p` with constant
`a ≥ 1`, `φ` is monotone, and `PhiScaleEquivWith L φ ψ` holds, then `φ` satisfies `(aInc)_p` with
constant `a * L ^ (2 * p)`. -/
theorem HasAlmostIncQuotientWith.of_phiScaleEquivWith {p : ℝ} (hp : 0 ≤ p)
    {a L : ℝ≥0} {φ ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientWith p a ψ) (hφ : Monotone φ) (heq : PhiScaleEquivWith L φ ψ) :
    HasAlmostIncQuotientWith p (a * L ^ (2 * p)) φ := by
  have hL_pos : 0 < L := zero_lt_one.trans_le heq.1
  have hL_ne0 : L ≠ 0 := hL_pos.ne'
  refine ⟨one_le_mul hψ.1 (NNReal.one_le_rpow heq.1 (by positivity)), fun {s t} hs hst ↦ ?_⟩
  have hs_ne0 : s ≠ 0 := hs.ne'
  have ht_ne0 : t ≠ 0 := (hs.trans hst).ne'
  have hs_pow_ne0 : (s : ℝ≥0∞) ^ p ≠ 0 := by
    rw [← ENNReal.coe_rpow_of_ne_zero hs_ne0]; exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos hs).ne'
  have hs_pow_top : (s : ℝ≥0∞) ^ p ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_ne_zero hs_ne0]; exact ENNReal.coe_ne_top
  have ht_pow_ne0 : (t : ℝ≥0∞) ^ p ≠ 0 := by
    rw [← ENNReal.coe_rpow_of_ne_zero ht_ne0]
    exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos (hs.trans hst)).ne'
  have ht_pow_top : (t : ℝ≥0∞) ^ p ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_ne_zero ht_ne0]; exact ENNReal.coe_ne_top
  have hL2p : ((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) = (L : ℝ≥0∞) ^ p * (L : ℝ≥0∞) ^ p := by
    rw [ENNReal.coe_rpow_of_ne_zero hL_ne0, two_mul, ENNReal.rpow_add _ _
      (ENNReal.coe_ne_zero.2 hL_ne0) ENNReal.coe_ne_top]
  by_cases hlt : L * s < L⁻¹ * t
  · have hq := hψ.2 (mul_pos hL_pos hs) hlt
    have hLs_pow : ((L * s : ℝ≥0) : ℝ≥0∞) ^ p = (L : ℝ≥0∞) ^ p * (s : ℝ≥0∞) ^ p := by
      rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero hL_ne0 hs_ne0), NNReal.mul_rpow,
        ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hL_ne0, ENNReal.coe_rpow_of_ne_zero hs_ne0]
    have hLit_pow : ((L⁻¹ * t : ℝ≥0) : ℝ≥0∞) ^ p = ((L : ℝ≥0∞) ^ p)⁻¹ * (t : ℝ≥0∞) ^ p := by
      rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero (inv_ne_zero hL_ne0) ht_ne0), NNReal.mul_rpow,
        ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero (inv_ne_zero hL_ne0),
        ENNReal.coe_rpow_of_ne_zero ht_ne0, ENNReal.coe_inv hL_ne0,
        ENNReal.inv_rpow]
    have hLpow_ne0 : (L : ℝ≥0∞) ^ p ≠ 0 := by
      rw [← ENNReal.coe_rpow_of_ne_zero hL_ne0]
      exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos hL_pos).ne'
    have hLpow_top : (L : ℝ≥0∞) ^ p ≠ ∞ := by
      rw [← ENNReal.coe_rpow_of_ne_zero hL_ne0]; exact ENNReal.coe_ne_top
    have hstep1 :
        φ s / (s : ℝ≥0∞) ^ p ≤ (L : ℝ≥0∞) ^ p * (ψ (L * s) / ((L * s : ℝ≥0) : ℝ≥0∞) ^ p) := by
      rw [hLs_pow, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hLpow_ne0) (Or.inl hLpow_top)]
      calc φ s * ((s : ℝ≥0∞) ^ p)⁻¹
          ≤ ψ (L * s) * ((s : ℝ≥0∞) ^ p)⁻¹ :=
            mul_le_mul_of_nonneg_right (heq.2 s).2 zero_le
        _ = (L : ℝ≥0∞) ^ p * (ψ (L * s) * (((L : ℝ≥0∞) ^ p)⁻¹ * ((s : ℝ≥0∞) ^ p)⁻¹)) := by
            calc ψ (L * s) * ((s : ℝ≥0∞) ^ p)⁻¹
                = ((L : ℝ≥0∞) ^ p * ((L : ℝ≥0∞) ^ p)⁻¹) * (ψ (L * s) * ((s : ℝ≥0∞) ^ p)⁻¹) := by
                  rw [ENNReal.mul_inv_cancel hLpow_ne0 hLpow_top, one_mul]
              _ = (L : ℝ≥0∞) ^ p * (ψ (L * s) * (((L : ℝ≥0∞) ^ p)⁻¹ * ((s : ℝ≥0∞) ^ p)⁻¹)) := by
                  ring
    have hstep2 : (L : ℝ≥0∞) ^ p * ((a : ℝ≥0∞) * (ψ (L⁻¹ * t) / ((L⁻¹ * t : ℝ≥0) : ℝ≥0∞) ^ p)) ≤
        ((a * L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (φ t / (t : ℝ≥0∞) ^ p) := by
      have hLpow_inv_ne0 : ((L : ℝ≥0∞) ^ p)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hLpow_top
      rw [hLit_pow, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hLpow_inv_ne0) (Or.inl (ENNReal.inv_ne_top.2 hLpow_ne0)),
        inv_inv, ENNReal.coe_mul, hL2p]
      calc (L : ℝ≥0∞) ^ p *
            ((a : ℝ≥0∞) * (ψ (L⁻¹ * t) * ((L : ℝ≥0∞) ^ p * ((t : ℝ≥0∞) ^ p)⁻¹)))
          = (a : ℝ≥0∞) * ((L : ℝ≥0∞) ^ p * (L : ℝ≥0∞) ^ p) *
              (ψ (L⁻¹ * t) * ((t : ℝ≥0∞) ^ p)⁻¹) := by
            ring
        _ ≤ (a : ℝ≥0∞) * ((L : ℝ≥0∞) ^ p * (L : ℝ≥0∞) ^ p) * (φ t * ((t : ℝ≥0∞) ^ p)⁻¹) := by
            gcongr; exact (heq.2 t).1
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hq zero_le).trans hstep2)
  · push Not at hlt
    have ht_le : t ≤ L * L * s := by
      have hmul := mul_le_mul_of_nonneg_left hlt (zero_le : (0 : ℝ≥0) ≤ L)
      rwa [mul_inv_cancel_left₀ hL_ne0, ← mul_assoc] at hmul
    have ht_pow_le : (t : ℝ≥0∞) ^ p ≤ ((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞) ^ p := by
      rw [hL2p]
      have hLLs : ((L * L * s : ℝ≥0) : ℝ≥0∞) ^ p =
          (L : ℝ≥0∞) ^ p * (L : ℝ≥0∞) ^ p * (s : ℝ≥0∞) ^ p := by
        rw [← ENNReal.coe_rpow_of_ne_zero (mul_ne_zero (mul_ne_zero hL_ne0 hL_ne0) hs_ne0),
          NNReal.mul_rpow, NNReal.mul_rpow, ENNReal.coe_mul, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_ne_zero hL_ne0, ENNReal.coe_rpow_of_ne_zero hs_ne0]
      exact (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 ht_le) hp).trans_eq hLLs
    have hinv_le : ((s : ℝ≥0∞) ^ p)⁻¹ ≤ ((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) ^ p)⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl ht_pow_ne0) (Or.inl ht_pow_top)]
      calc ((s : ℝ≥0∞) ^ p)⁻¹ * (t : ℝ≥0∞) ^ p
          ≤ ((s : ℝ≥0∞) ^ p)⁻¹ * (((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞) ^ p) :=
            mul_le_mul_of_nonneg_left ht_pow_le zero_le
        _ = ((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (((s : ℝ≥0∞) ^ p)⁻¹ * (s : ℝ≥0∞) ^ p) := by ring
        _ = ((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.inv_mul_cancel hs_pow_ne0 hs_pow_top, mul_one]
    have ha_ge1 : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) := ENNReal.one_le_coe_iff.2 hψ.1
    calc φ s / (s : ℝ≥0∞) ^ p
        ≤ φ t / (s : ℝ≥0∞) ^ p := ENNReal.div_le_div_right (hφ hst.le) _
      _ = φ t * ((s : ℝ≥0∞) ^ p)⁻¹ := div_eq_mul_inv _ _
      _ ≤ φ t * (((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) ^ p)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le zero_le
      _ = 1 * (((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (φ t / (t : ℝ≥0∞) ^ p)) := by
          rw [one_mul, div_eq_mul_inv]; ring
      _ ≤ (a : ℝ≥0∞) * (((L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (φ t / (t : ℝ≥0∞) ^ p)) :=
          mul_le_mul_of_nonneg_right ha_ge1 zero_le
      _ = ((a * L ^ (2 * p) : ℝ≥0) : ℝ≥0∞) * (φ t / (t : ℝ≥0∞) ^ p) := by
          rw [ENNReal.coe_mul, mul_assoc]

/-- Stability of `HasAlmostIncQuotient` under two-sided scale equivalence. -/
theorem HasAlmostIncQuotient.of_phiScaleEquiv {p : ℝ} (hp : 0 ≤ p)
    {φ ψ : ℝ≥0 → ℝ≥0∞} (hψ : HasAlmostIncQuotient p ψ) (hφ : Monotone φ)
    (heq : PhiScaleEquiv φ ψ) : HasAlmostIncQuotient p φ :=
  let ⟨a, ha⟩ := hψ; let ⟨L, hL⟩ := heq; ⟨a * L ^ (2 * p), ha.of_phiScaleEquivWith hp hφ hL⟩

/-- Stability of `HasAlmostIncQuotientOnWith` under `μ`-almost-everywhere scale equivalence. -/
theorem HasAlmostIncQuotientOnWith.of_phiProfileAEEquivWith {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 ≤ p) {a L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientOnWith μ p a ψ) (hφ : ∀ᵐ x ∂μ, Monotone (φ x))
    (heq : PhiProfileAEEquivWith μ L φ ψ) :
    HasAlmostIncQuotientOnWith μ p (a * L ^ (2 * p)) φ := by
  refine hasAlmostIncQuotientOnWith_iff_ae.2
    ⟨one_le_mul hψ.1 (NNReal.one_le_rpow heq.1 (by positivity)), ?_⟩
  exact (((hasAlmostIncQuotientOnWith_iff_ae.1 hψ).2.and hφ).and heq.2).mono
    fun x ⟨⟨hxψ, hxφ⟩, hxeq⟩ ↦ hxψ.of_phiScaleEquivWith hp hxφ ⟨heq.1, hxeq⟩

/-- Stability of `HasAlmostIncQuotientOnWith` under pointwise scale equivalence. -/
theorem HasAlmostIncQuotientOnWith.of_phiProfilePointwiseEquivWith {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 ≤ p) {a L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientOnWith μ p a ψ) (hφ : ∀ᵐ x ∂μ, Monotone (φ x))
    (heq : PhiProfilePointwiseEquivWith L φ ψ) :
    HasAlmostIncQuotientOnWith μ p (a * L ^ (2 * p)) φ :=
  hψ.of_phiProfileAEEquivWith hp hφ (heq.phiProfileAEEquivWith μ)

/-- Stability of `HasAlmostIncQuotientOn` under `μ`-almost-everywhere scale equivalence. -/
theorem HasAlmostIncQuotientOn.of_phiProfileAEEquiv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 ≤ p) {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientOn μ p ψ) (hφ : ∀ᵐ x ∂μ, Monotone (φ x))
    (heq : PhiProfileAEEquiv μ φ ψ) : HasAlmostIncQuotientOn μ p φ :=
  let ⟨a, ha⟩ := hψ; let ⟨L, hL⟩ := heq
  ⟨a * L ^ (2 * p), ha.of_phiProfileAEEquivWith hp hφ hL⟩

end AlmostIncQuotient

section PhiClasses

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` is *non-degenerate on `(0, ∞)`* if there exist `t₁ > 0` with
`ψ t₁ < ∞` and `t₂ > 0` with `0 < ψ t₂`. -/
@[expose] def IsNondegeneratePhi (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  (∃ t₁ : ℝ≥0, 0 < t₁ ∧ ψ t₁ < ∞) ∧ ∃ t₂ : ℝ≥0, 0 < t₂ ∧ 0 < ψ t₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsNondegeneratePhi`. -/
theorem isNondegeneratePhi_def (ψ : ℝ≥0 → ℝ≥0∞) :
    IsNondegeneratePhi ψ ↔
      (∃ t₁ : ℝ≥0, 0 < t₁ ∧ ψ t₁ < ∞) ∧ ∃ t₂ : ℝ≥0, 0 < t₂ ∧ 0 < ψ t₂ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsNondegeneratePhi`. -/
@[grind =] theorem isNondegeneratePhi_iff {ψ : ℝ≥0 → ℝ≥0∞} :
    IsNondegeneratePhi ψ ↔
      (∃ t₁ : ℝ≥0, 0 < t₁ ∧ ψ t₁ < ∞) ∧ ∃ t₂ : ℝ≥0, 0 < t₂ ∧ 0 < ψ t₂ := Iff.rfl

/-- Non-degeneracy on `(0, ∞)` is the negation of vanishing identically or being `∞` identically
on `(0, ∞)`. -/
theorem isNondegeneratePhi_iff_not_degenerate {ψ : ℝ≥0 → ℝ≥0∞} :
    IsNondegeneratePhi ψ ↔
      ¬ ((∀ t : ℝ≥0, 0 < t → ψ t = 0) ∨ (∀ t : ℝ≥0, 0 < t → ψ t = ∞)) := by
  rw [not_or]
  push Not
  simp only [IsNondegeneratePhi, lt_top_iff_ne_top, pos_iff_ne_zero]
  exact and_comm

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` is a *`Φ`-prefunction* if it is monotone, vanishes at `0`,
tends to `0` as `t → 0⁺`, and tends to `∞` as `t → ∞`. -/
@[expose] def IsPhiPrefunction (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  Monotone ψ ∧ ψ 0 = 0 ∧ Tendsto ψ (𝓝[>] 0) (𝓝 0) ∧ Tendsto ψ atTop (𝓝 ∞)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsPhiPrefunction`. -/
theorem isPhiPrefunction_def (ψ : ℝ≥0 → ℝ≥0∞) :
    IsPhiPrefunction ψ ↔
      Monotone ψ ∧ ψ 0 = 0 ∧ Tendsto ψ (𝓝[>] 0) (𝓝 0) ∧ Tendsto ψ atTop (𝓝 ∞) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsPhiPrefunction`. -/
@[grind =] theorem isPhiPrefunction_iff {ψ : ℝ≥0 → ℝ≥0∞} :
    IsPhiPrefunction ψ ↔
      Monotone ψ ∧ ψ 0 = 0 ∧ Tendsto ψ (𝓝[>] 0) (𝓝 0) ∧ Tendsto ψ atTop (𝓝 ∞) := Iff.rfl

/-- Monotonicity of a `Φ`-prefunction. -/
theorem IsPhiPrefunction.monotone {ψ : ℝ≥0 → ℝ≥0∞} (h : IsPhiPrefunction ψ) : Monotone ψ := h.1

/-- Value at `0` of a `Φ`-prefunction. -/
theorem IsPhiPrefunction.map_zero {ψ : ℝ≥0 → ℝ≥0∞} (h : IsPhiPrefunction ψ) : ψ 0 = 0 := h.2.1

/-- Right limit at `0` of a `Φ`-prefunction. -/
theorem IsPhiPrefunction.tendsto_nhdsGT_zero {ψ : ℝ≥0 → ℝ≥0∞} (h : IsPhiPrefunction ψ) :
    Tendsto ψ (𝓝[>] 0) (𝓝 0) := h.2.2.1

/-- Limit at `∞` of a `Φ`-prefunction. -/
theorem IsPhiPrefunction.tendsto_atTop {ψ : ℝ≥0 → ℝ≥0∞} (h : IsPhiPrefunction ψ) :
    Tendsto ψ atTop (𝓝 ∞) := h.2.2.2

/-- Every `Φ`-prefunction is Borel measurable on `ℝ≥0`. -/
@[fun_prop] theorem IsPhiPrefunction.measurable {ψ : ℝ≥0 → ℝ≥0∞} (h : IsPhiPrefunction ψ) :
    Measurable ψ :=
  h.monotone.measurable

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` is a *weak `Φ`-function with `(aInc)_1` constant `a ≥ 1`* if it is
a `Φ`-prefunction satisfying `HasAlmostIncQuotientWith 1 a ψ`. -/
@[expose] def IsWeakPhiFunctionWith (a : ℝ≥0) (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  IsPhiPrefunction ψ ∧ HasAlmostIncQuotientWith 1 a ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsWeakPhiFunctionWith`. -/
theorem isWeakPhiFunctionWith_def (a : ℝ≥0) (ψ : ℝ≥0 → ℝ≥0∞) :
    IsWeakPhiFunctionWith a ψ ↔ IsPhiPrefunction ψ ∧ HasAlmostIncQuotientWith 1 a ψ := Iff.rfl

/-- Simp/grind equivalence characterization of `PaperLib.MeasureTheory.IsWeakPhiFunctionWith`. -/
@[simp, grind =] theorem isWeakPhiFunctionWith_iff {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunctionWith a ψ ↔ IsPhiPrefunction ψ ∧ HasAlmostIncQuotientWith 1 a ψ := Iff.rfl

/-- Underlying `Φ`-prefunction property of a weak `Φ`-function. -/
theorem IsWeakPhiFunctionWith.isPhiPrefunction {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (h : IsWeakPhiFunctionWith a ψ) : IsPhiPrefunction ψ := h.1

/-- Underlying `(aInc)_1` property of a weak `Φ`-function with constant `a`. -/
theorem IsWeakPhiFunctionWith.hasAlmostIncQuotientWith {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (h : IsWeakPhiFunctionWith a ψ) : HasAlmostIncQuotientWith 1 a ψ := h.2

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` is a *weak `Φ`-function* (`ψ ∈ Φ_w`) if it is a `Φ`-prefunction
satisfying `(aInc)_1` for some constant `a ≥ 1`. -/
@[expose] def IsWeakPhiFunction (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ a : ℝ≥0, IsWeakPhiFunctionWith a ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsWeakPhiFunction`. -/
theorem isWeakPhiFunction_def (ψ : ℝ≥0 → ℝ≥0∞) :
    IsWeakPhiFunction ψ ↔ ∃ a : ℝ≥0, IsWeakPhiFunctionWith a ψ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsWeakPhiFunction`. -/
@[grind =] theorem isWeakPhiFunction_iff {ψ : ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunction ψ ↔ ∃ a : ℝ≥0, IsWeakPhiFunctionWith a ψ := Iff.rfl

/-- Characterization of `IsWeakPhiFunction` in terms of `IsPhiPrefunction` and
`HasAlmostIncQuotient 1`. -/
theorem isWeakPhiFunction_iff_isPhiPrefunction_and_hasAlmostIncQuotient {ψ : ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunction ψ ↔ IsPhiPrefunction ψ ∧ HasAlmostIncQuotient 1 ψ :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨ha.1, ⟨a, ha.2⟩⟩, fun ⟨hp, a, ha⟩ ↦ ⟨a, hp, ha⟩⟩

/-- Underlying `Φ`-prefunction property of `IsWeakPhiFunction`. -/
theorem IsWeakPhiFunction.isPhiPrefunction {ψ : ℝ≥0 → ℝ≥0∞} (h : IsWeakPhiFunction ψ) :
    IsPhiPrefunction ψ :=
  let ⟨_, ha⟩ := h; ha.1

/-- Underlying `(aInc)_1` property of `IsWeakPhiFunction`. -/
theorem IsWeakPhiFunction.hasAlmostIncQuotient {ψ : ℝ≥0 → ℝ≥0∞} (h : IsWeakPhiFunction ψ) :
    HasAlmostIncQuotient 1 ψ :=
  let ⟨a, ha⟩ := h; ⟨a, ha.2⟩

/-- A profile `ψ : ℝ≥0 → ℝ≥0∞` is a *convex `Φ`-function* (`ψ ∈ Φ_c`) if it is a weak
`Φ`-function that is left-continuous and convex on `ℝ≥0`. -/
@[expose] def IsConvexPhiFunction (ψ : ℝ≥0 → ℝ≥0∞) : Prop :=
  IsWeakPhiFunction ψ ∧ (∀ t : ℝ≥0, ContinuousWithinAt ψ (Iic t) t) ∧
    ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      ψ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * ψ a + (t₂ : ℝ≥0∞) * ψ b

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsConvexPhiFunction`. -/
theorem isConvexPhiFunction_def (ψ : ℝ≥0 → ℝ≥0∞) :
    IsConvexPhiFunction ψ ↔
      IsWeakPhiFunction ψ ∧ (∀ t : ℝ≥0, ContinuousWithinAt ψ (Iic t) t) ∧
        ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
          ψ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * ψ a + (t₂ : ℝ≥0∞) * ψ b := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsConvexPhiFunction`. -/
@[grind =] theorem isConvexPhiFunction_iff {ψ : ℝ≥0 → ℝ≥0∞} :
    IsConvexPhiFunction ψ ↔
      IsWeakPhiFunction ψ ∧ (∀ t : ℝ≥0, ContinuousWithinAt ψ (Iic t) t) ∧
        ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
          ψ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * ψ a + (t₂ : ℝ≥0∞) * ψ b := Iff.rfl

/-- Underlying weak `Φ`-function property of `IsConvexPhiFunction`. -/
theorem IsConvexPhiFunction.isWeakPhiFunction {ψ : ℝ≥0 → ℝ≥0∞} (h : IsConvexPhiFunction ψ) :
    IsWeakPhiFunction ψ := h.1

/-- Left-continuity of a convex `Φ`-function. -/
theorem IsConvexPhiFunction.continuousWithinAt_Iic {ψ : ℝ≥0 → ℝ≥0∞}
    (h : IsConvexPhiFunction ψ) (t : ℝ≥0) : ContinuousWithinAt ψ (Iic t) t := h.2.1 t

/-- Convexity inequality of a convex `Φ`-function. -/
theorem IsConvexPhiFunction.convex_le {ψ : ℝ≥0 → ℝ≥0∞} (h : IsConvexPhiFunction ψ)
    {a b t₁ t₂ : ℝ≥0} (ht : t₁ + t₂ = 1) :
    ψ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * ψ a + (t₂ : ℝ≥0∞) * ψ b := h.2.2 a b t₁ t₂ ht

/-- Any convex function `ψ : ℝ≥0 → ℝ≥0∞` vanishing at `0` satisfies `(Inc)_1`. -/
theorem hasIncQuotient_one_of_convex_of_map_zero {ψ : ℝ≥0 → ℝ≥0∞} (h0 : ψ 0 = 0)
    (hconv : ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      ψ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * ψ a + (t₂ : ℝ≥0∞) * ψ b) :
    HasIncQuotient 1 ψ := by
  intro s t hs hst
  have ht : 0 < t := hs.trans hst
  have hθ_le : s / t ≤ 1 := div_le_one_of_le₀ hst.le ht.le
  have hcomb : (s / t) * t + (1 - s / t) * 0 = s := by
    rw [mul_zero, add_zero, div_mul_cancel₀ s ht.ne']
  have hc := hconv t 0 (s / t) (1 - s / t) (add_tsub_cancel_of_le hθ_le)
  rw [hcomb, h0, mul_zero, add_zero, ENNReal.coe_div ht.ne'] at hc
  simp only [ENNReal.rpow_one]
  rw [ENNReal.div_le_iff (ENNReal.coe_ne_zero.2 hs.ne') ENNReal.coe_ne_top]
  calc ψ s
      ≤ (s : ℝ≥0∞) / (t : ℝ≥0∞) * ψ t := hc
    _ = ψ t / (t : ℝ≥0∞) * (s : ℝ≥0∞) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Every convex `Φ`-function automatically satisfies `(Inc)_1`. -/
theorem IsConvexPhiFunction.hasIncQuotient_one {ψ : ℝ≥0 → ℝ≥0∞}
    (h : IsConvexPhiFunction ψ) : HasIncQuotient 1 ψ :=
  hasIncQuotient_one_of_convex_of_map_zero h.1.isPhiPrefunction.map_zero h.2.2

/-- Every convex `Φ`-function is a weak `Φ`-function with `(aInc)_1` constant `1`. -/
theorem IsConvexPhiFunction.isWeakPhiFunctionWith_one {ψ : ℝ≥0 → ℝ≥0∞}
    (h : IsConvexPhiFunction ψ) : IsWeakPhiFunctionWith 1 ψ :=
  ⟨h.1.isPhiPrefunction, h.hasIncQuotient_one.hasAlmostIncQuotientWith⟩

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` is a *generalized `Φ`-prefunction* on `(α, μ)` if
`μ`-almost every section is a `Φ`-prefunction and `x ↦ φ x (g x)` is `AEMeasurable` whenever
`g : α → ℝ≥0` is `AEMeasurable`. -/
@[expose] def IsGenPhiPrefunction {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  (∀ᵐ x ∂μ, IsPhiPrefunction (φ x)) ∧
    ∀ g : α → ℝ≥0, AEMeasurable g μ → AEMeasurable (fun x ↦ φ x (g x)) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsGenPhiPrefunction`. -/
theorem isGenPhiPrefunction_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    IsGenPhiPrefunction μ φ ↔
      (∀ᵐ x ∂μ, IsPhiPrefunction (φ x)) ∧
        ∀ g : α → ℝ≥0, AEMeasurable g μ → AEMeasurable (fun x ↦ φ x (g x)) μ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsGenPhiPrefunction`. -/
@[grind =] theorem isGenPhiPrefunction_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsGenPhiPrefunction μ φ ↔
      (∀ᵐ x ∂μ, IsPhiPrefunction (φ x)) ∧
        ∀ g : α → ℝ≥0, AEMeasurable g μ → AEMeasurable (fun x ↦ φ x (g x)) μ := Iff.rfl

/-- Almost-everywhere sectionwise `Φ`-prefunction property of `IsGenPhiPrefunction`. -/
theorem IsGenPhiPrefunction.ae_isPhiPrefunction {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenPhiPrefunction μ φ) :
    ∀ᵐ x ∂μ, IsPhiPrefunction (φ x) := h.1

/-- Composition `AEMeasurable` property of `IsGenPhiPrefunction`. -/
theorem IsGenPhiPrefunction.aemeasurable_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenPhiPrefunction μ φ)
    {g : α → ℝ≥0} (hg : AEMeasurable g μ) : AEMeasurable (fun x ↦ φ x (g x)) μ := h.2 g hg

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` is a *generalized weak `Φ`-function with uniform
`(aInc)_1` constant `a ≥ 1`* on `(α, μ)` if it is a generalized `Φ`-prefunction satisfying
`HasAlmostIncQuotientOnWith μ 1 a φ`. -/
@[expose] def IsGenWeakPhiFunctionWith {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  IsGenPhiPrefunction μ φ ∧ HasAlmostIncQuotientOnWith μ 1 a φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsGenWeakPhiFunctionWith`. -/
theorem isGenWeakPhiFunctionWith_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) :
    IsGenWeakPhiFunctionWith μ a φ ↔
      IsGenPhiPrefunction μ φ ∧ HasAlmostIncQuotientOnWith μ 1 a φ := Iff.rfl

/-- Simp/grind equivalence characterization of `PaperLib.MeasureTheory.IsGenWeakPhiFunctionWith`. -/
@[simp, grind =] theorem isGenWeakPhiFunctionWith_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsGenWeakPhiFunctionWith μ a φ ↔
      IsGenPhiPrefunction μ φ ∧ HasAlmostIncQuotientOnWith μ 1 a φ := Iff.rfl

/-- Underlying `IsGenPhiPrefunction` of `IsGenWeakPhiFunctionWith`. -/
theorem IsGenWeakPhiFunctionWith.isGenPhiPrefunction {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenWeakPhiFunctionWith μ a φ) :
    IsGenPhiPrefunction μ φ := h.1

/-- Underlying `HasAlmostIncQuotientOnWith μ 1 a φ` of `IsGenWeakPhiFunctionWith`. -/
theorem IsGenWeakPhiFunctionWith.hasAlmostIncQuotientOnWith {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenWeakPhiFunctionWith μ a φ) :
    HasAlmostIncQuotientOnWith μ 1 a φ := h.2

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` is a *generalized weak `Φ`-function* on `(α, μ)`
if it satisfies `IsGenWeakPhiFunctionWith μ a φ` for some `a ≥ 1`. -/
@[expose] def IsGenWeakPhiFunction {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ a : ℝ≥0, IsGenWeakPhiFunctionWith μ a φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsGenWeakPhiFunction`. -/
theorem isGenWeakPhiFunction_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    IsGenWeakPhiFunction μ φ ↔ ∃ a : ℝ≥0, IsGenWeakPhiFunctionWith μ a φ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsGenWeakPhiFunction`. -/
@[grind =] theorem isGenWeakPhiFunction_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsGenWeakPhiFunction μ φ ↔ ∃ a : ℝ≥0, IsGenWeakPhiFunctionWith μ a φ := Iff.rfl

/-- Characterization of `IsGenWeakPhiFunction` via `IsGenPhiPrefunction` and
`HasAlmostIncQuotientOn μ 1`. -/
theorem isGenWeakPhiFunction_iff_isGenPhiPrefunction_and_hasAlmostIncQuotientOn
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsGenWeakPhiFunction μ φ ↔ IsGenPhiPrefunction μ φ ∧ HasAlmostIncQuotientOn μ 1 φ :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨ha.1, ⟨a, ha.2⟩⟩, fun ⟨hp, a, ha⟩ ↦ ⟨a, hp, ha⟩⟩

/-- Underlying `IsGenPhiPrefunction` of `IsGenWeakPhiFunction`. -/
theorem IsGenWeakPhiFunction.isGenPhiPrefunction {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenWeakPhiFunction μ φ) :
    IsGenPhiPrefunction μ φ :=
  let ⟨_, ha⟩ := h; ha.1

/-- Underlying `HasAlmostIncQuotientOn μ 1 φ` of `IsGenWeakPhiFunction`. -/
theorem IsGenWeakPhiFunction.hasAlmostIncQuotientOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenWeakPhiFunction μ φ) :
    HasAlmostIncQuotientOn μ 1 φ :=
  let ⟨a, ha⟩ := h; ⟨a, ha.2⟩

/-- A bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` is a *generalized convex `Φ`-function* on `(α, μ)`
if it is a generalized weak `Φ`-function whose `μ`-almost-every section is left-continuous and
convex on `ℝ≥0`. -/
@[expose] def IsGenConvexPhiFunction {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  IsGenWeakPhiFunction μ φ ∧
    ∀ᵐ x ∂μ, (∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t) ∧
      ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
        φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsGenConvexPhiFunction`. -/
theorem isGenConvexPhiFunction_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    IsGenConvexPhiFunction μ φ ↔
      IsGenWeakPhiFunction μ φ ∧
        ∀ᵐ x ∂μ, (∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t) ∧
          ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
            φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsGenConvexPhiFunction`. -/
@[grind =] theorem isGenConvexPhiFunction_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsGenConvexPhiFunction μ φ ↔
      IsGenWeakPhiFunction μ φ ∧
        ∀ᵐ x ∂μ, (∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t) ∧
          ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
            φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b := Iff.rfl

/-- Underlying `IsGenWeakPhiFunction` of `IsGenConvexPhiFunction`. -/
theorem IsGenConvexPhiFunction.isGenWeakPhiFunction {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenConvexPhiFunction μ φ) :
    IsGenWeakPhiFunction μ φ := h.1

/-- `μ`-almost every section of a generalized convex `Φ`-function is a convex `Φ`-function. -/
theorem IsGenConvexPhiFunction.ae_isConvexPhiFunction {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenConvexPhiFunction μ φ) :
    ∀ᵐ x ∂μ, IsConvexPhiFunction (φ x) := by
  obtain ⟨⟨a, hpre, hainc⟩, hconv⟩ := h
  refine ((hpre.1.and (hasAlmostIncQuotientOnWith_iff_ae.1 hainc).2).and hconv).mono
    fun x ⟨⟨hxpre, hxainc⟩, hxconv⟩ ↦ ⟨⟨a, hxpre, hxainc⟩, hxconv⟩

/-- Every generalized convex `Φ`-function automatically satisfies `(Inc)_1` on `(α, μ)`. -/
theorem IsGenConvexPhiFunction.hasIncQuotientOn_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenConvexPhiFunction μ φ) :
    HasIncQuotientOn μ 1 φ :=
  h.ae_isConvexPhiFunction.mono fun _ hx ↦ hx.hasIncQuotient_one

/-- Every generalized convex `Φ`-function is a generalized weak `Φ`-function with uniform
`(aInc)_1` constant `1`. -/
theorem IsGenConvexPhiFunction.isGenWeakPhiFunctionWith_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsGenConvexPhiFunction μ φ) :
    IsGenWeakPhiFunctionWith μ 1 φ :=
  ⟨h.1.isGenPhiPrefunction, h.hasIncQuotientOn_one.hasAlmostIncQuotientOnWith⟩

/-- Every single-variable `Φ`-prefunction induces a spatially constant generalized
`Φ`-prefunction on `(α, μ)`. -/
theorem IsPhiPrefunction.isGenPhiPrefunction {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ψ : ℝ≥0 → ℝ≥0∞} (h : IsPhiPrefunction ψ) : IsGenPhiPrefunction μ (fun _ ↦ ψ) :=
  ⟨Eventually.of_forall fun _ ↦ h, fun _ hg ↦ h.measurable.comp_aemeasurable hg⟩

/-- Every single-variable weak `Φ`-function induces a spatially constant generalized weak
`Φ`-function on `(α, μ)`. -/
theorem IsWeakPhiFunctionWith.isGenWeakPhiFunctionWith {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞} (h : IsWeakPhiFunctionWith a ψ) :
    IsGenWeakPhiFunctionWith μ a (fun _ ↦ ψ) :=
  ⟨h.1.isGenPhiPrefunction μ, ⟨h.2.1, Eventually.of_forall fun _ ↦ h.2.2⟩⟩

/-- Every single-variable convex `Φ`-function induces a spatially constant generalized convex
`Φ`-function on `(α, μ)`. -/
theorem IsConvexPhiFunction.isGenConvexPhiFunction {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ψ : ℝ≥0 → ℝ≥0∞} (h : IsConvexPhiFunction ψ) :
    IsGenConvexPhiFunction μ (fun _ ↦ ψ) :=
  let ⟨a, ha⟩ := h.1
  ⟨⟨a, ha.isGenWeakPhiFunctionWith μ⟩, Eventually.of_forall fun _ ↦ h.2⟩

end PhiClasses

section NondegenerateAndExtrema

private def ennrealMulOrderIso {c : ℝ≥0} (hc : 0 < c) : ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun u := (c : ℝ≥0∞) * u
  invFun u := (c : ℝ≥0∞)⁻¹ * u
  left_inv u := by
    dsimp only
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top,
      one_mul]
  right_inv u := by
    dsimp only
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top,
      one_mul]
  map_rel_iff' := by
    intro u v
    dsimp only [Equiv.coe_fn_mk]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h zero_le⟩
    have h' := mul_le_mul_of_nonneg_left h (zero_le : (0 : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹)
    have hc_inv : (c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top
    rwa [← mul_assoc, hc_inv, one_mul, ← mul_assoc, hc_inv, one_mul] at h'

/-- **Non-degenerate `(aInc)_1` criterion**: a monotone profile `ψ : ℝ≥0 → ℝ≥0∞` with `ψ 0 = 0`
and `(aInc)_1` constant `a` is a weak `Φ`-function with constant `a` if and only if it is
non-degenerate on `(0, ∞)`. -/
theorem isWeakPhiFunctionWith_iff_isNondegeneratePhi {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (hmono : Monotone ψ) (h0 : ψ 0 = 0) (hainc : HasAlmostIncQuotientWith 1 a ψ) :
    IsWeakPhiFunctionWith a ψ ↔ IsNondegeneratePhi ψ := by
  refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun hnd ↦ ⟨⟨hmono, h0, ?_, ?_⟩, hainc⟩⟩
  · have hlt : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ψ t < 1 :=
      hw.1.tendsto_nhdsGT_zero.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨t₁, ht₁_lt, ht₁_pos⟩ := (hlt.and self_mem_nhdsWithin).exists
    exact ⟨t₁, ht₁_pos, ht₁_lt.trans ENNReal.coe_lt_top⟩
  · have hpos : ∀ᶠ t : ℝ≥0 in atTop, 0 < ψ t :=
      hw.1.tendsto_atTop.eventually (Ioi_mem_nhds (by simp))
    obtain ⟨t₂, ht₂_pos, ht₂⟩ := ((eventually_gt_atTop (0 : ℝ≥0)).and hpos).exists
    exact ⟨t₂, ht₂_pos, ht₂⟩
  · obtain ⟨t₁, ht₁_pos, ht₁_lt⟩ := hnd.1
    lift ψ t₁ to ℝ≥0 using ht₁_lt.ne with c₁ hc₁
    set K : ℝ≥0 := a * (c₁ / t₁)
    have hlim0 : Tendsto (fun t : ℝ≥0 ↦ ((K * t : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ≥0 ↦ ((K * t : ℝ≥0) : ℝ≥0∞)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ⟨ht_pos, ht_lt⟩
    have hq := hainc.2 ht_pos ht_lt
    simp only [ENNReal.rpow_one] at hq
    rw [ENNReal.div_le_iff (ENNReal.coe_ne_zero.2 ht_pos.ne') ENNReal.coe_ne_top] at hq
    refine hq.trans_eq ?_
    rw [← hc₁, ← ENNReal.coe_div ht₁_pos.ne', ← ENNReal.coe_mul, ← ENNReal.coe_mul]
  · obtain ⟨t₂, ht₂_pos, ht₂_pos_val⟩ := hnd.2
    rcases eq_or_ne (ψ t₂) ∞ with htop | hfin
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop t₂] with t ht
      exact top_unique (htop ▸ hmono ht)
    · lift ψ t₂ to ℝ≥0 using hfin with c₂ hc₂
      have hc₂_pos : 0 < c₂ := ENNReal.coe_pos.1 (hc₂ ▸ ht₂_pos_val)
      have ha_pos : 0 < a := zero_lt_one.trans_le hainc.1
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      filter_upwards [eventually_gt_atTop (max t₂ (M * (a * t₂) / c₂))] with t ht
      have ht_gt_t₂ : t₂ < t := (le_max_left _ _).trans_lt ht
      have ht_pos : 0 < t := ht₂_pos.trans ht_gt_t₂
      have hq := hainc.2 ht₂_pos ht_gt_t₂
      simp only [ENNReal.rpow_one] at hq
      rw [← hc₂, ← mul_div_assoc,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 ht_pos.ne'))
          (Or.inl ENNReal.coe_ne_top),
        mul_comm (a : ℝ≥0∞) (ψ t),
        ← ENNReal.div_le_iff (ENNReal.coe_ne_zero.2 ha_pos.ne') ENNReal.coe_ne_top] at hq
      have hM : (M : ℝ≥0∞) < ((c₂ / (a * t₂) * t : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe]
        have hltM : M * (a * t₂) / c₂ < t := (le_max_right _ _).trans_lt ht
        rw [div_lt_iff₀ hc₂_pos] at hltM
        rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos ha_pos ht₂_pos), mul_comm c₂ t]; exact hltM
      refine hM.trans_le (le_of_eq_of_le ?_ hq)
      have heq_nn : c₂ / (a * t₂) * t = c₂ / t₂ * t / a := by
        have ha_ne : a ≠ 0 := ha_pos.ne'
        have ht2_ne : t₂ ≠ 0 := ht₂_pos.ne'
        field_simp [ha_ne, ht2_ne]
      rw [heq_nn, ENNReal.coe_div ha_pos.ne', ENNReal.coe_mul, ENNReal.coe_div ht₂_pos.ne']

/-- Non-degenerate `(aInc)_1` criterion for `IsWeakPhiFunction`. -/
theorem isWeakPhiFunction_iff_isNondegeneratePhi {ψ : ℝ≥0 → ℝ≥0∞}
    (hmono : Monotone ψ) (h0 : ψ 0 = 0) (hainc : HasAlmostIncQuotient 1 ψ) :
    IsWeakPhiFunction ψ ↔ IsNondegeneratePhi ψ :=
  let ⟨a, ha⟩ := hainc
  ⟨fun ⟨_, hb⟩ ↦ (isWeakPhiFunctionWith_iff_isNondegeneratePhi hmono h0 hb.2).1 hb,
    fun hnd ↦ ⟨a, (isWeakPhiFunctionWith_iff_isNondegeneratePhi hmono h0 ha).2 hnd⟩⟩

/-- Transfer of `HasAlmostIncQuotientOnWith` along `ν ≪ μ` preserving the constant `a`. -/
theorem HasAlmostIncQuotientOnWith.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {p : ℝ} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasAlmostIncQuotientOnWith μ p a φ) (hνμ : ν ≪ μ) :
    HasAlmostIncQuotientOnWith ν p a φ :=
  ⟨h.1, hνμ.ae_le h.2⟩

/-- Transfer of `HasAlmostIncQuotientOn` along `ν ≪ μ`. -/
theorem HasAlmostIncQuotientOn.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasAlmostIncQuotientOn μ p φ) (hνμ : ν ≪ μ) :
    HasAlmostIncQuotientOn ν p φ :=
  let ⟨a, ha⟩ := h; ⟨a, ha.mono_ac hνμ⟩

/-- Transfer of `HasIncQuotientOn` along `ν ≪ μ`. -/
theorem HasIncQuotientOn.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {p : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasIncQuotientOn μ p φ) (hνμ : ν ≪ μ) :
    HasIncQuotientOn ν p φ :=
  hνμ.ae_le h

/-- **Absolute continuity transfer**: every generalized `Φ`-prefunction on `(α, μ)` is a
generalized `Φ`-prefunction on `(α, ν)` whenever `ν ≪ μ`. -/
theorem IsGenPhiPrefunction.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsGenPhiPrefunction μ φ) (hνμ : ν ≪ μ) :
    IsGenPhiPrefunction ν φ := by
  refine ⟨hνμ.ae_le h.1, fun g hg ↦ ?_⟩
  have hmk : AEMeasurable (fun x ↦ φ x (hg.mk g x)) ν :=
    (h.2 (hg.mk g) hg.measurable_mk.aemeasurable).mono_ac hνμ
  refine hmk.congr ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  rw [hx]

/-- Transfer of `IsGenWeakPhiFunctionWith` along `ν ≪ μ` preserving the `(aInc)_1` constant. -/
theorem IsGenWeakPhiFunctionWith.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsGenWeakPhiFunctionWith μ a φ) (hνμ : ν ≪ μ) :
    IsGenWeakPhiFunctionWith ν a φ :=
  ⟨h.1.mono_ac hνμ, h.2.mono_ac hνμ⟩

/-- Transfer of `IsGenWeakPhiFunction` along `ν ≪ μ`. -/
theorem IsGenWeakPhiFunction.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsGenWeakPhiFunction μ φ) (hνμ : ν ≪ μ) :
    IsGenWeakPhiFunction ν φ :=
  let ⟨a, ha⟩ := h; ⟨a, ha.mono_ac hνμ⟩

/-- Transfer of `IsGenConvexPhiFunction` along `ν ≪ μ`. -/
theorem IsGenConvexPhiFunction.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsGenConvexPhiFunction μ φ) (hνμ : ν ≪ μ) :
    IsGenConvexPhiFunction ν φ :=
  ⟨h.1.mono_ac hνμ, hνμ.ae_le h.2⟩

/-- The *restricted essential supremum profile* `φ_S^+(t) = essSup_{x ∂(μ.restrict S)} φ x t` on
`S ⊆ α`. -/
@[expose] def phiSetEssSup {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  essSup (fun x ↦ φ x t) (μ.restrict S)

/-- Definitional unfolding of `PaperLib.MeasureTheory.phiSetEssSup`. -/
theorem phiSetEssSup_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    phiSetEssSup μ S φ = fun t : ℝ≥0 ↦ essSup (fun x ↦ φ x t) (μ.restrict S) := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.phiSetEssSup`. -/
@[simp, grind =] theorem phiSetEssSup_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    phiSetEssSup μ S φ t = essSup (fun x ↦ φ x t) (μ.restrict S) := rfl

/-- The *restricted essential infimum profile* `φ_S^-(t) = essInf_{x ∂(μ.restrict S)} φ x t` on
`S ⊆ α`. -/
@[expose] def phiSetEssInf {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  essInf (fun x ↦ φ x t) (μ.restrict S)

/-- Definitional unfolding of `PaperLib.MeasureTheory.phiSetEssInf`. -/
theorem phiSetEssInf_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    phiSetEssInf μ S φ = fun t : ℝ≥0 ↦ essInf (fun x ↦ φ x t) (μ.restrict S) := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.phiSetEssInf`. -/
@[simp, grind =] theorem phiSetEssInf_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    phiSetEssInf μ S φ t = essInf (fun x ↦ φ x t) (μ.restrict S) := rfl

/-- If `μ.restrict S ≠ 0` and `φ x 0 = 0` for `μ`-almost every `x`, then `phiSetEssSup μ S φ 0 = 0`.
-/
theorem phiSetEssSup_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hS : μ.restrict S ≠ 0) (h0 : ∀ᵐ x ∂μ, φ x 0 = 0) :
    phiSetEssSup μ S φ 0 = 0 := by
  rw [phiSetEssSup_apply, essSup_congr_ae (Measure.restrict_le_self.absolutelyContinuous.ae_le h0),
    essSup_const 0 hS]

/-- If `μ.restrict S ≠ 0` and `φ x 0 = 0` for `μ`-almost every `x`, then `phiSetEssInf μ S φ 0 = 0`.
-/
theorem phiSetEssInf_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hS : μ.restrict S ≠ 0) (h0 : ∀ᵐ x ∂μ, φ x 0 = 0) :
    phiSetEssInf μ S φ 0 = 0 := by
  rw [phiSetEssInf_apply, essInf_congr_ae (Measure.restrict_le_self.absolutelyContinuous.ae_le h0),
    essInf_const 0 hS]

/-- If `t ↦ φ x t` is monotone for `μ`-almost every `x`, then `phiSetEssSup μ S φ` is monotone. -/
theorem monotone_phiSetEssSup {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hmono : ∀ᵐ x ∂μ, Monotone (φ x)) :
    Monotone (phiSetEssSup μ S φ) := fun _ _ hst ↦
  essSup_mono_ae (Filter.Eventually.mono
    (Measure.restrict_le_self.absolutelyContinuous.ae_le hmono) fun _ hx ↦ hx hst)

/-- If `t ↦ φ x t` is monotone for `μ`-almost every `x`, then `phiSetEssInf μ S φ` is monotone. -/
theorem monotone_phiSetEssInf {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hmono : ∀ᵐ x ∂μ, Monotone (φ x)) :
    Monotone (phiSetEssInf μ S φ) := fun _ _ hst ↦
  essInf_mono_ae (Filter.Eventually.mono
    (Measure.restrict_le_self.absolutelyContinuous.ae_le hmono) fun _ hx ↦ hx hst)

/-- If `φ` satisfies `(aInc)_p` on `(α, μ)` with constant `a` and `μ.restrict S ≠ 0`, then
`phiSetEssSup μ S φ` satisfies `(aInc)_p` with the same constant `a`. -/
theorem HasAlmostIncQuotientOnWith.phiSetEssSup {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {p : ℝ} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hainc : HasAlmostIncQuotientOnWith μ p a φ) (hS : μ.restrict S ≠ 0) :
    HasAlmostIncQuotientWith p a (phiSetEssSup μ S φ) := by
  have _ : NeZero (μ.restrict S) := ⟨hS⟩
  have ha_pos : 0 < a := zero_lt_one.trans_le hainc.1
  refine ⟨hainc.1, fun {s t} hs hst ↦ ?_⟩
  have ht : 0 < t := hs.trans hst
  have hsp_pos : 0 < (s ^ p)⁻¹ := inv_pos.2 (NNReal.rpow_pos hs)
  have htp_pos : 0 < (t ^ p)⁻¹ := inv_pos.2 (NNReal.rpow_pos ht)
  have hatp_pos : 0 < a * (t ^ p)⁻¹ := mul_pos ha_pos htp_pos
  have hae : ∀ᵐ x ∂(μ.restrict S),
      (((s ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * φ x s ≤ ((a * (t ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * φ x t :=
    Filter.Eventually.mono (Measure.restrict_le_self.absolutelyContinuous.ae_le hainc.2)
      fun x hx ↦ by
        have hxq := hx hs hst
        rwa [← ENNReal.coe_rpow_of_ne_zero hs.ne', ← ENNReal.coe_rpow_of_ne_zero ht.ne',
          div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.coe_inv (NNReal.rpow_pos hs).ne',
          ← ENNReal.coe_inv (NNReal.rpow_pos ht).ne', mul_comm (φ x s), mul_comm (φ x t),
          ← mul_assoc (a : ℝ≥0∞), ← ENNReal.coe_mul] at hxq
  have hsup : essSup (fun x ↦ ennrealMulOrderIso hsp_pos (φ x s)) (μ.restrict S) ≤
      essSup (fun x ↦ ennrealMulOrderIso hatp_pos (φ x t)) (μ.restrict S) :=
    essSup_mono_ae hae
  rw [← (ennrealMulOrderIso hsp_pos).essSup_apply (fun x ↦ φ x s) (μ.restrict S),
    ← (ennrealMulOrderIso hatp_pos).essSup_apply (fun x ↦ φ x t) (μ.restrict S)] at hsup
  change (((s ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * essSup (fun x ↦ φ x s) (μ.restrict S) ≤
    ((a * (t ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * essSup (fun x ↦ φ x t) (μ.restrict S) at hsup
  rw [phiSetEssSup_apply, phiSetEssSup_apply,
    ← ENNReal.coe_rpow_of_ne_zero hs.ne', ← ENNReal.coe_rpow_of_ne_zero ht.ne',
    div_eq_mul_inv, div_eq_mul_inv]
  rwa [ENNReal.coe_inv (NNReal.rpow_pos hs).ne',
    ENNReal.coe_mul, ENNReal.coe_inv (NNReal.rpow_pos ht).ne',
    mul_comm _ (essSup (fun x ↦ φ x s) (μ.restrict S)),
    mul_assoc (a : ℝ≥0∞), mul_comm _ (essSup (fun x ↦ φ x t) (μ.restrict S))] at hsup

/-- If `φ` satisfies `(aInc)_p` on `(α, μ)` with constant `a` and `μ.restrict S ≠ 0`, then
`phiSetEssInf μ S φ` satisfies `(aInc)_p` with the same constant `a`. -/
theorem HasAlmostIncQuotientOnWith.phiSetEssInf {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {p : ℝ} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hainc : HasAlmostIncQuotientOnWith μ p a φ) (hS : μ.restrict S ≠ 0) :
    HasAlmostIncQuotientWith p a (phiSetEssInf μ S φ) := by
  have _ : NeZero (μ.restrict S) := ⟨hS⟩
  have ha_pos : 0 < a := zero_lt_one.trans_le hainc.1
  refine ⟨hainc.1, fun {s t} hs hst ↦ ?_⟩
  have ht : 0 < t := hs.trans hst
  have hsp_pos : 0 < (s ^ p)⁻¹ := inv_pos.2 (NNReal.rpow_pos hs)
  have htp_pos : 0 < (t ^ p)⁻¹ := inv_pos.2 (NNReal.rpow_pos ht)
  have hatp_pos : 0 < a * (t ^ p)⁻¹ := mul_pos ha_pos htp_pos
  have hae : ∀ᵐ x ∂(μ.restrict S),
      (((s ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * φ x s ≤ ((a * (t ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * φ x t :=
    Filter.Eventually.mono (Measure.restrict_le_self.absolutelyContinuous.ae_le hainc.2)
      fun x hx ↦ by
        have hxq := hx hs hst
        rwa [← ENNReal.coe_rpow_of_ne_zero hs.ne', ← ENNReal.coe_rpow_of_ne_zero ht.ne',
          div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.coe_inv (NNReal.rpow_pos hs).ne',
          ← ENNReal.coe_inv (NNReal.rpow_pos ht).ne', mul_comm (φ x s), mul_comm (φ x t),
          ← mul_assoc (a : ℝ≥0∞), ← ENNReal.coe_mul] at hxq
  have hinf : essInf (fun x ↦ ennrealMulOrderIso hsp_pos (φ x s)) (μ.restrict S) ≤
      essInf (fun x ↦ ennrealMulOrderIso hatp_pos (φ x t)) (μ.restrict S) :=
    essInf_mono_ae hae
  rw [← (ennrealMulOrderIso hsp_pos).essInf_apply (fun x ↦ φ x s) (μ.restrict S),
    ← (ennrealMulOrderIso hatp_pos).essInf_apply (fun x ↦ φ x t) (μ.restrict S)] at hinf
  change (((s ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * essInf (fun x ↦ φ x s) (μ.restrict S) ≤
    ((a * (t ^ p)⁻¹ : ℝ≥0) : ℝ≥0∞) * essInf (fun x ↦ φ x t) (μ.restrict S) at hinf
  rw [phiSetEssInf_apply, phiSetEssInf_apply,
    ← ENNReal.coe_rpow_of_ne_zero hs.ne', ← ENNReal.coe_rpow_of_ne_zero ht.ne',
    div_eq_mul_inv, div_eq_mul_inv]
  rwa [ENNReal.coe_inv (NNReal.rpow_pos hs).ne',
    ENNReal.coe_mul, ENNReal.coe_inv (NNReal.rpow_pos ht).ne',
    mul_comm _ (essInf (fun x ↦ φ x s) (μ.restrict S)),
    mul_assoc (a : ℝ≥0∞), mul_comm _ (essInf (fun x ↦ φ x t) (μ.restrict S))] at hinf

/-- If `φ` is a generalized weak `Φ`-function on `(α, μ)` with constant `a`, `μ.restrict S ≠ 0`,
and `phiSetEssSup μ S φ` is non-degenerate on `(0, ∞)`, then `phiSetEssSup μ S φ` is a weak
`Φ`-function with constant `a`. -/
theorem IsWeakPhiFunctionWith.phiSetEssSup {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenWeakPhiFunctionWith μ a φ) (hS : μ.restrict S ≠ 0)
    (hnd : IsNondegeneratePhi (phiSetEssSup μ S φ)) :
    IsWeakPhiFunctionWith a (phiSetEssSup μ S φ) :=
  (isWeakPhiFunctionWith_iff_isNondegeneratePhi
    (monotone_phiSetEssSup (hφ.1.1.mono fun _ hx ↦ hx.monotone))
    (phiSetEssSup_zero hS (hφ.1.1.mono fun _ hx ↦ hx.map_zero))
    (hφ.2.phiSetEssSup hS)).2 hnd

/-- If `φ` is a generalized weak `Φ`-function on `(α, μ)` with constant `a`, `μ.restrict S ≠ 0`,
and `phiSetEssInf μ S φ` is non-degenerate on `(0, ∞)`, then `phiSetEssInf μ S φ` is a weak
`Φ`-function with constant `a`. -/
theorem IsWeakPhiFunctionWith.phiSetEssInf {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {a : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenWeakPhiFunctionWith μ a φ) (hS : μ.restrict S ≠ 0)
    (hnd : IsNondegeneratePhi (phiSetEssInf μ S φ)) :
    IsWeakPhiFunctionWith a (phiSetEssInf μ S φ) :=
  (isWeakPhiFunctionWith_iff_isNondegeneratePhi
    (monotone_phiSetEssInf (hφ.1.1.mono fun _ hx ↦ hx.monotone))
    (phiSetEssInf_zero hS (hφ.1.1.mono fun _ hx ↦ hx.map_zero))
    (hφ.2.phiSetEssInf hS)).2 hnd

end NondegenerateAndExtrema

section ExtendedEvaluation

/-- *Extended evaluation* of a single-variable profile `ψ : ℝ≥0 → ℝ≥0∞` onto `ℝ≥0∞`, agreeing with
`ψ` on `ℝ≥0` and mapping `∞` to `∞`. -/
@[expose] def extendPhi (ψ : ℝ≥0 → ℝ≥0∞) (u : ℝ≥0∞) : ℝ≥0∞ :=
  u.recTopCoe ∞ ψ

/-- Definitional unfolding of `PaperLib.MeasureTheory.extendPhi`. -/
theorem extendPhi_def (ψ : ℝ≥0 → ℝ≥0∞) :
    extendPhi ψ = fun u : ℝ≥0∞ ↦ u.recTopCoe ∞ ψ := rfl

/-- Extended evaluation at `∞` equals `∞`. -/
@[simp, grind =] theorem extendPhi_top (ψ : ℝ≥0 → ℝ≥0∞) : extendPhi ψ ∞ = ∞ := rfl

/-- Extended evaluation on a finite radius `(t : ℝ≥0)` equals `ψ t`. -/
@[simp, grind =] theorem extendPhi_coe (ψ : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : extendPhi ψ t = ψ t := rfl

/-- Extended evaluation at `0` equals `ψ 0`. -/
@[simp, grind =] theorem extendPhi_zero (ψ : ℝ≥0 → ℝ≥0∞) : extendPhi ψ 0 = ψ 0 := rfl

/-- If `extendPhi ψ u < ∞`, then `u < ∞`. -/
theorem lt_top_of_extendPhi_lt_top {ψ : ℝ≥0 → ℝ≥0∞} {u : ℝ≥0∞} (hu : extendPhi ψ u < ∞) :
    u < ∞ := by
  rcases eq_top_or_lt_top u with rfl | hlt
  · simp at hu
  · exact hlt

/-- *Extended evaluation* of a bivariate profile `φ : α → ℝ≥0 → ℝ≥0∞` onto `α → ℝ≥0∞ → ℝ≥0∞`. -/
@[expose] def extendGenPhi {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (u : ℝ≥0∞) : ℝ≥0∞ :=
  extendPhi (φ x) u

/-- Definitional unfolding of `PaperLib.MeasureTheory.extendGenPhi`. -/
theorem extendGenPhi_def {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) :
    extendGenPhi φ = fun x u ↦ extendPhi (φ x) u := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.extendGenPhi`. -/
@[simp, grind =] theorem extendGenPhi_apply {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞)
    (x : α) (u : ℝ≥0∞) : extendGenPhi φ x u = extendPhi (φ x) u := rfl

/-- Extended bivariate evaluation at `∞` equals `∞`. -/
@[simp, grind =] theorem extendGenPhi_top {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    extendGenPhi φ x ∞ = ∞ := rfl

/-- Extended bivariate evaluation on `(t : ℝ≥0)` equals `φ x t`. -/
@[simp, grind =] theorem extendGenPhi_coe {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (t : ℝ≥0) :
    extendGenPhi φ x t = φ x t := rfl

/-- Extended bivariate evaluation at `0` equals `φ x 0`. -/
@[simp, grind =] theorem extendGenPhi_zero {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    extendGenPhi φ x 0 = φ x 0 := rfl

/-- **Extended monotonicity**: if `ψ : ℝ≥0 → ℝ≥0∞` is monotone on `ℝ≥0`, then `extendPhi ψ` is
monotone on `ℝ≥0∞`. -/
theorem Monotone.extendPhi {ψ : ℝ≥0 → ℝ≥0∞} (hψ : Monotone ψ) : Monotone (extendPhi ψ) := by
  intro u v huv
  rcases eq_top_or_lt_top v with rfl | hv
  · simp
  · lift v to ℝ≥0 using hv.ne
    have hu : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top huv
    lift u to ℝ≥0 using hu
    exact hψ (ENNReal.coe_le_coe.1 huv)

/-- Sectionwise extended monotonicity for `extendGenPhi`. -/
theorem Monotone.extendGenPhi {α : Type*} {φ : α → ℝ≥0 → ℝ≥0∞} {x : α}
    (hφ : Monotone (φ x)) : Monotone (extendGenPhi φ x) :=
  Monotone.extendPhi hφ

/-- Almost-everywhere sectionwise extended monotonicity for `extendGenPhi`. -/
theorem ae_monotone_extendGenPhi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : ∀ᵐ x ∂μ, Monotone (φ x)) :
    ∀ᵐ x ∂μ, Monotone (extendGenPhi φ x) :=
  hφ.mono fun _ hx ↦ Monotone.extendPhi hx

/-- Extended evaluation of a monotone profile is Borel measurable on `ℝ≥0∞`. -/
@[fun_prop] theorem Monotone.measurable_extendPhi {ψ : ℝ≥0 → ℝ≥0∞} (hψ : Monotone ψ) :
    Measurable (PaperLib.MeasureTheory.extendPhi ψ) :=
  (Monotone.extendPhi hψ).measurable

/-- **Extended almost-everywhere measurability**: if `φ` is a generalized `Φ`-prefunction on
`(α, μ)` and `g : α → ℝ≥0∞` is `AEMeasurable`, then `x ↦ extendGenPhi φ x (g x)` is
`AEMeasurable`. -/
theorem IsGenPhiPrefunction.aemeasurable_extendGenPhi {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenPhiPrefunction μ φ)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    AEMeasurable (fun x ↦ extendGenPhi φ x (g x)) μ := by
  let g' : α → ℝ≥0∞ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  let S : Set α := {x : α | g' x = ∞}
  have hS : MeasurableSet S := hg'_meas (measurableSet_singleton ∞)
  have hfin_meas : AEMeasurable (fun x ↦ φ x (g' x).toNNReal) μ :=
    hφ.2 (fun x ↦ (g' x).toNNReal) (ENNReal.measurable_toNNReal.comp hg'_meas).aemeasurable
  have hpw : Measurable (fun x ↦ if x ∈ S then (∞ : ℝ≥0∞) else hfin_meas.mk _ x) :=
    measurable_const.ite hS hfin_meas.measurable_mk
  refine hpw.aemeasurable.congr ?_
  filter_upwards [hg.ae_eq_mk, hfin_meas.ae_eq_mk] with x hx hxfin
  rw [hx]
  change (if x ∈ S then (∞ : ℝ≥0∞) else hfin_meas.mk _ x) = extendGenPhi φ x (g' x)
  by_cases hxS : x ∈ S
  · have htop : g' x = ∞ := hxS
    simp only [hxS, ↓reduceIte, htop, extendGenPhi_top]
  · have hne : g' x ≠ ∞ := hxS
    simp only [hxS, ↓reduceIte]
    rw [← hxfin, extendGenPhi_apply]
    conv_rhs => rw [← ENNReal.coe_toNNReal hne, extendPhi_coe]

end ExtendedEvaluation

end PaperLib.MeasureTheory
