/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Essential Suprema and Infima of Arbitrary Families of Measurable Functions

For an arbitrary index sort `ι` and a family `X : ι → α → EReal` of measurable extended-real
functions on an `s`-finite measure space `(α, μ)`, this module proves under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that the lattice supremum and infimum with respect to
almost-everywhere dominance `≤ᵐ[μ]` exist and are attained `μ`-almost everywhere along a countable
subfamily `J : Set ι`. Passing to the trimmed measure `μ.trim hm` yields the `m`-measurable
essential suprema and infima relative to any sub-σ-algebra `hm : m ≤ m₀` with
`[SFinite (μ.trim hm)]` (automatic whenever `[IsFiniteMeasure μ]`).

## Main definitions

* `PaperLib.MeasureTheory.IsEssSupFamily`, `PaperLib.MeasureTheory.IsEssInfFamily`: ambient
  `μ`-essential supremum and infimum predicates on `EReal`-valued families.
* `PaperLib.MeasureTheory.IsSubAlgEssSupFamily`, `PaperLib.MeasureTheory.IsSubAlgEssInfFamily`:
  `m`-measurable essential supremum and infimum predicates relative to `hm : m ≤ m₀`.
* `PaperLib.MeasureTheory.essSupFamily`, `PaperLib.MeasureTheory.essInfFamily`: canonical
  measurable essential supremum and infimum of an arbitrary family.
* `PaperLib.MeasureTheory.subAlgEssSupFamily`, `PaperLib.MeasureTheory.subAlgEssInfFamily`:
  canonical `m`-measurable essential supremum and infimum via `μ.trim hm`.
* `PaperLib.MeasureTheory.singletonSpikeFamily`: uncountable singleton-spike family on `ℝ`.

## Main results

* `PaperLib.MeasureTheory.IsEssSupFamily.ae_eq`, `PaperLib.MeasureTheory.IsEssInfFamily.ae_eq`,
  `PaperLib.MeasureTheory.isEssInfFamily_iff_isEssSupFamily_neg`,
  `PaperLib.MeasureTheory.isSubAlgEssSupFamily_iff_isEssSupFamily_trim`,
  `PaperLib.MeasureTheory.isSubAlgEssInfFamily_iff_isEssInfFamily_trim`: almost-everywhere
  uniqueness, order-reversal duality, and reduction to the trimmed measure space.
* `PaperLib.MeasureTheory.isEssSupFamily_essSupFamily`,
  `PaperLib.MeasureTheory.exists_countable_eq_essSupFamily`,
  `PaperLib.MeasureTheory.isEssInfFamily_essInfFamily`,
  `PaperLib.MeasureTheory.exists_countable_eq_essInfFamily`: existence and countable-subfamily
  attainment on `s`-finite measure spaces (with `subAlg` counterparts).
* `PaperLib.MeasureTheory.essSupFamily_ae_eq_iSup`,
  `PaperLib.MeasureTheory.essInfFamily_ae_eq_iInf`,
  `PaperLib.MeasureTheory.essSupFamily_mono`, `PaperLib.MeasureTheory.essInfFamily_mono`,
  `PaperLib.MeasureTheory.le_essSupFamily_of_absolutelyContinuous`,
  `PaperLib.MeasureTheory.essSupFamily_coe_add_le`,
  `PaperLib.MeasureTheory.essSupFamily_coe_const_mul_of_pos`,
  `PaperLib.MeasureTheory.essSupFamily_coe_add_right`: countable-index collapse, order transport,
  and extended-real convex calculus (with `subAlg` counterparts).
* `PaperLib.MeasureTheory.not_essSupFamily_singletonSpikeFamily_ae_eq_iSup`: separation of
  essential and pointwise suprema under Lebesgue measure on `ℝ`.

## References

* J. Neveu, *Discrete-Parameter Martingales*, North-Holland Mathematical Library, Vol. 10,
  North-Holland, Amsterdam, 1975, Proposition VI.1.1.
  DOI: `10.1016/s0924-6509(09)x7006-6`.
* H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, 2nd ed.,
  Walter de Gruyter, Berlin, 2004, Appendix A.5. ISBN `3-11-018346-3`.
-/

public section

noncomputable section

open Filter Set
open MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Essential Supremum and Infimum Predicates -/

section Predicates

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Sort*}

/-- Predicate stating that `g : α → EReal` is a `μ`-essential supremum of `X : ι → α → EReal`: `g`
is measurable, dominates each `X i` `μ`-almost everywhere, and is `μ`-almost everywhere minimal
among all measurable upper bounds of `X`. -/
@[expose]
def IsEssSupFamily (X : ι → α → EReal) (g : α → EReal) : Prop :=
  Measurable g ∧ (∀ i, X i ≤ᵐ[μ] g) ∧
    ∀ Y : α → EReal, Measurable Y → (∀ i, X i ≤ᵐ[μ] Y) → g ≤ᵐ[μ] Y

theorem isEssSupFamily_def (X : ι → α → EReal) (g : α → EReal) :
    IsEssSupFamily μ X g = (Measurable g ∧ (∀ i, X i ≤ᵐ[μ] g) ∧
      ∀ Y : α → EReal, Measurable Y → (∀ i, X i ≤ᵐ[μ] Y) → g ≤ᵐ[μ] Y) := by rfl

@[grind =]
theorem isEssSupFamily_iff (X : ι → α → EReal) (g : α → EReal) :
    IsEssSupFamily μ X g ↔ Measurable g ∧ (∀ i, X i ≤ᵐ[μ] g) ∧
      ∀ Y : α → EReal, Measurable Y → (∀ i, X i ≤ᵐ[μ] Y) → g ≤ᵐ[μ] Y := by rfl

/-- Predicate stating that `g : α → EReal` is a `μ`-essential infimum of `X : ι → α → EReal`: `g`
is measurable, is bounded above `μ`-almost everywhere by each `X i`, and is `μ`-almost everywhere
maximal among all measurable lower bounds of `X`. -/
@[expose]
def IsEssInfFamily (X : ι → α → EReal) (g : α → EReal) : Prop :=
  Measurable g ∧ (∀ i, g ≤ᵐ[μ] X i) ∧
    ∀ Y : α → EReal, Measurable Y → (∀ i, Y ≤ᵐ[μ] X i) → Y ≤ᵐ[μ] g

theorem isEssInfFamily_def (X : ι → α → EReal) (g : α → EReal) :
    IsEssInfFamily μ X g = (Measurable g ∧ (∀ i, g ≤ᵐ[μ] X i) ∧
      ∀ Y : α → EReal, Measurable Y → (∀ i, Y ≤ᵐ[μ] X i) → Y ≤ᵐ[μ] g) := by rfl

@[grind =]
theorem isEssInfFamily_iff (X : ι → α → EReal) (g : α → EReal) :
    IsEssInfFamily μ X g ↔ Measurable g ∧ (∀ i, g ≤ᵐ[μ] X i) ∧
      ∀ Y : α → EReal, Measurable Y → (∀ i, Y ≤ᵐ[μ] X i) → Y ≤ᵐ[μ] g := by rfl

variable {μ} {X X' : ι → α → EReal} {g g₁ g₂ : α → EReal}

/-- A `μ`-essential supremum `g` of `X` is measurable. -/
theorem IsEssSupFamily.measurable (hg : IsEssSupFamily μ X g) : Measurable g := hg.1

/-- A `μ`-essential supremum `g` of `X` dominates each `X i` `μ`-almost everywhere. -/
theorem IsEssSupFamily.le_ae (hg : IsEssSupFamily μ X g) (i : ι) : X i ≤ᵐ[μ] g := hg.2.1 i

/-- A `μ`-essential supremum `g` of `X` is `μ`-almost everywhere minimal among measurable upper
bounds of `X`. -/
theorem IsEssSupFamily.ae_le (hg : IsEssSupFamily μ X g) {Y : α → EReal} (hY : Measurable Y)
    (hXY : ∀ i, X i ≤ᵐ[μ] Y) : g ≤ᵐ[μ] Y :=
  hg.2.2 Y hY hXY

/-- Any two `μ`-essential suprema of the same family agree `μ`-almost everywhere. -/
theorem IsEssSupFamily.ae_eq (hg₁ : IsEssSupFamily μ X g₁) (hg₂ : IsEssSupFamily μ X g₂) :
    g₁ =ᵐ[μ] g₂ :=
  (hg₁.2.2 g₂ hg₂.1 hg₂.2.1).antisymm (hg₂.2.2 g₁ hg₁.1 hg₁.2.1)

/-- `IsEssSupFamily` is invariant under `μ`-almost-everywhere modification. -/
theorem IsEssSupFamily.congr (hg : IsEssSupFamily μ X g₁) (hm : Measurable g₂)
    (hX : ∀ i, X i =ᵐ[μ] X' i) (hg₁₂ : g₁ =ᵐ[μ] g₂) : IsEssSupFamily μ X' g₂ :=
  ⟨hm, fun i ↦ (hX i).symm.le.trans ((hg.2.1 i).trans hg₁₂.le),
    fun Y hY hX'Y ↦ hg₁₂.symm.le.trans (hg.2.2 Y hY fun i ↦ (hX i).le.trans (hX'Y i))⟩

/-- Equivalence of `IsEssSupFamily` across `μ`-almost-everywhere equal families and candidates. -/
theorem isEssSupFamily_congr (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    (hX : ∀ i, X i =ᵐ[μ] X' i) (hg : g₁ =ᵐ[μ] g₂) :
    IsEssSupFamily μ X g₁ ↔ IsEssSupFamily μ X' g₂ :=
  ⟨fun h ↦ h.congr hm₂ hX hg, fun h ↦ h.congr hm₁ (fun i ↦ (hX i).symm) hg.symm⟩

/-- A `μ`-essential infimum `g` of `X` is measurable. -/
theorem IsEssInfFamily.measurable (hg : IsEssInfFamily μ X g) : Measurable g := hg.1

/-- A `μ`-essential infimum `g` of `X` lies below each `X i` `μ`-almost everywhere. -/
theorem IsEssInfFamily.ae_le (hg : IsEssInfFamily μ X g) (i : ι) : g ≤ᵐ[μ] X i := hg.2.1 i

/-- A `μ`-essential infimum `g` of `X` is `μ`-almost everywhere maximal among measurable lower
bounds of `X`. -/
theorem IsEssInfFamily.le_ae (hg : IsEssInfFamily μ X g) {Y : α → EReal} (hY : Measurable Y)
    (hYX : ∀ i, Y ≤ᵐ[μ] X i) : Y ≤ᵐ[μ] g :=
  hg.2.2 Y hY hYX

/-- Any two `μ`-essential infima of the same family agree `μ`-almost everywhere. -/
theorem IsEssInfFamily.ae_eq (hg₁ : IsEssInfFamily μ X g₁) (hg₂ : IsEssInfFamily μ X g₂) :
    g₁ =ᵐ[μ] g₂ :=
  (hg₂.2.2 g₁ hg₁.1 hg₁.2.1).antisymm (hg₁.2.2 g₂ hg₂.1 hg₂.2.1)

/-- `IsEssInfFamily` is invariant under `μ`-almost-everywhere modification. -/
theorem IsEssInfFamily.congr (hg : IsEssInfFamily μ X g₁) (hm : Measurable g₂)
    (hX : ∀ i, X i =ᵐ[μ] X' i) (hg₁₂ : g₁ =ᵐ[μ] g₂) : IsEssInfFamily μ X' g₂ :=
  ⟨hm, fun i ↦ hg₁₂.symm.le.trans ((hg.2.1 i).trans (hX i).le),
    fun Y hY hYX' ↦ (hg.2.2 Y hY fun i ↦ (hYX' i).trans (hX i).symm.le).trans hg₁₂.le⟩

/-- Equivalence of `IsEssInfFamily` across `μ`-almost-everywhere equal families and candidates. -/
theorem isEssInfFamily_congr (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    (hX : ∀ i, X i =ᵐ[μ] X' i) (hg : g₁ =ᵐ[μ] g₂) :
    IsEssInfFamily μ X g₁ ↔ IsEssInfFamily μ X' g₂ :=
  ⟨fun h ↦ h.congr hm₂ hX hg, fun h ↦ h.congr hm₁ (fun i ↦ (hX i).symm) hg.symm⟩

/-- Order-reversal duality: `g` is a `μ`-essential infimum of `X` if and only if `-g` is a
`μ`-essential supremum of `-X`. -/
theorem isEssInfFamily_iff_isEssSupFamily_neg :
    IsEssInfFamily μ X g ↔ IsEssSupFamily μ (fun i ω ↦ -X i ω) (fun ω ↦ -g ω) := by
  refine ⟨fun ⟨hgm, hle, hmax⟩ ↦ ⟨hgm.neg,
      fun i ↦ (hle i).mono fun _ hω ↦ EReal.neg_le_neg_iff.2 hω, fun Y hY hXY ↦ ?_⟩,
    fun ⟨hgm, hle, hmin⟩ ↦
      ⟨by simpa only [Function.comp_def, neg_neg] using continuous_neg.measurable.comp hgm,
      fun i ↦ (hle i).mono fun _ hω ↦ EReal.neg_le_neg_iff.1 hω, fun Y hY hYX ↦ ?_⟩⟩
  · exact (hmax (fun ω ↦ -Y ω) hY.neg
      fun i ↦ (hXY i).mono fun _ hω ↦ EReal.neg_le.1 hω).mono fun _ hω ↦ EReal.neg_le.2 hω
  · exact (hmin (fun ω ↦ -Y ω) hY.neg
      fun i ↦ (hYX i).mono fun _ hω ↦ EReal.neg_le_neg_iff.2 hω).mono
      fun _ hω ↦ EReal.neg_le_neg_iff.1 hω

end Predicates

section SubAlgPredicates

variable {α : Type*} {m m₀ : MeasurableSpace α}

private lemma ae_le_trim_iff_of_measurable (hm : m ≤ m₀) {μ : Measure α} {f h : α → EReal}
    (hf : Measurable[m] f) (hh : Measurable[m] h) : f ≤ᵐ[μ.trim hm] h ↔ f ≤ᵐ[μ] h := by
  have hs : MeasurableSet[m] {a | ¬f a ≤ h a} := (hf.prodMk hh measurableSet_le').compl
  rw [EventuallyLE, ae_iff, EventuallyLE, ae_iff, trim_measurableSet_eq hm hs]

/-- Predicate stating that `g : α → EReal` is an `m`-measurable `μ`-essential supremum of
`X : ι → α → EReal` relative to a sub-σ-algebra `hm : m ≤ m₀`. -/
@[expose]
def IsSubAlgEssSupFamily (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) : Prop :=
  Measurable[m] g ∧ (∀ i, X i ≤ᵐ[μ] g) ∧
    ∀ Y : α → EReal, Measurable[m] Y → (∀ i, X i ≤ᵐ[μ] Y) → g ≤ᵐ[μ.trim hm] Y

theorem isSubAlgEssSupFamily_def (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) :
    IsSubAlgEssSupFamily hm μ X g ↔ Measurable[m] g ∧ (∀ i, X i ≤ᵐ[μ] g) ∧
      ∀ Y : α → EReal, Measurable[m] Y → (∀ i, X i ≤ᵐ[μ] Y) → g ≤ᵐ[μ] Y :=
  ⟨fun ⟨hg, hle, hmin⟩ ↦ ⟨hg, hle, fun Y hY hXY ↦
      (ae_le_trim_iff_of_measurable hm hg hY).1 (hmin Y hY hXY)⟩,
    fun ⟨hg, hle, hmin⟩ ↦ ⟨hg, hle, fun Y hY hXY ↦
      (ae_le_trim_iff_of_measurable hm hg hY).2 (hmin Y hY hXY)⟩⟩

@[grind =]
theorem isSubAlgEssSupFamily_iff (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) :
    IsSubAlgEssSupFamily hm μ X g ↔ Measurable[m] g ∧ (∀ i, X i ≤ᵐ[μ] g) ∧
      ∀ Y : α → EReal, Measurable[m] Y → (∀ i, X i ≤ᵐ[μ] Y) → g ≤ᵐ[μ] Y :=
  isSubAlgEssSupFamily_def hm μ X g

/-- Predicate stating that `g : α → EReal` is an `m`-measurable `μ`-essential infimum of
`X : ι → α → EReal` relative to a sub-σ-algebra `hm : m ≤ m₀`. -/
@[expose]
def IsSubAlgEssInfFamily (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) : Prop :=
  Measurable[m] g ∧ (∀ i, g ≤ᵐ[μ] X i) ∧
    ∀ Y : α → EReal, Measurable[m] Y → (∀ i, Y ≤ᵐ[μ] X i) → Y ≤ᵐ[μ.trim hm] g

theorem isSubAlgEssInfFamily_def (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) :
    IsSubAlgEssInfFamily hm μ X g ↔ Measurable[m] g ∧ (∀ i, g ≤ᵐ[μ] X i) ∧
      ∀ Y : α → EReal, Measurable[m] Y → (∀ i, Y ≤ᵐ[μ] X i) → Y ≤ᵐ[μ] g :=
  ⟨fun ⟨hg, hle, hmax⟩ ↦ ⟨hg, hle, fun Y hY hYX ↦
      (ae_le_trim_iff_of_measurable hm hY hg).1 (hmax Y hY hYX)⟩,
    fun ⟨hg, hle, hmax⟩ ↦ ⟨hg, hle, fun Y hY hYX ↦
      (ae_le_trim_iff_of_measurable hm hY hg).2 (hmax Y hY hYX)⟩⟩

@[grind =]
theorem isSubAlgEssInfFamily_iff (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) :
    IsSubAlgEssInfFamily hm μ X g ↔ Measurable[m] g ∧ (∀ i, g ≤ᵐ[μ] X i) ∧
      ∀ Y : α → EReal, Measurable[m] Y → (∀ i, Y ≤ᵐ[μ] X i) → Y ≤ᵐ[μ] g :=
  isSubAlgEssInfFamily_def hm μ X g

theorem isSubAlgEssSupFamily_self {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) :
    IsSubAlgEssSupFamily le_rfl μ X g ↔ IsEssSupFamily μ X g := by
  simp only [isSubAlgEssSupFamily_iff, isEssSupFamily_iff]

theorem isSubAlgEssInfFamily_self {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) (g : α → EReal) :
    IsSubAlgEssInfFamily le_rfl μ X g ↔ IsEssInfFamily μ X g := by
  simp only [isSubAlgEssInfFamily_iff, isEssInfFamily_iff]

variable {hm : m ≤ m₀} {μ : Measure α} {ι : Sort*} {X X' : ι → α → EReal} {g g₁ g₂ : α → EReal}

/-- An `m`-measurable `μ`-essential supremum `g` of `X` is `m`-measurable. -/
theorem IsSubAlgEssSupFamily.measurable (hg : IsSubAlgEssSupFamily hm μ X g) :
    Measurable[m] g := hg.1

/-- An `m`-measurable `μ`-essential supremum `g` of `X` dominates each `X i` `μ`-almost
everywhere. -/
theorem IsSubAlgEssSupFamily.le_ae (hg : IsSubAlgEssSupFamily hm μ X g) (i : ι) :
    X i ≤ᵐ[μ] g := hg.2.1 i

/-- An `m`-measurable `μ`-essential supremum `g` of `X` is `μ.trim hm`-almost everywhere minimal
among `m`-measurable upper bounds of `X`. -/
theorem IsSubAlgEssSupFamily.ae_le_trim (hg : IsSubAlgEssSupFamily hm μ X g) {Y : α → EReal}
    (hY : Measurable[m] Y) (hXY : ∀ i, X i ≤ᵐ[μ] Y) : g ≤ᵐ[μ.trim hm] Y :=
  hg.2.2 Y hY hXY

/-- An `m`-measurable `μ`-essential supremum `g` of `X` is `μ`-almost everywhere minimal among
`m`-measurable upper bounds of `X`. -/
theorem IsSubAlgEssSupFamily.ae_le (hg : IsSubAlgEssSupFamily hm μ X g) {Y : α → EReal}
    (hY : Measurable[m] Y) (hXY : ∀ i, X i ≤ᵐ[μ] Y) : g ≤ᵐ[μ] Y :=
  (ae_le_trim_iff_of_measurable hm hg.1 hY).1 (hg.2.2 Y hY hXY)

/-- Any two `m`-measurable `μ`-essential suprema of the same family agree `μ`-almost everywhere. -/
theorem IsSubAlgEssSupFamily.ae_eq (hg₁ : IsSubAlgEssSupFamily hm μ X g₁)
    (hg₂ : IsSubAlgEssSupFamily hm μ X g₂) : g₁ =ᵐ[μ] g₂ := by
  rw [isSubAlgEssSupFamily_iff] at hg₁ hg₂
  exact (hg₁.2.2 g₂ hg₂.1 hg₂.2.1).antisymm (hg₂.2.2 g₁ hg₁.1 hg₁.2.1)

/-- `IsSubAlgEssSupFamily` is invariant under `μ`-almost-everywhere modification. -/
theorem IsSubAlgEssSupFamily.congr (hg : IsSubAlgEssSupFamily hm μ X g₁) (hm₂ : Measurable[m] g₂)
    (hX : ∀ i, X i =ᵐ[μ] X' i) (hg₁₂ : g₁ =ᵐ[μ] g₂) : IsSubAlgEssSupFamily hm μ X' g₂ := by
  rw [isSubAlgEssSupFamily_iff] at hg ⊢
  exact ⟨hm₂, fun i ↦ (hX i).symm.le.trans ((hg.2.1 i).trans hg₁₂.le),
    fun Y hY hX'Y ↦ hg₁₂.symm.le.trans (hg.2.2 Y hY fun i ↦ (hX i).le.trans (hX'Y i))⟩

/-- An `m`-measurable `μ`-essential infimum `g` of `X` is `m`-measurable. -/
theorem IsSubAlgEssInfFamily.measurable (hg : IsSubAlgEssInfFamily hm μ X g) :
    Measurable[m] g := hg.1

/-- An `m`-measurable `μ`-essential infimum `g` of `X` lies below each `X i` `μ`-almost
everywhere. -/
theorem IsSubAlgEssInfFamily.ae_le (hg : IsSubAlgEssInfFamily hm μ X g) (i : ι) :
    g ≤ᵐ[μ] X i := hg.2.1 i

/-- An `m`-measurable `μ`-essential infimum `g` of `X` is `μ.trim hm`-almost everywhere maximal
among `m`-measurable lower bounds of `X`. -/
theorem IsSubAlgEssInfFamily.le_ae_trim (hg : IsSubAlgEssInfFamily hm μ X g) {Y : α → EReal}
    (hY : Measurable[m] Y) (hYX : ∀ i, Y ≤ᵐ[μ] X i) : Y ≤ᵐ[μ.trim hm] g :=
  hg.2.2 Y hY hYX

/-- An `m`-measurable `μ`-essential infimum `g` of `X` is `μ`-almost everywhere maximal among
`m`-measurable lower bounds of `X`. -/
theorem IsSubAlgEssInfFamily.le_ae (hg : IsSubAlgEssInfFamily hm μ X g) {Y : α → EReal}
    (hY : Measurable[m] Y) (hYX : ∀ i, Y ≤ᵐ[μ] X i) : Y ≤ᵐ[μ] g :=
  (ae_le_trim_iff_of_measurable hm hY hg.1).1 (hg.2.2 Y hY hYX)

/-- Any two `m`-measurable `μ`-essential infima of the same family agree `μ`-almost everywhere. -/
theorem IsSubAlgEssInfFamily.ae_eq (hg₁ : IsSubAlgEssInfFamily hm μ X g₁)
    (hg₂ : IsSubAlgEssInfFamily hm μ X g₂) : g₁ =ᵐ[μ] g₂ := by
  rw [isSubAlgEssInfFamily_iff] at hg₁ hg₂
  exact (hg₂.2.2 g₁ hg₁.1 hg₁.2.1).antisymm (hg₁.2.2 g₂ hg₂.1 hg₂.2.1)

/-- `IsSubAlgEssInfFamily` is invariant under `μ`-almost-everywhere modification. -/
theorem IsSubAlgEssInfFamily.congr (hg : IsSubAlgEssInfFamily hm μ X g₁) (hm₂ : Measurable[m] g₂)
    (hX : ∀ i, X i =ᵐ[μ] X' i) (hg₁₂ : g₁ =ᵐ[μ] g₂) : IsSubAlgEssInfFamily hm μ X' g₂ := by
  rw [isSubAlgEssInfFamily_iff] at hg ⊢
  exact ⟨hm₂, fun i ↦ hg₁₂.symm.le.trans ((hg.2.1 i).trans (hX i).le),
    fun Y hY hYX' ↦ (hg.2.2 Y hY fun i ↦ (hYX' i).trans (hX i).symm.le).trans hg₁₂.le⟩

/-- When every `X i` is `m`-measurable, `g` is an `m`-measurable `μ`-essential supremum of `X` if
and only if `g` is an essential supremum of `X` on `(α, m, μ.trim hm)`. -/
theorem isSubAlgEssSupFamily_iff_isEssSupFamily_trim (hm : m ≤ m₀) {X : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) (g : α → EReal) :
    IsSubAlgEssSupFamily hm μ X g ↔ @IsEssSupFamily α m (μ.trim hm) ι X g := by
  rw [isSubAlgEssSupFamily_iff, @isEssSupFamily_iff α m (μ.trim hm) ι X g]
  exact and_congr_right fun hg ↦ and_congr
    (forall_congr' fun i ↦ (ae_le_trim_iff_of_measurable hm (hX i) hg).symm)
    (forall_congr' fun Y ↦ imp_congr_right fun hY ↦ imp_congr
      (forall_congr' fun i ↦ (ae_le_trim_iff_of_measurable hm (hX i) hY).symm)
      (ae_le_trim_iff_of_measurable hm hg hY).symm)

/-- When every `X i` is `m`-measurable, `g` is an `m`-measurable `μ`-essential infimum of `X` if
and only if `g` is an essential infimum of `X` on `(α, m, μ.trim hm)`. -/
theorem isSubAlgEssInfFamily_iff_isEssInfFamily_trim (hm : m ≤ m₀) {X : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) (g : α → EReal) :
    IsSubAlgEssInfFamily hm μ X g ↔ @IsEssInfFamily α m (μ.trim hm) ι X g := by
  rw [isSubAlgEssInfFamily_iff, @isEssInfFamily_iff α m (μ.trim hm) ι X g]
  exact and_congr_right fun hg ↦ and_congr
    (forall_congr' fun i ↦ (ae_le_trim_iff_of_measurable hm hg (hX i)).symm)
    (forall_congr' fun Y ↦ imp_congr_right fun hY ↦ imp_congr
      (forall_congr' fun i ↦ (ae_le_trim_iff_of_measurable hm hY (hX i)).symm)
      (ae_le_trim_iff_of_measurable hm hY hg).symm)

end SubAlgPredicates

/-! ### 2. Canonical Construction and Countable Extraction on `SFinite` Measure Spaces -/

section SFiniteConstruction

private lemma exists_countable_nonempty_biSup_ge {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] {ι : Type*} [Nonempty ι] (X : ι → α → EReal) (hX : ∀ i, Measurable (X i)) :
    ∃ J : Set ι, J.Countable ∧ J.Nonempty ∧ ∀ i, X i ≤ᵐ[μ] fun ω ↦ ⨆ j ∈ J, X j ω := by
  -- Step 1: For each rational threshold `q`, extract a countable subfamily exhausting `{q < X i}`.
  have hrat (q : ℚ) : ∃ K : Set ι, K.Countable ∧ ∀ i : ι,
      {ω : α | ((q : ℝ) : EReal) < X i ω} ≤ᵐ[μ] ⋃ j ∈ K, {ω : α | ((q : ℝ) : EReal) < X j ω} := by
    let C : Set (Set α) := range fun i : ι ↦ {ω : α | ((q : ℝ) : EReal) < X i ω}
    have hC : ∀ s ∈ C, MeasurableSet s := by
      rintro _ ⟨i, rfl⟩
      exact measurableSet_lt measurable_const (hX i)
    obtain ⟨D, hDC, hD_count, hD_ae⟩ := Measure.exists_ae_subset_biUnion_countable μ hC
    choose idx hidx using fun s : D ↦ hDC s.2
    have : Countable D := hD_count.to_subtype
    refine ⟨range idx, countable_range idx, fun i ↦ ?_⟩
    have hEq : (⋃ j ∈ range idx, {ω : α | ((q : ℝ) : EReal) < X j ω}) = ⋃₀ D := by
      ext ω
      simp only [mem_iUnion, mem_range, mem_sUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨s, rfl⟩, hω⟩
        have hs_eq : {ω' : α | ((q : ℝ) : EReal) < X (idx s) ω'} = s.1 := hidx s
        exact ⟨s.1, s.2, hs_eq ▸ hω⟩
      · rintro ⟨s, hs, hω⟩
        have hs_eq : {ω' : α | ((q : ℝ) : EReal) < X (idx ⟨s, hs⟩) ω'} = s := hidx ⟨s, hs⟩
        exact ⟨idx ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, hs_eq.symm ▸ hω⟩
    rw [hEq]
    exact hD_ae _ (mem_range_self i)
  -- Step 2: Combine all rational subfamilies with a witness index `i₀` into a countable `J`.
  choose K hK_count hK_ae using hrat
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let J : Set ι := insert i₀ (⋃ q : ℚ, K q)
  refine ⟨J, (countable_iUnion hK_count).insert i₀, insert_nonempty i₀ _, fun i ↦ ?_⟩
  -- Step 3: Separate strict violations by a rational `q` to conclude `X i ≤ᵐ[μ] ⨆ j ∈ J, X j`.
  filter_upwards [ae_all_iff.2 fun q : ℚ ↦ hK_ae q i] with ω hω
  by_contra! hlt
  obtain ⟨q, hq_low, hq_high⟩ := EReal.exists_rat_btwn_of_lt hlt
  obtain ⟨j, hjK, hjq⟩ := mem_iUnion₂.1 (hω q hq_high)
  exact not_lt_of_ge
    (le_iSup₂ (f := fun k (_ : k ∈ J) ↦ X k ω) j (subset_insert i₀ _ (mem_iUnion.2 ⟨q, hjK⟩)))
    (hq_low.trans hjq)

private noncomputable def essSupIndexSet {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Sort*} (X : ι → α → EReal) : Set (PLift ι) := by
  classical
  exact if h : Nonempty ι ∧ SFinite μ ∧ ∀ i, Measurable (X i) then
    @Classical.choose _ (fun J : Set (PLift ι) ↦
      J.Countable ∧ J.Nonempty ∧ ∀ p : PLift ι, X p.down ≤ᵐ[μ] fun ω ↦ ⨆ q ∈ J, X q.down ω)
      (@exists_countable_nonempty_biSup_ge α _ μ h.2.1 (PLift ι)
        (Nonempty.map PLift.up h.1) (fun p ↦ X p.down) (fun p ↦ h.2.2 p.down))
  else ∅

private lemma essSupIndexSet_countable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Sort*} (X : ι → α → EReal) : (essSupIndexSet μ X).Countable := by
  classical
  unfold essSupIndexSet
  split_ifs with h
  · exact (Classical.choose_spec (@exists_countable_nonempty_biSup_ge α _ μ h.2.1 (PLift ι)
      (Nonempty.map PLift.up h.1) (fun p ↦ X p.down) (fun p ↦ h.2.2 p.down))).1
  · exact countable_empty

private lemma essSupIndexSet_eq_empty_of_not {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Sort*} (X : ι → α → EReal) (h : ¬ (Nonempty ι ∧ SFinite μ ∧ ∀ i, Measurable (X i))) :
    essSupIndexSet μ X = ∅ := by
  classical
  unfold essSupIndexSet
  exact dite_eq_right h

private lemma essSupIndexSet_spec {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {ι : Sort*} [Nonempty ι] {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) :
    (essSupIndexSet μ X).Nonempty ∧
      ∀ i : ι, X i ≤ᵐ[μ] fun ω ↦ ⨆ q ∈ essSupIndexSet μ X, X q.down ω := by
  classical
  have h : Nonempty ι ∧ SFinite μ ∧ ∀ i, Measurable (X i) := ⟨‹Nonempty ι›, ‹SFinite μ›, hX⟩
  have hspec := Classical.choose_spec (@exists_countable_nonempty_biSup_ge α _ μ h.2.1 (PLift ι)
    (Nonempty.map PLift.up h.1) (fun p ↦ X p.down) (fun p ↦ h.2.2 p.down))
  have hEq : essSupIndexSet μ X = Classical.choose (@exists_countable_nonempty_biSup_ge α _ μ h.2.1
      (PLift ι) (Nonempty.map PLift.up h.1) (fun p ↦ X p.down) (fun p ↦ h.2.2 p.down)) := by
    unfold essSupIndexSet
    exact dite_eq_left h
  exact ⟨hEq ▸ hspec.2.1, fun i ↦ hEq ▸ hspec.2.2 ⟨i⟩⟩

variable {α : Type*} [MeasurableSpace α]

/-- Canonical `μ`-essential supremum of an arbitrary family `X : ι → α → EReal`, equal to the
pointwise supremum over an extracted countable subfamily on `s`-finite spaces when each `X i` is
measurable, and to `⊥` when `ι` is empty or outside the `s`-finite measurable regime. -/
noncomputable def essSupFamily (μ : Measure α) {ι : Sort*} (X : ι → α → EReal) : α → EReal :=
  fun ω ↦ ⨆ p ∈ essSupIndexSet μ X, X p.down ω

/-- Canonical `μ`-essential infimum of an arbitrary family `X : ι → α → EReal`, defined by
order-reversal duality `fun ω ↦ -essSupFamily μ (fun i x ↦ -X i x) ω`. -/
noncomputable def essInfFamily (μ : Measure α) {ι : Sort*} (X : ι → α → EReal) : α → EReal :=
  fun ω ↦ -essSupFamily μ (fun i x ↦ -X i x) ω

theorem essInfFamily_def (μ : Measure α) {ι : Sort*} (X : ι → α → EReal) :
    essInfFamily μ X = fun ω ↦ -essSupFamily μ (fun i x ↦ -X i x) ω := by rfl

@[grind =]
theorem essInfFamily_apply (μ : Measure α) {ι : Sort*} (X : ι → α → EReal) (ω : α) :
    essInfFamily μ X ω = -essSupFamily μ (fun i x ↦ -X i x) ω := by rfl

/-- `essSupFamily μ X` is unconditionally measurable for every measure `μ` and family `X`. -/
@[fun_prop]
theorem measurable_essSupFamily {μ : Measure α} {ι : Sort*} {X : ι → α → EReal} :
    Measurable (essSupFamily μ X) := by
  by_cases h : Nonempty ι ∧ SFinite μ ∧ ∀ i, Measurable (X i)
  · exact Measurable.biSup (essSupIndexSet μ X) (essSupIndexSet_countable μ X)
      fun p _ ↦ h.2.2 p.down
  · have hbot : essSupFamily μ X = fun _ ↦ ⊥ := by
      ext ω; simp [essSupFamily, essSupIndexSet_eq_empty_of_not μ X h]
    rw [hbot]; exact measurable_const

/-- `essInfFamily μ X` is unconditionally measurable for every measure `μ` and family `X`. -/
@[fun_prop]
theorem measurable_essInfFamily {μ : Measure α} {ι : Sort*} {X : ι → α → EReal} :
    Measurable (essInfFamily μ X) :=
  measurable_essSupFamily.neg

@[simp]
theorem essSupFamily_of_isEmpty (μ : Measure α) {ι : Sort*} [IsEmpty ι] (X : ι → α → EReal) :
    essSupFamily μ X = ⊥ := by
  ext ω
  simp [essSupFamily, essSupIndexSet_eq_empty_of_not μ X
    fun h ↦ not_nonempty_iff.2 ‹IsEmpty ι› h.1]

/-- On an empty index sort, `essSupFamily` agrees `μ`-almost everywhere with `⊥`. -/
theorem essSupFamily_isEmpty (μ : Measure α) {ι : Sort*} [IsEmpty ι] (X : ι → α → EReal) :
    essSupFamily μ X =ᵐ[μ] ⊥ := by rw [essSupFamily_of_isEmpty]

@[simp]
theorem essInfFamily_of_isEmpty (μ : Measure α) {ι : Sort*} [IsEmpty ι] (X : ι → α → EReal) :
    essInfFamily μ X = ⊤ := by ext ω; simp [essInfFamily]

/-- On an empty index sort, `essInfFamily` agrees `μ`-almost everywhere with `⊤`. -/
theorem essInfFamily_isEmpty (μ : Measure α) {ι : Sort*} [IsEmpty ι] (X : ι → α → EReal) :
    essInfFamily μ X =ᵐ[μ] ⊤ := by rw [essInfFamily_of_isEmpty]

/-- On an `s`-finite measure space, `essSupFamily μ X` dominates each measurable `X i` `μ`-almost
everywhere. -/
theorem le_essSupFamily {μ : Measure α} [SFinite μ] {ι : Sort*} {X : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) (i : ι) : X i ≤ᵐ[μ] essSupFamily μ X := by
  have : Nonempty ι := ⟨i⟩
  exact (essSupIndexSet_spec μ hX).2 i

/-- `essSupFamily μ X` is bounded above `μ`-almost everywhere by any competitor `Y` dominating
every `X i` `μ`-almost everywhere. -/
theorem essSupFamily_le {μ : Measure α} {ι : Sort*} {X : ι → α → EReal} {Y : α → EReal}
    (hXY : ∀ i, X i ≤ᵐ[μ] Y) : essSupFamily μ X ≤ᵐ[μ] Y := by
  filter_upwards [(ae_ball_iff (essSupIndexSet_countable μ X)).2 fun p _ ↦ hXY p.down] with ω hω
  exact iSup₂_le hω

/-- On an `s`-finite measure space, `essSupFamily μ X` satisfies `IsEssSupFamily μ X`. -/
theorem isEssSupFamily_essSupFamily (μ : Measure α) [SFinite μ] {ι : Sort*} {X : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) : IsEssSupFamily μ X (essSupFamily μ X) :=
  ⟨measurable_essSupFamily, le_essSupFamily hX, fun _ _ hXY ↦ essSupFamily_le hXY⟩

/-- Countable subfamily extraction for `essSupFamily`: on an `s`-finite measure space, there exists
a countable `J : Set ι` (nonempty whenever `ι` is nonempty) with
`essSupFamily μ X =ᵐ[μ] fun ω ↦ ⨆ i ∈ J, X i ω`. -/
theorem exists_countable_eq_essSupFamily (μ : Measure α) [SFinite μ] {ι : Type*}
    {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      essSupFamily μ X =ᵐ[μ] fun ω ↦ ⨆ i ∈ J, X i ω := by
  let J : Set ι := PLift.up ⁻¹' essSupIndexSet μ X
  refine ⟨J, (essSupIndexSet_countable μ X).preimage fun _ _ h ↦ PLift.up.inj h,
    fun hι ↦ let ⟨⟨i⟩, hi⟩ := (@essSupIndexSet_spec α _ μ _ ι hι X hX).1; ⟨i, hi⟩,
    EventuallyEq.of_eq ?_⟩
  ext ω
  exact le_antisymm (iSup₂_le fun p hp ↦ le_biSup (fun i ↦ X i ω) hp)
    (iSup₂_le fun i hi ↦ le_biSup (fun p : PLift ι ↦ X p.down ω) hi)

/-- On an `s`-finite measure space, `essInfFamily μ X` is bounded above `μ`-almost everywhere by
every measurable `X i`. -/
theorem essInfFamily_le {μ : Measure α} [SFinite μ] {ι : Sort*} {X : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) (i : ι) : essInfFamily μ X ≤ᵐ[μ] X i :=
  (le_essSupFamily (μ := μ) (X := fun j x ↦ -X j x)
    (fun j ↦ (hX j).neg) i).mono fun _ hω ↦ EReal.neg_le.2 hω

/-- Any competitor `Y` bounded above `μ`-almost everywhere by every `X i` is bounded above
`μ`-almost everywhere by `essInfFamily μ X`. -/
theorem le_essInfFamily {μ : Measure α} {ι : Sort*} {X : ι → α → EReal} {Y : α → EReal}
    (hYX : ∀ i, Y ≤ᵐ[μ] X i) : Y ≤ᵐ[μ] essInfFamily μ X :=
  (essSupFamily_le (μ := μ) (X := fun i x ↦ -X i x)
    fun i ↦ (hYX i).mono fun _ hω ↦ EReal.neg_le_neg_iff.2 hω).mono fun _ hω ↦ EReal.le_neg.2 hω

/-- On an `s`-finite measure space, `essInfFamily μ X` satisfies `IsEssInfFamily μ X`. -/
theorem isEssInfFamily_essInfFamily (μ : Measure α) [SFinite μ] {ι : Sort*} {X : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) : IsEssInfFamily μ X (essInfFamily μ X) :=
  ⟨measurable_essInfFamily, essInfFamily_le hX, fun _ _ hYX ↦ le_essInfFamily hYX⟩

/-- Countable subfamily extraction for `essInfFamily`: on an `s`-finite measure space, there exists
a countable `J : Set ι` (nonempty whenever `ι` is nonempty) with
`essInfFamily μ X =ᵐ[μ] fun ω ↦ ⨅ i ∈ J, X i ω`. -/
theorem exists_countable_eq_essInfFamily (μ : Measure α) [SFinite μ] {ι : Type*}
    {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      essInfFamily μ X =ᵐ[μ] fun ω ↦ ⨅ i ∈ J, X i ω := by
  obtain ⟨J, hJ_count, hJ_ne, hJ_eq⟩ := exists_countable_eq_essSupFamily μ
    (X := fun i x ↦ -X i x) (fun i ↦ (hX i).neg)
  refine ⟨J, hJ_count, hJ_ne, hJ_eq.mono fun ω hω ↦ ?_⟩
  rw [essInfFamily_apply, hω]
  exact le_antisymm
    (le_iInf₂ fun i hi ↦ EReal.neg_le.2 (le_biSup (fun j ↦ -X j ω) hi))
    (EReal.le_neg.2 (iSup₂_le fun i hi ↦ EReal.neg_le_neg_iff.2 (biInf_le (fun j ↦ X j ω) hi)))

end SFiniteConstruction

/-! ### 3. Sub-σ-Algebra Essential Suprema and Infima -/

section SubAlgConstruction

variable {α : Type*} {m m₀ : MeasurableSpace α}

/-- Canonical `m`-measurable `μ`-essential supremum of `X : ι → α → EReal` relative to
`hm : m ≤ m₀`, defined as `essSupFamily (μ.trim hm) X` on `(α, m)`. -/
noncomputable def subAlgEssSupFamily (hm : m ≤ m₀) (μ : Measure α)
    {ι : Sort*} (X : ι → α → EReal) : α → EReal :=
  @essSupFamily α m (μ.trim hm) ι X

theorem subAlgEssSupFamily_def (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} (X : ι → α → EReal) :
    subAlgEssSupFamily hm μ X = @essSupFamily α m (μ.trim hm) ι X := by rfl

/-- Canonical `m`-measurable `μ`-essential infimum of `X : ι → α → EReal` relative to
`hm : m ≤ m₀`, defined as `essInfFamily (μ.trim hm) X` on `(α, m)`. -/
noncomputable def subAlgEssInfFamily (hm : m ≤ m₀) (μ : Measure α)
    {ι : Sort*} (X : ι → α → EReal) : α → EReal :=
  @essInfFamily α m (μ.trim hm) ι X

theorem subAlgEssInfFamily_def (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} (X : ι → α → EReal) :
    subAlgEssInfFamily hm μ X = @essInfFamily α m (μ.trim hm) ι X := by rfl

@[grind =]
theorem subAlgEssInfFamily_apply (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} (X : ι → α → EReal)
    (ω : α) : subAlgEssInfFamily hm μ X ω = -subAlgEssSupFamily hm μ (fun i x ↦ -X i x) ω := by rfl

@[simp]
theorem subAlgEssSupFamily_self {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) : subAlgEssSupFamily le_rfl μ X = essSupFamily μ X := by
  rw [subAlgEssSupFamily_def, trim_eq_self]

@[simp]
theorem subAlgEssInfFamily_self {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Sort*}
    (X : ι → α → EReal) : subAlgEssInfFamily le_rfl μ X = essInfFamily μ X := by
  rw [subAlgEssInfFamily_def, trim_eq_self]

/-- `subAlgEssSupFamily hm μ X` is unconditionally `m`-measurable. -/
theorem measurable_subAlgEssSupFamily {hm : m ≤ m₀} {μ : Measure α} {ι : Sort*}
    {X : ι → α → EReal} : Measurable[m] (subAlgEssSupFamily hm μ X) :=
  @measurable_essSupFamily α m (μ.trim hm) ι X

/-- `subAlgEssInfFamily hm μ X` is unconditionally `m`-measurable. -/
theorem measurable_subAlgEssInfFamily {hm : m ≤ m₀} {μ : Measure α} {ι : Sort*}
    {X : ι → α → EReal} : Measurable[m] (subAlgEssInfFamily hm μ X) :=
  @measurable_essInfFamily α m (μ.trim hm) ι X

@[simp]
theorem subAlgEssSupFamily_of_isEmpty (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} [IsEmpty ι]
    (X : ι → α → EReal) : subAlgEssSupFamily hm μ X = ⊥ :=
  @essSupFamily_of_isEmpty α m (μ.trim hm) ι _ X

theorem subAlgEssSupFamily_isEmpty (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} [IsEmpty ι]
    (X : ι → α → EReal) : subAlgEssSupFamily hm μ X =ᵐ[μ] ⊥ := by rw [subAlgEssSupFamily_of_isEmpty]

@[simp]
theorem subAlgEssInfFamily_of_isEmpty (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} [IsEmpty ι]
    (X : ι → α → EReal) : subAlgEssInfFamily hm μ X = ⊤ :=
  @essInfFamily_of_isEmpty α m (μ.trim hm) ι _ X

theorem subAlgEssInfFamily_isEmpty (hm : m ≤ m₀) (μ : Measure α) {ι : Sort*} [IsEmpty ι]
    (X : ι → α → EReal) : subAlgEssInfFamily hm μ X =ᵐ[μ] ⊤ := by rw [subAlgEssInfFamily_of_isEmpty]

/-- When `μ.trim hm` is `s`-finite and every `X i` is `m`-measurable, `subAlgEssSupFamily hm μ X`
dominates each `X i` `μ`-almost everywhere. -/
theorem le_subAlgEssSupFamily {hm : m ≤ m₀} {μ : Measure α} [SFinite (μ.trim hm)] {ι : Sort*}
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) (i : ι) :
    X i ≤ᵐ[μ] subAlgEssSupFamily hm μ X :=
  ae_le_of_ae_le_trim (@le_essSupFamily α m (μ.trim hm) _ ι X hX i)

/-- `subAlgEssSupFamily hm μ X` is bounded above `μ`-almost everywhere by any competitor `Y`
dominating every `X i` `μ`-almost everywhere. -/
theorem subAlgEssSupFamily_le {hm : m ≤ m₀} {μ : Measure α} {ι : Sort*} {X : ι → α → EReal}
    {Y : α → EReal} (hXY : ∀ i, X i ≤ᵐ[μ] Y) : subAlgEssSupFamily hm μ X ≤ᵐ[μ] Y := by
  filter_upwards [(ae_ball_iff (@essSupIndexSet_countable α m (μ.trim hm) ι X)).2
    fun p _ ↦ hXY p.down] with ω hω
  exact iSup₂_le hω

/-- When `μ.trim hm` is `s`-finite and every `X i` is `m`-measurable, `subAlgEssSupFamily hm μ X`
satisfies `IsSubAlgEssSupFamily hm μ X`. -/
theorem isSubAlgEssSupFamily_subAlgEssSupFamily (hm : m ≤ m₀) (μ : Measure α) [SFinite (μ.trim hm)]
    {ι : Sort*} {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    IsSubAlgEssSupFamily hm μ X (subAlgEssSupFamily hm μ X) :=
  (isSubAlgEssSupFamily_iff_isEssSupFamily_trim hm hX _).2
    (@isEssSupFamily_essSupFamily α m (μ.trim hm) _ ι X hX)

/-- Countable subfamily extraction for `subAlgEssSupFamily`. -/
theorem exists_countable_eq_subAlgEssSupFamily (hm : m ≤ m₀) (μ : Measure α) [SFinite (μ.trim hm)]
    {ι : Type*} {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      subAlgEssSupFamily hm μ X =ᵐ[μ] fun ω ↦ ⨆ i ∈ J, X i ω :=
  let ⟨J, hJc, hJne, hJeq⟩ := @exists_countable_eq_essSupFamily α m (μ.trim hm) _ ι X hX
  ⟨J, hJc, hJne, ae_eq_of_ae_eq_trim hJeq⟩

/-- When `μ.trim hm` is `s`-finite and every `X i` is `m`-measurable, `subAlgEssInfFamily hm μ X`
is bounded above `μ`-almost everywhere by each `X i`. -/
theorem subAlgEssInfFamily_le {hm : m ≤ m₀} {μ : Measure α} [SFinite (μ.trim hm)] {ι : Sort*}
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) (i : ι) :
    subAlgEssInfFamily hm μ X ≤ᵐ[μ] X i :=
  ae_le_of_ae_le_trim (@essInfFamily_le α m (μ.trim hm) _ ι X hX i)

/-- Any competitor `Y` bounded above `μ`-almost everywhere by every `X i` is bounded above
`μ`-almost everywhere by `subAlgEssInfFamily hm μ X`. -/
theorem le_subAlgEssInfFamily {hm : m ≤ m₀} {μ : Measure α} {ι : Sort*} {X : ι → α → EReal}
    {Y : α → EReal} (hYX : ∀ i, Y ≤ᵐ[μ] X i) : Y ≤ᵐ[μ] subAlgEssInfFamily hm μ X :=
  (subAlgEssSupFamily_le (hm := hm) (μ := μ) (X := fun i x ↦ -X i x)
    fun i ↦ (hYX i).mono fun _ hω ↦ EReal.neg_le_neg_iff.2 hω).mono fun _ hω ↦ EReal.le_neg.2 hω

/-- When `μ.trim hm` is `s`-finite and every `X i` is `m`-measurable, `subAlgEssInfFamily hm μ X`
satisfies `IsSubAlgEssInfFamily hm μ X`. -/
theorem isSubAlgEssInfFamily_subAlgEssInfFamily (hm : m ≤ m₀) (μ : Measure α) [SFinite (μ.trim hm)]
    {ι : Sort*} {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    IsSubAlgEssInfFamily hm μ X (subAlgEssInfFamily hm μ X) :=
  (isSubAlgEssInfFamily_iff_isEssInfFamily_trim hm hX _).2
    (@isEssInfFamily_essInfFamily α m (μ.trim hm) _ ι X hX)

/-- Countable subfamily extraction for `subAlgEssInfFamily`. -/
theorem exists_countable_eq_subAlgEssInfFamily (hm : m ≤ m₀) (μ : Measure α) [SFinite (μ.trim hm)]
    {ι : Type*} {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      subAlgEssInfFamily hm μ X =ᵐ[μ] fun ω ↦ ⨅ i ∈ J, X i ω :=
  let ⟨J, hJc, hJne, hJeq⟩ := @exists_countable_eq_essInfFamily α m (μ.trim hm) _ ι X hX
  ⟨J, hJc, hJne, ae_eq_of_ae_eq_trim hJeq⟩

end SubAlgConstruction

/-! ### 4. Countable Index Collapse, Order Transport, and Convex Algebraic Calculus -/

section Calculus

section Ambient

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {ι : Sort*}

/-- Over a countable index sort, `essSupFamily μ X` agrees `μ`-almost everywhere with the pointwise
supremum `fun ω ↦ ⨆ i, X i ω`. -/
theorem essSupFamily_ae_eq_iSup [SFinite μ] [Countable ι] {X : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) : essSupFamily μ X =ᵐ[μ] fun ω ↦ ⨆ i, X i ω :=
  (essSupFamily_le fun i ↦ ae_of_all μ fun ω ↦ le_iSup (fun j ↦ X j ω) i).antisymm
    ((ae_all_iff.2 fun i ↦ le_essSupFamily hX i).mono fun _ hω ↦ iSup_le hω)

/-- Over a countable index sort, `essInfFamily μ X` agrees `μ`-almost everywhere with the pointwise
infimum `fun ω ↦ ⨅ i, X i ω`. -/
theorem essInfFamily_ae_eq_iInf [SFinite μ] [Countable ι] {X : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) : essInfFamily μ X =ᵐ[μ] fun ω ↦ ⨅ i, X i ω := by
  have hle : essInfFamily μ X ≤ᵐ[μ] fun ω ↦ ⨅ i, X i ω :=
    (ae_all_iff.2 fun i ↦ essInfFamily_le hX i).mono fun _ hω ↦ le_iInf hω
  exact hle.antisymm (le_essInfFamily fun i ↦ ae_of_all μ fun ω ↦ iInf_le (fun j ↦ X j ω) i)

/-- Monotonicity of `essSupFamily` under indexwise `μ`-almost-everywhere dominance. -/
theorem essSupFamily_mono [SFinite μ] {X Y : ι → α → EReal}
    (hY : ∀ i, Measurable (Y i)) (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    essSupFamily μ X ≤ᵐ[μ] essSupFamily μ Y :=
  essSupFamily_le fun i ↦ (hXY i).trans (le_essSupFamily hY i)

/-- Monotonicity of `essInfFamily` under indexwise `μ`-almost-everywhere dominance. -/
theorem essInfFamily_mono [SFinite μ] {X Y : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    essInfFamily μ X ≤ᵐ[μ] essInfFamily μ Y :=
  le_essInfFamily fun i ↦ (essInfFamily_le hX i).trans (hXY i)

/-- Congruence of `essSupFamily` under indexwise `μ`-almost-everywhere equality. -/
theorem essSupFamily_congr [SFinite μ] {X Y : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    essSupFamily μ X =ᵐ[μ] essSupFamily μ Y :=
  (essSupFamily_mono hY fun i ↦ (hXY i).le).antisymm (essSupFamily_mono hX fun i ↦ (hXY i).symm.le)

/-- Congruence of `essInfFamily` under indexwise `μ`-almost-everywhere equality. -/
theorem essInfFamily_congr [SFinite μ] {X Y : ι → α → EReal}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    essInfFamily μ X =ᵐ[μ] essInfFamily μ Y :=
  (essInfFamily_mono hX fun i ↦ (hXY i).le).antisymm (essInfFamily_mono hY fun i ↦ (hXY i).symm.le)

/-- Over a nonempty index sort, the essential supremum of a constant measurable family `f` agrees
with `f` `μ`-almost everywhere. -/
theorem essSupFamily_const [SFinite μ] [Nonempty ι] {f : α → EReal} (hf : Measurable f) :
    essSupFamily μ (fun _ : ι ↦ f) =ᵐ[μ] f :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  (essSupFamily_le fun _ ↦ EventuallyLE.rfl).antisymm (le_essSupFamily (fun _ ↦ hf) i₀)

/-- Over a nonempty index sort, the essential infimum of a constant measurable family `f` agrees
with `f` `μ`-almost everywhere. -/
theorem essInfFamily_const [SFinite μ] [Nonempty ι] {f : α → EReal} (hf : Measurable f) :
    essInfFamily μ (fun _ : ι ↦ f) =ᵐ[μ] f :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  (essInfFamily_le (fun _ ↦ hf) i₀).antisymm (le_essInfFamily fun _ ↦ EventuallyLE.rfl)

/-- Absolute-continuity transport: if `ν ≪ μ`, then `essSupFamily μ X` dominates each `X i`
`ν`-almost everywhere. -/
theorem le_essSupFamily_of_absolutelyContinuous [SFinite μ] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) (i : ι) : X i ≤ᵐ[ν] essSupFamily μ X :=
  hν.ae_le (le_essSupFamily hX i)

/-- Absolute-continuity transport: if `ν ≪ μ`, then `essInfFamily μ X` is bounded above by each
`X i` `ν`-almost everywhere. -/
theorem essInfFamily_le_of_absolutelyContinuous [SFinite μ] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) (i : ι) : essInfFamily μ X ≤ᵐ[ν] X i :=
  hν.ae_le (essInfFamily_le hX i)

/-- Passing to an absolutely continuous measure `ν ≪ μ` can only decrease `essSupFamily`
`ν`-almost everywhere. -/
theorem essSupFamily_le_of_absolutelyContinuous [SFinite μ] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) : essSupFamily ν X ≤ᵐ[ν] essSupFamily μ X :=
  essSupFamily_le (le_essSupFamily_of_absolutelyContinuous hν hX)

/-- Mutually absolutely continuous `s`-finite measures yield `μ`-almost-everywhere equal essential
suprema. -/
theorem essSupFamily_ae_eq_of_absolutelyContinuous [SFinite μ] [SFinite ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) :
    essSupFamily μ X =ᵐ[μ] essSupFamily ν X :=
  (essSupFamily_le_of_absolutelyContinuous hμν hX).antisymm
    (hμν.ae_le (essSupFamily_le_of_absolutelyContinuous hνμ hX))

/-- Passing to an absolutely continuous measure `ν ≪ μ` can only increase `essInfFamily`
`ν`-almost everywhere. -/
theorem essInfFamily_le_essInfFamily_of_absolutelyContinuous [SFinite μ] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) :
    essInfFamily μ X ≤ᵐ[ν] essInfFamily ν X :=
  le_essInfFamily (essInfFamily_le_of_absolutelyContinuous hν hX)

/-- Mutually absolutely continuous `s`-finite measures yield `μ`-almost-everywhere equal essential
infima. -/
theorem essInfFamily_ae_eq_of_absolutelyContinuous [SFinite μ] [SFinite ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {X : ι → α → EReal} (hX : ∀ i, Measurable (X i)) :
    essInfFamily μ X =ᵐ[μ] essInfFamily ν X :=
  Filter.EventuallyLE.antisymm
    (hμν.ae_le (essInfFamily_le_essInfFamily_of_absolutelyContinuous hνμ hX))
    (essInfFamily_le_essInfFamily_of_absolutelyContinuous hμν hX)

/-- Subadditivity of `essSupFamily` for real-valued measurable families viewed in `EReal`. -/
theorem essSupFamily_coe_add_le [SFinite μ] {f g : ι → α → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    essSupFamily μ (fun i ω ↦ ((f i ω + g i ω : ℝ) : EReal)) ≤ᵐ[μ]
      essSupFamily μ (fun i ω ↦ (f i ω : EReal)) +
        essSupFamily μ (fun i ω ↦ (g i ω : EReal)) := by
  refine essSupFamily_le fun i ↦ ?_
  filter_upwards [le_essSupFamily (μ := μ) (X := fun j ω ↦ (f j ω : EReal))
      (fun j ↦ (hf j).coe_real_ereal) i,
    le_essSupFamily (μ := μ) (X := fun j ω ↦ (g j ω : EReal))
      (fun j ↦ (hg j).coe_real_ereal) i] with ω hωf hωg
  dsimp only [Pi.add_apply]
  rw [EReal.coe_add]
  exact add_le_add hωf hωg

/-- Positive scalar homogeneity of `essSupFamily` for real-valued measurable families (`0 < c`). -/
theorem essSupFamily_coe_const_mul_of_pos [SFinite μ] {f : ι → α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ i, Measurable (f i)) :
    essSupFamily μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) * essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω := by
  have hcE : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.2 hc.le
  have hle : essSupFamily μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ (c : EReal) * essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω :=
    essSupFamily_le fun i ↦ (le_essSupFamily (μ := μ) (X := fun j ω ↦ (f j ω : EReal))
      (fun j ↦ (hf j).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hω hcE
  have hge_inv : essSupFamily μ (fun i ω ↦ ((c⁻¹ * (c * f i ω) : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ ((c⁻¹ : ℝ) : EReal) * essSupFamily μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ω :=
    essSupFamily_le fun i ↦ (le_essSupFamily (μ := μ) (X := fun j ω ↦ ((c * f j ω : ℝ) : EReal))
      (fun j ↦ ((hf j).const_mul c).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left hω (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
  have hrew : (fun i ω ↦ ((c⁻¹ * (c * f i ω) : ℝ) : EReal)) = fun i ω ↦ (f i ω : EReal) := by
    ext i ω; rw [inv_mul_cancel_left₀ hc.ne']
  rw [hrew] at hge_inv
  refine hle.antisymm (hge_inv.mono fun ω hω ↦ ?_)
  calc (c : EReal) * essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω
      ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) *
          essSupFamily μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ω) :=
        mul_le_mul_of_nonneg_left hω hcE
    _ = essSupFamily μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ω := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]

/-- Nonnegative scalar homogeneity of `essSupFamily` over a nonempty index sort (`0 ≤ c`). -/
theorem essSupFamily_coe_const_mul_of_nonneg [SFinite μ] [Nonempty ι] {f : ι → α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i, Measurable (f i)) :
    essSupFamily μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) * essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [zero_mul, EReal.coe_zero]
    exact essSupFamily_const (μ := μ) (ι := ι) (f := fun _ ↦ 0) measurable_const
  · exact essSupFamily_coe_const_mul_of_pos hpos hf

/-- Translation equivariance of `essSupFamily` under adding a measurable real shift `h : α → ℝ`. -/
theorem essSupFamily_coe_add_right [SFinite μ] {f : ι → α → ℝ} {h : α → ℝ}
    (hf : ∀ i, Measurable (f i)) (hh : Measurable h) :
    essSupFamily μ (fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal) := by
  have hle : essSupFamily μ (fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal) :=
    essSupFamily_le fun i ↦ (le_essSupFamily (μ := μ) (X := fun j ω ↦ (f j ω : EReal))
      (fun j ↦ (hf j).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [EReal.coe_add]; exact add_le_add_left hω _
  have hge_sub : essSupFamily μ (fun i ω ↦ (((f i ω + h ω) + -h ω : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ essSupFamily μ (fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ω + (-h ω : ℝ) :=
    essSupFamily_le fun i ↦ (le_essSupFamily (μ := μ) (X := fun j ω ↦ ((f j ω + h ω : ℝ) : EReal))
      (fun j ↦ ((hf j).add hh).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [EReal.coe_add]; exact add_le_add_left hω _
  have hrew : (fun i ω ↦ (((f i ω + h ω) + -h ω : ℝ) : EReal)) = fun i ω ↦ (f i ω : EReal) := by
    ext i ω; rw [add_neg_cancel_right]
  rw [hrew] at hge_sub
  refine hle.antisymm (hge_sub.mono fun ω hω ↦ ?_)
  calc essSupFamily μ (fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal)
      ≤ (essSupFamily μ (fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ω - (h ω : EReal)) +
          (h ω : EReal) := by
        simpa only [EReal.coe_neg, sub_eq_add_neg] using add_le_add_left hω (h ω : EReal)
    _ = essSupFamily μ (fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ω := EReal.sub_add_cancel

end Ambient

section SubAlgCalculus

variable {α : Type*} {m m₀ : MeasurableSpace α} (hm : m ≤ m₀) {μ ν : Measure α} {ι : Sort*}

/-- Over a countable index sort, `subAlgEssSupFamily hm μ X` agrees `μ`-almost everywhere with the
pointwise supremum `fun ω ↦ ⨆ i, X i ω`. -/
theorem subAlgEssSupFamily_ae_eq_iSup [SFinite (μ.trim hm)] [Countable ι]
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    subAlgEssSupFamily hm μ X =ᵐ[μ] fun ω ↦ ⨆ i, X i ω :=
  ae_eq_of_ae_eq_trim (@essSupFamily_ae_eq_iSup α m (μ.trim hm) ι _ _ X hX)

/-- Over a countable index sort, `subAlgEssInfFamily hm μ X` agrees `μ`-almost everywhere with the
pointwise infimum `fun ω ↦ ⨅ i, X i ω`. -/
theorem subAlgEssInfFamily_ae_eq_iInf [SFinite (μ.trim hm)] [Countable ι]
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    subAlgEssInfFamily hm μ X =ᵐ[μ] fun ω ↦ ⨅ i, X i ω :=
  ae_eq_of_ae_eq_trim (@essInfFamily_ae_eq_iInf α m (μ.trim hm) ι _ _ X hX)

/-- Monotonicity of `subAlgEssSupFamily` under indexwise `μ`-almost-everywhere dominance. -/
theorem subAlgEssSupFamily_mono [SFinite (μ.trim hm)] {X Y : ι → α → EReal}
    (hY : ∀ i, Measurable[m] (Y i)) (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    subAlgEssSupFamily hm μ X ≤ᵐ[μ] subAlgEssSupFamily hm μ Y :=
  subAlgEssSupFamily_le fun i ↦ (hXY i).trans (le_subAlgEssSupFamily hY i)

/-- Monotonicity of `subAlgEssInfFamily` under indexwise `μ`-almost-everywhere dominance. -/
theorem subAlgEssInfFamily_mono [SFinite (μ.trim hm)] {X Y : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    subAlgEssInfFamily hm μ X ≤ᵐ[μ] subAlgEssInfFamily hm μ Y :=
  le_subAlgEssInfFamily fun i ↦ (subAlgEssInfFamily_le hX i).trans (hXY i)

/-- Congruence of `subAlgEssSupFamily` under indexwise `μ`-almost-everywhere equality. -/
theorem subAlgEssSupFamily_congr [SFinite (μ.trim hm)] {X Y : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) (hY : ∀ i, Measurable[m] (Y i)) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    subAlgEssSupFamily hm μ X =ᵐ[μ] subAlgEssSupFamily hm μ Y :=
  (subAlgEssSupFamily_mono hm hY fun i ↦ (hXY i).le).antisymm
    (subAlgEssSupFamily_mono hm hX fun i ↦ (hXY i).symm.le)

/-- Congruence of `subAlgEssInfFamily` under indexwise `μ`-almost-everywhere equality. -/
theorem subAlgEssInfFamily_congr [SFinite (μ.trim hm)] {X Y : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) (hY : ∀ i, Measurable[m] (Y i)) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    subAlgEssInfFamily hm μ X =ᵐ[μ] subAlgEssInfFamily hm μ Y :=
  (subAlgEssInfFamily_mono hm hX fun i ↦ (hXY i).le).antisymm
    (subAlgEssInfFamily_mono hm hY fun i ↦ (hXY i).symm.le)

/-- Over a nonempty index sort, the `m`-measurable essential supremum of a constant `m`-measurable
family `f` agrees with `f` `μ`-almost everywhere. -/
theorem subAlgEssSupFamily_const [SFinite (μ.trim hm)] [Nonempty ι] {f : α → EReal}
    (hf : Measurable[m] f) : subAlgEssSupFamily hm μ (fun _ : ι ↦ f) =ᵐ[μ] f :=
  ae_eq_of_ae_eq_trim (@essSupFamily_const α m (μ.trim hm) ι _ _ f hf)

/-- Over a nonempty index sort, the `m`-measurable essential infimum of a constant `m`-measurable
family `f` agrees with `f` `μ`-almost everywhere. -/
theorem subAlgEssInfFamily_const [SFinite (μ.trim hm)] [Nonempty ι] {f : α → EReal}
    (hf : Measurable[m] f) : subAlgEssInfFamily hm μ (fun _ : ι ↦ f) =ᵐ[μ] f :=
  ae_eq_of_ae_eq_trim (@essInfFamily_const α m (μ.trim hm) ι _ _ f hf)

/-- Absolute-continuity transport for `subAlgEssSupFamily`: if `ν ≪ μ`, then
`subAlgEssSupFamily hm μ X` dominates each `X i` `ν`-almost everywhere. -/
theorem le_subAlgEssSupFamily_of_absolutelyContinuous [SFinite (μ.trim hm)] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) (i : ι) :
    X i ≤ᵐ[ν] subAlgEssSupFamily hm μ X :=
  hν.ae_le (le_subAlgEssSupFamily hX i)

/-- Absolute-continuity transport for `subAlgEssInfFamily`: if `ν ≪ μ`, then
`subAlgEssInfFamily hm μ X` is bounded above by each `X i` `ν`-almost everywhere. -/
theorem subAlgEssInfFamily_le_of_absolutelyContinuous [SFinite (μ.trim hm)] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) (i : ι) :
    subAlgEssInfFamily hm μ X ≤ᵐ[ν] X i :=
  hν.ae_le (subAlgEssInfFamily_le hX i)

/-- Passing to an absolutely continuous measure `ν ≪ μ` can only decrease `subAlgEssSupFamily`
`ν`-almost everywhere. -/
theorem subAlgEssSupFamily_le_of_absolutelyContinuous [SFinite (μ.trim hm)] (hν : ν ≪ μ)
    {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    subAlgEssSupFamily hm ν X ≤ᵐ[ν] subAlgEssSupFamily hm μ X :=
  subAlgEssSupFamily_le (le_subAlgEssSupFamily_of_absolutelyContinuous hm hν hX)

/-- Passing to an absolutely continuous measure `ν ≪ μ` can only increase `subAlgEssInfFamily`
`ν`-almost everywhere. -/
theorem subAlgEssInfFamily_le_subAlgEssInfFamily_of_absolutelyContinuous [SFinite (μ.trim hm)]
    (hν : ν ≪ μ) {X : ι → α → EReal} (hX : ∀ i, Measurable[m] (X i)) :
    subAlgEssInfFamily hm μ X ≤ᵐ[ν] subAlgEssInfFamily hm ν X :=
  le_subAlgEssInfFamily (subAlgEssInfFamily_le_of_absolutelyContinuous hm hν hX)

/-- Mutually absolutely continuous measures with `s`-finite `m`-trims yield `μ`-almost-everywhere
equal `m`-measurable essential suprema. -/
theorem subAlgEssSupFamily_ae_eq_of_absolutelyContinuous [SFinite (μ.trim hm)]
    [SFinite (ν.trim hm)] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {X : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) :
    subAlgEssSupFamily hm μ X =ᵐ[μ] subAlgEssSupFamily hm ν X :=
  (subAlgEssSupFamily_le_of_absolutelyContinuous hm hμν hX).antisymm
    (hμν.ae_le (subAlgEssSupFamily_le_of_absolutelyContinuous hm hνμ hX))

/-- Mutually absolutely continuous measures with `s`-finite `m`-trims yield `μ`-almost-everywhere
equal `m`-measurable essential infima. -/
theorem subAlgEssInfFamily_ae_eq_of_absolutelyContinuous [SFinite (μ.trim hm)]
    [SFinite (ν.trim hm)] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {X : ι → α → EReal}
    (hX : ∀ i, Measurable[m] (X i)) :
    subAlgEssInfFamily hm μ X =ᵐ[μ] subAlgEssInfFamily hm ν X :=
  Filter.EventuallyLE.antisymm
    (hμν.ae_le (subAlgEssInfFamily_le_subAlgEssInfFamily_of_absolutelyContinuous hm hνμ hX))
    (subAlgEssInfFamily_le_subAlgEssInfFamily_of_absolutelyContinuous hm hμν hX)

/-- Subadditivity of `subAlgEssSupFamily` for `m`-measurable real-valued families. -/
theorem subAlgEssSupFamily_coe_add_le [SFinite (μ.trim hm)] {f g : ι → α → ℝ}
    (hf : ∀ i, Measurable[m] (f i)) (hg : ∀ i, Measurable[m] (g i)) :
    subAlgEssSupFamily hm μ (fun i ω ↦ ((f i ω + g i ω : ℝ) : EReal)) ≤ᵐ[μ]
      subAlgEssSupFamily hm μ (fun i ω ↦ (f i ω : EReal)) +
        subAlgEssSupFamily hm μ (fun i ω ↦ (g i ω : EReal)) :=
  ae_le_of_ae_le_trim (@essSupFamily_coe_add_le α m (μ.trim hm) ι _ f g hf hg)

/-- Positive scalar homogeneity of `subAlgEssSupFamily` for `m`-measurable real-valued families
(`0 < c`). -/
theorem subAlgEssSupFamily_coe_const_mul_of_pos [SFinite (μ.trim hm)] {f : ι → α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ i, Measurable[m] (f i)) :
    subAlgEssSupFamily hm μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) * subAlgEssSupFamily hm μ (fun i ω ↦ (f i ω : EReal)) ω :=
  ae_eq_of_ae_eq_trim (@essSupFamily_coe_const_mul_of_pos α m (μ.trim hm) ι _ f c hc hf)

/-- Nonnegative scalar homogeneity of `subAlgEssSupFamily` over a nonempty index sort (`0 ≤ c`). -/
theorem subAlgEssSupFamily_coe_const_mul_of_nonneg [SFinite (μ.trim hm)] [Nonempty ι]
    {f : ι → α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, Measurable[m] (f i)) :
    subAlgEssSupFamily hm μ (fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) * subAlgEssSupFamily hm μ (fun i ω ↦ (f i ω : EReal)) ω :=
  ae_eq_of_ae_eq_trim (@essSupFamily_coe_const_mul_of_nonneg α m (μ.trim hm) ι _ _ f c hc hf)

/-- Translation equivariance of `subAlgEssSupFamily` under adding an `m`-measurable real shift
`h : α → ℝ`. -/
theorem subAlgEssSupFamily_coe_add_right [SFinite (μ.trim hm)] {f : ι → α → ℝ} {h : α → ℝ}
    (hf : ∀ i, Measurable[m] (f i)) (hh : Measurable[m] h) :
    subAlgEssSupFamily hm μ (fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ subAlgEssSupFamily hm μ (fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal) :=
  ae_eq_of_ae_eq_trim (@essSupFamily_coe_add_right α m (μ.trim hm) ι _ f h hf hh)

end SubAlgCalculus

end Calculus

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Classic uncountable family of singleton indicator spikes on `ℝ`: `singletonSpikeFamily x ω`
equals `1` at `ω = x` and `0` everywhere else. -/
noncomputable def singletonSpikeFamily (x : ℝ) (ω : ℝ) : EReal :=
  if ω = x then 1 else 0

theorem singletonSpikeFamily_def (x ω : ℝ) :
    singletonSpikeFamily x ω = if ω = x then 1 else 0 := by rfl

@[grind =]
theorem singletonSpikeFamily_apply (x ω : ℝ) :
    singletonSpikeFamily x ω = if ω = x then 1 else 0 := by rfl

/-- Every singleton spike `singletonSpikeFamily x` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_singletonSpikeFamily (x : ℝ) : Measurable (singletonSpikeFamily x) := by
  have hEq : singletonSpikeFamily x = ({x} : Set ℝ).indicator (fun _ ↦ (1 : EReal)) := by
    ext ω; simp [singletonSpikeFamily, Set.indicator_apply]
  rw [hEq]; exact measurable_const.indicator (measurableSet_singleton x)

/-- The pointwise supremum of the uncountable singleton-spike family on `ℝ` is identically `1`. -/
theorem iSup_singletonSpikeFamily :
    (fun ω : ℝ ↦ ⨆ x : ℝ, singletonSpikeFamily x ω) = fun _ ↦ 1 := by
  ext ω
  exact le_antisymm
    (iSup_le fun x ↦ by by_cases h : ω = x <;> simp [singletonSpikeFamily, h])
    (le_iSup_of_le ω (by simp [singletonSpikeFamily]))

/-- Each singleton spike `singletonSpikeFamily x` vanishes `volume`-almost everywhere on `ℝ`. -/
theorem singletonSpikeFamily_ae_eq_zero (x : ℝ) : singletonSpikeFamily x =ᵐ[volume] 0 := by
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_singleton x)
  by_contra hne
  rw [mem_singleton_iff] at hne
  exact hω (ite_eq_right hne)

/-- Under Lebesgue measure on `ℝ`, the essential supremum of `singletonSpikeFamily` agrees
`volume`-almost everywhere with `0`. -/
theorem essSupFamily_singletonSpikeFamily :
    essSupFamily (volume : Measure ℝ) singletonSpikeFamily =ᵐ[volume] 0 :=
  (essSupFamily_congr measurable_singletonSpikeFamily (fun _ ↦ measurable_const)
    singletonSpikeFamily_ae_eq_zero).trans
    (essSupFamily_const (μ := (volume : Measure ℝ)) (ι := ℝ) (f := 0) measurable_const)

/-- The constant zero function is a `volume`-essential supremum of `singletonSpikeFamily`. -/
theorem isEssSupFamily_zero_singletonSpikeFamily :
    IsEssSupFamily (volume : Measure ℝ) singletonSpikeFamily 0 :=
  (isEssSupFamily_essSupFamily (volume : Measure ℝ) measurable_singletonSpikeFamily).congr
    measurable_const (fun _ ↦ EventuallyEq.rfl) essSupFamily_singletonSpikeFamily

/-- The constant zero function is also a `volume`-essential infimum of `singletonSpikeFamily`. -/
theorem isEssInfFamily_zero_singletonSpikeFamily :
    IsEssInfFamily (volume : Measure ℝ) singletonSpikeFamily 0 :=
  (isEssInfFamily_essInfFamily (volume : Measure ℝ) measurable_singletonSpikeFamily).congr
    measurable_const (fun _ ↦ EventuallyEq.rfl)
    ((essInfFamily_congr measurable_singletonSpikeFamily (fun _ ↦ measurable_const)
      singletonSpikeFamily_ae_eq_zero).trans
      (essInfFamily_const (μ := (volume : Measure ℝ)) (ι := ℝ) (f := 0) measurable_const))

private lemma not_zero_ae_eq_one_volume_real :
    ¬ ((0 : ℝ → EReal) =ᵐ[volume] (fun _ : ℝ ↦ (1 : EReal))) := fun h ↦
  let ⟨_, hω⟩ := h.exists; zero_ne_one hω

/-- Separation theorem: the essential supremum of `singletonSpikeFamily` on `(ℝ, volume)` does not
agree `volume`-almost everywhere with its pointwise supremum `fun ω ↦ ⨆ x : ℝ, ...`. -/
theorem not_essSupFamily_singletonSpikeFamily_ae_eq_iSup :
    ¬ (essSupFamily (volume : Measure ℝ) singletonSpikeFamily =ᵐ[volume]
        fun ω ↦ ⨆ x : ℝ, singletonSpikeFamily x ω) := by
  rw [iSup_singletonSpikeFamily]
  exact fun h ↦ not_zero_ae_eq_one_volume_real (essSupFamily_singletonSpikeFamily.symm.trans h)

/-- The constant function `1` is not a `volume`-essential supremum of `singletonSpikeFamily`. -/
theorem not_isEssSupFamily_one_singletonSpikeFamily :
    ¬ IsEssSupFamily (volume : Measure ℝ) singletonSpikeFamily (fun _ ↦ 1) :=
  fun h ↦ not_zero_ae_eq_one_volume_real (isEssSupFamily_zero_singletonSpikeFamily.ae_eq h)

/-- The constant function `1` is not a `volume`-essential infimum of `singletonSpikeFamily`. -/
theorem not_isEssInfFamily_one_singletonSpikeFamily :
    ¬ IsEssInfFamily (volume : Measure ℝ) singletonSpikeFamily (fun _ ↦ 1) :=
  fun h ↦ not_zero_ae_eq_one_volume_real (isEssInfFamily_zero_singletonSpikeFamily.ae_eq h)

/-- Positive `[Nontrivial]` witness for `IsEssSupFamily` on `ℝ`. -/
theorem exists_isEssSupFamily_real :
    ∃ g : ℝ → EReal, IsEssSupFamily (volume : Measure ℝ) singletonSpikeFamily g :=
  ⟨0, isEssSupFamily_zero_singletonSpikeFamily⟩

/-- Negative `[Nontrivial]` witness for `IsEssSupFamily` on `ℝ`. -/
theorem exists_not_isEssSupFamily_real :
    ∃ g : ℝ → EReal, ¬ IsEssSupFamily (volume : Measure ℝ) singletonSpikeFamily g :=
  ⟨fun _ ↦ 1, not_isEssSupFamily_one_singletonSpikeFamily⟩

/-- Positive `[Nontrivial]` witness for `IsEssInfFamily` on `ℝ`. -/
theorem exists_isEssInfFamily_real :
    ∃ g : ℝ → EReal, IsEssInfFamily (volume : Measure ℝ) singletonSpikeFamily g :=
  ⟨0, isEssInfFamily_zero_singletonSpikeFamily⟩

/-- Negative `[Nontrivial]` witness for `IsEssInfFamily` on `ℝ`. -/
theorem exists_not_isEssInfFamily_real :
    ∃ g : ℝ → EReal, ¬ IsEssInfFamily (volume : Measure ℝ) singletonSpikeFamily g :=
  ⟨fun _ ↦ 1, not_isEssInfFamily_one_singletonSpikeFamily⟩

end Witnesses

end PaperLib.MeasureTheory
