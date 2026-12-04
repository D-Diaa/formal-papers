/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.MeasureTheory.OuterMeasure.Regularity

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Symmetric Vitali Covering and Lebesgue Density for Outer Measures

This module develops the geometric measure theory Vitali covering theorem and Lebesgue density
theorem directly for outer measures `μ : MeasureTheory.OuterMeasure X` on a pseudometric space
`X`, following Leon Simon, *Lectures on Geometric Measure Theory*, Chapter 1, Section 3. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Building on `PaperLib.MeasureTheory.OuterMeasure.IsBorelRegular` from
`PaperLib.MeasureTheory.OuterMeasure.Regularity`, we introduce four outer-measure properties in
`namespace PaperLib.MeasureTheory.OuterMeasure`:
- `PaperLib.MeasureTheory.OuterMeasure.IsOpenSigmaFinite`: `X` is covered by countably many open
  sets of finite `μ`-measure;
- `PaperLib.MeasureTheory.OuterMeasure.IsClosedBallDoubling`: closed balls satisfy
  `μ (closedBall x r) ≤ ENNReal.ofReal C * μ (closedBall x (r / 2))` for all `x : X` and `r > 0`;
- `PaperLib.MeasureTheory.OuterMeasure.HasSymmetricVitali`: every fine family of positive-radius
  closed balls at a finite-measure subset `E ⊆ X` admits a countable pairwise disjoint subfamily
  covering `E` up to a `μ`-null set;
- `PaperLib.MeasureTheory.OuterMeasure.SatisfiesLebesgueDensity`: for every
  `μ`-Carathéodory-measurable set `A ⊆ X`, the closed-ball density ratio
  `μ (A ∩ closedBall x r) / μ (closedBall x r)` tends to `1` as `r → 0⁺` for `μ`-almost every
  `x ∈ A`.

On a separable pseudometric space, every Borel regular closed-ball doubling outer measure that is
finite on positive-radius closed balls (equivalently, open `σ`-finite) satisfies the symmetric
Vitali property (`HasSymmetricVitali.of_isBorelRegular_of_isClosedBallDoubling` and
`HasSymmetricVitali.of_isOpenSigmaFinite_of_isClosedBallDoubling`). On an arbitrary pseudometric
space (without separability), every Borel regular, open `σ`-finite outer measure with the symmetric
Vitali property has outer density `1` at `μ`-almost every point of every subset `A ⊆ X`
(`ae_tendsto_closedBall_density_one`) and satisfies the Lebesgue density theorem
(`SatisfiesLebesgueDensity.of_isBorelRegular_of_isOpenSigmaFinite_of_hasSymmetricVitali`), together
with density `0` on the complement of every Carathéodory-measurable set. Concrete Euclidean
examples on `ℝ` verify all properties for Lebesgue outer measure and show sharpness of both
closed-ball doubling and open `σ`-finiteness.

## Main definitions

* `IsOpenSigmaFinite`: open `σ`-finiteness predicate on `MeasureTheory.OuterMeasure X`.
* `IsClosedBallDoubling`: global closed-ball doubling predicate on `MeasureTheory.OuterMeasure X`.
* `HasSymmetricVitali`: symmetric Vitali covering property for closed balls.
* `SatisfiesLebesgueDensity`: outer-measure Lebesgue density property on Carathéodory-measurable
  sets.

## Main results

* `isBorelRegular_iff_of_borelSpace`: characterization of
  `PaperLib.MeasureTheory.OuterMeasure.IsBorelRegular` on `[MeasurableSpace X] [BorelSpace X]`.
* `IsOpenSigmaFinite.of_univ_lt_top`, `IsOpenSigmaFinite.of_closedBall_lt_top`,
  `isOpenSigmaFinite_zero`: sufficient criteria and zero simp rule for open `σ`-finiteness.
* `IsClosedBallDoubling.closedBall_two_pow_mul_le`,
  `IsClosedBallDoubling.closedBall_three_mul_le`,
  `IsClosedBallDoubling.closedBall_five_mul_le`,
  `IsClosedBallDoubling.closedBall_lt_top_of_isOpenSigmaFinite`,
  `IsClosedBallDoubling.isOpenSigmaFinite_iff_closedBall_lt_top`: multiscale `2 ^ k * r`,
  `3 * r`, and `5 * r` bounds and equivalence between open `σ`-finiteness and ball finiteness.
* `HasSymmetricVitali.of_isBorelRegular_of_isClosedBallDoubling`,
  `HasSymmetricVitali.of_isOpenSigmaFinite_of_isClosedBallDoubling`: derivation of the symmetric
  Vitali property from Borel regularity and closed-ball doubling on a separable pseudometric space.
* `ae_tendsto_closedBall_density_one`,
  `SatisfiesLebesgueDensity.of_isBorelRegular_of_isOpenSigmaFinite_of_hasSymmetricVitali`,
  `SatisfiesLebesgueDensity.of_isClosedBallDoubling`,
  `ae_tendsto_closedBall_density_compl_zero`,
  `ae_tendsto_closedBall_density_indicator`: outer density `1`, Lebesgue density on Carathéodory
  sets, and complement/indicator convergence.
* `SatisfiesLebesgueDensity.ae_toMeasure_restrict`,
  `SatisfiesLebesgueDensity.ae_restrict`: measure restriction bridges.
* `isOpenSigmaFinite_volume_real`, `isClosedBallDoubling_volume_real`,
  `hasSymmetricVitali_volume_real`, `satisfiesLebesgueDensity_volume_real`,
  `isOpenSigmaFinite_dirac_add_restrict_Ioi_real`,
  `not_isClosedBallDoubling_dirac_add_restrict_Ioi_real`,
  `hasSymmetricVitali_count_real`, `not_isOpenSigmaFinite_count_real`,
  `not_satisfiesLebesgueDensity_count_real`, `exists_not_isClosedBallDoubling_real`,
  `exists_hasSymmetricVitali_not_satisfiesLebesgueDensity_real`: positive Lebesgue-measure and
  sharpness counterexample results on `ℝ`.

## References

* Leon Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Vol. 3, Australian National University, 1984, Chapter 1, Section 3.
* Herbert Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.

## Tags

outer measure, Vitali covering theorem, Lebesgue density theorem, doubling measure, Borel regular
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory.OuterMeasure

section Predicates

/-- On a Borel space, an outer measure `μ` is Borel regular if and only if every measurable set is
`μ`-Carathéodory measurable and every subset `A ⊆ X` admits a measurable superset `B ⊇ A` of equal
outer measure. -/
theorem isBorelRegular_iff_of_borelSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : MeasureTheory.OuterMeasure X} :
    IsBorelRegular μ ↔
      (∀ s : Set X, MeasurableSet s → μ.IsCaratheodory s) ∧
        ∀ A : Set X, ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ μ B = μ A := by
  rw [isBorelRegular_iff, ← BorelSpace.measurable_eq (α := X)]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun s hs ↦ h₁ s hs, fun A ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun s hs ↦ h₁ s hs, fun A ↦ ?_⟩⟩
  · obtain ⟨B, hAB, hBm, hμB⟩ := h₂ A
    exact ⟨B, hBm, hAB, hμB⟩
  · obtain ⟨B, hBm, hAB, hμB⟩ := h₂ A
    exact ⟨B, hAB, hBm, hμB⟩

/-- An outer measure `μ` on a topological space `X` is *open `σ`-finite* if `X` can be covered by
countably many open sets of finite `μ`-measure. -/
@[expose]
def IsOpenSigmaFinite {X : Type*} [TopologicalSpace X]
    (μ : MeasureTheory.OuterMeasure X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, μ (U n) < ⊤) ∧ (⋃ n, U n) = Set.univ

/-- Definitional unfolding of `PaperLib.MeasureTheory.OuterMeasure.IsOpenSigmaFinite`. -/
theorem isOpenSigmaFinite_def {X : Type*} [TopologicalSpace X]
    (μ : MeasureTheory.OuterMeasure X) :
    IsOpenSigmaFinite μ =
      (∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, μ (U n) < ⊤) ∧ (⋃ n, U n) = Set.univ) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.OuterMeasure.IsOpenSigmaFinite`. -/
theorem isOpenSigmaFinite_iff {X : Type*} [TopologicalSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    IsOpenSigmaFinite μ ↔
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, μ (U n) < ⊤) ∧ (⋃ n, U n) = Set.univ :=
  Iff.rfl

/-- Any outer measure assigning finite measure to `Set.univ` is open `σ`-finite. -/
theorem IsOpenSigmaFinite.of_univ_lt_top {X : Type*} [TopologicalSpace X]
    {μ : MeasureTheory.OuterMeasure X} (h : μ Set.univ < ⊤) : IsOpenSigmaFinite μ :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ ↦ h, iUnion_const Set.univ⟩

/-- On a pseudometric space, any outer measure assigning finite measure to all positive-radius
closed balls is open `σ`-finite. -/
theorem IsOpenSigmaFinite.of_closedBall_lt_top {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X}
    (h : ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.closedBall x r) < ⊤) :
    IsOpenSigmaFinite μ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    refine ⟨fun n ↦ Metric.ball x₀ (n + 1 : ℝ), fun _ ↦ Metric.isOpen_ball, fun n ↦ ?_, ?_⟩
    · exact (μ.mono Metric.ball_subset_closedBall).trans_lt (h x₀ (n + 1 : ℝ) (by positivity))
    · ext y
      simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact ⟨n, hn.trans (by linarith)⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ ↦ by simp, Subsingleton.elim _ _⟩

/-- The zero outer measure is open `σ`-finite. -/
@[simp]
theorem isOpenSigmaFinite_zero {X : Type*} [TopologicalSpace X] :
    IsOpenSigmaFinite (0 : MeasureTheory.OuterMeasure X) :=
  IsOpenSigmaFinite.of_univ_lt_top (by simp)

/-- An outer measure `μ` on a pseudometric space `X` is *closed-ball doubling* if there exists a
constant `C > 0` such that `μ (closedBall x r) ≤ ENNReal.ofReal C * μ (closedBall x (r / 2))` for
all `x : X` and `r > 0`. -/
@[expose]
def IsClosedBallDoubling {X : Type*} [PseudoMetricSpace X]
    (μ : MeasureTheory.OuterMeasure X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r : ℝ), 0 < r →
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2))

/-- Definitional unfolding of `PaperLib.MeasureTheory.OuterMeasure.IsClosedBallDoubling`. -/
theorem isClosedBallDoubling_def {X : Type*} [PseudoMetricSpace X]
    (μ : MeasureTheory.OuterMeasure X) :
    IsClosedBallDoubling μ =
      (∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r : ℝ), 0 < r →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2))) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.OuterMeasure.IsClosedBallDoubling`. -/
theorem isClosedBallDoubling_iff {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    IsClosedBallDoubling μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r : ℝ), 0 < r →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2)) :=
  Iff.rfl

/-- The zero outer measure satisfies closed-ball doubling. -/
@[simp]
theorem isClosedBallDoubling_zero {X : Type*} [PseudoMetricSpace X] :
    IsClosedBallDoubling (0 : MeasureTheory.OuterMeasure X) :=
  ⟨1, zero_lt_one, fun _ _ _ ↦ by simp⟩

/-- An outer measure `μ` on a pseudometric space `X` has the *symmetric Vitali property* if for
every `E ⊆ X` with `μ E < ⊤` and every family `ℬ` of positive-radius closed balls containing
arbitrarily small closed balls centered at each `x ∈ E`, there exists a countable pairwise disjoint
subfamily `ℬ' ⊆ ℬ` covering `E` up to `μ`-measure zero. -/
@[expose]
def HasSymmetricVitali {X : Type*} [PseudoMetricSpace X]
    (μ : MeasureTheory.OuterMeasure X) : Prop :=
  ∀ (E : Set X), μ E < ⊤ → ∀ (ℬ : Set (Set X)),
    (∀ B ∈ ℬ, ∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.closedBall x r) →
    (∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ Metric.closedBall x r ∈ ℬ) →
    ∃ ℬ' : Set (Set X), ℬ' ⊆ ℬ ∧ ℬ'.Countable ∧ ℬ'.PairwiseDisjoint id ∧ μ (E \ ⋃₀ ℬ') = 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.OuterMeasure.HasSymmetricVitali`. -/
theorem hasSymmetricVitali_def {X : Type*} [PseudoMetricSpace X]
    (μ : MeasureTheory.OuterMeasure X) :
    HasSymmetricVitali μ =
      (∀ (E : Set X), μ E < ⊤ → ∀ (ℬ : Set (Set X)),
        (∀ B ∈ ℬ, ∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.closedBall x r) →
        (∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ Metric.closedBall x r ∈ ℬ) →
        ∃ ℬ' : Set (Set X),
          ℬ' ⊆ ℬ ∧ ℬ'.Countable ∧ ℬ'.PairwiseDisjoint id ∧ μ (E \ ⋃₀ ℬ') = 0) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.OuterMeasure.HasSymmetricVitali`. -/
theorem hasSymmetricVitali_iff {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    HasSymmetricVitali μ ↔
      ∀ (E : Set X), μ E < ⊤ → ∀ (ℬ : Set (Set X)),
        (∀ B ∈ ℬ, ∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.closedBall x r) →
        (∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ Metric.closedBall x r ∈ ℬ) →
        ∃ ℬ' : Set (Set X), ℬ' ⊆ ℬ ∧ ℬ'.Countable ∧ ℬ'.PairwiseDisjoint id ∧ μ (E \ ⋃₀ ℬ') = 0 :=
  Iff.rfl

/-- The zero outer measure satisfies the symmetric Vitali property. -/
@[simp]
theorem hasSymmetricVitali_zero {X : Type*} [PseudoMetricSpace X] :
    HasSymmetricVitali (0 : MeasureTheory.OuterMeasure X) :=
  fun _ _ _ _ _ ↦ ⟨∅, empty_subset _, countable_empty, pairwiseDisjoint_empty, by simp⟩

/-- Restricting the closed balls in `ℬ` to have centers in `E` yields an equivalent formulation of
`PaperLib.MeasureTheory.OuterMeasure.HasSymmetricVitali`. -/
theorem hasSymmetricVitali_iff_centers_mem {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    HasSymmetricVitali μ ↔
      ∀ (E : Set X), μ E < ⊤ → ∀ (ℬ : Set (Set X)),
        (∀ B ∈ ℬ, ∃ x ∈ E, ∃ r : ℝ, 0 < r ∧ B = Metric.closedBall x r) →
        (∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ Metric.closedBall x r ∈ ℬ) →
        ∃ ℬ' : Set (Set X), ℬ' ⊆ ℬ ∧ ℬ'.Countable ∧ ℬ'.PairwiseDisjoint id ∧ μ (E \ ⋃₀ ℬ') = 0 := by
  constructor
  · intro h E hE ℬ hℬ hfine
    exact h E hE ℬ (fun B hB ↦ let ⟨x, _, r, hr, hEq⟩ := hℬ B hB; ⟨x, r, hr, hEq⟩) hfine
  · intro h E hE ℬ _ hfine
    let ℬ₀ : Set (Set X) := {B ∈ ℬ | ∃ x ∈ E, ∃ r : ℝ, 0 < r ∧ B = Metric.closedBall x r}
    obtain ⟨ℬ', hℬ'sub, hcnt, hdisj, hnull⟩ := h E hE ℬ₀
      (fun B hB ↦ hB.2)
      (fun x hx ε hε ↦ by
        obtain ⟨r, hr₀, hrε, hrB⟩ := hfine x hx ε hε
        exact ⟨r, hr₀, hrε, hrB, x, hx, r, hr₀, rfl⟩)
    exact ⟨ℬ', hℬ'sub.trans (fun _ hB ↦ hB.1), hcnt, hdisj, hnull⟩

/-- Characterization of `PaperLib.MeasureTheory.OuterMeasure.HasSymmetricVitali` via nonemptiness
and zero infimum of `{r : ℝ | 0 < r ∧ Metric.closedBall x r ∈ ℬ}` for every `x ∈ E`. -/
theorem hasSymmetricVitali_iff_sInf {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    HasSymmetricVitali μ ↔
      ∀ (E : Set X), μ E < ⊤ → ∀ (ℬ : Set (Set X)),
        (∀ B ∈ ℬ, ∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.closedBall x r) →
        (∀ x ∈ E, {r : ℝ | 0 < r ∧ Metric.closedBall x r ∈ ℬ}.Nonempty ∧
          sInf {r : ℝ | 0 < r ∧ Metric.closedBall x r ∈ ℬ} = 0) →
        ∃ ℬ' : Set (Set X), ℬ' ⊆ ℬ ∧ ℬ'.Countable ∧ ℬ'.PairwiseDisjoint id ∧ μ (E \ ⋃₀ ℬ') = 0 := by
  refine forall_congr' fun E ↦ imp_congr_right fun _ ↦ forall_congr' fun ℬ ↦
    imp_congr_right fun _ ↦ imp_congr_left (forall₂_congr fun x _ ↦ ?_)
  set S : Set ℝ := {r : ℝ | 0 < r ∧ Metric.closedBall x r ∈ ℬ}
  have hbdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  constructor
  · intro hfine
    obtain ⟨r₁, hr₁, -, hr₁B⟩ := hfine 1 zero_lt_one
    refine ⟨⟨r₁, hr₁, hr₁B⟩, le_antisymm ?_ (le_csInf ⟨r₁, hr₁, hr₁B⟩ fun _ hr ↦ hr.1.le)⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨r, hr₀, hrε, hrB⟩ := hfine ε hε
    rw [zero_add]
    exact (csInf_le hbdd ⟨hr₀, hrB⟩).trans_lt hrε
  · rintro ⟨hne, hinf⟩ ε hε
    have hlt : sInf S < ε := by rwa [hinf]
    obtain ⟨r, ⟨hr₀, hrB⟩, hrε⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨r, hr₀, hrε, hrB⟩

/-- An outer measure `μ` on a pseudometric space `X` *satisfies the Lebesgue density theorem* if
for every `μ`-Carathéodory-measurable set `A ⊆ X`, at `μ`-almost every `x ∈ A`,
`μ (A ∩ closedBall x r) / μ (closedBall x r) → 1` as `r → 0⁺`. -/
@[expose]
def SatisfiesLebesgueDensity {X : Type*} [PseudoMetricSpace X]
    (μ : MeasureTheory.OuterMeasure X) : Prop :=
  ∀ A : Set X, μ.IsCaratheodory A →
    ∀ᵐ x ∂(MeasureTheory.OuterMeasure.restrict A μ),
      Filter.Tendsto
        (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.OuterMeasure.SatisfiesLebesgueDensity`. -/
theorem satisfiesLebesgueDensity_def {X : Type*} [PseudoMetricSpace X]
    (μ : MeasureTheory.OuterMeasure X) :
    SatisfiesLebesgueDensity μ =
      (∀ A : Set X, μ.IsCaratheodory A →
        ∀ᵐ x ∂(MeasureTheory.OuterMeasure.restrict A μ),
          Filter.Tendsto
            (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.OuterMeasure.SatisfiesLebesgueDensity`. -/
theorem satisfiesLebesgueDensity_iff {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    SatisfiesLebesgueDensity μ ↔
      ∀ A : Set X, μ.IsCaratheodory A →
        ∀ᵐ x ∂(MeasureTheory.OuterMeasure.restrict A μ),
          Filter.Tendsto
            (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  Iff.rfl

/-- The zero outer measure satisfies the Lebesgue density theorem vacuously. -/
@[simp]
theorem satisfiesLebesgueDensity_zero {X : Type*} [PseudoMetricSpace X] :
    SatisfiesLebesgueDensity (0 : MeasureTheory.OuterMeasure X) := by
  intro A _
  rw [MeasureTheory.ae_iff]
  simp

/-- Uncurried almost-everywhere implication form of
`PaperLib.MeasureTheory.OuterMeasure.SatisfiesLebesgueDensity`. -/
theorem satisfiesLebesgueDensity_iff_ae_imp {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    SatisfiesLebesgueDensity μ ↔
      ∀ A : Set X, μ.IsCaratheodory A →
        ∀ᵐ x ∂μ, x ∈ A →
          Filter.Tendsto
            (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ ?_
  rw [MeasureTheory.ae_iff, MeasureTheory.ae_iff, MeasureTheory.OuterMeasure.restrict_apply]
  have hEq :
      {x : X | ¬Filter.Tendsto
          (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)} ∩ A =
        {x : X | ¬(x ∈ A → Filter.Tendsto
          (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))} := by
    ext x
    simp [not_imp, and_comm]
  rw [hEq]

/-- Explicit null-exceptional-set form of
`PaperLib.MeasureTheory.OuterMeasure.SatisfiesLebesgueDensity`. -/
theorem satisfiesLebesgueDensity_iff_null {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} :
    SatisfiesLebesgueDensity μ ↔
      ∀ A : Set X, μ.IsCaratheodory A →
        μ {x ∈ A | ¬Filter.Tendsto
            (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)} = 0 := by
  rw [satisfiesLebesgueDensity_iff_ae_imp]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ ?_
  rw [MeasureTheory.ae_iff]
  have hEq :
      {x : X | ¬(x ∈ A → Filter.Tendsto
          (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))} =
        {x ∈ A | ¬Filter.Tendsto
          (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)} := by
    ext x
    simp [not_imp]
  rw [hEq]

/-- On a Borel space, for a Borel regular outer measure `μ` satisfying `SatisfiesLebesgueDensity`,
the closed-ball density limit holds almost everywhere with respect to `(μ.toMeasure hm).restrict A`
for every Borel-measurable set `A`. -/
theorem SatisfiesLebesgueDensity.ae_toMeasure_restrict {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : MeasureTheory.OuterMeasure X}
    [hreg : IsBorelRegular μ] (hldt : SatisfiesLebesgueDensity μ)
    (hm : ‹MeasurableSpace X› ≤ μ.caratheodory) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂((μ.toMeasure hm).restrict A),
      Filter.Tendsto
        (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hto : (μ.toMeasure hm).toOuterMeasure = μ := by
    rw [MeasureTheory.toMeasure_toOuterMeasure, BorelSpace.measurable_eq (α := X)]
    exact (isBorelRegular_iff_trim_eq.mp hreg).2
  have hrest : ((μ.toMeasure hm).restrict A).toOuterMeasure =
      MeasureTheory.OuterMeasure.restrict A μ := by
    rw [Measure.restrict_toOuterMeasure_eq_toOuterMeasure_restrict hA, hto]
  have hae := hldt A (hm A hA)
  rw [MeasureTheory.ae_iff, ← hrest] at hae
  rw [MeasureTheory.ae_iff]
  exact hae

/-- If the outer measure induced by a measure `ν` on a measurable pseudometric space satisfies
`SatisfiesLebesgueDensity`, then for every measurable set `A`, the closed-ball density ratio for
`ν` converges to `1` at `(ν.restrict A)`-almost every `x`. -/
theorem SatisfiesLebesgueDensity.ae_restrict {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X}
    (hldt : SatisfiesLebesgueDensity ν.toOuterMeasure) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂(ν.restrict A),
      Filter.Tendsto
        (fun r : ℝ ↦ ν (A ∩ Metric.closedBall x r) / ν (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hae := hldt A (MeasureTheory.le_toOuterMeasure_caratheodory ν A hA)
  rw [MeasureTheory.ae_iff, MeasureTheory.OuterMeasure.restrict_apply] at hae
  rw [MeasureTheory.ae_iff]
  simpa only [Measure.restrict_apply' hA, Measure.coe_toOuterMeasure] using hae

end Predicates

section DoublingProperties

/-- Dyadic multiscale bound for a closed-ball doubling outer measure:
`μ (closedBall x (2 ^ k * r)) ≤ ENNReal.ofReal (C ^ k) * μ (closedBall x r)`. -/
theorem IsClosedBallDoubling.closedBall_two_pow_mul_le {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hdoub : IsClosedBallDoubling μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : X) (r : ℝ), 0 < r →
      μ (Metric.closedBall x (2 ^ k * r)) ≤ ENNReal.ofReal (C ^ k) * μ (Metric.closedBall x r) := by
  obtain ⟨C, hC, h⟩ := hdoub
  refine ⟨C, hC, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro x r _
    simp
  | succ k ih =>
    intro x r hr
    have hrk : 0 < (2 : ℝ) ^ (k + 1) * r := by positivity
    have hhalf : ((2 : ℝ) ^ (k + 1) * r) / 2 = (2 : ℝ) ^ k * r := by ring
    calc
      μ (Metric.closedBall x ((2 : ℝ) ^ (k + 1) * r))
          ≤ ENNReal.ofReal C * μ (Metric.closedBall x (((2 : ℝ) ^ (k + 1) * r) / 2)) :=
        h x _ hrk
      _ = ENNReal.ofReal C * μ (Metric.closedBall x ((2 : ℝ) ^ k * r)) := by rw [hhalf]
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ k) * μ (Metric.closedBall x r)) := by
        gcongr
        exact ih x r hr
      _ = ENNReal.ofReal (C ^ (k + 1)) * μ (Metric.closedBall x r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, pow_succ']

/-- `3r` closed-ball bound `μ (closedBall x (3 * r)) ≤ ENNReal.ofReal (C ^ 2) * μ (closedBall x r)`
for a closed-ball doubling outer measure. -/
theorem IsClosedBallDoubling.closedBall_three_mul_le {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hdoub : IsClosedBallDoubling μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r : ℝ), 0 < r →
      μ (Metric.closedBall x (3 * r)) ≤ ENNReal.ofReal (C ^ 2) * μ (Metric.closedBall x r) := by
  obtain ⟨C, hC, hpow⟩ := hdoub.closedBall_two_pow_mul_le
  refine ⟨C, hC, fun x r hr ↦ ?_⟩
  have hsub : Metric.closedBall x (3 * r) ⊆ Metric.closedBall x ((2 : ℝ) ^ 2 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  exact (μ.mono hsub).trans (hpow 2 x r hr)

/-- `5r` closed-ball bound `μ (closedBall x (5 * r)) ≤ ENNReal.ofReal (C ^ 3) * μ (closedBall x r)`
for a closed-ball doubling outer measure. -/
theorem IsClosedBallDoubling.closedBall_five_mul_le {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hdoub : IsClosedBallDoubling μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r : ℝ), 0 < r →
      μ (Metric.closedBall x (5 * r)) ≤ ENNReal.ofReal (C ^ 3) * μ (Metric.closedBall x r) := by
  obtain ⟨C, hC, hpow⟩ := hdoub.closedBall_two_pow_mul_le
  refine ⟨C, hC, fun x r hr ↦ ?_⟩
  have hsub : Metric.closedBall x (5 * r) ⊆ Metric.closedBall x ((2 : ℝ) ^ 3 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  exact (μ.mono hsub).trans (hpow 3 x r hr)

/-- Every closed ball has finite outer measure under a closed-ball doubling, open `σ`-finite outer
measure. -/
theorem IsClosedBallDoubling.closedBall_lt_top_of_isOpenSigmaFinite {X : Type*}
    [PseudoMetricSpace X] {μ : MeasureTheory.OuterMeasure X} (hdoub : IsClosedBallDoubling μ)
    (hσ : IsOpenSigmaFinite μ) (x : X) (r : ℝ) :
    μ (Metric.closedBall x r) < ⊤ := by
  obtain ⟨C, _hC, hpow⟩ := hdoub.closedBall_two_pow_mul_le
  obtain ⟨U, hUo, hUfin, hUcov⟩ := hσ
  have hx : x ∈ ⋃ n, U n := hUcov.symm ▸ mem_univ x
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo n) x hxn
  set r₀ : ℝ := δ / 2
  have hr₀ : 0 < r₀ := half_pos hδ
  have hcb₀ : Metric.closedBall x r₀ ⊆ U n :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hfin₀ : μ (Metric.closedBall x r₀) < ⊤ := (μ.mono hcb₀).trans_lt (hUfin n)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, max r 1 ≤ (2 : ℝ) ^ k * r₀ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max r 1 / r₀)
    refine ⟨k, ?_⟩
    have h1 : max r 1 / r₀ ≤ (k : ℝ) := hk.le
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := mod_cast Nat.lt_two_pow_self.le
    exact (div_le_iff₀ hr₀).mp (h1.trans h2)
  have hsub : Metric.closedBall x r ⊆ Metric.closedBall x ((2 : ℝ) ^ k * r₀) :=
    Metric.closedBall_subset_closedBall ((le_max_left r 1).trans hk)
  calc
    μ (Metric.closedBall x r)
        ≤ μ (Metric.closedBall x ((2 : ℝ) ^ k * r₀)) := μ.mono hsub
    _ ≤ ENNReal.ofReal (C ^ k) * μ (Metric.closedBall x r₀) := hpow k x r₀ hr₀
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₀

/-- Under closed-ball doubling, open `σ`-finiteness is equivalent to finiteness on all
positive-radius closed balls. -/
theorem IsClosedBallDoubling.isOpenSigmaFinite_iff_closedBall_lt_top {X : Type*}
    [PseudoMetricSpace X] {μ : MeasureTheory.OuterMeasure X} (hdoub : IsClosedBallDoubling μ) :
    IsOpenSigmaFinite μ ↔ ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.closedBall x r) < ⊤ :=
  ⟨fun hσ x r _ ↦ hdoub.closedBall_lt_top_of_isOpenSigmaFinite hσ x r,
    IsOpenSigmaFinite.of_closedBall_lt_top⟩

end DoublingProperties

section SymmetricVitali

private theorem hasSymmetricVitali_of_locallyFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsLocallyFiniteMeasure ν] (hdoub : IsClosedBallDoubling ν.toOuterMeasure) :
    HasSymmetricVitali ν.toOuterMeasure := by
  obtain ⟨C₀, _hC₀, hthree⟩ := hdoub.closedBall_three_mul_le
  set K : ℝ≥0 := Real.toNNReal (C₀ ^ 2)
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal (C₀ ^ 2) := by
    simp [K, ENNReal.ofReal]
  intro E _ ℬ _ hfine
  let t : Set (X × ℝ) := {p | 0 < p.2 ∧ Metric.closedBall p.1 p.2 ∈ ℬ}
  obtain ⟨u, hut, hu_cnt, hu_disj, hu_null⟩ :=
    Vitali.exists_disjoint_covering_ae ν E t K Prod.snd Prod.fst
      (fun p ↦ Metric.closedBall p.1 p.2)
      (fun _ _ ↦ Subset.rfl)
      (fun p hp ↦ by
        rw [hK]
        exact hthree p.1 p.2 hp.1)
      (fun p hp ↦ (Metric.nonempty_ball.mpr hp.1).mono Metric.ball_subset_interior_closedBall)
      (fun _ _ ↦ Metric.isClosed_closedBall)
      (fun x hx ε hε ↦ by
        obtain ⟨r, hr₀, hrε, hrB⟩ := hfine x hx ε hε
        exact ⟨(x, r), ⟨hr₀, hrB⟩, hrε.le, rfl⟩)
  refine ⟨(fun p : X × ℝ ↦ Metric.closedBall p.1 p.2) '' u, ?_, hu_cnt.image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hut hp).2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact hu_disj hp hq (ne_of_apply_ne (fun z : X × ℝ ↦ Metric.closedBall z.1 z.2) hne)
  · rw [sUnion_image]
    exact hu_null

private theorem hasSymmetricVitali_toOuterMeasure_of_closedBall_lt_top {X : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    {μ : MeasureTheory.OuterMeasure X} (hν : ν.toOuterMeasure = μ)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.closedBall x r) < ⊤)
    (hdoub : IsClosedBallDoubling μ) :
    HasSymmetricVitali μ := by
  subst hν
  have hloc : IsLocallyFiniteMeasure ν :=
    ⟨fun x ↦ ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
      hfin x 1 zero_lt_one⟩⟩
  exact @hasSymmetricVitali_of_locallyFiniteMeasure X _ _ _ _ ν hloc hdoub

/-- On a separable pseudometric space, every Borel regular closed-ball doubling outer measure that
is finite on positive-radius closed balls satisfies the symmetric Vitali property. -/
theorem HasSymmetricVitali.of_isBorelRegular_of_isClosedBallDoubling {X : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] {μ : MeasureTheory.OuterMeasure X}
    (hreg : IsBorelRegular μ)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.closedBall x r) < ⊤)
    (hdoub : IsClosedBallDoubling μ) :
    HasSymmetricVitali μ := by
  obtain ⟨ν, hν⟩ := isBorelRegular_iff_exists_measure.mp hreg
  exact @hasSymmetricVitali_toOuterMeasure_of_closedBall_lt_top X _ _ (borel X)
    (@BorelSpace.mk X _ (borel X) rfl) ν μ hν hfin hdoub

/-- On a separable pseudometric space, every Borel regular, open `σ`-finite, closed-ball doubling
outer measure satisfies the symmetric Vitali property. -/
theorem HasSymmetricVitali.of_isOpenSigmaFinite_of_isClosedBallDoubling
    {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] {μ : MeasureTheory.OuterMeasure X}
    (hreg : IsBorelRegular μ) (hσ : IsOpenSigmaFinite μ) (hdoub : IsClosedBallDoubling μ) :
    HasSymmetricVitali μ :=
  HasSymmetricVitali.of_isBorelRegular_of_isClosedBallDoubling hreg
    (fun x r _ ↦ hdoub.closedBall_lt_top_of_isOpenSigmaFinite hσ x r) hdoub

end SymmetricVitali

section LebesgueDensity

private lemma exists_isOpen_superset_lt_of_borel {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) {μ : MeasureTheory.OuterMeasure X}
    (hν : ν.toOuterMeasure = μ) (hσ : IsOpenSigmaFinite μ) {S : Set X} {t : ℝ≥0∞}
    (ht : μ S < t) :
    ∃ V : Set X, S ⊆ V ∧ IsOpen V ∧ μ V < t := by
  subst hν
  obtain ⟨U, hUo, hUfin, hUcov⟩ := hσ
  let span : ν.FiniteSpanningSetsIn {W : Set X | IsOpen W ∧ Measure.OuterRegular (ν.restrict W)} :=
    { set := U
      set_mem := fun n ↦ by
        have hfin : IsFiniteMeasure (ν.restrict (U n)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hUfin n⟩
        exact ⟨hUo n, inferInstance⟩
      finite := hUfin
      spanning := hUcov }
  have hout : Measure.OuterRegular ν := span.outerRegular
  exact S.exists_isOpen_lt_of_lt t ht

private lemma measure_sUnion_closedBall_le_of_borel {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) {μ : MeasureTheory.OuterMeasure X}
    (hν : ν.toOuterMeasure = μ) {ℬ' : Set (Set X)} {V : Set X}
    (hcnt : ℬ'.Countable) (hdisj : ℬ'.PairwiseDisjoint id)
    (hcl : ∀ B ∈ ℬ', IsClosed B) (hsub : ∀ B ∈ ℬ', B ⊆ V) :
    ∑' B : ℬ', μ B ≤ μ V := by
  subst hν
  have hmeas : ∀ B ∈ ℬ', MeasurableSet B := fun B hB ↦ (hcl B hB).measurableSet
  calc
    ∑' B : ℬ', ν.toOuterMeasure B
        = ∑' B : ℬ', ν B := rfl
    _ = ν (⋃ B ∈ ℬ', B) := (MeasureTheory.measure_biUnion hcnt hdisj hmeas).symm
    _ ≤ ν V := measure_mono (iUnion₂_subset hsub)

private lemma exists_isOpen_superset_lt {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hreg : IsBorelRegular μ) (hσ : IsOpenSigmaFinite μ)
    {S : Set X} {t : ℝ≥0∞} (ht : μ S < t) :
    ∃ V : Set X, S ⊆ V ∧ IsOpen V ∧ μ V < t := by
  obtain ⟨ν, hν⟩ := isBorelRegular_iff_exists_measure.mp hreg
  exact @exists_isOpen_superset_lt_of_borel X _ (borel X) (@BorelSpace.mk X _ (borel X) rfl)
    ν μ hν hσ S t ht

private lemma tsum_closedBall_le_of_isBorelRegular {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hreg : IsBorelRegular μ) {ℬ' : Set (Set X)} {V : Set X}
    (hcnt : ℬ'.Countable) (hdisj : ℬ'.PairwiseDisjoint id)
    (hcl : ∀ B ∈ ℬ', IsClosed B) (hsub : ∀ B ∈ ℬ', B ⊆ V) :
    ∑' B : ℬ', μ B ≤ μ V := by
  obtain ⟨ν, hν⟩ := isBorelRegular_iff_exists_measure.mp hreg
  exact @measure_sUnion_closedBall_le_of_borel X _ (borel X) (@BorelSpace.mk X _ (borel X) rfl)
    ν μ hν ℬ' V hcnt hdisj hcl hsub

private lemma measure_low_density_eq_zero {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hreg : IsBorelRegular μ) (hσ : IsOpenSigmaFinite μ)
    (hvit : HasSymmetricVitali μ) (A U : Set X) (hUo : IsOpen U) (hUfin : μ U < ⊤)
    {α : ℝ≥0∞} (hα₀ : 0 < α) (hα₁ : α < 1) :
    μ {x ∈ A ∩ U | ∃ᶠ r : ℝ in 𝓝[>] 0,
        μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) ≤ α} = 0 := by
  set E : Set X := {x ∈ A ∩ U | ∃ᶠ r : ℝ in 𝓝[>] 0,
    μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) ≤ α}
  have hE_sub_A : E ⊆ A := fun _ hx ↦ hx.1.1
  have hE_sub_U : E ⊆ U := fun _ hx ↦ hx.1.2
  have hE_fin : μ E < ⊤ := (μ.mono hE_sub_U).trans_lt hUfin
  -- Step 1: Bound `μ E ≤ α * μ V` for every open superset `V ⊇ E` using symmetric Vitali.
  have hle_open : ∀ V : Set X, E ⊆ V → IsOpen V → μ E ≤ α * μ V := by
    intro V hEV hVo
    set W : Set X := V ∩ U
    have hWo : IsOpen W := hVo.inter hUo
    have hEW : E ⊆ W := subset_inter hEV hE_sub_U
    have hWfin : μ W < ⊤ := (μ.mono inter_subset_right).trans_lt hUfin
    let ℬ : Set (Set X) :=
      {B | ∃ x ∈ E, ∃ r : ℝ, 0 < r ∧ B = Metric.closedBall x r ∧ B ⊆ W ∧ μ (A ∩ B) ≤ α * μ B}
    have hℬ_balls : ∀ B ∈ ℬ, ∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.closedBall x r := by
      rintro B ⟨x, _, r, hr, hEq, -, -⟩
      exact ⟨x, r, hr, hEq⟩
    have hℬ_fine :
        ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ Metric.closedBall x r ∈ ℬ := by
      intro x hx ε hε
      obtain ⟨δ, hδ, hballW⟩ := Metric.isOpen_iff.mp hWo x (hEW hx)
      have hε₁ : 0 < min ε δ := lt_min hε hδ
      obtain ⟨r, hle_α, hr₀, hr_min⟩ :=
        (hx.2.and_eventually (Ioo_mem_nhdsGT hε₁)).exists
      have hrW : Metric.closedBall x r ⊆ W :=
        (Metric.closedBall_subset_ball (hr_min.trans_le (min_le_right ε δ))).trans hballW
      have hr_fin : μ (Metric.closedBall x r) ≠ ⊤ :=
        ((μ.mono hrW).trans_lt hWfin).ne
      have hr_mul : μ (A ∩ Metric.closedBall x r) ≤ α * μ (Metric.closedBall x r) := by
        by_cases hb0 : μ (Metric.closedBall x r) = 0
        · have ha0 : μ (A ∩ Metric.closedBall x r) = 0 :=
            nonpos_iff_eq_zero.mp ((μ.mono inter_subset_right).trans_eq hb0)
          simp [ha0]
        · exact (ENNReal.div_le_iff hb0 hr_fin).mp hle_α
      exact ⟨r, hr₀, hr_min.trans_le (min_le_left ε δ), x, hx, r, hr₀, rfl, hrW, hr_mul⟩
    obtain ⟨ℬ', hℬ'sub, hcnt, hdisj, hnull⟩ := hvit E hE_fin ℬ hℬ_balls hℬ_fine
    have _ : Countable ℬ' := hcnt.to_subtype
    have hcov : E ⊆ (E \ ⋃₀ ℬ') ∪ ⋃ B : ℬ', (A ∩ B.1) := by
      intro z hz
      by_cases hzB : z ∈ ⋃₀ ℬ'
      · obtain ⟨B, hB', hz_in⟩ := mem_sUnion.mp hzB
        exact Or.inr (mem_iUnion.mpr ⟨⟨B, hB'⟩, hE_sub_A hz, hz_in⟩)
      · exact Or.inl ⟨hz, hzB⟩
    have hcl : ∀ B ∈ ℬ', IsClosed B := by
      intro B hB
      obtain ⟨x, _, r, _, rfl, -, -⟩ := hℬ'sub hB
      exact Metric.isClosed_closedBall
    have hsubV : ∀ B ∈ ℬ', B ⊆ V := by
      intro B hB
      obtain ⟨_, _, _, _, _, hBW, -⟩ := hℬ'sub hB
      exact hBW.trans inter_subset_left
    calc
      μ E ≤ μ ((E \ ⋃₀ ℬ') ∪ ⋃ B : ℬ', (A ∩ B.1)) := μ.mono hcov
      _ ≤ μ (E \ ⋃₀ ℬ') + μ (⋃ B : ℬ', (A ∩ B.1)) := measure_union_le _ _
      _ = μ (⋃ B : ℬ', (A ∩ B.1)) := by rw [hnull, zero_add]
      _ ≤ ∑' B : ℬ', μ (A ∩ B.1) := measure_iUnion_le _
      _ ≤ ∑' B : ℬ', α * μ B.1 := by
        refine tsum_le_tsum fun B ↦ ?_
        obtain ⟨_, _, _, _, _, _, hAB⟩ := hℬ'sub B.2
        exact hAB
      _ = α * ∑' B : ℬ', μ B.1 := ENNReal.tsum_mul_left
      _ ≤ α * μ V := by
        gcongr
        exact tsum_closedBall_le_of_isBorelRegular hreg hcnt hdisj hcl hsubV
  -- Step 2: Deduce `μ E = 0` by outer regularity on open supersets `V ⊇ E` since `α < 1`.
  by_contra hE_ne
  have hα_ne_top : α ≠ ⊤ := (hα₁.trans_le le_top).ne
  have hmul_lt : α * μ E < μ E := by
    have hα_real : α.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hα_ne_top ENNReal.one_ne_top).mpr hα₁
      simpa using this
    have hE_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hE_ne hE_fin.ne
    refine (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hα_ne_top hE_fin.ne) hE_fin.ne).mp ?_
    rw [ENNReal.toReal_mul]
    nlinarith
  have hlt_div : μ E < μ E / α := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hα₀.ne') (Or.inl hα_ne_top), mul_comm]
    exact hmul_lt
  obtain ⟨V, hEV, hVo, hVt⟩ := exists_isOpen_superset_lt hreg hσ hlt_div
  have hmulV : α * μ V < μ E := by
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hα₀.ne') (Or.inl hα_ne_top)).mp hVt
  exact (hle_open V hEV hVo).not_gt hmulV

/-- Outer-density `1` theorem for outer measures: if `μ` is Borel regular, open `σ`-finite, and
satisfies `HasSymmetricVitali`, then for *every* (not necessarily measurable) subset `A ⊆ X`,
`μ (A ∩ closedBall x r) / μ (closedBall x r) → 1` as `r → 0⁺` for `μ`-almost every `x ∈ A`. -/
theorem ae_tendsto_closedBall_density_one {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hreg : IsBorelRegular μ) (hσ : IsOpenSigmaFinite μ)
    (hvit : HasSymmetricVitali μ) (A : Set X) :
    ∀ᵐ x ∂(MeasureTheory.OuterMeasure.restrict A μ),
      Filter.Tendsto
        (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  -- Step 1: Form the countable union `⋃ m k, E m k` of low-density exceptional sets.
  obtain ⟨U, hUo, hUfin, hUcov⟩ := hσ
  let α : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))
  have hα₀ : ∀ k : ℕ, 0 < α k := fun k ↦ by
    refine ENNReal.ofReal_pos.mpr ?_
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hdiv : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hk
    linarith
  have hα₁ : ∀ k : ℕ, α k < 1 := fun k ↦ by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  let E : ℕ → ℕ → Set X := fun m k ↦
    {x ∈ A ∩ U m | ∃ᶠ r : ℝ in 𝓝[>] 0,
      μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) ≤ α k}
  have hE_null : ∀ (m k : ℕ), μ (E m k) = 0 := fun m k ↦
    measure_low_density_eq_zero hreg ⟨U, hUo, hUfin, hUcov⟩ hvit A (U m) (hUo m) (hUfin m)
      (hα₀ k) (hα₁ k)
  have hUnion_null : μ (⋃ m : ℕ, ⋃ k : ℕ, E m k) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      μ (⋃ m : ℕ, ⋃ k : ℕ, E m k) ≤ ∑' m : ℕ, μ (⋃ k : ℕ, E m k) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ∑' k : ℕ, μ (E m k) := tsum_le_tsum fun _ ↦ measure_iUnion_le _
      _ = 0 := by simp [hE_null]
  -- Step 2: Show every point of `A` outside `⋃ m k, E m k` has closed-ball density limit `1`.
  rw [MeasureTheory.ae_iff, MeasureTheory.OuterMeasure.restrict_apply]
  refine nonpos_iff_eq_zero.mp ((μ.mono ?_).trans_eq hUnion_null)
  rintro x ⟨hx_not, hxA⟩
  have hxU : x ∈ ⋃ m : ℕ, U m := hUcov.symm ▸ mem_univ x
  obtain ⟨m, hxm⟩ := mem_iUnion.mp hxU
  by_contra hx_not_in
  apply hx_not
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_ne_top : a ≠ ⊤ := (ha.trans_le le_top).ne
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have ha_real : a.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal ha_ne_top ENNReal.one_ne_top).mpr ha
      simpa using this
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - a.toReal))
    have hsub_pos : 0 < 1 - a.toReal := sub_pos.mpr ha_real
    have hk2 : 1 / (1 - a.toReal) < (k : ℝ) + 2 := hk.trans (by linarith)
    have hdiv_lt : 1 / ((k : ℝ) + 2) < 1 - a.toReal :=
      (div_lt_comm₀ (by positivity) hsub_pos).mpr hk2
    have ha_lt_α : a < α k := by
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hnot_E : x ∉ E m k := fun hmem ↦
      hx_not_in (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, hmem⟩⟩)
    have hnot_freq : ¬∃ᶠ r : ℝ in 𝓝[>] 0,
        μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) ≤ α k :=
      fun hfreq ↦ hnot_E ⟨⟨hxA, hxm⟩, hfreq⟩
    rw [Filter.not_frequently] at hnot_freq
    filter_upwards [hnot_freq] with r hr
    exact ha_lt_α.trans (lt_of_not_ge hr)
  · refine Filter.Eventually.of_forall fun r ↦ ?_
    have hle1 : μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) ≤ 1 :=
      (ENNReal.div_le_div_right (μ.mono inter_subset_right) _).trans ENNReal.div_self_le_one
    exact hle1.trans_lt hb

/-- **Lebesgue density theorem for outer measures**: if `μ` is a Borel regular, open `σ`-finite
outer measure on a pseudometric space `X` satisfying the symmetric Vitali property, then `μ`
satisfies the Lebesgue density theorem. -/
theorem SatisfiesLebesgueDensity.of_isBorelRegular_of_isOpenSigmaFinite_of_hasSymmetricVitali
    {X : Type*} [PseudoMetricSpace X] {μ : MeasureTheory.OuterMeasure X}
    (hreg : IsBorelRegular μ) (hσ : IsOpenSigmaFinite μ) (hvit : HasSymmetricVitali μ) :
    SatisfiesLebesgueDensity μ :=
  fun A _ ↦ ae_tendsto_closedBall_density_one hreg hσ hvit A

/-- On a separable pseudometric space, every Borel regular, open `σ`-finite, closed-ball doubling
outer measure satisfies the Lebesgue density theorem. -/
theorem SatisfiesLebesgueDensity.of_isClosedBallDoubling
    {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] {μ : MeasureTheory.OuterMeasure X}
    (hreg : IsBorelRegular μ) (hσ : IsOpenSigmaFinite μ) (hdoub : IsClosedBallDoubling μ) :
    SatisfiesLebesgueDensity μ :=
  SatisfiesLebesgueDensity.of_isBorelRegular_of_isOpenSigmaFinite_of_hasSymmetricVitali hreg hσ
    (HasSymmetricVitali.of_isOpenSigmaFinite_of_isClosedBallDoubling hreg hσ hdoub)

/-- Complement density `0` theorem: if `μ` is open `σ`-finite and satisfies
`SatisfiesLebesgueDensity`, then for every `μ`-Carathéodory-measurable set `A ⊆ X`, at `μ`-almost
every `x ∈ Aᶜ`, `μ (A ∩ closedBall x r) / μ (closedBall x r) → 0` as `r → 0⁺`. -/
theorem ae_tendsto_closedBall_density_compl_zero {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hσ : IsOpenSigmaFinite μ)
    (hldt : SatisfiesLebesgueDensity μ) {A : Set X} (hA : μ.IsCaratheodory A) :
    ∀ᵐ x ∂(MeasureTheory.OuterMeasure.restrict Aᶜ μ),
      Filter.Tendsto
        (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- Step 1: Apply `SatisfiesLebesgueDensity` to `Aᶜ` and localize small balls inside `U m`.
  obtain ⟨U, hUo, hUfin, hUcov⟩ := hσ
  filter_upwards [hldt Aᶜ (μ.isCaratheodory_compl hA)] with x hx
  have hxU : x ∈ ⋃ m : ℕ, U m := hUcov.symm ▸ mem_univ x
  obtain ⟨m, hxm⟩ := mem_iUnion.mp hxU
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp (hUo m) x hxm
  have hfin_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.closedBall x r) < ⊤ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact (μ.mono ((Metric.closedBall_subset_ball hr.2).trans hballU)).trans_lt (hUfin m)
  have hpos_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.closedBall x r) := by
    have hgt : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (0 : ℝ≥0∞) < μ (Aᶜ ∩ Metric.closedBall x r) / μ (Metric.closedBall x r) :=
      (tendsto_order.mp hx).1 0 zero_lt_one
    filter_upwards [hgt] with r hr
    by_contra hnot
    have h0 : μ (Metric.closedBall x r) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
    have ha0 : μ (Aᶜ ∩ Metric.closedBall x r) = 0 :=
      nonpos_iff_eq_zero.mp ((μ.mono inter_subset_right).trans_eq h0)
    simp [ha0] at hr
  -- Step 2: Use Carathéodory additivity of `A` on `closedBall x r` to deduce density `→ 0`.
  refine tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun b hb ↦ ?_⟩
  have hb' : (1 : ℝ≥0∞) - min b 1 < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (lt_min hb zero_lt_one).ne'
  filter_upwards [hfin_ev, hpos_ev, (tendsto_order.mp hx).1 (1 - min b 1) hb'] with r hfin hpos hgt
  set denom := μ (Metric.closedBall x r)
  have hcar : denom = μ (Metric.closedBall x r ∩ A) + μ (Metric.closedBall x r \ A) :=
    hA (Metric.closedBall x r)
  have hsum :
      μ (A ∩ Metric.closedBall x r) / denom + μ (Aᶜ ∩ Metric.closedBall x r) / denom = 1 := by
    rw [← ENNReal.add_div, inter_comm A,
      show Aᶜ ∩ Metric.closedBall x r = Metric.closedBall x r \ A from inter_comm _ _,
      ← hcar, ENNReal.div_self hpos.ne' hfin.ne]
  have hle_sub : μ (A ∩ Metric.closedBall x r) / denom < min b 1 := by
    by_contra hge
    have hge' : min b 1 ≤ μ (A ∩ Metric.closedBall x r) / denom := le_of_not_gt hge
    have h1 : (1 : ℝ≥0∞) < μ (A ∩ Metric.closedBall x r) / denom +
        μ (Aᶜ ∩ Metric.closedBall x r) / denom := by
      calc
        (1 : ℝ≥0∞) = min b 1 + (1 - min b 1) :=
          (add_tsub_cancel_of_le (min_le_right b 1)).symm
        _ ≤ μ (A ∩ Metric.closedBall x r) / denom + (1 - min b 1) := by
          gcongr
        _ < μ (A ∩ Metric.closedBall x r) / denom + μ (Aᶜ ∩ Metric.closedBall x r) / denom :=
          ENNReal.add_lt_add_of_le_of_lt
            ((ENNReal.div_le_div_right (μ.mono inter_subset_right) _).trans
              ENNReal.div_self_le_one |>.trans_lt ENNReal.one_lt_top).ne
            le_rfl hgt
    exact h1.ne hsum.symm
  exact hle_sub.trans_le (min_le_left b 1)

/-- Indicator form of the Lebesgue density theorem: if `μ` is open `σ`-finite and satisfies
`SatisfiesLebesgueDensity`, then for every `μ`-Carathéodory-measurable set `A ⊆ X`, at `μ`-almost
every `x : X`, `μ (A ∩ closedBall x r) / μ (closedBall x r) → A.indicator 1 x` as `r → 0⁺`. -/
theorem ae_tendsto_closedBall_density_indicator {X : Type*} [PseudoMetricSpace X]
    {μ : MeasureTheory.OuterMeasure X} (hσ : IsOpenSigmaFinite μ)
    (hldt : SatisfiesLebesgueDensity μ) {A : Set X} (hA : μ.IsCaratheodory A) :
    ∀ᵐ x ∂μ,
      Filter.Tendsto
        (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.indicator 1 x)) := by
  have h1 := hldt A hA
  have h0 := ae_tendsto_closedBall_density_compl_zero hσ hldt hA
  rw [MeasureTheory.ae_iff, MeasureTheory.OuterMeasure.restrict_apply] at h1 h0
  rw [MeasureTheory.ae_iff]
  set S := {x : X | ¬Filter.Tendsto
    (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.indicator 1 x))}
  have hsub : S ⊆
      ({x : X | ¬Filter.Tendsto
          (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)} ∩ A) ∪
      ({x : X | ¬Filter.Tendsto
          (fun r : ℝ ↦ μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)} ∩ Aᶜ) := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      refine ⟨?_, hxA⟩
      simpa [S, Set.indicator_of_mem hxA] using hx
    · right
      refine ⟨?_, hxA⟩
      simpa [S, Set.indicator_of_notMem hxA] using hx
  refine nonpos_iff_eq_zero.mp ?_
  calc
    μ S ≤ μ _ := μ.mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ = 0 := by rw [h1, h0, add_zero]

end LebesgueDensity

section EuclideanWitnesses

/-- Lebesgue outer measure on `ℝ` is closed-ball doubling (with doubling constant `C = 2`). -/
theorem isClosedBallDoubling_volume_real :
    IsClosedBallDoubling (volume : Measure ℝ).toOuterMeasure := by
  refine ⟨2, zero_lt_two, fun x r _hr ↦ ?_⟩
  simp only [Measure.coe_toOuterMeasure, Real.closedBall_eq_Icc, Real.volume_Icc]
  have h1 : x + r - (x - r) = 2 * r := by ring
  have h2 : x + r / 2 - (x - r / 2) = r := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul zero_le_two]

/-- Lebesgue outer measure on `ℝ` is open `σ`-finite. -/
theorem isOpenSigmaFinite_volume_real :
    IsOpenSigmaFinite (volume : Measure ℝ).toOuterMeasure := by
  refine IsOpenSigmaFinite.of_closedBall_lt_top fun x r _ ↦ ?_
  simp [Measure.coe_toOuterMeasure, Real.closedBall_eq_Icc, Real.volume_Icc]

/-- Lebesgue outer measure on `ℝ` satisfies the symmetric Vitali covering property. -/
theorem hasSymmetricVitali_volume_real :
    HasSymmetricVitali (volume : Measure ℝ).toOuterMeasure :=
  HasSymmetricVitali.of_isOpenSigmaFinite_of_isClosedBallDoubling
    inferInstance isOpenSigmaFinite_volume_real isClosedBallDoubling_volume_real

/-- Lebesgue outer measure on `ℝ` satisfies the Lebesgue density theorem. -/
theorem satisfiesLebesgueDensity_volume_real :
    SatisfiesLebesgueDensity (volume : Measure ℝ).toOuterMeasure :=
  SatisfiesLebesgueDensity.of_isBorelRegular_of_isOpenSigmaFinite_of_hasSymmetricVitali
    inferInstance isOpenSigmaFinite_volume_real hasSymmetricVitali_volume_real

/-- The outer measure on `ℝ` induced by `Measure.dirac 0 + volume.restrict (Set.Ioi 0)` is open
`σ`-finite. -/
theorem isOpenSigmaFinite_dirac_add_restrict_Ioi_real :
    IsOpenSigmaFinite
      (Measure.dirac (0 : ℝ) + (volume : Measure ℝ).restrict (Set.Ioi 0)).toOuterMeasure := by
  refine IsOpenSigmaFinite.of_closedBall_lt_top fun x r _ ↦ ?_
  simp only [Measure.coe_toOuterMeasure, FunLike.coe_add, Pi.add_apply]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet]
    by_cases h0 : (0 : ℝ) ∈ Metric.closedBall x r <;> simp [h0]
  · calc
      (volume : Measure ℝ).restrict (Set.Ioi 0) (Metric.closedBall x r)
          ≤ (volume : Measure ℝ) (Metric.closedBall x r) := Measure.restrict_apply_le _ _
      _ < ⊤ := by simp [Real.closedBall_eq_Icc, Real.volume_Icc]

/-- The Borel regular, open `σ`-finite outer measure induced by
`Measure.dirac 0 + volume.restrict (Set.Ioi 0)` on `ℝ` fails `IsClosedBallDoubling`. -/
theorem not_isClosedBallDoubling_dirac_add_restrict_Ioi_real :
    ¬IsClosedBallDoubling
      (Measure.dirac (0 : ℝ) + (volume : Measure ℝ).restrict (Set.Ioi 0)).toOuterMeasure := by
  rintro ⟨C, _, hC⟩
  have h1 := hC (-1) 1 zero_lt_one
  simp only [Measure.coe_toOuterMeasure, FunLike.coe_add, Pi.add_apply] at h1
  have hdirac_small : Measure.dirac (0 : ℝ) (Metric.closedBall (-1 : ℝ) (1 / 2)) = 0 := by
    rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet, Set.indicator_of_notMem]
    rw [Metric.mem_closedBall, Real.dist_eq]
    norm_num
  have hvol_small :
      (volume : Measure ℝ).restrict (Set.Ioi 0) (Metric.closedBall (-1 : ℝ) (1 / 2)) = 0 := by
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    have hdisj : Metric.closedBall (-1 : ℝ) (1 / 2) ∩ Set.Ioi 0 = ∅ := by
      ext y
      simp only [mem_inter_iff, Real.closedBall_eq_Icc, mem_Icc, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      intro hy _; linarith
    rw [hdisj, measure_empty]
  have hdirac_big : Measure.dirac (0 : ℝ) (Metric.closedBall (-1 : ℝ) 1) = 1 := by
    rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet, Set.indicator_of_mem]
    · simp
    · rw [Metric.mem_closedBall, Real.dist_eq]
      norm_num
  rw [hdirac_small, hvol_small, add_zero, mul_zero, hdirac_big] at h1
  exact not_le_of_gt (zero_lt_one.trans_le le_self_add) h1

/-- Counting outer measure on `ℝ` satisfies the symmetric Vitali covering property (because every
set of finite counting outer measure is finite). -/
theorem hasSymmetricVitali_count_real :
    HasSymmetricVitali (Measure.count : Measure ℝ).toOuterMeasure := by
  intro E hE ℬ _ hfine
  have hE_fin : E.Finite := (Measure.count_apply_lt_top (s := E)).mp hE
  classical
  let F : Finset ℝ := hE_fin.toFinset
  let pairs : Finset (ℝ × ℝ) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  let δ : ℝ :=
    if hne : pairs.Nonempty then
      (pairs.inf' hne fun p ↦ dist p.1 p.2) / 2
    else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · refine half_pos ((Finset.lt_inf'_iff hne).mpr ?_)
      intro p hp
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    · exact zero_lt_one
  have hδ_le : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → 2 * δ ≤ dist x y := by
    intro x hx y hy hxy
    have hmem : (x, y) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hE_fin.mem_toFinset.mpr hx,
        hE_fin.mem_toFinset.mpr hy⟩, hxy⟩
    dsimp [δ]
    split_ifs with hne
    · have hinf : pairs.inf' hne (fun p ↦ dist p.1 p.2) ≤ dist x y :=
        Finset.inf'_le (fun p ↦ dist p.1 p.2) hmem
      linarith
    · exact (hne ⟨(x, y), hmem⟩).elim
  have hchoice : ∀ x : E, ∃ r : ℝ, 0 < r ∧ r < δ ∧ Metric.closedBall x.1 r ∈ ℬ :=
    fun x ↦ hfine x.1 x.2 δ hδ_pos
  choose r hr₀ hrδ hrB using hchoice
  refine ⟨Set.range fun x : E ↦ Metric.closedBall x.1 (r x), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hrB x
  · have : Finite E := hE_fin.to_subtype
    exact Set.countable_range _
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne_ball
    have hxy : x.1 ≠ y.1 := fun hEq ↦ hne_ball (by cases Subtype.ext hEq; rfl)
    refine Metric.closedBall_disjoint_closedBall ?_
    calc
      r x + r y < δ + δ := add_lt_add (hrδ x) (hrδ y)
      _ = 2 * δ := by ring
      _ ≤ dist x.1 y.1 := hδ_le x.1 x.2 y.1 y.2 hxy
  · have hcov : E \ ⋃₀ Set.range (fun x : E ↦ Metric.closedBall x.1 (r x)) = ∅ := by
      ext z
      simp only [Set.mem_sdiff, mem_sUnion, mem_range, exists_exists_eq_and, mem_empty_iff_false,
        iff_false, not_and, Classical.not_not]
      intro hz
      exact ⟨⟨z, hz⟩, Metric.mem_closedBall_self (hr₀ ⟨z, hz⟩).le⟩
    rw [hcov]
    simp

/-- Counting outer measure on `ℝ` is not open `σ`-finite. -/
theorem not_isOpenSigmaFinite_count_real :
    ¬IsOpenSigmaFinite (Measure.count : Measure ℝ).toOuterMeasure := by
  rintro ⟨U, hUo, hUfin, hUcov⟩
  have h0 : (0 : ℝ) ∈ ⋃ n, U n := hUcov.symm ▸ mem_univ 0
  obtain ⟨n, hn⟩ := mem_iUnion.mp h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo n) 0 hn
  have hinf : (U n).Infinite := by
    refine (Set.Ioo_infinite (a := -δ) (b := δ) (by linarith)).mono ?_
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hy
  have htop : (Measure.count : Measure ℝ).toOuterMeasure (U n) = ⊤ :=
    (Measure.count_apply_eq_top (s := U n)).mpr hinf
  exact (hUfin n).ne htop

/-- Counting outer measure on `ℝ` fails `SatisfiesLebesgueDensity`, demonstrating that
`IsOpenSigmaFinite` cannot be omitted in the outer-measure Lebesgue density theorem. -/
theorem not_satisfiesLebesgueDensity_count_real :
    ¬SatisfiesLebesgueDensity (Measure.count : Measure ℝ).toOuterMeasure := by
  intro hldt
  have hcar : (Measure.count : Measure ℝ).toOuterMeasure.IsCaratheodory ({0} : Set ℝ) :=
    MeasureTheory.le_toOuterMeasure_caratheodory Measure.count _ isClosed_singleton.measurableSet
  have hae := (satisfiesLebesgueDensity_iff_null.mp hldt) ({0} : Set ℝ) hcar
  rw [Measure.coe_toOuterMeasure, Measure.count_eq_zero_iff] at hae
  have h0_mem :
      (0 : ℝ) ∈ {x ∈ ({0} : Set ℝ) |
        ¬Filter.Tendsto
          (fun r : ℝ ↦
            (Measure.count : Measure ℝ).toOuterMeasure (({0} : Set ℝ) ∩ Metric.closedBall x r) /
              (Measure.count : Measure ℝ).toOuterMeasure (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)} := by
    refine ⟨mem_singleton 0, fun htend ↦ ?_⟩
    have hzero_ev :
        (fun r : ℝ ↦
          (Measure.count : Measure ℝ).toOuterMeasure (({0} : Set ℝ) ∩ Metric.closedBall 0 r) /
            (Measure.count : Measure ℝ).toOuterMeasure (Metric.closedBall 0 r))
          =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hinf : (Metric.closedBall (0 : ℝ) r).Infinite := by
        rw [Real.closedBall_eq_Icc]
        exact Set.Icc_infinite (by linarith)
      have hdenom : (Measure.count : Measure ℝ).toOuterMeasure (Metric.closedBall (0 : ℝ) r) = ⊤ :=
        (Measure.count_apply_eq_top (s := Metric.closedBall (0 : ℝ) r)).mpr hinf
      have hinter : ({0} : Set ℝ) ∩ Metric.closedBall (0 : ℝ) r = {0} :=
        inter_eq_left.mpr (singleton_subset_iff.mpr (Metric.mem_closedBall_self hr.le))
      have hnum :
          (Measure.count : Measure ℝ).toOuterMeasure
            (({0} : Set ℝ) ∩ Metric.closedBall 0 r) = 1 := by
        rw [hinter]
        simp
      rw [hnum, hdenom, ENNReal.div_top]
    have htend0 : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) :=
      htend.congr' hzero_ev
    have h01 : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique tendsto_const_nhds htend0
    exact zero_ne_one h01
  exact notMem_empty (0 : ℝ) (hae ▸ h0_mem)

/-- There exists a Borel regular, open `σ`-finite outer measure on `ℝ` that is not closed-ball
doubling. -/
theorem exists_not_isClosedBallDoubling_real :
    ∃ μ : MeasureTheory.OuterMeasure ℝ,
      IsBorelRegular μ ∧ IsOpenSigmaFinite μ ∧ ¬IsClosedBallDoubling μ :=
  ⟨(Measure.dirac (0 : ℝ) + (volume : Measure ℝ).restrict (Set.Ioi 0)).toOuterMeasure,
    inferInstance, isOpenSigmaFinite_dirac_add_restrict_Ioi_real,
    not_isClosedBallDoubling_dirac_add_restrict_Ioi_real⟩

/-- There exists a Borel regular outer measure on `ℝ` satisfying `HasSymmetricVitali` that is not
open `σ`-finite and fails `SatisfiesLebesgueDensity`. -/
theorem exists_hasSymmetricVitali_not_satisfiesLebesgueDensity_real :
    ∃ μ : MeasureTheory.OuterMeasure ℝ,
      IsBorelRegular μ ∧ HasSymmetricVitali μ ∧ ¬IsOpenSigmaFinite μ ∧
        ¬SatisfiesLebesgueDensity μ :=
  ⟨(Measure.count : Measure ℝ).toOuterMeasure, inferInstance, hasSymmetricVitali_count_real,
    not_isOpenSigmaFinite_count_real, not_satisfiesLebesgueDensity_count_real⟩

end EuclideanWitnesses

end PaperLib.MeasureTheory.OuterMeasure
