module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Sauvageot's Plancherel Density Principle and Spectral Sandwich Equidistribution

This module develops François Sauvageot's Plancherel density and spectral sandwich approximation
principle (*Principe de densité pour les groupes réductifs*, Compositio Math. 108 (1997), 151–184,
§7) on general topological and locally compact Hausdorff tempered dual spaces `(Θ, μ)` equipped
with a linear spectral trace transform `transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)`. All results are proved
unconditionally under standard Lean axioms.

1. **Continuity sets (`IsContinuitySet`)**: sets `Ω ⊆ Θ` with null topological boundary
   `μ (frontier Ω) = 0`, Boolean algebra closure under complementation, finite unions, finite
   intersections, and set differences, automatic satisfaction on clopen sets (such as
   non-archimedean Bernstein components), and equality of interior, set, and closure measures.
2. **Admissible spectral sandwiches (`AdmissibleSandwich`)**: pairs `(lower, upper)` in an
   admissible test space `𝒜` satisfying `transform lower ≤ g ≤ transform upper` pointwise with
   `μ`-integrable transforms and `L¹(μ)` approximation defect `gap`, closed under addition,
   negation, subtraction, nonnegative scalar multiplication, and two-stage sandwich transitivity.
3. **Barrier-weighted uniform density and Urysohn continuity-set approximation**: Sauvageot's
   barrier-weighted uniform criterion (`HasBarrierUniformDensity → IsSandwichDense`), Urysohn
   construction of compactly supported continuous `[0, 1]` bump sandwiches for indicators
   `Ω.indicator 1` and weighted indicators `Ω.indicator w` (`Continuous w`) of relatively compact
   `μ`-continuity sets `Ω` on locally compact Hausdorff spaces, and transfer to arbitrary
   sandwich-dense admissible spectral transforms.
4. **Sauvageot's asymptotic equidistribution and trace-limit theorem**: squeeze convergence for
   sequences of asymptotically positive or positive spectral/orbital linear functionals and Radon
   or atomic spectral measures `ν : ℕ → Measure Θ` converging on admissible test transforms,
   together with single-level quantitative lower and upper spectral sandwich bounds.
5. **Concrete realizations and boundary sharpness**: unconditional Lebesgue equidistribution on
   `[0, 1] ⊆ ℝ` with non-stationary Radon measures, paired with a Dirac boundary-atom
   counterexample on `[0, 1]` (`(Measure.dirac 0) (frontier [0, 1]) = 1 > 0`) refuting both
   `ε`-tight sandwich existence (`ε < 1`) and weak-limit set equidistribution when
   `μ (frontier Ω) > 0`.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsContinuitySet`: Jordan–Portmanteau–
  Sauvageot continuity set predicate `μ (frontier Ω) = 0`.
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.AdmissibleSandwich`: bundled admissible
  lower/upper majorant pair `(lower, upper)` for `g : Θ → ℝ` with `L¹(μ)` defect
  `AdmissibleSandwich.gap`.
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.compactlySupportedToFun`: canonical
  ℝ-linear evaluation map `C_c(Θ, ℝ) →ₗ[ℝ] (Θ → ℝ)`.
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsSandwichDense`: `L¹(μ)` sandwich density
  of an admissible spectral transform in `C_c(Θ, ℝ)`.
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.HasBarrierUniformDensity`: Sauvageot's
  `L¹(μ)`-barrier-weighted uniform approximation criterion on `C_c(Θ, ℝ)`.
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsAsymptoticallyPositiveOn`: asymptotic
  monotonicity of a sequence of linear functionals with respect to admissible spectral transforms.

## Main results

* `SauvageotPlancherel.hasBarrierUniformDensity_compactlySupported`,
  `SauvageotPlancherel.hasBarrierUniformDensity_of_separatesPoints_compactSupport`,
  `SauvageotPlancherel.HasBarrierUniformDensity.isSandwichDense`: unconditional barrier-weighted
  uniform density from `C_c(Θ, ℝ)` and from point-separating multiplier subalgebras with local
  compactly supported barriers, and implication to `L¹(μ)` sandwich density.
* `SauvageotPlancherel.exists_compactlySupported_sandwich_indicator_one`,
  `SauvageotPlancherel.IsSandwichDense.exists_admissibleSandwich_indicator_continuous`:
  every relatively compact `μ`-continuity set `Ω` and continuous weight `w : Θ → ℝ` admits
  `ε`-tight `C_c(Θ, ℝ)` and `𝒜`-admissible upper/lower spectral sandwiches.
* `SauvageotPlancherel.sauvageot_tendsto_setIntegral_compactlySupported`,
  `SauvageotPlancherel.sauvageot_tendsto_measureReal_compactlySupported`,
  `SauvageotPlancherel.sauvageot_tendsto_posLinearFunctional_of_separatesPoints_compactSupport`,
  `SauvageotPlancherel.sauvageot_tendsto_setIntegral_of_separatesPoints_compactSupport`,
  `SauvageotPlancherel.sauvageot_tendsto_measureReal_of_separatesPoints_compactSupport`:
  unconditional Sauvageot equidistribution and trace-limit theorems on continuity sets.
* `SauvageotPlancherel.exists_leb_unitInterval_sauvageot_equidistribution`:
  concrete non-vacuity realization on `(ℝ, volume)` over `[0, 1]`.
* `SauvageotPlancherel.not_exists_tight_sandwich_dirac_unitInterval`,
  `SauvageotPlancherel.not_sauvageot_equidistribution_dirac_unitInterval`:
  sharpness counterexamples when `μ (frontier Ω) > 0` for a Dirac atom on `∂[0, 1]`.

## References

* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Section 7, Théorème 7.3 and Corollaire 7.4,
  doi:10.1023/A:1000216412619.
* S. W. Shin, *Automorphic Plancherel density theorem*, Israel Journal of Mathematics 192 (2012),
  no. 1, 83–120, Sections 2 and 4, doi:10.1007/s11856-012-0018-z.

## Tags

Plancherel density, Sauvageot principle, continuity set, Beurling-Selberg sandwich, Urysohn bump,
spectral equidistribution, tempered dual
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Continuity Sets on Topological Measure Spaces -/

section ContinuitySets

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]

/-- A subset `Ω ⊆ Θ` is a `μ`-continuity set if its topological boundary
`frontier Ω = closure Ω \ interior Ω` has `μ`-measure zero. -/
def IsContinuitySet (μ : Measure Θ) (Ω : Set Θ) : Prop :=
  μ (frontier Ω) = 0

/-- Characterization of `IsContinuitySet μ Ω` by `μ (frontier Ω) = 0`. -/
theorem isContinuitySet_iff {μ : Measure Θ} {Ω : Set Θ} :
    IsContinuitySet μ Ω ↔ μ (frontier Ω) = 0 :=
  Iff.rfl

/-- The empty set is a `μ`-continuity set for every measure `μ`. -/
@[simp]
theorem isContinuitySet_empty (μ : Measure Θ) : IsContinuitySet μ (∅ : Set Θ) := by
  rw [IsContinuitySet, frontier_empty, measure_empty]

/-- The whole space `Set.univ` is a `μ`-continuity set for every measure `μ`. -/
@[simp]
theorem isContinuitySet_univ (μ : Measure Θ) : IsContinuitySet μ (Set.univ : Set Θ) := by
  rw [IsContinuitySet, frontier_univ, measure_empty]

/-- Complement invariance of `μ`-continuity sets: `Ωᶜ` is a `μ`-continuity set iff `Ω` is. -/
@[simp]
theorem isContinuitySet_compl {μ : Measure Θ} {Ω : Set Θ} :
    IsContinuitySet μ Ωᶜ ↔ IsContinuitySet μ Ω := by
  rw [IsContinuitySet, IsContinuitySet, frontier_compl]

/-- The complement of a `μ`-continuity set is a `μ`-continuity set. -/
theorem IsContinuitySet.compl {μ : Measure Θ} {Ω : Set Θ} (hΩ : IsContinuitySet μ Ω) :
    IsContinuitySet μ Ωᶜ :=
  isContinuitySet_compl.mpr hΩ

/-- Every clopen subset (such as a compact open subset of a totally disconnected non-archimedean
tempered dual) has empty frontier and is therefore a `μ`-continuity set for every measure `μ`. -/
theorem isContinuitySet_of_isClopen (μ : Measure Θ) {Ω : Set Θ} (hΩ : IsClopen Ω) :
    IsContinuitySet μ Ω := by
  rw [IsContinuitySet, frontier, hΩ.isClosed.closure_eq, hΩ.isOpen.interior_eq,
    Set.sdiff_self, measure_empty]

/-- Finite union closure for `μ`-continuity sets. -/
theorem IsContinuitySet.union {μ : Measure Θ} {Ω₁ Ω₂ : Set Θ}
    (h₁ : IsContinuitySet μ Ω₁) (h₂ : IsContinuitySet μ Ω₂) :
    IsContinuitySet μ (Ω₁ ∪ Ω₂) := by
  have hsub : frontier (Ω₁ ∪ Ω₂) ⊆ frontier Ω₁ ∪ frontier Ω₂ :=
    (frontier_union_subset Ω₁ Ω₂).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
  exact measure_mono_null hsub (measure_union_null h₁ h₂)

/-- Finite intersection closure for `μ`-continuity sets. -/
theorem IsContinuitySet.inter {μ : Measure Θ} {Ω₁ Ω₂ : Set Θ}
    (h₁ : IsContinuitySet μ Ω₁) (h₂ : IsContinuitySet μ Ω₂) :
    IsContinuitySet μ (Ω₁ ∩ Ω₂) := by
  rw [← isContinuitySet_compl, Set.compl_inter]
  exact h₁.compl.union h₂.compl

/-- Set-difference closure for `μ`-continuity sets. -/
theorem IsContinuitySet.sdiff {μ : Measure Θ} {Ω₁ Ω₂ : Set Θ}
    (h₁ : IsContinuitySet μ Ω₁) (h₂ : IsContinuitySet μ Ω₂) :
    IsContinuitySet μ (Ω₁ \ Ω₂) :=
  h₁.inter h₂.compl

/-- For any `μ`-continuity set `Ω`, `closure Ω` and `interior Ω` have equal `μ`-measure. -/
theorem IsContinuitySet.measure_closure_eq_interior {μ : Measure Θ} {Ω : Set Θ}
    (hΩ : IsContinuitySet μ Ω) : μ (closure Ω) = μ (interior Ω) := by
  apply le_antisymm
  · calc
      μ (closure Ω) = μ (interior Ω ∪ frontier Ω) := by rw [closure_eq_interior_union_frontier]
      _ ≤ μ (interior Ω) + μ (frontier Ω) := measure_union_le (interior Ω) (frontier Ω)
      _ = μ (interior Ω) := by rw [hΩ, add_zero]
  · exact measure_mono interior_subset_closure

/-- For any `μ`-continuity set `Ω`, `μ Ω = μ (interior Ω)`. -/
theorem IsContinuitySet.measure_eq_interior {μ : Measure Θ} {Ω : Set Θ}
    (hΩ : IsContinuitySet μ Ω) : μ Ω = μ (interior Ω) :=
  le_antisymm
    ((measure_mono subset_closure).trans_eq hΩ.measure_closure_eq_interior)
    (measure_mono interior_subset)

/-- For any `μ`-continuity set `Ω`, `μ Ω = μ (closure Ω)`. -/
theorem IsContinuitySet.measure_eq_closure {μ : Measure Θ} {Ω : Set Θ}
    (hΩ : IsContinuitySet μ Ω) : μ Ω = μ (closure Ω) := by
  rw [hΩ.measure_eq_interior, hΩ.measure_closure_eq_interior]

/-- Real-valued measure equality `μ.real Ω = μ.real (interior Ω)` for a `μ`-continuity set `Ω`. -/
theorem IsContinuitySet.measureReal_eq_interior {μ : Measure Θ} {Ω : Set Θ}
    (hΩ : IsContinuitySet μ Ω) : μ.real Ω = μ.real (interior Ω) := by
  simp only [Measure.real, hΩ.measure_eq_interior]

/-- Real-valued measure equality `μ.real Ω = μ.real (closure Ω)` for a `μ`-continuity set `Ω`. -/
theorem IsContinuitySet.measureReal_eq_closure {μ : Measure Θ} {Ω : Set Θ}
    (hΩ : IsContinuitySet μ Ω) : μ.real Ω = μ.real (closure Ω) := by
  simp only [Measure.real, hΩ.measure_eq_closure]

end ContinuitySets

/-! ### 2. Admissible Spectral Sandwiches and Majorant Calculus -/

section AdmissibleSandwich

variable {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]

/-- An admissible spectral sandwich for a target function `g : Θ → ℝ` with respect to an ℝ-linear
spectral transform `transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)` and Plancherel measure `μ : Measure Θ`: a pair
`(lower, upper)` in `𝒜` whose transforms bracket `g` pointwise everywhere and are `μ`-integrable. -/
@[ext]
structure AdmissibleSandwich (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) (g : Θ → ℝ) where
  /-- Admissible lower minorant test element `f⁻ ∈ 𝒜`. -/
  lower : 𝒜
  /-- Admissible upper majorant test element `f⁺ ∈ 𝒜`. -/
  upper : 𝒜
  /-- Pointwise minorization `transform lower θ ≤ g θ` across all `θ ∈ Θ`. -/
  lower_le : ∀ θ : Θ, transform lower θ ≤ g θ
  /-- Pointwise majorization `g θ ≤ transform upper θ` across all `θ ∈ Θ`. -/
  le_upper : ∀ θ : Θ, g θ ≤ transform upper θ
  /-- `L¹(μ)` integrability of the lower spectral transform `transform lower`. -/
  integrable_lower : Integrable (transform lower) μ
  /-- `L¹(μ)` integrability of the upper spectral transform `transform upper`. -/
  integrable_upper : Integrable (transform upper) μ

namespace AdmissibleSandwich

variable {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g g₁ g₂ : Θ → ℝ}

/-- The `L¹(μ)` approximation defect `∫ (transform upper - transform lower) dμ` of an admissible
spectral sandwich. -/
noncomputable def gap (s : AdmissibleSandwich transform μ g) : ℝ :=
  ∫ θ, (transform s.upper θ - transform s.lower θ) ∂μ

/-- Pointwise nonnegativity `0 ≤ transform s.upper θ - transform s.lower θ`. -/
theorem transform_sub_nonneg (s : AdmissibleSandwich transform μ g) (θ : Θ) :
    0 ≤ transform s.upper θ - transform s.lower θ :=
  sub_nonneg.mpr ((s.lower_le θ).trans (s.le_upper θ))

/-- `L¹(μ)` integrability of the pointwise sandwich difference. -/
theorem integrable_sub (s : AdmissibleSandwich transform μ g) :
    Integrable (fun θ ↦ transform s.upper θ - transform s.lower θ) μ :=
  s.integrable_upper.sub s.integrable_lower

/-- Expansion of `s.gap` as the difference of upper and lower Plancherel integrals. -/
theorem gap_eq_sub (s : AdmissibleSandwich transform μ g) :
    s.gap = (∫ θ, transform s.upper θ ∂μ) - ∫ θ, transform s.lower θ ∂μ :=
  integral_sub s.integrable_upper s.integrable_lower

/-- The `L¹(μ)` sandwich gap is always nonnegative. -/
theorem gap_nonneg (s : AdmissibleSandwich transform μ g) : 0 ≤ s.gap :=
  integral_nonneg s.transform_sub_nonneg

/-- Any `μ`-a.e. strongly measurable target function bracketed by an `AdmissibleSandwich` is
automatically `μ`-integrable. -/
theorem integrable_target (s : AdmissibleSandwich transform μ g)
    (hg : AEStronglyMeasurable g μ) : Integrable g μ := by
  refine (s.integrable_lower.norm.add s.integrable_upper.norm).mono' hg
    (Eventually.of_forall fun θ ↦ ?_)
  have hl := s.lower_le θ
  have hu := s.le_upper θ
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total 0 (g θ) with h0 | h0
  · calc
      |g θ| = g θ := abs_of_nonneg h0
      _ ≤ transform s.upper θ := hu
      _ ≤ |transform s.upper θ| := le_abs_self _
      _ ≤ |transform s.lower θ| + |transform s.upper θ| := le_add_of_nonneg_left (abs_nonneg _)
  · calc
      |g θ| = -g θ := abs_of_nonpos h0
      _ ≤ -transform s.lower θ := neg_le_neg hl
      _ ≤ |transform s.lower θ| := neg_le_abs _
      _ ≤ |transform s.lower θ| + |transform s.upper θ| := le_add_of_nonneg_right (abs_nonneg _)

/-- Lower integral bound `∫ transform s.lower dμ ≤ ∫ g dμ` for measurable `g`. -/
theorem integral_lower_le (s : AdmissibleSandwich transform μ g)
    (hg : AEStronglyMeasurable g μ) :
    (∫ θ, transform s.lower θ ∂μ) ≤ ∫ θ, g θ ∂μ :=
  integral_mono s.integrable_lower (s.integrable_target hg) s.lower_le

/-- Upper integral bound `∫ g dμ ≤ ∫ transform s.upper dμ` for measurable `g`. -/
theorem integral_le_upper (s : AdmissibleSandwich transform μ g)
    (hg : AEStronglyMeasurable g μ) :
    (∫ θ, g θ ∂μ) ≤ ∫ θ, transform s.upper θ ∂μ :=
  integral_mono (s.integrable_target hg) s.integrable_upper s.le_upper

/-- Zero admissible sandwich `(0, 0)` for the identically zero function `0 : Θ → ℝ`. -/
@[expose, simps]
def zero (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) :
    AdmissibleSandwich transform μ (0 : Θ → ℝ) where
  lower := 0
  upper := 0
  lower_le θ := by simp only [map_zero, Pi.zero_apply, le_refl]
  le_upper θ := by simp only [map_zero, Pi.zero_apply, le_refl]
  integrable_lower := by rw [map_zero]; exact integrable_zero Θ ℝ μ
  integrable_upper := by rw [map_zero]; exact integrable_zero Θ ℝ μ

/-- The zero sandwich has gap `0`. -/
@[simp]
theorem gap_zero (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) :
    (zero transform μ).gap = 0 := by
  simp only [gap, zero_upper, zero_lower, map_zero, Pi.zero_apply, sub_self, integral_zero]

/-- Exact zero-gap sandwich `(a, a)` for an integrable admissible transform `transform a`. -/
@[expose, simps]
def refl (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) (a : 𝒜)
    (ha : Integrable (transform a) μ) : AdmissibleSandwich transform μ (transform a) where
  lower := a
  upper := a
  lower_le _ := le_refl _
  le_upper _ := le_refl _
  integrable_lower := ha
  integrable_upper := ha

/-- Every exact sandwich `refl transform μ a ha` has zero `L¹(μ)` gap. -/
@[simp]
theorem gap_refl (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) (a : 𝒜)
    (ha : Integrable (transform a) μ) : (refl transform μ a ha).gap = 0 := by
  rw [gap]; simp only [refl_upper, refl_lower, sub_self, integral_zero]

/-- Pointwise sum of two admissible spectral sandwiches. -/
@[expose, simps]
def add (s₁ : AdmissibleSandwich transform μ g₁) (s₂ : AdmissibleSandwich transform μ g₂) :
    AdmissibleSandwich transform μ (g₁ + g₂) where
  lower := s₁.lower + s₂.lower
  upper := s₁.upper + s₂.upper
  lower_le θ := by
    simp only [map_add, Pi.add_apply]; exact add_le_add (s₁.lower_le θ) (s₂.lower_le θ)
  le_upper θ := by
    simp only [map_add, Pi.add_apply]; exact add_le_add (s₁.le_upper θ) (s₂.le_upper θ)
  integrable_lower := by rw [map_add]; exact s₁.integrable_lower.add s₂.integrable_lower
  integrable_upper := by rw [map_add]; exact s₁.integrable_upper.add s₂.integrable_upper

/-- Additivity of the `L¹(μ)` gap under addition of admissible sandwiches. -/
theorem gap_add (s₁ : AdmissibleSandwich transform μ g₁) (s₂ : AdmissibleSandwich transform μ g₂) :
    (s₁.add s₂).gap = s₁.gap + s₂.gap := by
  have hfun : (fun θ ↦ transform (s₁.add s₂).upper θ - transform (s₁.add s₂).lower θ) =
      fun θ ↦ (transform s₁.upper θ - transform s₁.lower θ) +
        (transform s₂.upper θ - transform s₂.lower θ) := by
    ext θ; simp only [add_upper, add_lower, map_add, Pi.add_apply]; ring
  rw [gap, hfun, integral_add s₁.integrable_sub s₂.integrable_sub, ← gap, ← gap]

/-- Negation of an admissible spectral sandwich, swapping `-upper` and `-lower`. -/
@[expose, simps]
def neg (s : AdmissibleSandwich transform μ g) : AdmissibleSandwich transform μ (-g) where
  lower := -s.upper
  upper := -s.lower
  lower_le θ := by simp only [map_neg, Pi.neg_apply]; exact neg_le_neg (s.le_upper θ)
  le_upper θ := by simp only [map_neg, Pi.neg_apply]; exact neg_le_neg (s.lower_le θ)
  integrable_lower := by rw [map_neg]; exact s.integrable_upper.neg
  integrable_upper := by rw [map_neg]; exact s.integrable_lower.neg

/-- Negating an admissible spectral sandwich preserves its `L¹(μ)` gap. -/
@[simp]
theorem gap_neg (s : AdmissibleSandwich transform μ g) : s.neg.gap = s.gap := by
  have hfun : (fun θ ↦ transform s.neg.upper θ - transform s.neg.lower θ) =
      fun θ ↦ transform s.upper θ - transform s.lower θ := by
    ext θ; simp only [neg_upper, neg_lower, map_neg, Pi.neg_apply]; ring
  rw [gap, hfun, ← gap]

/-- Difference of two admissible spectral sandwiches, bracketing `g₁ - g₂` via
`(s₁.lower - s₂.upper, s₁.upper - s₂.lower)`. -/
@[expose, simps]
def sub (s₁ : AdmissibleSandwich transform μ g₁) (s₂ : AdmissibleSandwich transform μ g₂) :
    AdmissibleSandwich transform μ (g₁ - g₂) where
  lower := s₁.lower - s₂.upper
  upper := s₁.upper - s₂.lower
  lower_le θ := by
    simp only [map_sub, Pi.sub_apply]; exact sub_le_sub (s₁.lower_le θ) (s₂.le_upper θ)
  le_upper θ := by
    simp only [map_sub, Pi.sub_apply]; exact sub_le_sub (s₁.le_upper θ) (s₂.lower_le θ)
  integrable_lower := by rw [map_sub]; exact s₁.integrable_lower.sub s₂.integrable_upper
  integrable_upper := by rw [map_sub]; exact s₁.integrable_upper.sub s₂.integrable_lower

/-- The `L¹(μ)` gap of `s₁.sub s₂` equals `s₁.gap + s₂.gap`. -/
theorem gap_sub (s₁ : AdmissibleSandwich transform μ g₁) (s₂ : AdmissibleSandwich transform μ g₂) :
    (s₁.sub s₂).gap = s₁.gap + s₂.gap := by
  have hfun : (fun θ ↦ transform (s₁.sub s₂).upper θ - transform (s₁.sub s₂).lower θ) =
      fun θ ↦ (transform s₁.upper θ - transform s₁.lower θ) +
        (transform s₂.upper θ - transform s₂.lower θ) := by
    ext θ; simp only [sub_upper, sub_lower, map_sub, Pi.sub_apply]; ring
  rw [gap, hfun, integral_add s₁.integrable_sub s₂.integrable_sub, ← gap, ← gap]

/-- Nonnegative scalar multiple `c • s` of an admissible spectral sandwich (`0 ≤ c`). -/
@[expose, simps]
def smulNonneg {c : ℝ} (hc : 0 ≤ c) (s : AdmissibleSandwich transform μ g) :
    AdmissibleSandwich transform μ (c • g) where
  lower := c • s.lower
  upper := c • s.upper
  lower_le θ := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (s.lower_le θ) hc
  le_upper θ := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (s.le_upper θ) hc
  integrable_lower := by rw [map_smul]; exact s.integrable_lower.smul c
  integrable_upper := by rw [map_smul]; exact s.integrable_upper.smul c

/-- Scaling an admissible sandwich by `c ≥ 0` scales its `L¹(μ)` gap by `c`. -/
theorem gap_smulNonneg {c : ℝ} (hc : 0 ≤ c) (s : AdmissibleSandwich transform μ g) :
    (s.smulNonneg hc).gap = c * s.gap := by
  have hfun : (fun θ ↦ transform (s.smulNonneg hc).upper θ -
        transform (s.smulNonneg hc).lower θ) =
      fun θ ↦ c * (transform s.upper θ - transform s.lower θ) := by
    ext θ; simp only [smulNonneg_upper, smulNonneg_lower, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [gap, hfun, integral_const_mul, ← gap]

/-- Two-stage sandwich composition: if `φ_low ≤ g ≤ φ_upp` pointwise and `s_low`, `s_upp` are
admissible sandwiches for `φ_low`, `φ_upp`, then `(s_low.lower, s_upp.upper)` brackets `g`. -/
@[expose, simps]
def trans {φ_low φ_upp : Θ → ℝ} (hlow : ∀ θ, φ_low θ ≤ g θ) (hupp : ∀ θ, g θ ≤ φ_upp θ)
    (s_low : AdmissibleSandwich transform μ φ_low)
    (s_upp : AdmissibleSandwich transform μ φ_upp) :
    AdmissibleSandwich transform μ g where
  lower := s_low.lower
  upper := s_upp.upper
  lower_le θ := (s_low.lower_le θ).trans (hlow θ)
  le_upper θ := (hupp θ).trans (s_upp.le_upper θ)
  integrable_lower := s_low.integrable_lower
  integrable_upper := s_upp.integrable_upper

/-- Subadditivity of the `L¹(μ)` gap under two-stage sandwich composition. -/
theorem gap_trans_le {φ_low φ_upp : Θ → ℝ} (hlow : ∀ θ, φ_low θ ≤ g θ)
    (hupp : ∀ θ, g θ ≤ φ_upp θ) (hφ_low : Integrable φ_low μ) (hφ_upp : Integrable φ_upp μ)
    (s_low : AdmissibleSandwich transform μ φ_low)
    (s_upp : AdmissibleSandwich transform μ φ_upp) :
    (trans hlow hupp s_low s_upp).gap ≤
      (∫ θ, (φ_upp θ - φ_low θ) ∂μ) + s_low.gap + s_upp.gap := by
  have hpt : ∀ θ, transform s_upp.upper θ - transform s_low.lower θ ≤
      ((φ_upp θ - φ_low θ) + (transform s_low.upper θ - transform s_low.lower θ)) +
        (transform s_upp.upper θ - transform s_upp.lower θ) := by
    intro θ
    have h₁ := s_low.le_upper θ
    have h₂ := s_upp.lower_le θ
    linarith
  have hint₁ : Integrable (fun θ ↦ φ_upp θ - φ_low θ) μ := hφ_upp.sub hφ_low
  have hint_rhs : Integrable (fun θ ↦
      ((φ_upp θ - φ_low θ) + (transform s_low.upper θ - transform s_low.lower θ)) +
        (transform s_upp.upper θ - transform s_upp.lower θ)) μ :=
    (hint₁.add s_low.integrable_sub).add s_upp.integrable_sub
  calc
    (trans hlow hupp s_low s_upp).gap
      = ∫ θ, (transform s_upp.upper θ - transform s_low.lower θ) ∂μ := rfl
    _ ≤ ∫ θ, (((φ_upp θ - φ_low θ) + (transform s_low.upper θ - transform s_low.lower θ)) +
          (transform s_upp.upper θ - transform s_upp.lower θ)) ∂μ :=
        integral_mono (trans hlow hupp s_low s_upp).integrable_sub hint_rhs hpt
    _ = (∫ θ, (φ_upp θ - φ_low θ) ∂μ) + s_low.gap + s_upp.gap := by
        have h1 := integral_add (hint₁.add s_low.integrable_sub) s_upp.integrable_sub
        have h2 := integral_add hint₁ s_low.integrable_sub
        dsimp only [Pi.add_apply] at h1 h2
        rw [h1, h2, ← gap, ← gap]

end AdmissibleSandwich

end AdmissibleSandwich

/-! ### 3. Barrier-Weighted Uniform Density and Urysohn Continuity-Set Sandwiching -/

section UrysohnSandwich

/-- Canonical ℝ-linear evaluation map sending `φ ∈ C_c(Θ, ℝ)` to its underlying function `Θ → ℝ`. -/
@[expose, simps]
def compactlySupportedToFun (Θ : Type*) [TopologicalSpace Θ] :
    CompactlySupportedContinuousMap Θ ℝ →ₗ[ℝ] (Θ → ℝ) where
  toFun φ := ⇑φ
  map_add' φ ψ := CompactlySupportedContinuousMap.coe_add φ ψ
  map_smul' c φ := CompactlySupportedContinuousMap.coe_smul c φ

/-- An ℝ-linear spectral transform `transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)` is `L¹(μ)`-sandwich-dense if
every continuous compactly supported test function `φ ∈ C_c(Θ, ℝ)` admits `ε`-tight admissible
upper and lower spectral majorants for every `ε > 0`. -/
def IsSandwichDense {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [TopologicalSpace Θ] [MeasurableSpace Θ]
    (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) : Prop :=
  ∀ (φ : CompactlySupportedContinuousMap Θ ℝ) {ε : ℝ}, 0 < ε →
    ∃ s : AdmissibleSandwich transform μ φ, s.gap < ε

/-- Barrier-weighted uniform density of an ℝ-linear spectral transform: for every `φ ∈ C_c(Θ, ℝ)`,
there exists a nonnegative `μ`-integrable barrier `b ∈ 𝒜` such that `φ` can be approximated in
`transform(𝒜)` uniformly relative to `transform b`. -/
def HasBarrierUniformDensity {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [TopologicalSpace Θ] [MeasurableSpace Θ]
    (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) : Prop :=
  ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
    ∃ b : 𝒜, (∀ θ : Θ, 0 ≤ transform b θ) ∧ Integrable (transform b) μ ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ f₀ : 𝒜, Integrable (transform f₀) μ ∧
        ∀ θ : Θ, |φ θ - transform f₀ θ| ≤ δ * transform b θ

/-- Sauvageot's barrier-weighted uniform approximation criterion implies `IsSandwichDense`. -/
theorem HasBarrierUniformDensity.isSandwichDense {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [TopologicalSpace Θ] [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    (h : HasBarrierUniformDensity transform μ) : IsSandwichDense transform μ := by
  intro φ ε hε
  obtain ⟨b, hb_nonneg, hb_int, happrox⟩ := h φ
  set B : ℝ := ∫ θ, transform b θ ∂μ
  have hB_nonneg : 0 ≤ B := integral_nonneg hb_nonneg
  have hB1_pos : 0 < 2 * (B + 1) := by linarith
  set δ : ℝ := ε / (2 * (B + 1))
  obtain ⟨f₀, hf₀_int, hf₀_bound⟩ := happrox (div_pos hε hB1_pos : 0 < δ)
  refine ⟨{
    lower := f₀ - δ • b, upper := f₀ + δ • b
    lower_le := fun θ ↦ by
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp (hf₀_bound θ)).1]
    le_upper := fun θ ↦ by
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp (hf₀_bound θ)).2]
    integrable_lower := by rw [map_sub, map_smul]; exact hf₀_int.sub (hb_int.smul δ)
    integrable_upper := by rw [map_add, map_smul]; exact hf₀_int.add (hb_int.smul δ) }, ?_⟩
  have hdiff : (fun θ ↦ transform (f₀ + δ • b) θ - transform (f₀ - δ • b) θ) =
      fun θ ↦ (2 * δ) * transform b θ := by
    ext θ; simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [AdmissibleSandwich.gap, hdiff, integral_const_mul]
  change (2 * δ) * B < ε
  exact (mul_lt_mul_of_pos_left (lt_add_one B)
    (mul_pos zero_lt_two (div_pos hε hB1_pos))).trans_eq
    (by simp only [δ]; field_simp [hB1_pos.ne'] : (2 * δ) * (B + 1) = ε)

/-- On any topological measure space where open sets are measurable and compact sets have finite
measure, `C_c(Θ, ℝ)` unconditionally satisfies `HasBarrierUniformDensity` via
`compactlySupportedToFun Θ`. -/
theorem hasBarrierUniformDensity_compactlySupported {Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] :
    HasBarrierUniformDensity (compactlySupportedToFun Θ) μ := by
  intro φ
  let b : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ |φ θ|, φ.toContinuousMap.continuous.abs⟩,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (closure_mono fun _ hθ ↦ abs_ne_zero.mp hθ)⟩
  have hφ_int : Integrable (compactlySupportedToFun Θ φ) μ :=
    φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hb_int : Integrable (compactlySupportedToFun Θ b) μ :=
    b.toContinuousMap.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  refine ⟨b, fun θ ↦ abs_nonneg (φ θ), hb_int, fun {δ} hδ ↦ ⟨φ, hφ_int, fun θ ↦ ?_⟩⟩
  simp only [compactlySupportedToFun_apply, sub_self, abs_zero]
  exact mul_nonneg hδ.le (abs_nonneg (φ θ))

/-- On any topological measure space where open sets are measurable and compact sets have finite
measure, `C_c(Θ, ℝ)` is `L¹(μ)`-sandwich-dense via `compactlySupportedToFun Θ`. -/
theorem isSandwichDense_compactlySupported {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] :
    IsSandwichDense (compactlySupportedToFun Θ) μ :=
  (hasBarrierUniformDensity_compactlySupported μ).isSandwichDense

/-- On a finite measure space `[IsFiniteMeasure μ]`, if `transform(𝒜)` contains the constant unit
function `1` and approximates `C_c(Θ, ℝ)` uniformly, then `HasBarrierUniformDensity` holds. -/
theorem HasBarrierUniformDensity.of_uniform_on_finiteMeasure {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [MeasurableSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} [IsFiniteMeasure μ]
    (hunit : ∃ u : 𝒜, transform u = 1)
    (hunif : ∀ (φ : CompactlySupportedContinuousMap Θ ℝ) {δ : ℝ}, 0 < δ →
      ∃ f₀ : 𝒜, Integrable (transform f₀) μ ∧ ∀ θ : Θ, |φ θ - transform f₀ θ| ≤ δ) :
    HasBarrierUniformDensity transform μ := by
  intro φ; obtain ⟨u, hu⟩ := hunit
  refine ⟨u, fun θ ↦ by simp only [hu, Pi.one_apply, zero_le_one], ?_, fun {δ} hδ ↦ ?_⟩
  · rw [hu]; exact integrable_const (1 : ℝ)
  · obtain ⟨f₀, hf₀_int, hf₀⟩ := hunif φ hδ
    exact ⟨f₀, hf₀_int, fun θ ↦ by simpa only [hu, Pi.one_apply, mul_one] using hf₀ θ⟩

/-- **Sauvageot's Non-Compact Barrier-Weighted Uniform Density Theorem** (*Compositio Math.* 108,
1997, §7, Lemmes 7.1–7.2): on any Hausdorff topological measure space `(Θ, μ)` with measurable open
sets and finite measure on compacts, if `A : Subalgebra ℝ C(Θ, ℝ)` separates points of `Θ`,
`act : C(Θ, ℝ) → 𝒜 → 𝒜` intertwines `transform` on `A`, and every `θ ∈ Θ` admits a continuous
compactly supported nonnegative barrier `b ∈ 𝒜` with `0 < transform b θ`, then
`HasBarrierUniformDensity transform μ` holds unconditionally. -/
theorem hasBarrierUniformDensity_of_separatesPoints_compactSupport {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] {A : Subalgebra ℝ C(Θ, ℝ)} (hA : A.SeparatesPoints)
    {act : C(Θ, ℝ) → 𝒜 → 𝒜}
    (hact : ∀ m ∈ A, ∀ (f : 𝒜) (θ : Θ), transform (act m f) θ = m θ * transform f θ)
    (hbarrier : ∀ θ : Θ, ∃ b : 𝒜, Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ (∀ x : Θ, 0 ≤ transform b x) ∧ 0 < transform b θ) :
    HasBarrierUniformDensity transform μ := by
  classical
  intro φ
  let K : Set Θ := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  by_cases hKne : K.Nonempty
  · choose by_ hby_cont hby_supp hby_nonneg hby_pos using hbarrier
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun y ↦ {x : Θ | 0 < transform (by_ y) x})
      (fun y ↦ isOpen_lt continuous_const (hby_cont y))
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hby_pos y⟩)
    let b₀ : 𝒜 := ∑ y ∈ F, by_ y
    have hb₀_eq : transform b₀ = fun x ↦ ∑ y ∈ F, transform (by_ y) x := by
      ext x; simp only [b₀, map_sum, Finset.sum_apply]
    have hsum_cont : ∀ s : Finset Θ, Continuous (fun x ↦ ∑ y ∈ s, transform (by_ y) x) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using continuous_const
        | @insert a s ha ih =>
          have hfn : (fun x ↦ ∑ y ∈ insert a s, transform (by_ y) x) =
              transform (by_ a) + fun x ↦ ∑ y ∈ s, transform (by_ y) x := by
            ext x; simp only [Finset.sum_insert ha, Pi.add_apply]
          rw [hfn]; exact (hby_cont a).add ih
    have hb₀_cont : Continuous (transform b₀) := hb₀_eq ▸ hsum_cont F
    have hb₀_nonneg : ∀ x : Θ, 0 ≤ transform b₀ x := fun x ↦ by
      rw [hb₀_eq]; exact Finset.sum_nonneg fun y _ ↦ hby_nonneg y x
    have hb₀_pos_K : ∀ x ∈ K, 0 < transform b₀ x := fun x hx ↦ by
      obtain ⟨y, hyF, hy_pos⟩ := Set.mem_iUnion₂.mp (hF_cov hx); rw [hb₀_eq]
      exact lt_of_lt_of_le hy_pos (Finset.single_le_sum (fun z _ ↦ hby_nonneg z x) hyF)
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hb₀_cont.continuousOn
    set c : ℝ := transform b₀ x₀
    have hc_pos : 0 < c := hb₀_pos_K x₀ hx₀K
    let b : 𝒜 := c⁻¹ • b₀
    have hb_eq : transform b = fun x ↦ c⁻¹ * transform b₀ x := by
      ext x; simp only [b, map_smul, Pi.smul_apply, smul_eq_mul]
    have hb_nonneg : ∀ x : Θ, 0 ≤ transform b x := fun x ↦ by
      rw [hb_eq]; exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (hb₀_nonneg x)
    have hb_cont : Continuous (transform b) := by rw [hb_eq]; exact continuous_const.mul hb₀_cont
    have hb_supp : HasCompactSupport (transform b) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (F.isCompact_biUnion fun y _ ↦ hby_supp y) fun x hx ↦ ?_
      have hx_sum : ∑ y ∈ F, transform (by_ y) x ≠ 0 :=
        fun h0 ↦ hx (by simp only [hb_eq, hb₀_eq, h0, mul_zero])
      obtain ⟨y, hyF, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_sum
      exact Set.mem_biUnion hyF (subset_tsupport _ hy_ne)
    have hb_ge_one : ∀ x ∈ K, 1 ≤ transform b x := fun x hx ↦ by
      rw [hb_eq]; calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc_pos.ne').symm
        _ ≤ c⁻¹ * transform b₀ x :=
          mul_le_mul_of_nonneg_left (hx₀_min hx) (inv_nonneg.mpr hc_pos.le)
    refine ⟨b, hb_nonneg, hb_cont.integrable_of_hasCompactSupport hb_supp, fun {δ} hδ ↦ ?_⟩
    let ψ : C(Θ, ℝ) := ⟨fun x ↦ φ x / max (transform b x) 1,
      φ.toContinuousMap.continuous.div (hb_cont.max continuous_const)
        fun x ↦ (lt_of_lt_of_le zero_lt_one (le_max_right (transform b x) 1)).ne'⟩
    obtain ⟨m, hm_A, hm_approx⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hA ψ hb_supp hδ
    let f₀ : 𝒜 := act m b
    have hf₀_eq : transform f₀ = fun x ↦ m x * transform b x := funext (hact m hm_A b)
    have hf₀_cont : Continuous (transform f₀) := by rw [hf₀_eq]; exact m.continuous.mul hb_cont
    have hf₀_supp : HasCompactSupport (transform f₀) := by rw [hf₀_eq]; exact hb_supp.mul_left
    refine ⟨f₀, hf₀_cont.integrable_of_hasCompactSupport hf₀_supp, fun θ ↦ ?_⟩
    by_cases hθ : θ ∈ tsupport (transform b)
    · have hψ_mul : ψ θ * transform b θ = φ θ := by
        change (φ θ / max (transform b θ) 1) * transform b θ = φ θ
        by_cases hθK : θ ∈ K
        · have hb1 := hb_ge_one θ hθK; rw [max_eq_left hb1]
          exact div_mul_cancel₀ (φ θ) (lt_of_lt_of_le zero_lt_one hb1).ne'
        · simp only [image_eq_zero_of_notMem_tsupport hθK, zero_div, zero_mul]
      have hle : |ψ θ - m θ| ≤ δ := by
        rw [abs_sub_comm]; exact (by simpa only [Real.norm_eq_abs] using hm_approx θ hθ : _ < δ).le
      calc |φ θ - transform f₀ θ|
          = |ψ θ - m θ| * transform b θ := by
              rw [hact m hm_A b θ, ← hψ_mul, ← sub_mul, abs_mul, abs_of_nonneg (hb_nonneg θ)]
        _ ≤ δ * transform b θ := mul_le_mul_of_nonneg_right hle (hb_nonneg θ)
    · have hb0 : transform b θ = 0 := image_eq_zero_of_notMem_tsupport hθ
      have hθK : θ ∉ K := fun hmem ↦ by linarith [hb_ge_one θ hmem, hb0]
      rw [hact m hm_A b θ, hb0, image_eq_zero_of_notMem_tsupport hθK]
      simp only [mul_zero, sub_self, abs_zero, le_refl]
  · have hK_empty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have h0_int : Integrable (transform 0) μ := by rw [map_zero]; exact integrable_zero Θ ℝ μ
    refine ⟨0, fun θ ↦ by simp only [map_zero, Pi.zero_apply, le_refl], h0_int,
      fun {_} _ ↦ ⟨0, h0_int, fun θ ↦ ?_⟩⟩
    have hφ0 : φ θ = 0 := image_eq_zero_of_notMem_tsupport (by simp [K, hK_empty])
    simp only [hφ0, map_zero, Pi.zero_apply, sub_self, abs_zero, mul_zero, le_refl]

/-- Corollary of `hasBarrierUniformDensity_of_separatesPoints_compactSupport`: a point-separating
multiplier subalgebra acting on local compactly supported barriers yields `IsSandwichDense`. -/
theorem isSandwichDense_of_separatesPoints_compactSupport {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] {A : Subalgebra ℝ C(Θ, ℝ)} (hA : A.SeparatesPoints)
    {act : C(Θ, ℝ) → 𝒜 → 𝒜}
    (hact : ∀ m ∈ A, ∀ (f : 𝒜) (θ : Θ), transform (act m f) θ = m θ * transform f θ)
    (hbarrier : ∀ θ : Θ, ∃ b : 𝒜, Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ (∀ x : Θ, 0 ≤ transform b x) ∧ 0 < transform b θ) :
    IsSandwichDense transform μ :=
  (hasBarrierUniformDensity_of_separatesPoints_compactSupport hA hact hbarrier).isSandwichDense

/-- Internal Urysohn helper producing compactly supported `[0, 1]` bump sandwiches inside a fixed
compact neighborhood `K'` of `closure Ω`. -/
private theorem exists_compactlySupported_sandwich_in_compact {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {Ω K' : Set Θ} (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    (hK' : IsCompact K') (hsub_K' : closure Ω ⊆ interior K') {ε : ℝ} (hε : 0 < ε) :
    ∃ φ_low φ_upp : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ_low θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
      (∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ) ∧
      Function.support φ_low ⊆ K' ∧ Function.support φ_upp ⊆ K' ∧
      ∫ θ, (φ_upp θ - φ_low θ) ∂μ < ε := by
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_enn : (ENNReal.ofReal δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  -- Step 1: Construct the upper compactly supported Urysohn bump `φ_upp ≥ Ω.indicator 1`.
  have hcl_meas : MeasurableSet (closure Ω) := isClosed_closure.measurableSet
  have hcl_lt_top : μ (closure Ω) < ⊤ := hΩ_compact.measure_lt_top
  obtain ⟨U₁, hcl_U₁, hU₁_open, _, hU₁_diff⟩ :=
    hcl_meas.exists_isOpen_sdiff_lt hcl_lt_top.ne hδ_enn
  set U : Set Θ := U₁ ∩ interior K'
  have hU_open : IsOpen U := hU₁_open.inter isOpen_interior
  have hcl_U : closure Ω ⊆ U := Set.subset_inter hcl_U₁ hsub_K'
  have hU_K' : U ⊆ K' := Set.inter_subset_right.trans interior_subset
  have hU_lt_top : μ U < ⊤ := (measure_mono hU_K').trans_lt hK'.measure_lt_top
  obtain ⟨g_upp, hg_upp_zero, hg_upp_one, hg_upp_Icc⟩ := exists_continuous_zero_one_of_isCompact
    hΩ_compact hU_open.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hcl_U)
  have hsupp_upp : Function.support (fun θ ↦ 1 - g_upp θ) ⊆ K' := by
    intro θ hθ
    by_contra hnotK'
    have hnotU : θ ∈ Uᶜ := fun hU ↦ hnotK' (hU_K' hU)
    have hval : g_upp θ = 1 := hg_upp_one hnotU
    exact hθ (by simp only [hval, sub_self])
  let φ_upp : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ 1 - g_upp θ, continuous_const.sub g_upp.continuous⟩,
      HasCompactSupport.of_support_subset_isCompact hK' hsupp_upp⟩
  have hφ_upp_nonneg : ∀ θ, 0 ≤ φ_upp θ := fun θ ↦ sub_nonneg.mpr (hg_upp_Icc θ).2
  have hφ_upp_le_one : ∀ θ, φ_upp θ ≤ 1 := fun θ ↦ sub_le_self 1 (hg_upp_Icc θ).1
  have hind_le_φ_upp : ∀ θ, Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ := by
    intro θ
    by_cases hθ : θ ∈ Ω
    · have hcl : θ ∈ closure Ω := subset_closure hθ
      have hval : g_upp θ = 0 := hg_upp_zero hcl
      change Ω.indicator (1 : Θ → ℝ) θ ≤ 1 - g_upp θ
      rw [Set.indicator_of_mem hθ, Pi.one_apply, hval, sub_zero]
    · rw [Set.indicator_of_notMem hθ]
      exact hφ_upp_nonneg θ
  have hφ_upp_le_U : ∀ θ, φ_upp θ ≤ U.indicator (1 : Θ → ℝ) θ := by
    intro θ
    by_cases hθ : θ ∈ U
    · rw [Set.indicator_of_mem hθ, Pi.one_apply]
      exact hφ_upp_le_one θ
    · have hval : g_upp θ = 1 := hg_upp_one hθ
      change 1 - g_upp θ ≤ U.indicator (1 : Θ → ℝ) θ
      rw [Set.indicator_of_notMem hθ, hval, sub_self]
  have hU_int : Integrable (U.indicator (1 : Θ → ℝ)) μ :=
    (integrableOn_const hU_lt_top.ne).integrable_indicator hU_open.measurableSet
  have hφ_upp_int : Integrable (⇑φ_upp) μ :=
    φ_upp.toContinuousMap.continuous.integrable_of_hasCompactSupport φ_upp.hasCompactSupport
  have hU_decomp : μ.real U = μ.real (closure Ω) + μ.real (U \ closure Ω) := by
    have hunion : closure Ω ∪ (U \ closure Ω) = U := Set.union_sdiff_cancel hcl_U
    have hdisj : Disjoint (closure Ω) (U \ closure Ω) := disjoint_sdiff_self_right
    have hdiff_meas : MeasurableSet (U \ closure Ω) := hU_open.measurableSet.diff hcl_meas
    have hdiff_lt : μ (U \ closure Ω) < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hU_lt_top
    conv_lhs => rw [Measure.real, ← hunion]
    rw [measure_union hdisj hdiff_meas, ENNReal.toReal_add hcl_lt_top.ne hdiff_lt.ne]
    rfl
  have hU_sdiff_lt : μ.real (U \ closure Ω) < δ := by
    have hlt_enn : μ (U \ closure Ω) < ENNReal.ofReal δ :=
      (measure_mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)).trans_lt hU₁_diff
    have hfin : μ (U \ closure Ω) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt hU_lt_top).ne
    simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt_enn
  have hφ_upp_integral_lt : (∫ θ, φ_upp θ ∂μ) < μ.real (closure Ω) + δ := by
    calc
      (∫ θ, φ_upp θ ∂μ) ≤ ∫ θ, U.indicator (1 : Θ → ℝ) θ ∂μ :=
        integral_mono hφ_upp_int hU_int hφ_upp_le_U
      _ = μ.real U := integral_indicator_one hU_open.measurableSet
      _ = μ.real (closure Ω) + μ.real (U \ closure Ω) := hU_decomp
      _ < μ.real (closure Ω) + δ := by linarith
  -- Step 2: Construct the lower compactly supported Urysohn bump `φ_low ≤ Ω.indicator 1`.
  have hint_meas : MeasurableSet (interior Ω) := isOpen_interior.measurableSet
  have hint_lt_top : μ (interior Ω) < ⊤ :=
    (measure_mono interior_subset_closure).trans_lt hcl_lt_top
  obtain ⟨K₀, hK₀_sub, hK₀_compact, hK₀_add⟩ :=
    hint_meas.exists_isCompact_lt_add hint_lt_top.ne hδ_enn
  obtain ⟨g_low, hg_low_zero, hg_low_one, hg_low_Icc⟩ := exists_continuous_zero_one_of_isCompact
    hK₀_compact isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hK₀_sub)
  have hsupp_low : Function.support (fun θ ↦ 1 - g_low θ) ⊆ K' := by
    intro θ hθ
    by_contra hnotK'
    have hnotInt : θ ∈ (interior Ω)ᶜ := fun hint ↦
      hnotK' (interior_subset (hsub_K' (interior_subset_closure hint)))
    have hval : g_low θ = 1 := hg_low_one hnotInt
    exact hθ (by simp only [hval, sub_self])
  let φ_low : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ 1 - g_low θ, continuous_const.sub g_low.continuous⟩,
      HasCompactSupport.of_support_subset_isCompact hK' hsupp_low⟩
  have hφ_low_nonneg : ∀ θ, 0 ≤ φ_low θ := fun θ ↦ sub_nonneg.mpr (hg_low_Icc θ).2
  have hφ_low_le_one : ∀ θ, φ_low θ ≤ 1 := fun θ ↦ sub_le_self 1 (hg_low_Icc θ).1
  have hφ_low_le_ind : ∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ := by
    intro θ
    by_cases hθ : θ ∈ interior Ω
    · rw [Set.indicator_of_mem (interior_subset hθ), Pi.one_apply]
      exact hφ_low_le_one θ
    · have hval : g_low θ = 1 := hg_low_one hθ
      change 1 - g_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ
      rw [hval, sub_self]
      by_cases hΩθ : θ ∈ Ω
      · rw [Set.indicator_of_mem hΩθ, Pi.one_apply]
        exact zero_le_one
      · rw [Set.indicator_of_notMem hΩθ]
  have hK₀_le_φ_low : ∀ θ, K₀.indicator (1 : Θ → ℝ) θ ≤ φ_low θ := by
    intro θ
    by_cases hθ : θ ∈ K₀
    · have hval : g_low θ = 0 := hg_low_zero hθ
      change K₀.indicator (1 : Θ → ℝ) θ ≤ 1 - g_low θ
      rw [Set.indicator_of_mem hθ, Pi.one_apply, hval, sub_zero]
    · rw [Set.indicator_of_notMem hθ]
      exact hφ_low_nonneg θ
  have hK₀_lt_top : μ K₀ < ⊤ := hK₀_compact.measure_lt_top
  have hK₀_int : Integrable (K₀.indicator (1 : Θ → ℝ)) μ :=
    (integrableOn_const hK₀_lt_top.ne).integrable_indicator hK₀_compact.isClosed.measurableSet
  have hφ_low_int : Integrable (⇑φ_low) μ :=
    φ_low.toContinuousMap.continuous.integrable_of_hasCompactSupport φ_low.hasCompactSupport
  have hint_lt_K₀ : μ.real (interior Ω) < μ.real K₀ + δ := by
    have hsum_ne_top : μ K₀ + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hK₀_lt_top.ne, ENNReal.ofReal_ne_top⟩
    have hreal := (ENNReal.toReal_lt_toReal hint_lt_top.ne hsum_ne_top).mpr hK₀_add
    rw [ENNReal.toReal_add hK₀_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le] at hreal
    exact hreal
  have hφ_low_integral_gt : μ.real (interior Ω) - δ < ∫ θ, φ_low θ ∂μ := by
    have hle : μ.real K₀ ≤ ∫ θ, φ_low θ ∂μ := by
      rw [← integral_indicator_one hK₀_compact.isClosed.measurableSet]
      exact integral_mono hK₀_int hφ_low_int hK₀_le_φ_low
    linarith
  -- Step 3: Combine via `μ.real (closure Ω) = μ.real (interior Ω)` on continuity sets.
  have hcl_eq_int : μ.real (closure Ω) = μ.real (interior Ω) := by
    rw [← hΩ_cont.measureReal_eq_closure, ← hΩ_cont.measureReal_eq_interior]
  refine ⟨φ_low, φ_upp, hφ_low_nonneg, hφ_upp_le_one,
    fun θ ↦ ⟨hφ_low_le_ind θ, hind_le_φ_upp θ⟩, hsupp_low, hsupp_upp, ?_⟩
  rw [integral_sub hφ_upp_int hφ_low_int]
  have hsum_δ : δ + δ = ε := add_halves ε
  linarith

/-- **Urysohn Continuity-Set Bump Theorem**: on a locally compact Hausdorff Borel space `(Θ, μ)`
with an outer-regular and compact-inner-regular Radon measure `μ`, every relatively compact
`μ`-continuity set `Ω` (`IsCompact (closure Ω)`, `IsContinuitySet μ Ω`) admits `[0, 1]`-valued
continuous compactly supported lower and upper bump approximations `φ_low, φ_upp ∈ C_c(Θ, ℝ)`
with `φ_low ≤ Ω.indicator 1 ≤ φ_upp` and `∫ (φ_upp - φ_low) dμ < ε`. -/
theorem exists_compactlySupported_sandwich_indicator_one {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ_low φ_upp : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ_low θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
      (∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ) ∧
      ∫ θ, (φ_upp θ - φ_low θ) ∂μ < ε := by
  obtain ⟨K', hK', hsub_K'⟩ := exists_compact_superset hΩ_compact
  obtain ⟨φ_low, φ_upp, hnonneg, hle_one, hbrack, _, _, hgap⟩ :=
    exists_compactlySupported_sandwich_in_compact μ hΩ_compact hΩ_cont hK' hsub_K' hε
  exact ⟨φ_low, φ_upp, hnonneg, hle_one, hbrack, hgap⟩

/-- Internal helper sandwiching `Ω.indicator g` for a nonnegative continuous weight `g ≥ 0` on a
relatively compact `μ`-continuity set `Ω`. -/
private theorem exists_compactlySupported_sandwich_indicator_nonneg {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {g : Θ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ θ, 0 ≤ g θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich (compactlySupportedToFun Θ) μ (Ω.indicator g), s.gap < ε := by
  obtain ⟨K', hK', hsub_K'⟩ := exists_compact_superset hΩ_compact
  obtain ⟨M₀, hM₀⟩ := hK'.exists_bound_of_continuousOn hg_cont.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨φ_low, φ_upp, hφ_low_nonneg, _, hbrack, hsupp_low, hsupp_upp, hgap⟩ :=
    exists_compactlySupported_sandwich_in_compact μ hΩ_compact hΩ_cont hK' hsub_K'
      (div_pos hε hM_pos)
  let ψ_low : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ φ_low θ * g θ, φ_low.toContinuousMap.continuous.mul hg_cont⟩,
      φ_low.hasCompactSupport.mul_right⟩
  let ψ_upp : CompactlySupportedContinuousMap Θ ℝ :=
    ⟨⟨fun θ ↦ φ_upp θ * g θ, φ_upp.toContinuousMap.continuous.mul hg_cont⟩,
      φ_upp.hasCompactSupport.mul_right⟩
  refine ⟨{
    lower := ψ_low
    upper := ψ_upp
    lower_le := fun θ ↦ by
      change φ_low θ * g θ ≤ Ω.indicator g θ
      by_cases hθ : θ ∈ Ω
      · rw [Set.indicator_of_mem hθ]
        have h1 : φ_low θ ≤ 1 := by
          have := (hbrack θ).1
          rw [Set.indicator_of_mem hθ, Pi.one_apply] at this
          exact this
        calc
          φ_low θ * g θ ≤ 1 * g θ := mul_le_mul_of_nonneg_right h1 (hg_nonneg θ)
          _ = g θ := one_mul (g θ)
      · rw [Set.indicator_of_notMem hθ]
        have h0 : φ_low θ = 0 := by
          have hle := (hbrack θ).1
          rw [Set.indicator_of_notMem hθ] at hle
          exact le_antisymm hle (hφ_low_nonneg θ)
        rw [h0, zero_mul]
    le_upper := fun θ ↦ by
      change Ω.indicator g θ ≤ φ_upp θ * g θ
      by_cases hθ : θ ∈ Ω
      · rw [Set.indicator_of_mem hθ]
        have h1 : 1 ≤ φ_upp θ := by
          have := (hbrack θ).2
          rw [Set.indicator_of_mem hθ, Pi.one_apply] at this
          exact this
        calc
          g θ = 1 * g θ := (one_mul (g θ)).symm
          _ ≤ φ_upp θ * g θ := mul_le_mul_of_nonneg_right h1 (hg_nonneg θ)
      · rw [Set.indicator_of_notMem hθ]
        have h0 : 0 ≤ φ_upp θ := by
          have := (hbrack θ).2
          rw [Set.indicator_of_notMem hθ] at this
          exact this
        exact mul_nonneg h0 (hg_nonneg θ)
    integrable_lower :=
      ψ_low.toContinuousMap.continuous.integrable_of_hasCompactSupport ψ_low.hasCompactSupport
    integrable_upper :=
      ψ_upp.toContinuousMap.continuous.integrable_of_hasCompactSupport ψ_upp.hasCompactSupport
  }, ?_⟩
  have hpt : ∀ θ, (φ_upp θ * g θ - φ_low θ * g θ) ≤ M * (φ_upp θ - φ_low θ) := by
    intro θ
    have hdiff_nonneg : 0 ≤ φ_upp θ - φ_low θ :=
      sub_nonneg.mpr ((hbrack θ).1.trans (hbrack θ).2)
    by_cases hθK : θ ∈ K'
    · have hgM₀ : g θ ≤ M₀ :=
        (le_abs_self (g θ)).trans (by simpa [Real.norm_eq_abs] using hM₀ θ hθK)
      have hgM : g θ ≤ M := hgM₀.trans ((le_max_left M₀ 0).trans (by linarith))
      calc
        φ_upp θ * g θ - φ_low θ * g θ = (φ_upp θ - φ_low θ) * g θ := by ring
        _ ≤ (φ_upp θ - φ_low θ) * M := mul_le_mul_of_nonneg_left hgM hdiff_nonneg
        _ = M * (φ_upp θ - φ_low θ) := mul_comm _ _
    · have h0_upp : φ_upp θ = 0 := Function.notMem_support.mp (fun hs ↦ hθK (hsupp_upp hs))
      have h0_low : φ_low θ = 0 := Function.notMem_support.mp (fun hs ↦ hθK (hsupp_low hs))
      simp only [h0_upp, h0_low, zero_mul, sub_self, mul_zero, le_refl]
  have hφ_sub_int : Integrable (fun θ ↦ φ_upp θ - φ_low θ) μ :=
    (φ_upp.toContinuousMap.continuous.integrable_of_hasCompactSupport φ_upp.hasCompactSupport).sub
      (φ_low.toContinuousMap.continuous.integrable_of_hasCompactSupport φ_low.hasCompactSupport)
  have hψ_sub_int : Integrable (fun θ ↦ φ_upp θ * g θ - φ_low θ * g θ) μ :=
    (ψ_upp.toContinuousMap.continuous.integrable_of_hasCompactSupport ψ_upp.hasCompactSupport).sub
      (ψ_low.toContinuousMap.continuous.integrable_of_hasCompactSupport ψ_low.hasCompactSupport)
  calc
    (∫ θ, (φ_upp θ * g θ - φ_low θ * g θ) ∂μ)
      ≤ ∫ θ, M * (φ_upp θ - φ_low θ) ∂μ := integral_mono hψ_sub_int (hφ_sub_int.const_mul M) hpt
    _ = M * ∫ θ, (φ_upp θ - φ_low θ) ∂μ := integral_const_mul M _
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hgap hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Weighted Urysohn Continuity-Set Bump Theorem**: for every relatively compact `μ`-continuity
set `Ω` and every continuous weight `w : Θ → ℝ`, `Ω.indicator w` admits `ε`-tight `C_c(Θ, ℝ)`
upper and lower majorants. -/
theorem exists_compactlySupported_sandwich_indicator_continuous {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {w : Θ → ℝ} (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich (compactlySupportedToFun Θ) μ (Ω.indicator w), s.gap < ε := by
  let w_pos : Θ → ℝ := fun θ ↦ max (w θ) 0
  let w_neg : Θ → ℝ := fun θ ↦ max (-w θ) 0
  have hw_pos_cont : Continuous w_pos := hw.max continuous_const
  have hw_neg_cont : Continuous w_neg := hw.neg.max continuous_const
  obtain ⟨s₁, hs₁⟩ := exists_compactlySupported_sandwich_indicator_nonneg μ hΩ_compact hΩ_cont
    hw_pos_cont (fun θ ↦ le_max_right _ _) (half_pos hε)
  obtain ⟨s₂, hs₂⟩ := exists_compactlySupported_sandwich_indicator_nonneg μ hΩ_compact hΩ_cont
    hw_neg_cont (fun θ ↦ le_max_right _ _) (half_pos hε)
  have hdecomp : Ω.indicator w = Ω.indicator w_pos - Ω.indicator w_neg := by
    ext θ
    by_cases hθ : θ ∈ Ω
    · simp only [Set.indicator_of_mem hθ, Pi.sub_apply, w_pos, w_neg]
      rcases le_total 0 (w θ) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    · simp only [Set.indicator_of_notMem hθ, Pi.sub_apply, sub_zero]
  rw [hdecomp]
  refine ⟨s₁.sub s₂, ?_⟩
  rw [AdmissibleSandwich.gap_sub]
  linarith

/-- **Sauvageot's Admissible Spectral Sandwich Theorem (Weighted Form)**: if an admissible
spectral transform `transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)` is `L¹(μ)`-sandwich-dense, then for every
relatively compact `μ`-continuity set `Ω` and every continuous weight `w : Θ → ℝ`, `Ω.indicator w`
admits `ε`-tight admissible upper and lower spectral majorants `(f⁻, f⁺)` in `𝒜`. -/
theorem IsSandwichDense.exists_admissibleSandwich_indicator_continuous {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ Ω) {w : Θ → ℝ} (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ (Ω.indicator w), s.gap < ε := by
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨sc, hsc⟩ := exists_compactlySupported_sandwich_indicator_continuous μ hΩ_compact
    hΩ_cont hw hε3
  obtain ⟨s_low, hs_low⟩ := hdense sc.lower hε3
  obtain ⟨s_upp, hs_upp⟩ := hdense sc.upper hε3
  refine ⟨AdmissibleSandwich.trans sc.lower_le sc.le_upper s_low s_upp, ?_⟩
  calc
    (AdmissibleSandwich.trans sc.lower_le sc.le_upper s_low s_upp).gap
      ≤ (∫ θ, ((compactlySupportedToFun Θ sc.upper) θ -
          (compactlySupportedToFun Θ sc.lower) θ) ∂μ) + s_low.gap + s_upp.gap :=
        AdmissibleSandwich.gap_trans_le sc.lower_le sc.le_upper sc.integrable_lower
          sc.integrable_upper s_low s_upp
    _ = sc.gap + s_low.gap + s_upp.gap := rfl
    _ < ε := by linarith

/-- **Sauvageot's Admissible Spectral Sandwich Theorem (Characteristic Indicator Form)**: if
`transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)` is `L¹(μ)`-sandwich-dense, then every relatively compact
`μ`-continuity set `Ω` admits `ε`-tight admissible majorants `(f⁻, f⁺)` for `Ω.indicator 1`. -/
theorem IsSandwichDense.exists_admissibleSandwich_indicator_one {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ (Ω.indicator 1), s.gap < ε :=
  hdense.exists_admissibleSandwich_indicator_continuous hΩ_compact hΩ_cont
    (w := (1 : Θ → ℝ)) continuous_const hε

end UrysohnSandwich

/-! ### 4. Sauvageot's Asymptotic Equidistribution and Trace-Limit Theorems -/

section AsymptoticEquidistribution

/-- Abstract squeeze principle for admissible spectral sandwiches: if a sequence
`I : ℕ → 𝒜 →ₗ[ℝ] ℝ` converges to `∫ transform f dμ` on `μ`-integrable admissible test elements and
brackets a sequence `L : ℕ → ℝ` up to `o(1)` errors on every admissible sandwich of `g`, and `g`
admits arbitrarily tight admissible sandwiches, then `L n → ∫ g dμ`. -/
theorem tendsto_of_admissibleSandwich_family {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (hg : AEStronglyMeasurable g μ) (I : ℕ → 𝒜 →ₗ[ℝ] ℝ) (L : ℕ → ℝ)
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ I n f) atTop (𝓝 (∫ θ, transform f θ ∂μ)))
    (hmono : ∀ s : AdmissibleSandwich transform μ g, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, I n s.lower - r n ≤ L n ∧ L n ≤ I n s.upper + r n)
    (htight : ∀ {ε : ℝ}, 0 < ε → ∃ s : AdmissibleSandwich transform μ g, s.gap < ε) :
    Tendsto L atTop (𝓝 (∫ θ, g θ ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨s, hs_gap⟩ := htight hε3
  obtain ⟨r, hr_lim, hr_brack⟩ := hmono s
  have hIl := s.integral_lower_le hg
  have hIu := s.integral_le_upper hg
  have hgap_sub := s.gap_eq_sub
  have hlim_low : ∀ᶠ n in atTop,
      dist (I n s.lower) (∫ θ, transform s.lower θ ∂μ) < ε / 3 :=
    Metric.tendsto_nhds.mp (htrace s.lower s.integrable_lower) (ε / 3) hε3
  have hlim_upp : ∀ᶠ n in atTop,
      dist (I n s.upper) (∫ θ, transform s.upper θ ∂μ) < ε / 3 :=
    Metric.tendsto_nhds.mp (htrace s.upper s.integrable_upper) (ε / 3) hε3
  have hlim_r : ∀ᶠ n in atTop, dist (r n) 0 < ε / 3 :=
    Metric.tendsto_nhds.mp hr_lim (ε / 3) hε3
  filter_upwards [hr_brack, hlim_low, hlim_upp, hlim_r] with n hbr hlow hupp hr
  rw [Real.dist_eq] at hlow hupp hr ⊢
  rw [sub_zero] at hr
  have hlow' := (abs_lt.mp hlow).1
  have hupp' := (abs_lt.mp hupp).2
  have hr' := (abs_lt.mp hr).2
  refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith [hbr.1, hbr.2]

/-- Asymptotic positivity of a sequence of linear functionals `J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ` on
nonnegative differences `(g - transform f)` and `(transform f - g)`. -/
def IsAsymptoticallyPositiveOn {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ) (g : Θ → ℝ) : Prop :=
  (∀ f : 𝒜, (∀ θ, transform f θ ≤ g θ) → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, J n (transform f) - r n ≤ J n g) ∧
  (∀ f : 𝒜, (∀ θ, g θ ≤ transform f θ) → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, J n g ≤ J n (transform f) + r n)

/-- Exact positivity (`0 ≤ h → 0 ≤ J n h`) implies `IsAsymptoticallyPositiveOn` with zero error
for every target function `g : Θ → ℝ`. -/
theorem isAsymptoticallyPositiveOn_of_nonneg {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ (n : ℕ) (h : Θ → ℝ), (∀ θ, 0 ≤ h θ) → 0 ≤ J n h) (g : Θ → ℝ) :
    IsAsymptoticallyPositiveOn transform J g := by
  refine ⟨fun f hle ↦ ⟨0, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩,
    fun f hle ↦ ⟨0, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩⟩
  · simp only [Pi.zero_apply, sub_zero]
    have h0 : 0 ≤ J n (g - transform f) := hpos n _ (fun θ ↦ sub_nonneg.mpr (hle θ))
    rw [map_sub] at h0
    linarith
  · simp only [Pi.zero_apply, add_zero]
    have h0 : 0 ≤ J n (transform f - g) := hpos n _ (fun θ ↦ sub_nonneg.mpr (hle θ))
    rw [map_sub] at h0
    linarith

/-- **Sauvageot's Trace-Limit Theorem for Linear Functionals (Weighted Form)**: if `transform` is
`L¹(μ)`-sandwich-dense and `J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ` converges to `∫ · dμ` on admissible
transforms and is asymptotically positive on `Ω.indicator w`, then for every relatively compact
measurable `μ`-continuity set `Ω` and continuous weight `w : Θ → ℝ`,
`J n (Ω.indicator w) → ∫ θ in Ω, w θ ∂μ`. -/
theorem sauvageot_tendsto_linearFunctional_indicator_continuous {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {w : Θ → ℝ} (hw : Continuous w) {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : IsAsymptoticallyPositiveOn transform J (Ω.indicator w))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ J n (transform f)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ J n (Ω.indicator w)) atTop (𝓝 (∫ θ in Ω, w θ ∂μ)) := by
  rw [← integral_indicator hΩ_meas]
  refine tendsto_of_admissibleSandwich_family (hw.aestronglyMeasurable.indicator hΩ_meas)
    (fun n ↦ (J n).comp transform) (fun n ↦ J n (Ω.indicator w)) htrace (fun s ↦ ?_)
    (fun {ε} hε ↦ hdense.exists_admissibleSandwich_indicator_continuous hΩ_compact hΩ_cont hw hε)
  obtain ⟨r₁, hr₁_lim, hr₁⟩ := hpos.1 s.lower s.lower_le
  obtain ⟨r₂, hr₂_lim, hr₂⟩ := hpos.2 s.upper s.le_upper
  refine ⟨fun n ↦ |r₁ n| + |r₂ n|, by simpa using hr₁_lim.abs.add hr₂_lim.abs, ?_⟩
  filter_upwards [hr₁, hr₂] with n h₁ h₂
  simp only [LinearMap.comp_apply]
  exact ⟨by linarith [le_abs_self (r₁ n), abs_nonneg (r₂ n)],
    by linarith [le_abs_self (r₂ n), abs_nonneg (r₁ n)]⟩

/-- **Sauvageot's Trace-Limit Theorem for Linear Functionals (Continuity-Set Form)**: under the
hypotheses of `sauvageot_tendsto_linearFunctional_indicator_continuous` for `w = 1`,
`J n (Ω.indicator 1) → μ.real Ω`. -/
theorem sauvageot_tendsto_linearFunctional_indicator_one {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : IsAsymptoticallyPositiveOn transform J (Ω.indicator 1))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ J n (transform f)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ J n (Ω.indicator 1)) atTop (𝓝 (μ.real Ω)) := by
  have h := sauvageot_tendsto_linearFunctional_indicator_continuous hdense hΩ_meas hΩ_compact
    hΩ_cont (w := (1 : Θ → ℝ)) continuous_const hpos htrace
  rwa [← integral_indicator hΩ_meas, integral_indicator_one hΩ_meas] at h

/-- **Quantitative Single-Level Set-Integral Sandwich Bound**: for any measure `ν : Measure Θ` on
which the endpoints of an admissible sandwich `s` of `Ω.indicator w` are integrable, `∫_Ω w dν` is
bounded below by `∫ transform s.lower dν` and above by `∫ transform s.upper dν`. -/
theorem setIntegral_bounds_of_admissibleSandwich {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ ν : Measure Θ} {Ω : Set Θ}
    (hΩ_meas : MeasurableSet Ω) {w : Θ → ℝ} (hw : AEStronglyMeasurable w ν)
    (s : AdmissibleSandwich transform μ (Ω.indicator w))
    (hlow_ν : Integrable (transform s.lower) ν) (hupp_ν : Integrable (transform s.upper) ν) :
    (∫ θ, transform s.lower θ ∂ν) ≤ (∫ θ in Ω, w θ ∂ν) ∧
      (∫ θ in Ω, w θ ∂ν) ≤ ∫ θ, transform s.upper θ ∂ν := by
  let sν : AdmissibleSandwich transform ν (Ω.indicator w) :=
    ⟨s.lower, s.upper, s.lower_le, s.le_upper, hlow_ν, hupp_ν⟩
  have hind : AEStronglyMeasurable (Ω.indicator w) ν := hw.indicator hΩ_meas
  rw [← integral_indicator hΩ_meas]
  exact ⟨sν.integral_lower_le hind, sν.integral_le_upper hind⟩

/-- **Quantitative Single-Level Measure Sandwich Bound**: for any measure `ν : Measure Θ` on which
the endpoints of an admissible sandwich `s` of `Ω.indicator 1` are integrable,
`∫ transform s.lower dν ≤ ν.real Ω ≤ ∫ transform s.upper dν`. -/
theorem measureReal_bounds_of_admissibleSandwich {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ ν : Measure Θ} {Ω : Set Θ}
    (hΩ_meas : MeasurableSet Ω) (s : AdmissibleSandwich transform μ (Ω.indicator 1))
    (hlow_ν : Integrable (transform s.lower) ν) (hupp_ν : Integrable (transform s.upper) ν) :
    (∫ θ, transform s.lower θ ∂ν) ≤ ν.real Ω ∧ ν.real Ω ≤ ∫ θ, transform s.upper θ ∂ν := by
  have h := setIntegral_bounds_of_admissibleSandwich hΩ_meas
    (w := (1 : Θ → ℝ)) aestronglyMeasurable_const s hlow_ν hupp_ν
  rwa [← integral_indicator hΩ_meas, integral_indicator_one hΩ_meas] at h

/-- **Sauvageot's Plancherel Equidistribution Theorem (Weighted Measure-Sequence Form)**: let
`ν : ℕ → Measure Θ` be a sequence of measures on a locally compact Hausdorff Borel space `(Θ, μ)`
such that for every `μ`-integrable admissible test element `f ∈ 𝒜`, `transform f` is eventually
`ν n`-integrable and `∫ transform f d(ν n) → ∫ transform f dμ`. If `transform` is
`L¹(μ)`-sandwich-dense, then for every relatively compact measurable `μ`-continuity set `Ω` and
every continuous weight `w : Θ → ℝ`, `∫_Ω w d(ν n) → ∫_Ω w dμ`. -/
theorem sauvageot_tendsto_setIntegral_of_isContinuitySet {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {w : Θ → ℝ} (hw : Continuous w) {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜, Integrable (transform f) μ → ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop (𝓝 (∫ θ in Ω, w θ ∂μ)) := by
  rw [← integral_indicator hΩ_meas, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, hs_gap⟩ :=
    hdense.exists_admissibleSandwich_indicator_continuous hΩ_compact hΩ_cont hw hε2
  have hg_meas : AEStronglyMeasurable (Ω.indicator w) μ := hw.aestronglyMeasurable.indicator hΩ_meas
  have hIl := s.integral_lower_le hg_meas
  have hIu := s.integral_le_upper hg_meas
  have hgap_sub := s.gap_eq_sub
  have hlim_low : ∀ᶠ n in atTop,
      dist (∫ θ, transform s.lower θ ∂(ν n)) (∫ θ, transform s.lower θ ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (htrace s.lower s.integrable_lower) (ε / 2) hε2
  have hlim_upp : ∀ᶠ n in atTop,
      dist (∫ θ, transform s.upper θ ∂(ν n)) (∫ θ, transform s.upper θ ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (htrace s.upper s.integrable_upper) (ε / 2) hε2
  filter_upwards [hint s.lower s.integrable_lower, hint s.upper s.integrable_upper,
    hlim_low, hlim_upp] with n hlow_int hupp_int hlow hupp
  have hbds := setIntegral_bounds_of_admissibleSandwich hΩ_meas hw.aestronglyMeasurable s
    hlow_int hupp_int
  rw [Real.dist_eq] at hlow hupp ⊢
  have hlow' := (abs_lt.mp hlow).1
  have hupp' := (abs_lt.mp hupp).2
  refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith [hbds.1, hbds.2]

/-- **Sauvageot's Plancherel Equidistribution Theorem (Measure Continuity-Set Form)**: under the
hypotheses of `sauvageot_tendsto_setIntegral_of_isContinuitySet`, `(ν n).real Ω → μ.real Ω` for
every relatively compact measurable `μ`-continuity set `Ω`. -/
theorem sauvageot_tendsto_measureReal_of_isContinuitySet {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜, Integrable (transform f) μ → ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ (ν n).real Ω) atTop (𝓝 (μ.real Ω)) := by
  have h := sauvageot_tendsto_setIntegral_of_isContinuitySet hdense hΩ_meas hΩ_compact hΩ_cont
    (w := (1 : Θ → ℝ)) continuous_const hint htrace
  have hfun : (fun n ↦ ∫ θ in Ω, (1 : Θ → ℝ) θ ∂(ν n)) = fun n ↦ (ν n).real Ω := by
    ext n
    rw [← integral_indicator hΩ_meas, integral_indicator_one hΩ_meas]
  have hlim : (∫ θ in Ω, (1 : Θ → ℝ) θ ∂μ) = μ.real Ω := by
    rw [← integral_indicator hΩ_meas, integral_indicator_one hΩ_meas]
  rwa [hfun, hlim] at h

/-- **Unconditional `C_c(Θ, ℝ)` Continuity-Set Weighted Equidistribution** (Sauvageot 1997,
Corollaire 7.4): on any locally compact Hausdorff Borel Radon space `(Θ, μ)`, convergence of
`ν : ℕ → Measure Θ` to `μ` on `C_c(Θ, ℝ)` implies `∫_Ω w d(ν n) → ∫_Ω w dμ` on every relatively
compact measurable set `Ω` with `μ (frontier Ω) = 0` and every continuous `w : Θ → ℝ`. -/
theorem sauvageot_tendsto_setIntegral_compactlySupported {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ (frontier Ω) = 0) {w : Θ → ℝ} (hw : Continuous w) {ν : ℕ → Measure Θ}
    (hint : ∀ φ : CompactlySupportedContinuousMap Θ ℝ, ∀ᶠ n in atTop, Integrable (⇑φ) (ν n))
    (htrace : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      Tendsto (fun n ↦ ∫ θ, φ θ ∂(ν n)) atTop (𝓝 (∫ θ, φ θ ∂μ))) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop (𝓝 (∫ θ in Ω, w θ ∂μ)) :=
  sauvageot_tendsto_setIntegral_of_isContinuitySet (isSandwichDense_compactlySupported μ)
    hΩ_meas hΩ_compact hΩ_frontier hw (fun φ _ ↦ hint φ) (fun φ _ ↦ htrace φ)

/-- **Unconditional `C_c(Θ, ℝ)` Continuity-Set Measure Equidistribution** (Sauvageot 1997,
Corollaire 7.4): convergence of `ν : ℕ → Measure Θ` to `μ` on `C_c(Θ, ℝ)` implies
`(ν n).real Ω → μ.real Ω` whenever `Ω` is measurable, `closure Ω` is compact, and
`μ (frontier Ω) = 0`. -/
theorem sauvageot_tendsto_measureReal_compactlySupported {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ (frontier Ω) = 0) {ν : ℕ → Measure Θ}
    (hint : ∀ φ : CompactlySupportedContinuousMap Θ ℝ, ∀ᶠ n in atTop, Integrable (⇑φ) (ν n))
    (htrace : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      Tendsto (fun n ↦ ∫ θ, φ θ ∂(ν n)) atTop (𝓝 (∫ θ, φ θ ∂μ))) :
    Tendsto (fun n ↦ (ν n).real Ω) atTop (𝓝 (μ.real Ω)) :=
  sauvageot_tendsto_measureReal_of_isContinuitySet (isSandwichDense_compactlySupported μ)
    hΩ_meas hΩ_compact hΩ_frontier (fun φ _ ↦ hint φ) (fun φ _ ↦ htrace φ)

/-- **Sauvageot's Positive Linear-Functional Trace-Limit Theorem** (*Compositio Math.* 108, 1997,
§7, Théorème 7.3): from point-separating multipliers `A ⊆ C(Θ, ℝ)`, local compactly supported
barriers in `𝒜`, and genuine positivity `0 ≤ h → 0 ≤ J n h`, trace convergence on `transform(𝒜)`
yields `J n (Ω.indicator w) → ∫_Ω w dμ` on every relatively compact measurable set `Ω` with
`μ (frontier Ω) = 0`. -/
theorem sauvageot_tendsto_posLinearFunctional_of_separatesPoints_compactSupport {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {A : Subalgebra ℝ C(Θ, ℝ)} (hA : A.SeparatesPoints) {act : C(Θ, ℝ) → 𝒜 → 𝒜}
    (hact : ∀ m ∈ A, ∀ (f : 𝒜) (θ : Θ), transform (act m f) θ = m θ * transform f θ)
    (hbarrier : ∀ θ : Θ, ∃ b : 𝒜, Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ (∀ x : Θ, 0 ≤ transform b x) ∧ 0 < transform b θ)
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ (frontier Ω) = 0) {w : Θ → ℝ} (hw : Continuous w)
    {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ} (hpos : ∀ (n : ℕ) (h : Θ → ℝ), (∀ θ, 0 ≤ h θ) → 0 ≤ J n h)
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ J n (transform f)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ J n (Ω.indicator w)) atTop (𝓝 (∫ θ in Ω, w θ ∂μ)) :=
  sauvageot_tendsto_linearFunctional_indicator_continuous
    (isSandwichDense_of_separatesPoints_compactSupport hA hact hbarrier)
    hΩ_meas hΩ_compact hΩ_frontier hw (isAsymptoticallyPositiveOn_of_nonneg transform hpos _)
    htrace

/-- **Sauvageot's Plancherel Equidistribution Theorem (Weighted Multiplier-Barrier Form)**
(*Compositio Math.* 108, 1997, §7, Théorème 7.3 & Corollaire 7.4): under point-separating
multipliers `A ⊆ C(Θ, ℝ)` and local compactly supported barriers in `𝒜`, convergence of `ν n` to
`μ` on integrable transforms implies `∫_Ω w d(ν n) → ∫_Ω w dμ` whenever `μ (frontier Ω) = 0`. -/
theorem sauvageot_tendsto_setIntegral_of_separatesPoints_compactSupport {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {A : Subalgebra ℝ C(Θ, ℝ)} (hA : A.SeparatesPoints) {act : C(Θ, ℝ) → 𝒜 → 𝒜}
    (hact : ∀ m ∈ A, ∀ (f : 𝒜) (θ : Θ), transform (act m f) θ = m θ * transform f θ)
    (hbarrier : ∀ θ : Θ, ∃ b : 𝒜, Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ (∀ x : Θ, 0 ≤ transform b x) ∧ 0 < transform b θ)
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ (frontier Ω) = 0) {w : Θ → ℝ} (hw : Continuous w) {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜, Integrable (transform f) μ → ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop (𝓝 (∫ θ in Ω, w θ ∂μ)) :=
  sauvageot_tendsto_setIntegral_of_isContinuitySet
    (isSandwichDense_of_separatesPoints_compactSupport hA hact hbarrier)
    hΩ_meas hΩ_compact hΩ_frontier hw hint htrace

/-- **Sauvageot's Plancherel Equidistribution Theorem (Continuity-Set Measure Form)** (*Compositio
Math.* 108, 1997, §7, Corollaire 7.4): under point-separating multipliers `A ⊆ C(Θ, ℝ)` and local
compactly supported barriers in `𝒜`, `(ν n).real Ω → μ.real Ω` on every relatively compact
measurable set `Ω` with `μ (frontier Ω) = 0`. -/
theorem sauvageot_tendsto_measureReal_of_separatesPoints_compactSupport {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    {A : Subalgebra ℝ C(Θ, ℝ)} (hA : A.SeparatesPoints) {act : C(Θ, ℝ) → 𝒜 → 𝒜}
    (hact : ∀ m ∈ A, ∀ (f : 𝒜) (θ : Θ), transform (act m f) θ = m θ * transform f θ)
    (hbarrier : ∀ θ : Θ, ∃ b : 𝒜, Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ (∀ x : Θ, 0 ≤ transform b x) ∧ 0 < transform b θ)
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ (frontier Ω) = 0) {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜, Integrable (transform f) μ → ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ (ν n).real Ω) atTop (𝓝 (μ.real Ω)) :=
  sauvageot_tendsto_measureReal_of_isContinuitySet
    (isSandwichDense_of_separatesPoints_compactSupport hA hact hbarrier)
    hΩ_meas hΩ_compact hΩ_frontier hint htrace

end AsymptoticEquidistribution

/-! ### 5. Concrete Ground Realizations and Boundary Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- **Concrete Non-Vacuity Realization on `(ℝ, volume)`**: the compact interval `Ω = [0, 1] ⊆ ℝ`
is a Lebesgue continuity set of real measure `1`, admits `ε`-tight `C_c(ℝ, ℝ)` spectral sandwiches
for every `ε > 0`, and satisfies Sauvageot equidistribution `(ν n).real [0, 1] → 1` along the
non-stationary Radon measure sequence `ν n = (1 + (n + 1)⁻¹) • volume`. -/
theorem exists_leb_unitInterval_sauvageot_equidistribution :
    ∃ (Ω : Set ℝ) (ν : ℕ → Measure ℝ),
      MeasurableSet Ω ∧ IsCompact (closure Ω) ∧ IsContinuitySet (volume : Measure ℝ) Ω ∧
      (volume : Measure ℝ).real Ω = 1 ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) volume (Ω.indicator 1), s.gap < ε) ∧
      (∀ n : ℕ, (ν n).real Ω ≠ (volume : Measure ℝ).real Ω) ∧
      Tendsto (fun n ↦ (ν n).real Ω) atTop (𝓝 ((volume : Measure ℝ).real Ω)) := by
  let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  let ν : ℕ → Measure ℝ := fun n ↦ ENNReal.ofReal (c n) • (volume : Measure ℝ)
  have hΩ_compact : IsCompact (closure Ω) := by rw [closure_Icc]; exact isCompact_Icc
  have hΩ_cont : IsContinuitySet (volume : Measure ℝ) Ω := by
    rw [IsContinuitySet, frontier_Icc zero_le_one]
    exact measure_union_null (s := {0}) (t := {1}) Real.volume_singleton Real.volume_singleton
  have hΩ_vol : (volume : Measure ℝ).real Ω = 1 := by
    simp only [Ω, Measure.real, Real.volume_Icc]; norm_num
  have hdense := isSandwichDense_compactlySupported (volume : Measure ℝ)
  have hc_pos : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by positivity
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨Ω, ν, measurableSet_Icc, hΩ_compact, hΩ_cont, hΩ_vol,
    fun {ε} hε ↦ hdense.exists_admissibleSandwich_indicator_one hΩ_compact hΩ_cont hε,
    fun n ↦ ?_, ?_⟩
  · have hval : (ν n).real Ω = c n := by
      change (ENNReal.ofReal (c n) • (volume : Measure ℝ)).real (Set.Icc (0 : ℝ) 1) = c n
      rw [Measure.real, smul_apply, smul_eq_mul, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
        mul_one, ENNReal.toReal_ofReal (hc_pos n)]
    rw [hval, hΩ_vol]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith [show c n = 1 + 1 / ((n : ℝ) + 1) from rfl]
  · refine sauvageot_tendsto_measureReal_compactlySupported measurableSet_Icc hΩ_compact hΩ_cont
      (fun f ↦ Eventually.of_forall fun _ ↦
        (f.toContinuousMap.continuous.integrable_of_hasCompactSupport
          f.hasCompactSupport).smul_measure ENNReal.ofReal_ne_top)
      fun f ↦ ?_
    have hfun : (fun n ↦ ∫ θ, f θ ∂(ν n)) = fun n ↦ c n * ∫ θ, f θ ∂(volume : Measure ℝ) := by
      ext n; rw [integral_smul_measure, ENNReal.toReal_ofReal (hc_pos n), smul_eq_mul]
    rw [hfun]; simpa only [one_mul] using hc_tendsto.mul tendsto_const_nhds

/-- **Boundary Sharpness for Spectral Sandwiches**: for `μ = Measure.dirac 0` on `ℝ` and
`Ω = [0, 1]`, `μ (frontier Ω) = 1 > 0` and no `C_c(ℝ, ℝ)` admissible sandwich of `Ω.indicator 1`
achieves `gap < 1`. -/
theorem not_exists_tight_sandwich_dirac_unitInterval :
    (Measure.dirac (0 : ℝ)) (frontier (Set.Icc (0 : ℝ) 1)) = 1 ∧
      ¬ ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) (Measure.dirac (0 : ℝ))
          ((Set.Icc (0 : ℝ) 1).indicator 1), s.gap < 1 := by
  have hfront : (Measure.dirac (0 : ℝ)) (frontier (Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [frontier_Icc zero_le_one]; exact Measure.dirac_apply_of_mem (Set.mem_insert 0 {1})
  refine ⟨hfront, fun ⟨s, hs_gap⟩ ↦ ?_⟩
  have hφ_low_neg : ∀ n : ℕ, s.lower (-((1 : ℝ) / ((n : ℝ) + 1))) ≤ 0 := fun n ↦ by
    have hnot : -((1 : ℝ) / ((n : ℝ) + 1)) ∉ Set.Icc (0 : ℝ) 1 := fun hmem ↦ by
      have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith [hmem.1]
    have hle : s.lower (-((1 : ℝ) / ((n : ℝ) + 1))) ≤ _ := s.lower_le (-((1 : ℝ) / ((n : ℝ) + 1)))
    rwa [Set.indicator_of_notMem hnot] at hle
  have hseq : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hφ_low_zero : s.lower 0 ≤ 0 := le_of_tendsto
    ((s.lower.toContinuousMap.continuous.tendsto 0).comp hseq) (Eventually.of_forall hφ_low_neg)
  have hφ_upp_zero : 1 ≤ s.upper 0 := by
    have hle : _ ≤ s.upper 0 := s.le_upper 0
    rwa [Set.indicator_of_mem (⟨le_refl 0, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1), Pi.one_apply]
      at hle
  have hgap_val : s.gap = s.upper 0 - s.lower 0 := by
    rw [AdmissibleSandwich.gap, integral_dirac]; rfl
  linarith

/-- **Boundary Sharpness for Sauvageot Equidistribution**: when `μ = Measure.dirac 0` and
`Ω = [0, 1] ⊆ ℝ` (`μ (frontier Ω) = 1 > 0`), `ν n = Measure.dirac (-(n + 1)⁻¹)` converges to `μ` on
`C_c(ℝ, ℝ)` while `IsSandwichDense` holds, yet `(ν n).real Ω = 0` fails to converge to `1`. -/
theorem not_sauvageot_equidistribution_dirac_unitInterval :
    let μ : Measure ℝ := Measure.dirac 0
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (-((1 : ℝ) / ((n : ℝ) + 1)))
    0 < μ (frontier Ω) ∧ IsSandwichDense (compactlySupportedToFun ℝ) μ ∧
      MeasurableSet Ω ∧ IsCompact (closure Ω) ∧
      (∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
        Tendsto (fun n ↦ ∫ x, compactlySupportedToFun ℝ φ x ∂(ν n)) atTop
          (𝓝 (∫ x, compactlySupportedToFun ℝ φ x ∂μ))) ∧
      ¬ Tendsto (fun n ↦ (ν n).real Ω) atTop (𝓝 (μ.real Ω)) := by
  dsimp only
  refine ⟨by rw [not_exists_tight_sandwich_dirac_unitInterval.1]; exact zero_lt_one,
    isSandwichDense_compactlySupported (Measure.dirac (0 : ℝ)), measurableSet_Icc,
    by rw [closure_Icc]; exact isCompact_Icc, fun φ ↦ ?_, ?_⟩
  · have hseq : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hfun : (fun n : ℕ ↦
          ∫ x, compactlySupportedToFun ℝ φ x ∂Measure.dirac (-((1 : ℝ) / ((n : ℝ) + 1)))) =
        fun n : ℕ ↦ φ (-((1 : ℝ) / ((n : ℝ) + 1))) :=
      funext fun n ↦ integral_dirac (⇑φ) (-((1 : ℝ) / ((n : ℝ) + 1)))
    rw [hfun, integral_dirac]; exact (φ.toContinuousMap.continuous.tendsto 0).comp hseq
  · have hν_zero : (fun n : ℕ ↦
        (Measure.dirac (-((1 : ℝ) / ((n : ℝ) + 1)))).real (Set.Icc (0 : ℝ) 1)) = fun _ ↦ 0 := by
      ext n
      have hnot : -((1 : ℝ) / ((n : ℝ) + 1)) ∉ Set.Icc (0 : ℝ) 1 := fun hmem ↦ by
        have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        linarith [hmem.1]
      simp only [Measure.real, Measure.dirac_apply' _ measurableSet_Icc,
        Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    have hμ_one : (Measure.dirac (0 : ℝ)).real (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Measure.dirac_apply_of_mem h0_mem, ENNReal.toReal_one]
    rw [hν_zero, hμ_one]; intro hlim
    have heq : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at heq

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
