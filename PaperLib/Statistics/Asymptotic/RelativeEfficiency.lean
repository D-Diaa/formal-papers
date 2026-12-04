/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Asymptotic Normality and Asymptotic Relative Efficiency of Estimators

Standardized asymptotic normality, asymptotic relative efficiency (ARE) of real-valued estimator
sequences along general filters, algebraic laws for ARE, and rate-rescaling transfer from Gaussian
limit laws, proved unconditionally under standard Lean axioms.

1. **Asymptotic normality and ARE** (`PaperLib.ProbabilityTheory.IsAsympNormalStd`,
   `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency`,
   `PaperLib.ProbabilityTheory.asympRelEfficiency`): an estimator sequence `est` is standardized
   asymptotically normal around `θ` at scale `σ` along `l` if `σ i > 0` eventually and
   `(est i - θ) / σ i` converges in distribution to the standard normal law `gaussianReal 0 1`.
   Two standardized asymptotically normal estimators have asymptotic relative efficiency `e` if
   the squared scale ratio `σ₂ i ^ 2 / σ₁ i ^ 2` converges to `e`.
2. **Algebraic laws**: under `NeBot l`, ARE equals the filter limit `asympRelEfficiency l σ₁ σ₂`,
   is nonnegative, and is unique; reflexivity gives ARE `1`; positive ARE inverts upon exchanging
   estimators; and ARE multiplies under transitivity.
3. **Rate-scaling transfer**: along an arbitrary filter `l`, if `r i > 0` eventually and
   `r i * (est i - θ)` converges in distribution to `gaussianReal 0 v` (`v > 0`), then `est` is
   standardized asymptotically normal with scale `√v / r i`. For two estimators with limiting
   variances `v₁, v₂ > 0` at a shared rate `r`, the asymptotic relative efficiency equals
   `v₂ / v₁`.

## Main definitions

* `PaperLib.ProbabilityTheory.IsAsympNormalStd`: standardized asymptotic normality of an estimator
  sequence `(est i - θ) / σ i → gaussianReal 0 1` in distribution with `0 < σ i` eventually.
* `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency`: asymptotic relative efficiency `e` of
  `est₁` relative to `est₂` via `σ₂ i ^ 2 / σ₁ i ^ 2 → e`.
* `PaperLib.ProbabilityTheory.asympRelEfficiency`: functional asymptotic relative efficiency
  `Filter.limUnder l (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2)`.

## Main results

* `PaperLib.ProbabilityTheory.isAsympNormalStd_iff`,
  `PaperLib.ProbabilityTheory.IsAsympNormalStd.eventually_pos`,
  `PaperLib.ProbabilityTheory.IsAsympNormalStd.tendstoInDistribution`,
  `PaperLib.ProbabilityTheory.IsAsympNormalStd.mono_filter`: characterizations and filter
  monotonicity for standardized asymptotic normality.
* `PaperLib.ProbabilityTheory.hasAsympRelativeEfficiency_iff`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.isAsympNormalStd_left`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.isAsympNormalStd_right`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.tendsto_ratio_sq`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.mono_filter`,
  `PaperLib.ProbabilityTheory.asympRelEfficiency_apply`,
  `PaperLib.ProbabilityTheory.asympRelEfficiency_eq_of_tendsto`: characterizations and limit
  identification for asymptotic relative efficiency.
* `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.nonneg`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.asympRelEfficiency_eq`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.unique`,
  `PaperLib.ProbabilityTheory.hasAsympRelativeEfficiency_self`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.symm_inv`,
  `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency.trans_mul`: nonnegativity, uniqueness,
  reflexivity, reciprocal symmetry, and multiplicative transitivity of ARE.
* `PaperLib.ProbabilityTheory.isAsympNormalStd_of_tendstoInDistribution_gaussianReal`,
  `PaperLib.ProbabilityTheory.hasAsympRelativeEfficiency_of_tendstoInDistribution_gaussianReal`:
  rate-scaling transfer from centered Gaussian limit laws along arbitrary filters.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge Series in Statistical and Probabilistic
  Mathematics, Cambridge University Press, 1998, ISBN 978-0-521-78450-4,
  doi:10.1017/cbo9780511802256.
* E. L. Lehmann, *Elements of Large-Sample Theory*, Springer Texts in Statistics, Springer,
  1999, doi:10.1007/b98855.
* R. J. Serfling, *Approximation Theorems of Mathematical Statistics*, Wiley Series in Probability
  and Statistics, Wiley, 1980, doi:10.1002/9780470316481.

## Tags

asymptotic normality, asymptotic relative efficiency, convergence in distribution, statistics
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Asymptotic Normality and Asymptotic Relative Efficiency -/

section Definitions

/-- An estimator sequence `est` is standardized asymptotically normal around `θ` with scale
sequence `σ` along filter `l` under probability measures `P` if `σ i > 0` eventually along `l` and
`(est i ω - θ) / σ i` converges in distribution to `gaussianReal 0 1`. -/
def IsAsympNormalStd {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (est : (i : ι) → Ω i → ℝ) (θ : ℝ) (σ : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < σ i) ∧
    MeasureTheory.TendstoInDistribution (fun i ω ↦ (est i ω - θ) / σ i) l
      (id : ℝ → ℝ) P (gaussianReal 0 1)

/-- Characterization of `PaperLib.ProbabilityTheory.IsAsympNormalStd`. -/
theorem isAsympNormalStd_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {est : (i : ι) → Ω i → ℝ} {θ : ℝ} {σ : ι → ℝ} :
    IsAsympNormalStd l P est θ σ ↔
      (∀ᶠ i in l, 0 < σ i) ∧
        MeasureTheory.TendstoInDistribution (fun i ω ↦ (est i ω - θ) / σ i) l
          (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  Iff.rfl

/-- Under `IsAsympNormalStd l P est θ σ`, the scale sequence satisfies `0 < σ i` eventually along
`l`. -/
theorem IsAsympNormalStd.eventually_pos {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {est : (i : ι) → Ω i → ℝ} {θ : ℝ} {σ : ι → ℝ}
    (h : IsAsympNormalStd l P est θ σ) : ∀ᶠ i in l, 0 < σ i :=
  h.1

/-- Under `IsAsympNormalStd l P est θ σ`, the standardized sequence `(est i - θ) / σ i` converges
in distribution along `l` to `gaussianReal 0 1`. -/
theorem IsAsympNormalStd.tendstoInDistribution {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {est : (i : ι) → Ω i → ℝ} {θ : ℝ} {σ : ι → ℝ}
    (h : IsAsympNormalStd l P est θ σ) :
    MeasureTheory.TendstoInDistribution (fun i ω ↦ (est i ω - θ) / σ i) l
      (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  h.2

/-- Standardized asymptotic normality passes to any finer filter `l' ≤ l`. -/
theorem IsAsympNormalStd.mono_filter {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l l' : Filter ι} (hl : l' ≤ l)
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {est : (i : ι) → Ω i → ℝ} {θ : ℝ} {σ : ι → ℝ}
    (h : IsAsympNormalStd l P est θ σ) :
    IsAsympNormalStd l' P est θ σ :=
  ⟨h.1.filter_mono hl, ⟨h.2.forall_aemeasurable, h.2.aemeasurable_limit, h.2.tendsto.mono_left hl⟩⟩

/-- Standardized asymptotic normality is equivariant under adding a constant shift `c`. -/
@[simp]
theorem isAsympNormalStd_add_const_iff {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {est : (i : ι) → Ω i → ℝ} {θ c : ℝ} {σ : ι → ℝ} :
    IsAsympNormalStd l P (fun i ω ↦ est i ω + c) (θ + c) σ ↔
      IsAsympNormalStd l P est θ σ := by
  simp only [isAsympNormalStd_iff, add_sub_add_right_eq_sub]

/-- Standardized asymptotic normality is equivariant under subtracting a constant shift `c`. -/
@[simp]
theorem isAsympNormalStd_sub_const_iff {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {est : (i : ι) → Ω i → ℝ} {θ c : ℝ} {σ : ι → ℝ} :
    IsAsympNormalStd l P (fun i ω ↦ est i ω - c) (θ - c) σ ↔
      IsAsympNormalStd l P est θ σ := by
  simp only [isAsympNormalStd_iff, sub_sub_sub_cancel_right]

/-- Estimator sequence `est₁` (under `P₁` with scale `σ₁`) has asymptotic relative efficiency `e`
relative to `est₂` (under `P₂` with scale `σ₂`) at parameter `θ` along filter `l` if both are
standardized asymptotically normal and `σ₂ i ^ 2 / σ₁ i ^ 2` tends to `e` along `l`. -/
def HasAsympRelativeEfficiency {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    (l : Filter ι) (P₁ : (i : ι) → Measure (Ω₁ i)) (P₂ : (i : ι) → Measure (Ω₂ i))
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    (est₁ : (i : ι) → Ω₁ i → ℝ) (est₂ : (i : ι) → Ω₂ i → ℝ) (θ : ℝ) (σ₁ σ₂ : ι → ℝ)
    (e : ℝ) : Prop :=
  IsAsympNormalStd l P₁ est₁ θ σ₁ ∧
    IsAsympNormalStd l P₂ est₂ θ σ₂ ∧
    Filter.Tendsto (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2) l (𝓝 e)

/-- Characterization of `PaperLib.ProbabilityTheory.HasAsympRelativeEfficiency`. -/
theorem hasAsympRelativeEfficiency_iff {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} :
    HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e ↔
      IsAsympNormalStd l P₁ est₁ θ σ₁ ∧
        IsAsympNormalStd l P₂ est₂ θ σ₂ ∧
        Filter.Tendsto (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2) l (𝓝 e) :=
  Iff.rfl

/-- The first estimator in `HasAsympRelativeEfficiency` is standardized asymptotically normal. -/
theorem HasAsympRelativeEfficiency.isAsympNormalStd_left {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) :
    IsAsympNormalStd l P₁ est₁ θ σ₁ :=
  h.1

/-- The second estimator in `HasAsympRelativeEfficiency` is standardized asymptotically normal. -/
theorem HasAsympRelativeEfficiency.isAsympNormalStd_right {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) :
    IsAsympNormalStd l P₂ est₂ θ σ₂ :=
  h.2.1

/-- Under `HasAsympRelativeEfficiency`, the squared scale ratio `σ₂ i ^ 2 / σ₁ i ^ 2` converges to
`e` along `l`. -/
theorem HasAsympRelativeEfficiency.tendsto_ratio_sq {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) :
    Filter.Tendsto (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2) l (𝓝 e) :=
  h.2.2

/-- Asymptotic relative efficiency passes to any finer filter `l' ≤ l`. -/
theorem HasAsympRelativeEfficiency.mono_filter {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l l' : Filter ι} (hl : l' ≤ l)
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) :
    HasAsympRelativeEfficiency l' P₁ P₂ est₁ est₂ θ σ₁ σ₂ e :=
  ⟨h.1.mono_filter hl, h.2.1.mono_filter hl, h.2.2.mono_left hl⟩

/-- Asymptotic relative efficiency is invariant under adding a constant shift `c`. -/
@[simp]
theorem hasAsympRelativeEfficiency_add_const_iff {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ c : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} :
    HasAsympRelativeEfficiency l P₁ P₂ (fun i ω ↦ est₁ i ω + c)
        (fun i ω ↦ est₂ i ω + c) (θ + c) σ₁ σ₂ e ↔
      HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e := by
  simp only [hasAsympRelativeEfficiency_iff, isAsympNormalStd_add_const_iff]

/-- Asymptotic relative efficiency is invariant under subtracting a constant shift `c`. -/
@[simp]
theorem hasAsympRelativeEfficiency_sub_const_iff {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ c : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} :
    HasAsympRelativeEfficiency l P₁ P₂ (fun i ω ↦ est₁ i ω - c)
        (fun i ω ↦ est₂ i ω - c) (θ - c) σ₁ σ₂ e ↔
      HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e := by
  simp only [hasAsympRelativeEfficiency_iff, isAsympNormalStd_sub_const_iff]

/-- Asymptotic relative efficiency of a scale sequence `σ₁` relative to `σ₂` along filter `l`,
defined as the filter limit `Filter.limUnder l (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2)`. -/
def asympRelEfficiency {ι : Type*} (l : Filter ι) (σ₁ σ₂ : ι → ℝ) : ℝ :=
  Filter.limUnder l (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2)

/-- Pointwise unfolding of `PaperLib.ProbabilityTheory.asympRelEfficiency`. -/
theorem asympRelEfficiency_apply {ι : Type*} (l : Filter ι) (σ₁ σ₂ : ι → ℝ) :
    asympRelEfficiency l σ₁ σ₂ = Filter.limUnder l (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2) := by
  rfl

/-- Negating the first scale sequence does not change `asympRelEfficiency`. -/
@[simp]
theorem asympRelEfficiency_neg_left {ι : Type*} (l : Filter ι) (σ₁ σ₂ : ι → ℝ) :
    asympRelEfficiency l (fun i ↦ -σ₁ i) σ₂ = asympRelEfficiency l σ₁ σ₂ := by
  simp only [asympRelEfficiency_apply, neg_sq]

/-- Negating the second scale sequence does not change `asympRelEfficiency`. -/
@[simp]
theorem asympRelEfficiency_neg_right {ι : Type*} (l : Filter ι) (σ₁ σ₂ : ι → ℝ) :
    asympRelEfficiency l σ₁ (fun i ↦ -σ₂ i) = asympRelEfficiency l σ₁ σ₂ := by
  simp only [asympRelEfficiency_apply, neg_sq]

/-- Along a nontrivial filter `l`, if `σ₁ i ≠ 0` eventually, then
`asympRelEfficiency l σ₁ 0 = 0`. -/
theorem asympRelEfficiency_zero_right {ι : Type*} {l : Filter ι} [l.NeBot] {σ₁ : ι → ℝ}
    (hσ₁ : ∀ᶠ i in l, σ₁ i ≠ 0) :
    asympRelEfficiency l σ₁ 0 = 0 := by
  rw [asympRelEfficiency_apply]
  exact (tendsto_const_nhds.congr' (hσ₁.mono fun _ _ ↦ by simp)).limUnder_eq

/-- If `σ₂ i ^ 2 / σ₁ i ^ 2` converges to `e` along a nontrivial filter `l`, then
`asympRelEfficiency l σ₁ σ₂ = e`. -/
theorem asympRelEfficiency_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {σ₁ σ₂ : ι → ℝ} {e : ℝ} (h : Filter.Tendsto (fun i ↦ σ₂ i ^ 2 / σ₁ i ^ 2) l (𝓝 e)) :
    asympRelEfficiency l σ₁ σ₂ = e := by
  rw [asympRelEfficiency_apply]
  exact h.limUnder_eq

end Definitions

/-! ### 2. Algebraic and Rate-Scaling Theorems -/

section AlgebraicLaws

/-- Along a nontrivial filter `l`, any asymptotic relative efficiency `e` is nonnegative. -/
theorem HasAsympRelativeEfficiency.nonneg {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} [l.NeBot]
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) :
    0 ≤ e :=
  ge_of_tendsto h.2.2 (h.1.1.mono fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Along a nontrivial filter `l`, `HasAsympRelativeEfficiency` determines `asympRelEfficiency`. -/
theorem HasAsympRelativeEfficiency.asympRelEfficiency_eq {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} [l.NeBot]
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) :
    asympRelEfficiency l σ₁ σ₂ = e :=
  asympRelEfficiency_eq_of_tendsto h.2.2

/-- Along a nontrivial filter `l`, the asymptotic relative efficiency value `e` is unique. -/
theorem HasAsympRelativeEfficiency.unique {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} [l.NeBot]
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e₁ e₂ : ℝ} (h₁ : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e₁)
    (h₂ : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e₂) :
    e₁ = e₂ :=
  tendsto_nhds_unique h₁.2.2 h₂.2.2

/-- Every standardized asymptotically normal estimator has asymptotic relative efficiency `1` with
respect to itself. -/
theorem hasAsympRelativeEfficiency_self {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {est : (i : ι) → Ω i → ℝ} {θ : ℝ} {σ : ι → ℝ}
    (h : IsAsympNormalStd l P est θ σ) :
    HasAsympRelativeEfficiency l P P est est θ σ σ 1 := by
  refine ⟨h, h, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h.1] with i hi
  exact (div_self (pow_ne_zero 2 hi.ne')).symm

/-- Reversing the two estimators in `HasAsympRelativeEfficiency` inverts a positive asymptotic
relative efficiency `e > 0` to `e⁻¹`. -/
theorem HasAsympRelativeEfficiency.symm_inv {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {σ₁ σ₂ : ι → ℝ}
    {e : ℝ} (h : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e) (he : 0 < e) :
    HasAsympRelativeEfficiency l P₂ P₁ est₂ est₁ θ σ₂ σ₁ e⁻¹ :=
  ⟨h.2.1, h.1, (h.2.2.inv₀ he.ne').congr fun _ ↦ inv_div _ _⟩

/-- Asymptotic relative efficiency multiplies under composition of three estimators. -/
theorem HasAsympRelativeEfficiency.trans_mul {ι : Type*} {Ω₁ Ω₂ Ω₃ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)] [∀ i, MeasurableSpace (Ω₃ i)]
    {l : Filter ι} {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    {P₃ : (i : ι) → Measure (Ω₃ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    [∀ i, IsProbabilityMeasure (P₃ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {est₃ : (i : ι) → Ω₃ i → ℝ}
    {θ : ℝ} {σ₁ σ₂ σ₃ : ι → ℝ} {e₁ e₂ : ℝ}
    (h₁₂ : HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ σ₁ σ₂ e₁)
    (h₂₃ : HasAsympRelativeEfficiency l P₂ P₃ est₂ est₃ θ σ₂ σ₃ e₂) :
    HasAsympRelativeEfficiency l P₁ P₃ est₁ est₃ θ σ₁ σ₃ (e₁ * e₂) := by
  refine ⟨h₁₂.1, h₂₃.2.1, (h₁₂.2.2.mul h₂₃.2.2).congr' ?_⟩
  filter_upwards [h₁₂.2.1.1] with i hσ₂
  have hsq : σ₂ i ^ 2 ≠ 0 := pow_ne_zero 2 hσ₂.ne'
  field_simp [hsq]

end AlgebraicLaws

section RateScaling

/-- **Rate-scaling transfer to standardized asymptotic normality**: along an arbitrary filter `l`,
if `r i > 0` eventually and `r i * (est i ω - θ)` converges in distribution to a centered
Gaussian `gaussianReal 0 (NNReal.mk v hv.le)` with `v > 0`, then `est` is standardized
asymptotically normal around `θ` with scale `fun i ↦ √v / r i`. -/
theorem isAsympNormalStd_of_tendstoInDistribution_gaussianReal {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {est : (i : ι) → Ω i → ℝ} {θ : ℝ} {r : ι → ℝ} (hr : ∀ᶠ i in l, 0 < r i)
    {v : ℝ} (hv : 0 < v)
    (hT : MeasureTheory.TendstoInDistribution (fun i ω ↦ r i * (est i ω - θ)) l
      (id : ℝ → ℝ) P (gaussianReal 0 (NNReal.mk v hv.le))) :
    IsAsympNormalStd l P est θ (fun i ↦ Real.sqrt v / r i) := by
  have hsqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hcomp := hT.continuous_comp (continuous_const_mul (Real.sqrt v)⁻¹)
  have hmap : Measure.map ((fun x : ℝ ↦ (Real.sqrt v)⁻¹ * x) ∘ (id : ℝ → ℝ))
      (gaussianReal 0 (NNReal.mk v hv.le)) =
      Measure.map (id : ℝ → ℝ) (gaussianReal 0 1) := by
    rw [Function.comp_id, gaussianReal_map_const_mul, mul_zero, Measure.map_id]
    congr 1
    ext
    simp [hv.ne', Real.sq_sqrt hv.le]
  have hfun : (fun i ω ↦ (est i ω - θ) / (Real.sqrt v / r i)) =
      fun i ↦ (fun x : ℝ ↦ (Real.sqrt v)⁻¹ * x) ∘ fun ω ↦ r i * (est i ω - θ) := by
    ext i ω
    rw [Function.comp_apply, div_div_eq_mul_div, div_eq_inv_mul, mul_comm (r i)]
  refine ⟨hr.mono fun _ hi ↦ div_pos hsqrt hi, ?_⟩
  rw [hfun]
  refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa only [hmap] using hcomp.tendsto

/-- **Asymptotic relative efficiency from common-rate Gaussian limits**: along an arbitrary filter
`l`, if `r i > 0` eventually and two estimator sequences `est₁, est₂` satisfy
`r i * (est_k i ω - θ) → gaussianReal 0 v_k` in distribution with `v₁, v₂ > 0`, then `est₁` has
asymptotic relative efficiency `v₂ / v₁` relative to `est₂` at scales `√v₁ / r i` and
`√v₂ / r i`. -/
theorem hasAsympRelativeEfficiency_of_tendstoInDistribution_gaussianReal
    {ι : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {l : Filter ι}
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {est₁ : (i : ι) → Ω₁ i → ℝ} {est₂ : (i : ι) → Ω₂ i → ℝ} {θ : ℝ} {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h₁ : MeasureTheory.TendstoInDistribution (fun i ω ↦ r i * (est₁ i ω - θ)) l
      (id : ℝ → ℝ) P₁ (gaussianReal 0 (NNReal.mk v₁ hv₁.le)))
    (h₂ : MeasureTheory.TendstoInDistribution (fun i ω ↦ r i * (est₂ i ω - θ)) l
      (id : ℝ → ℝ) P₂ (gaussianReal 0 (NNReal.mk v₂ hv₂.le))) :
    HasAsympRelativeEfficiency l P₁ P₂ est₁ est₂ θ
      (fun i ↦ Real.sqrt v₁ / r i) (fun i ↦ Real.sqrt v₂ / r i) (v₂ / v₁) := by
  refine ⟨isAsympNormalStd_of_tendstoInDistribution_gaussianReal hr hv₁ h₁,
    isAsympNormalStd_of_tendstoInDistribution_gaussianReal hr hv₂ h₂,
    tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hr] with i hi
  rw [div_pow, div_pow, Real.sq_sqrt hv₁.le, Real.sq_sqrt hv₂.le,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hi.ne')]

end RateScaling

/-! ### 3. Non-Vacuity Witness -/

section NonVacuityWitness

private theorem hasAsympRelativeEfficiency_gaussianReal_witness :
    Nontrivial ℝ ∧
      HasAsympRelativeEfficiency atTop
        (fun _ : ℕ ↦ gaussianReal 0 1) (fun _ : ℕ ↦ gaussianReal 0 1)
        (fun _ ω ↦ ω) (fun _ ω ↦ 2 * ω) 0 (fun _ ↦ 1) (fun _ ↦ 2) 4 ∧
      asympRelEfficiency atTop (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ)) = 4 := by
  let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have h₁ : MeasureTheory.TendstoInDistribution
      (fun (_ : ℕ) (ω : ℝ) ↦ (1 : ℝ) * (ω - 0)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (NNReal.mk 1 zero_le_one)) := by
    rw [show (fun (_ : ℕ) (ω : ℝ) ↦ (1 : ℝ) * (ω - 0)) = fun _ ↦ (id : ℝ → ℝ) by
        ext _ ω; simp,
      show NNReal.mk 1 zero_le_one = 1 by ext; rfl]
    exact tendstoInDistribution_const aemeasurable_id
  have h₂_law : HasLaw (fun ω : ℝ ↦ 2 * ω) (gaussianReal 0 (NNReal.mk 4 (by norm_num)))
      (gaussianReal 0 1) := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) 2
    have hv : NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg 2) * 1 = NNReal.mk 4 (by norm_num) := by
      ext; norm_num
    rwa [mul_zero, hv] at h
  have h₂ : MeasureTheory.TendstoInDistribution
      (fun (_ : ℕ) (ω : ℝ) ↦ (1 : ℝ) * (2 * ω - 0)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (NNReal.mk 4 (by norm_num))) := by
    rw [show (fun (_ : ℕ) (ω : ℝ) ↦ (1 : ℝ) * (2 * ω - 0)) = fun _ ω ↦ 2 * ω by
      ext _ ω; simp]
    exact tendstoInDistribution_of_identDistrib 0
      (fun _ ↦ IdentDistrib.refl h₂_law.aemeasurable)
      ⟨h₂_law.aemeasurable, aemeasurable_id, h₂_law.map_eq.trans Measure.map_id.symm⟩
  have hare := hasAsympRelativeEfficiency_of_tendstoInDistribution_gaussianReal
    (Eventually.of_forall fun _ : ℕ ↦ zero_lt_one) zero_lt_one (by norm_num : (0 : ℝ) < 4) h₁ h₂
  have hs1 : (fun _ : ℕ ↦ Real.sqrt 1 / (1 : ℝ)) = fun _ ↦ 1 := by
    ext _; simp
  have hs2 : (fun _ : ℕ ↦ Real.sqrt 4 / (1 : ℝ)) = fun _ ↦ 2 := by
    ext _; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, div_one]
  rw [hs1, hs2, show (4 : ℝ) / 1 = 4 by norm_num] at hare
  exact ⟨inferInstance, hare, hare.asympRelEfficiency_eq⟩

end NonVacuityWitness

end PaperLib.ProbabilityTheory

end
