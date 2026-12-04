/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Extreme Couplings, Atomless Conditionals, and Uniform Circle Couplings

Reusable theory (under standard Lean axioms) for extreme points of sets of couplings, couplings
with atomless conditional disintegrations, and geometric barycenter/affine-span properties of
atomless probability measures on the unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`:

1. **Extreme couplings and atomless conditionals**: universe-polymorphic predicates
   `PaperLib.ProbabilityTheory.IsExtremeCoupling` and
   `PaperLib.ProbabilityTheory.HasAtomlessConditionals` on general measurable spaces, equivalence
   with `Measure.condKernel` on standard Borel spaces, atomlessness of marginals
   (`NullSingletonClass`), symmetry under `Prod.swap`, and invariance under measurable equivalences
   (`MeasurableEquiv`).
2. **Independence witnesses**: the diagonal coupling `μ.diagonalCoupling` is extreme (and fails
   `HasAtomlessConditionals` when `μ ≠ 0`), while the uniform product measure on `(0, 1)^2` has
   atomless conditionals and is not extreme.
3. **Unit-circle arclength measure and sphere geometry**:
   `PaperLib.ProbabilityTheory.circleUniformMeasure` is atomless (`NullSingletonClass`, proved in
   general for `TauCeti.Probability.uniformSphereMeasure E` when `2 ≤ Module.finrank ℝ E`); any
   atomless probability measure on `Metric.sphere 0 1` in `ℝ^2` gives measure zero to every proper
   affine subspace (so every full-measure subset has full affine and vector span `⊤`), and has
   barycenter strictly inside the open unit ball (`‖∫ u, u ∂η‖ < 1`).
4. **Conditional barycenter and full-span consequences**:
   `PaperLib.ProbabilityTheory.hasAtomlessConditionals_condKernel_barycenter_and_span`, deducing
   almost-sure strict unit-ball barycenter and full affine/vector span on `Metric.sphere 0 1`
   for the conditional kernels of any coupling of `circleUniformMeasure` having atomless
   conditionals.

## Main definitions

* `PaperLib.ProbabilityTheory.IsExtremeCoupling`,
  `PaperLib.ProbabilityTheory.HasAtomlessConditionals`.
* `PaperLib.ProbabilityTheory.unitIntervalUniformMeasure`,
  `PaperLib.ProbabilityTheory.circleUniformMeasure`.

## Main results

* `PaperLib.ProbabilityTheory.hasAtomlessConditionals_iff_condKernel`,
  `PaperLib.ProbabilityTheory.HasAtomlessConditionals.nullSingletonClass_fst`,
  `PaperLib.ProbabilityTheory.HasAtomlessConditionals.nullSingletonClass_snd`.
* `PaperLib.ProbabilityTheory.isExtremeCoupling_map_prodMap_iff`,
  `PaperLib.ProbabilityTheory.hasAtomlessConditionals_map_prodMap_iff`.
* `PaperLib.ProbabilityTheory.isExtremeCoupling_diagonalCoupling`,
  `PaperLib.ProbabilityTheory.not_hasAtomlessConditionals_diagonalCoupling`.
* `PaperLib.ProbabilityTheory.hasAtomlessConditionals_prod`,
  `PaperLib.ProbabilityTheory.hasAtomlessConditionals_unitIntervalUniformMeasure_prod`,
  `PaperLib.ProbabilityTheory.not_isExtremeCoupling_unitIntervalUniformMeasure_prod`.
* `PaperLib.ProbabilityTheory.nullSingletonClass_uniformSphereMeasure`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_circleUniformMeasure`.
* `PaperLib.ProbabilityTheory.exists_subset_pair_inter_sphere_of_finrank_le_one`,
  `PaperLib.ProbabilityTheory.measure_inter_sphere_eq_zero_of_affineSubspace_ne_top`,
  `PaperLib.ProbabilityTheory.affineSpan_eq_top_of_ae_mem_of_sphere`,
  `PaperLib.ProbabilityTheory.vectorSpan_eq_top_of_ae_mem_of_sphere`,
  `PaperLib.ProbabilityTheory.norm_integral_lt_one_of_nullSingletonClass_sphere`.
* `PaperLib.ProbabilityTheory.hasAtomlessConditionals_condKernel_barycenter_and_span`.

## References

* [J. Lindenstrauss, *A Remark on Extreme Doubly Stochastic Measures*][lindenstrauss_1965] (1965),
  The American Mathematical Monthly 72(4), 379–382, doi:10.2307/2313497.
* [C. Villani, *Optimal Transport: Old and New*][villani_2009] (2009), Grundlehren der
  mathematischen Wissenschaften 338, Springer-Verlag, Berlin, doi:10.1007/978-3-540-71050-9,
  ISBN 978-3-540-71049-3.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd edition,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

optimal transport, coupling, extreme coupling, disintegration, atomless measure, circle measure
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Extreme Couplings and Atomless Conditionals -/

section Definitions

universe u v u' v'

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- A coupling `ζ` of `μ` and `ν` is extreme if it cannot be expressed as a nontrivial convex
combination `ENNReal.ofReal t • ζ₁ + ENNReal.ofReal (1 - t) • ζ₂` (`0 < t < 1`) of two distinct
couplings `ζ₁, ζ₂` of `μ` and `ν`. -/
def IsExtremeCoupling (ζ : Measure (α × β)) (μ : Measure α) (ν : Measure β) : Prop :=
  TauCeti.IsCoupling ζ μ ν ∧
    ∀ ⦃ζ₁ ζ₂ : Measure (α × β)⦄ ⦃t : ℝ⦄, 0 < t → t < 1 →
      TauCeti.IsCoupling ζ₁ μ ν → TauCeti.IsCoupling ζ₂ μ ν →
      ζ = ENNReal.ofReal t • ζ₁ + ENNReal.ofReal (1 - t) • ζ₂ →
      ζ₁ = ζ ∧ ζ₂ = ζ

lemma isExtremeCoupling_def (ζ : Measure (α × β)) (μ : Measure α) (ν : Measure β) :
    IsExtremeCoupling ζ μ ν =
      (TauCeti.IsCoupling ζ μ ν ∧
        ∀ ⦃ζ₁ ζ₂ : Measure (α × β)⦄ ⦃t : ℝ⦄, 0 < t → t < 1 →
          TauCeti.IsCoupling ζ₁ μ ν → TauCeti.IsCoupling ζ₂ μ ν →
          ζ = ENNReal.ofReal t • ζ₁ + ENNReal.ofReal (1 - t) • ζ₂ →
          ζ₁ = ζ ∧ ζ₂ = ζ) := by
  rfl

lemma isExtremeCoupling_iff {ζ : Measure (α × β)} {μ : Measure α} {ν : Measure β} :
    IsExtremeCoupling ζ μ ν ↔
      TauCeti.IsCoupling ζ μ ν ∧
        ∀ ⦃ζ₁ ζ₂ : Measure (α × β)⦄ ⦃t : ℝ⦄, 0 < t → t < 1 →
          TauCeti.IsCoupling ζ₁ μ ν → TauCeti.IsCoupling ζ₂ μ ν →
          ζ = ENNReal.ofReal t • ζ₁ + ENNReal.ofReal (1 - t) • ζ₂ →
          ζ₁ = ζ ∧ ζ₂ = ζ := Iff.rfl

/-- An extreme coupling of `μ` and `ν` is in particular a coupling of `μ` and `ν`. -/
theorem IsExtremeCoupling.isCoupling {ζ : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    (h : IsExtremeCoupling ζ μ ν) : TauCeti.IsCoupling ζ μ ν :=
  (isExtremeCoupling_iff.mp h).1

/-- An extreme coupling whose left marginal is a probability measure is a probability measure. -/
theorem IsExtremeCoupling.isProbabilityMeasure_of_left {ζ : Measure (α × β)} {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure μ] (h : IsExtremeCoupling ζ μ ν) :
    IsProbabilityMeasure ζ :=
  h.isCoupling.isProbabilityMeasure

/-- An extreme coupling whose right marginal is a probability measure is a probability measure. -/
theorem IsExtremeCoupling.isProbabilityMeasure_of_right {ζ : Measure (α × β)} {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure ν] (h : IsExtremeCoupling ζ μ ν) :
    IsProbabilityMeasure ζ :=
  h.isCoupling.isProbabilityMeasure_of_right

/-- An extreme coupling whose left marginal is finite is a finite measure. -/
theorem IsExtremeCoupling.isFiniteMeasure_of_left {ζ : Measure (α × β)} {μ : Measure α}
    {ν : Measure β} [IsFiniteMeasure μ] (h : IsExtremeCoupling ζ μ ν) :
    IsFiniteMeasure ζ :=
  h.isCoupling.isFiniteMeasure

/-- An extreme coupling whose right marginal is finite is a finite measure. -/
theorem IsExtremeCoupling.isFiniteMeasure_of_right {ζ : Measure (α × β)} {μ : Measure α}
    {ν : Measure β} [IsFiniteMeasure ν] (h : IsExtremeCoupling ζ μ ν) :
    IsFiniteMeasure ζ :=
  h.isCoupling.isFiniteMeasure_of_right

/-- A finite product measure `ζ : Measure (α × β)` has atomless conditionals if both `ζ` and
`ζ.map Prod.swap` admit finite disintegrating kernels whose fibers almost surely vanish on
singletons (`NullSingletonClass`). On standard Borel spaces, this agrees with `ζ.condKernel` and
`(ζ.map Prod.swap).condKernel`. -/
def HasAtomlessConditionals (ζ : Measure (α × β)) : Prop :=
  IsFiniteMeasure ζ ∧
    (∃ κ₁ : Kernel α β, IsFiniteKernel κ₁ ∧ ζ.IsCondKernel κ₁ ∧
      ∀ᵐ x ∂ζ.fst, NullSingletonClass (κ₁ x)) ∧
    (∃ κ₂ : Kernel β α, IsFiniteKernel κ₂ ∧ (ζ.map Prod.swap).IsCondKernel κ₂ ∧
      ∀ᵐ y ∂ζ.snd, NullSingletonClass (κ₂ y))

lemma hasAtomlessConditionals_def (ζ : Measure (α × β)) :
    HasAtomlessConditionals ζ =
      (IsFiniteMeasure ζ ∧
        (∃ κ₁ : Kernel α β, IsFiniteKernel κ₁ ∧ ζ.IsCondKernel κ₁ ∧
          ∀ᵐ x ∂ζ.fst, NullSingletonClass (κ₁ x)) ∧
        (∃ κ₂ : Kernel β α, IsFiniteKernel κ₂ ∧ (ζ.map Prod.swap).IsCondKernel κ₂ ∧
          ∀ᵐ y ∂ζ.snd, NullSingletonClass (κ₂ y))) := by
  rfl

lemma hasAtomlessConditionals_iff {ζ : Measure (α × β)} :
    HasAtomlessConditionals ζ ↔
      IsFiniteMeasure ζ ∧
        (∃ κ₁ : Kernel α β, IsFiniteKernel κ₁ ∧ ζ.IsCondKernel κ₁ ∧
          ∀ᵐ x ∂ζ.fst, NullSingletonClass (κ₁ x)) ∧
        (∃ κ₂ : Kernel β α, IsFiniteKernel κ₂ ∧ (ζ.map Prod.swap).IsCondKernel κ₂ ∧
          ∀ᵐ y ∂ζ.snd, NullSingletonClass (κ₂ y)) := Iff.rfl

/-- A measure with atomless conditionals is finite. -/
theorem HasAtomlessConditionals.isFiniteMeasure {ζ : Measure (α × β)}
    (h : HasAtomlessConditionals ζ) : IsFiniteMeasure ζ :=
  (hasAtomlessConditionals_iff.mp h).1

/-- Swapping coordinates preserves extremity of a coupling. -/
theorem IsExtremeCoupling.swap {ζ : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    (h : IsExtremeCoupling ζ μ ν) :
    IsExtremeCoupling (ζ.map Prod.swap) ν μ := by
  rw [isExtremeCoupling_iff] at h ⊢
  refine ⟨h.1.swap, fun ζ₁ ζ₂ t ht0 ht1 hζ₁ hζ₂ hcomb ↦ ?_⟩
  have heq : ζ = ENNReal.ofReal t • (ζ₁.map Prod.swap) +
      ENNReal.ofReal (1 - t) • (ζ₂.map Prod.swap) := by
    have hmap := congrArg (Measure.map Prod.swap) hcomb
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
      Measure.map_add _ _ measurable_swap, Measure.map_smul _ measurable_swap.aemeasurable,
      Measure.map_smul _ measurable_swap.aemeasurable] at hmap
    exact hmap
  obtain ⟨h1, h2⟩ := h.2 ht0 ht1 hζ₁.swap hζ₂.swap heq
  constructor
  · have := congrArg (Measure.map Prod.swap) h1
    simpa [Measure.map_map measurable_swap measurable_swap] using this
  · have := congrArg (Measure.map Prod.swap) h2
    simpa [Measure.map_map measurable_swap measurable_swap] using this

/-- Extremity of a coupling is invariant under swapping the two coordinates. -/
@[simp]
theorem isExtremeCoupling_map_swap_iff {ζ : Measure (α × β)} {μ : Measure α} {ν : Measure β} :
    IsExtremeCoupling (ζ.map Prod.swap) ν μ ↔ IsExtremeCoupling ζ μ ν := by
  refine ⟨fun h ↦ ?_, IsExtremeCoupling.swap⟩
  simpa [Measure.map_map measurable_swap measurable_swap] using h.swap

/-- Swapping coordinates preserves `HasAtomlessConditionals`. -/
theorem HasAtomlessConditionals.swap {ζ : Measure (α × β)} (h : HasAtomlessConditionals ζ) :
    HasAtomlessConditionals (ζ.map Prod.swap) := by
  rw [hasAtomlessConditionals_iff] at h ⊢
  obtain ⟨hfin, ⟨κ₁, hκ₁fin, hκ₁cond, hκ₁ae⟩, ⟨κ₂, hκ₂fin, hκ₂cond, hκ₂ae⟩⟩ := h
  refine ⟨Measure.isFiniteMeasure_map _ _, ⟨κ₂, hκ₂fin, ?_, ?_⟩, ⟨κ₁, hκ₁fin, ?_, ?_⟩⟩
  · simpa [Measure.fst_map_swap] using hκ₂cond
  · rwa [Measure.fst_map_swap]
  · simpa [Measure.map_map measurable_swap measurable_swap] using hκ₁cond
  · rwa [Measure.snd_map_swap]

/-- Having atomless conditionals is invariant under swapping the two coordinates. -/
@[simp]
theorem hasAtomlessConditionals_map_swap_iff {ζ : Measure (α × β)} :
    HasAtomlessConditionals (ζ.map Prod.swap) ↔ HasAtomlessConditionals ζ := by
  refine ⟨fun h ↦ ?_, HasAtomlessConditionals.swap⟩
  simpa [Measure.map_map measurable_swap measurable_swap] using h.swap

/-- On standard Borel spaces, for any finite measure `ζ`, `HasAtomlessConditionals ζ` is equivalent
to `NullSingletonClass` almost everywhere for `ζ.condKernel` and `(ζ.map Prod.swap).condKernel`.
-/
theorem hasAtomlessConditionals_iff_condKernel [StandardBorelSpace α] [StandardBorelSpace β]
    [Nonempty α] [Nonempty β] {ζ : Measure (α × β)} [IsFiniteMeasure ζ] :
    HasAtomlessConditionals ζ ↔
      (∀ᵐ x ∂ζ.fst, NullSingletonClass (ζ.condKernel x)) ∧
        (∀ᵐ y ∂ζ.snd, NullSingletonClass ((ζ.map Prod.swap).condKernel y)) := by
  rw [hasAtomlessConditionals_iff]
  constructor
  · rintro ⟨_, ⟨κ₁, hκ₁fin, hκ₁cond, hκ₁ae⟩, ⟨κ₂, hκ₂fin, hκ₂cond, hκ₂ae⟩⟩
    have hae₁ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₁
      hκ₁cond.disintegrate.symm
    have hae₂ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₂
      hκ₂cond.disintegrate.symm
    rw [Measure.fst_map_swap] at hae₂
    refine ⟨?_, ?_⟩
    · filter_upwards [hκ₁ae, hae₁] with x hx heq
      rwa [← heq]
    · filter_upwards [hκ₂ae, hae₂] with y hy heq
      rwa [← heq]
  · rintro ⟨hae₁, hae₂⟩
    refine ⟨inferInstance, ⟨ζ.condKernel, inferInstance, inferInstance, hae₁⟩,
      ⟨(ζ.map Prod.swap).condKernel, inferInstance, inferInstance, hae₂⟩⟩

/-- If `ζ` has atomless conditionals on standard Borel spaces, then `ζ.condKernel x` is atomless
for `ζ.fst`-almost every `x`. -/
theorem HasAtomlessConditionals.nullSingletonClass_condKernel
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    {ζ : Measure (α × β)} [IsFiniteMeasure ζ] (h : HasAtomlessConditionals ζ) :
    ∀ᵐ x ∂ζ.fst, NullSingletonClass (ζ.condKernel x) :=
  (hasAtomlessConditionals_iff_condKernel.mp h).1

/-- If `ζ` has atomless conditionals on standard Borel spaces, then `(ζ.map Prod.swap).condKernel y`
is atomless for `ζ.snd`-almost every `y`. -/
theorem HasAtomlessConditionals.nullSingletonClass_swap_condKernel
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    {ζ : Measure (α × β)} [IsFiniteMeasure ζ] (h : HasAtomlessConditionals ζ) :
    ∀ᵐ y ∂ζ.snd, NullSingletonClass ((ζ.map Prod.swap).condKernel y) :=
  (hasAtomlessConditionals_iff_condKernel.mp h).2

/-- If `ζ` has atomless conditionals and `α` has measurable singletons, then `ζ.fst` has no atoms
(`NullSingletonClass ζ.fst`). -/
theorem HasAtomlessConditionals.nullSingletonClass_fst [MeasurableSingletonClass α]
    {ζ : Measure (α × β)} (h : HasAtomlessConditionals ζ) :
    NullSingletonClass ζ.fst := by
  obtain ⟨hfin, _, ⟨κ₂, hκ₂fin, hκ₂cond, hκ₂ae⟩⟩ := hasAtomlessConditionals_iff.mp h
  refine ⟨fun x ↦ ?_⟩
  have h1 : ζ.fst {x} = (ζ.map Prod.swap) (univ ×ˢ {x}) := by
    rw [Measure.map_apply measurable_swap (MeasurableSet.univ.prod (measurableSet_singleton x)),
      Measure.fst_apply (measurableSet_singleton x)]
    congr 1
    ext p
    simp
  have hdis := hκ₂cond.disintegrate
  have h2 : (ζ.map Prod.swap) (univ ×ˢ {x}) = ∫⁻ y, κ₂ y {x} ∂ζ.snd := by
    conv_lhs => rw [← hdis]
    rw [Measure.fst_map_swap, Measure.compProd_apply_prod MeasurableSet.univ
      (measurableSet_singleton x), setLIntegral_univ]
  have hnull : (fun y ↦ κ₂ y {x}) =ᵐ[ζ.snd] fun _ ↦ 0 := by
    filter_upwards [hκ₂ae] with y hy
    exact hy.measure_singleton x
  rw [h1, h2, lintegral_congr_ae hnull, lintegral_zero]

/-- If `ζ` has atomless conditionals and `β` has measurable singletons, then `ζ.snd` has no atoms
(`NullSingletonClass ζ.snd`). -/
theorem HasAtomlessConditionals.nullSingletonClass_snd [MeasurableSingletonClass β]
    {ζ : Measure (α × β)} (h : HasAtomlessConditionals ζ) :
    NullSingletonClass ζ.snd := by
  simpa [Measure.fst_map_swap] using h.swap.nullSingletonClass_fst

/-- Pushing an extreme coupling forward by measurable equivalences preserves extremity. -/
theorem IsExtremeCoupling.map_prodMap {α' : Type u'} {β' : Type v'}
    [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    {ζ : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    (h : IsExtremeCoupling ζ μ ν) :
    IsExtremeCoupling (ζ.map (Prod.map e f)) (μ.map e) (ν.map f) := by
  rw [isExtremeCoupling_iff] at h ⊢
  refine ⟨h.1.map e.measurable f.measurable, fun ζ₁ ζ₂ t ht0 ht1 hζ₁ hζ₂ hcomb ↦ ?_⟩
  have hmef : Measurable (Prod.map (e.symm : α' → α) (f.symm : β' → β)) :=
    e.symm.measurable.prodMap f.symm.measurable
  have hpull : ζ = ENNReal.ofReal t • (ζ₁.map (Prod.map e.symm f.symm)) +
      ENNReal.ofReal (1 - t) • (ζ₂.map (Prod.map e.symm f.symm)) := by
    have hmap := congrArg (Measure.map (Prod.map e.symm f.symm)) hcomb
    have hid : Measure.map (Prod.map e.symm f.symm) (Measure.map (Prod.map e f) ζ) = ζ := by
      rw [Measure.map_map hmef (e.measurable.prodMap f.measurable)]
      simp [Prod.map_comp_map]
    rw [hid, Measure.map_add _ _ hmef, Measure.map_smul _ hmef.aemeasurable,
      Measure.map_smul _ hmef.aemeasurable] at hmap
    exact hmap
  have hζ₁' : TauCeti.IsCoupling (ζ₁.map (Prod.map e.symm f.symm)) μ ν := by
    simpa [Measure.map_map] using hζ₁.map e.symm.measurable f.symm.measurable
  have hζ₂' : TauCeti.IsCoupling (ζ₂.map (Prod.map e.symm f.symm)) μ ν := by
    simpa [Measure.map_map] using hζ₂.map e.symm.measurable f.symm.measurable
  obtain ⟨h1, h2⟩ := h.2 ht0 ht1 hζ₁' hζ₂' hpull
  constructor
  · have := congrArg (Measure.map (Prod.map e f)) h1
    simpa [Measure.map_map (e.measurable.prodMap f.measurable) hmef, Prod.map_comp_map] using this
  · have := congrArg (Measure.map (Prod.map e f)) h2
    simpa [Measure.map_map (e.measurable.prodMap f.measurable) hmef, Prod.map_comp_map] using this

/-- Extremity of a coupling is invariant under Borel isomorphisms (`MeasurableEquiv`) of both
factors. -/
@[simp]
theorem isExtremeCoupling_map_prodMap_iff {α' : Type u'} {β' : Type v'}
    [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    {ζ : Measure (α × β)} {μ : Measure α} {ν : Measure β} :
    IsExtremeCoupling (ζ.map (Prod.map e f)) (μ.map e) (ν.map f) ↔
      IsExtremeCoupling ζ μ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_prodMap e f⟩
  have h' := h.map_prodMap e.symm f.symm
  simpa [Measure.map_map (e.symm.measurable.prodMap f.symm.measurable)
    (e.measurable.prodMap f.measurable), Prod.map_comp_map] using h'

private lemma nullSingletonClass_map_equiv {γ : Type*} {γ' : Type*}
    [MeasurableSpace γ] [MeasurableSpace γ'] (g : γ ≃ᵐ γ') {ρ : Measure γ}
    (h : NullSingletonClass ρ) : NullSingletonClass (ρ.map g) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨u, hsub, hum, hu0⟩ := exists_measurable_superset_of_null (h.measure_singleton (g.symm y))
  have htm : MeasurableSet (g.symm ⁻¹' u) := g.symm.measurable hum
  have hy : y ∈ g.symm ⁻¹' u := by
    simp only [mem_preimage]
    exact hsub (mem_singleton (g.symm y))
  have hle : (ρ.map g) {y} ≤ (ρ.map g) (g.symm ⁻¹' u) :=
    measure_mono (singleton_subset_iff.mpr hy)
  rw [Measure.map_apply g.measurable htm] at hle
  have hpre : g ⁻¹' (g.symm ⁻¹' u) = u := by
    ext x
    simp
  rw [hpre, hu0] at hle
  exact le_antisymm hle zero_le

private lemma exists_atomless_condKernel_map_prodMap {α' : Type u'} {β' : Type v'}
    [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    {ζ : Measure (α × β)} [IsFiniteMeasure ζ]
    (κ : Kernel α β) (hκfin : IsFiniteKernel κ) (hκcond : ζ.IsCondKernel κ)
    (hκae : ∀ᵐ x ∂ζ.fst, NullSingletonClass (κ x)) :
    ∃ κ' : Kernel α' β', IsFiniteKernel κ' ∧
      (ζ.map (Prod.map e f)).IsCondKernel κ' ∧
      ∀ᵐ x' ∂(ζ.map (Prod.map e f)).fst, NullSingletonClass (κ' x') := by
  let κ' : Kernel α' β' := (κ.map f).comap e.symm e.symm.measurable
  have : IsFiniteKernel κ := hκfin
  have hκx : ∀ x : α, κ' (e x) = (κ x).map f := fun x ↦ by
    simp [κ', Kernel.comap_apply, Kernel.map_apply _ f.measurable]
  have hfst : (ζ.map (Prod.map e f)).fst = ζ.fst.map e := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply (e.measurable.prodMap f.measurable)
      (measurable_fst hs), Measure.map_apply e.measurable hs, Measure.fst_apply (e.measurable hs)]
    rfl
  refine ⟨κ', inferInstance, ⟨?_⟩, ?_⟩
  · ext s hs
    rw [hfst, Measure.compProd_apply hs, Measure.map_apply (e.measurable.prodMap f.measurable) hs,
      lintegral_map _ e.measurable]
    · conv_rhs => rw [← hκcond.disintegrate]
      rw [Measure.compProd_apply ((e.measurable.prodMap f.measurable) hs)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hκx x, Measure.map_apply f.measurable (measurable_prodMk_left hs)]
      rfl
    · exact Kernel.measurable_kernel_prodMk_left (κ := κ') hs
  · obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hκae)
    have hN'm : MeasurableSet (e.symm ⁻¹' N) := e.symm.measurable hNm
    have hN'0 : (ζ.map (Prod.map e f)).fst (e.symm ⁻¹' N) = 0 := by
      rw [hfst, Measure.map_apply e.measurable hN'm]
      have hpre : e ⁻¹' (e.symm ⁻¹' N) = N := by
        ext x
        simp
      rwa [hpre]
    have hae_not : ∀ᵐ x' ∂(ζ.map (Prod.map e f)).fst, x' ∉ e.symm ⁻¹' N := by
      rw [ae_iff]
      convert hN'0 using 2
      ext x'
      simp
    filter_upwards [hae_not] with x' hx'
    have hnot : e.symm x' ∉ N := hx'
    have hnull : NullSingletonClass (κ (e.symm x')) := by
      by_contra hbad
      exact hnot (hNsub hbad)
    have hκx' : κ' x' = (κ (e.symm x')).map f := by
      simpa using hκx (e.symm x')
    rw [hκx']
    exact nullSingletonClass_map_equiv f hnull

/-- Pushing a measure with atomless conditionals forward by measurable equivalences preserves
`HasAtomlessConditionals`. -/
theorem HasAtomlessConditionals.map_prodMap {α' : Type u'} {β' : Type v'}
    [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    {ζ : Measure (α × β)} (h : HasAtomlessConditionals ζ) :
    HasAtomlessConditionals (ζ.map (Prod.map e f)) := by
  rw [hasAtomlessConditionals_iff] at h ⊢
  obtain ⟨hfin, ⟨κ₁, hκ₁fin, hκ₁cond, hκ₁ae⟩, ⟨κ₂, hκ₂fin, hκ₂cond, hκ₂ae⟩⟩ := h
  have hswap : (ζ.map (Prod.map e f)).map Prod.swap = (ζ.map Prod.swap).map (Prod.map f e) := by
    rw [Measure.map_map measurable_swap (e.measurable.prodMap f.measurable),
      Measure.map_map (f.measurable.prodMap e.measurable) measurable_swap]
    rfl
  have hsnd : ((ζ.map Prod.swap).map (Prod.map f e)).fst = (ζ.map (Prod.map e f)).snd := by
    rw [← hswap, Measure.fst_map_swap]
  obtain ⟨κ₁', h1⟩ := exists_atomless_condKernel_map_prodMap e f κ₁ hκ₁fin hκ₁cond hκ₁ae
  obtain ⟨κ₂', h2fin, h2cond, h2ae⟩ :=
    exists_atomless_condKernel_map_prodMap f e κ₂ hκ₂fin hκ₂cond (by rwa [Measure.fst_map_swap])
  refine ⟨Measure.isFiniteMeasure_map _ _, ⟨κ₁', h1⟩, ⟨κ₂', h2fin, ?_, ?_⟩⟩
  · rwa [hswap]
  · rwa [← hsnd]

/-- Having atomless conditionals is invariant under Borel isomorphisms (`MeasurableEquiv`) of both
factors. -/
@[simp]
theorem hasAtomlessConditionals_map_prodMap_iff {α' : Type u'} {β' : Type v'}
    [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    {ζ : Measure (α × β)} :
    HasAtomlessConditionals (ζ.map (Prod.map e f)) ↔ HasAtomlessConditionals ζ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_prodMap e f⟩
  have h' := h.map_prodMap e.symm f.symm
  simpa [Measure.map_map (e.symm.measurable.prodMap f.symm.measurable)
    (e.measurable.prodMap f.measurable), Prod.map_comp_map] using h'

end Definitions

/-! ### Diagonal and Uniform Product Independence Witnesses -/

section Witnesses

universe u v

/-- Any diagonal coupling `μ.diagonalCoupling` on a space with measurable equality (for instance,
any `StandardBorelSpace`) is an extreme coupling of `μ` and `μ`. -/
theorem isExtremeCoupling_diagonalCoupling {α : Type u} [MeasurableSpace α] [MeasurableEq α]
    (μ : Measure α) :
    IsExtremeCoupling μ.diagonalCoupling μ μ := by
  refine isExtremeCoupling_iff.mpr ⟨Measure.isCoupling_diagonalCoupling μ, ?_⟩
  intro ζ₁ ζ₂ t ht0 ht1 hζ₁ hζ₂ hcomb
  have hdiagM : MeasurableSet (Set.diagonal α) := measurableSet_diagonal
  have hdiag0 : μ.diagonalCoupling (Set.diagonal α)ᶜ = 0 := by
    rw [Measure.diagonalCoupling_apply μ hdiagM.compl]
    have hempty : {x : α | (x, x) ∈ (Set.diagonal α)ᶜ} = ∅ := by
      ext x
      simp
    rw [hempty, measure_empty]
  have hcomb0 :
      ENNReal.ofReal t * ζ₁ (Set.diagonal α)ᶜ + ENNReal.ofReal (1 - t) * ζ₂ (Set.diagonal α)ᶜ =
        0 := by
    have h := congrArg (fun ρ : Measure (α × α) ↦ ρ (Set.diagonal α)ᶜ) hcomb
    simpa [add_apply, smul_apply, smul_eq_mul] using h.symm.trans hdiag0
  have ht_pos : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
  have h1t_pos : ENNReal.ofReal (1 - t) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne'
  have h1c : ζ₁ (Set.diagonal α)ᶜ = 0 :=
    (mul_eq_zero.mp (add_eq_zero.mp hcomb0).1).resolve_left ht_pos
  have h2c : ζ₂ (Set.diagonal α)ᶜ = 0 :=
    (mul_eq_zero.mp (add_eq_zero.mp hcomb0).2).resolve_left h1t_pos
  have h_eq_diag : ∀ {ρ : Measure (α × α)}, TauCeti.IsCoupling ρ μ μ →
      ρ (Set.diagonal α)ᶜ = 0 → ρ = μ.diagonalCoupling := by
    intro ρ hρ hρc
    ext s hs
    have hs1 : ρ s = ρ (s ∩ Set.diagonal α) := by
      have hpart := measure_inter_add_sdiff s hdiagM (μ := ρ)
      have hdiff0 : ρ (s \ Set.diagonal α) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hρc
      rw [← hpart, hdiff0, add_zero]
    let A : Set α := {x : α | (x, x) ∈ s}
    have hAm : MeasurableSet A := (measurable_id.prodMk measurable_id) hs
    have hset : s ∩ Set.diagonal α = (A ×ˢ univ) ∩ Set.diagonal α := by
      ext p
      rcases p with ⟨x, y⟩
      simp only [mem_inter_iff, mem_diagonal_iff, mem_prod, mem_univ, and_true, A,
        mem_ofPred_eq]
      constructor
      · rintro ⟨hxy, rfl⟩
        exact ⟨hxy, rfl⟩
      · rintro ⟨hxx, rfl⟩
        exact ⟨hxx, rfl⟩
    have hA1 : ρ (A ×ˢ univ) = ρ ((A ×ˢ univ) ∩ Set.diagonal α) := by
      have hpart := measure_inter_add_sdiff (A ×ˢ univ) hdiagM (μ := ρ)
      have hdiff0 : ρ ((A ×ˢ univ) \ Set.diagonal α) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hρc
      rw [← hpart, hdiff0, add_zero]
    rw [hs1, hset, ← hA1, hρ.measure_prod_univ hAm, Measure.diagonalCoupling_apply μ hs]
  exact ⟨h_eq_diag hζ₁ h1c, h_eq_diag hζ₂ h2c⟩

/-- For any nonzero measure `μ` on a measurable space with measurable equality,
`μ.diagonalCoupling` does not have atomless conditionals. -/
theorem not_hasAtomlessConditionals_diagonalCoupling {α : Type u} [MeasurableSpace α]
    [MeasurableEq α] {μ : Measure α} (hμ : μ ≠ 0) :
    ¬ HasAtomlessConditionals μ.diagonalCoupling := by
  intro h
  obtain ⟨hfin, ⟨κ₁, hκ₁fin, hκ₁cond, hκ₁ae⟩, _⟩ := hasAtomlessConditionals_iff.mp h
  have : IsFiniteMeasure μ.diagonalCoupling := hfin
  have : IsFiniteKernel κ₁ := hκ₁fin
  have hfst : μ.diagonalCoupling.fst = μ := (Measure.isCoupling_diagonalCoupling μ).fst_eq
  have : IsFiniteMeasure μ := by
    rw [← hfst]
    infer_instance
  have hdiag : μ.diagonalCoupling (Set.diagonal α) = μ univ := by
    rw [Measure.diagonalCoupling_apply μ measurableSet_diagonal]
    simp
  have hint : μ.diagonalCoupling (Set.diagonal α) = ∫⁻ x, κ₁ x {x} ∂μ := by
    conv_lhs => rw [← hκ₁cond.disintegrate]
    rw [hfst, Measure.compProd_apply measurableSet_diagonal]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hpre : Prod.mk x ⁻¹' Set.diagonal α = {x} := by
      ext y
      simp [eq_comm]
    dsimp only
    rw [hpre]
  have hzero : (fun x ↦ κ₁ x {x}) =ᵐ[μ] fun _ ↦ 0 := by
    rw [hfst] at hκ₁ae
    filter_upwards [hκ₁ae] with x hx
    exact hx.measure_singleton x
  rw [lintegral_congr_ae hzero, lintegral_zero] at hint
  rw [hdiag] at hint
  exact hμ (Measure.measure_univ_eq_zero.mp hint)

private lemma exists_condKernel_prod_atomless {α : Type u} {β : Type v} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass ν] :
    ∃ κ : Kernel α β, IsFiniteKernel κ ∧ (μ.prod ν).IsCondKernel κ ∧
      ∀ᵐ x ∂(μ.prod ν).fst, NullSingletonClass (κ x) := by
  by_cases hν : ν = 0
  · subst hν
    refine ⟨Kernel.const α (0 : Measure β), inferInstance, ⟨?_⟩,
      ae_of_all _ fun x ↦ by simp only [Kernel.const_apply]; infer_instance⟩
    rw [Measure.prod_zero, Measure.fst_zero, Measure.compProd_const, Measure.zero_prod]
  · let c : ℝ≥0∞ := ν univ
    have hc0 : c ≠ 0 := by
      intro h0
      exact hν (Measure.measure_univ_eq_zero.mp h0)
    have hc_top : c ≠ ⊤ := measure_ne_top ν univ
    let ν' : Measure β := c⁻¹ • ν
    have : IsProbabilityMeasure ν' := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hc_top]
    have hν'_null : NullSingletonClass ν' := by
      refine ⟨fun y ↦ ?_⟩
      rw [smul_apply, smul_eq_mul, measure_singleton, mul_zero]
    have : IsFiniteMeasure (c • μ) :=
      ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_top) (measure_lt_top μ univ)⟩
    have hfst : (μ.prod ν).fst = c • μ := by
      ext s hs
      rw [Measure.fst_apply hs, smul_apply, smul_eq_mul, ← prod_univ, Measure.prod_prod, mul_comm]
    refine ⟨Kernel.const α ν', inferInstance, ⟨?_⟩, ae_of_all _ fun _ ↦ hν'_null⟩
    rw [hfst, Measure.compProd_const, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ENNReal.mul_inv_cancel hc0 hc_top, one_smul]

/-- The product of any two finite atomless (`NullSingletonClass`) measures has atomless
conditionals. -/
theorem hasAtomlessConditionals_prod {α : Type u} {β : Type v} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    HasAtomlessConditionals (μ.prod ν) := by
  refine hasAtomlessConditionals_iff.mpr ⟨inferInstance, exists_condKernel_prod_atomless μ ν, ?_⟩
  obtain ⟨κ₂, hκ₂fin, hκ₂cond, hκ₂ae⟩ := exists_condKernel_prod_atomless ν μ
  refine ⟨κ₂, hκ₂fin, ?_, ?_⟩
  · rwa [Measure.prod_swap]
  · rwa [← Measure.fst_map_swap, Measure.prod_swap]

/-- Canonical Lebesgue uniform probability measure on the open unit interval `(0, 1)`. -/
def unitIntervalUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

lemma unitIntervalUniformMeasure_def :
    unitIntervalUniformMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rfl

instance isProbabilityMeasure_unitIntervalUniformMeasure :
    IsProbabilityMeasure unitIntervalUniformMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalUniformMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  norm_num

instance nullSingletonClass_unitIntervalUniformMeasure :
    NullSingletonClass unitIntervalUniformMeasure := by
  rw [unitIntervalUniformMeasure_def]
  infer_instance

/-- The uniform product measure on `(0, 1) × (0, 1)` satisfies `HasAtomlessConditionals`. -/
theorem hasAtomlessConditionals_unitIntervalUniformMeasure_prod :
    HasAtomlessConditionals (unitIntervalUniformMeasure.prod unitIntervalUniformMeasure) :=
  hasAtomlessConditionals_prod unitIntervalUniformMeasure unitIntervalUniformMeasure

/-- The uniform product measure on `(0, 1) × (0, 1)` is not an extreme coupling. -/
theorem not_isExtremeCoupling_unitIntervalUniformMeasure_prod :
    ¬ IsExtremeCoupling (unitIntervalUniformMeasure.prod unitIntervalUniformMeasure)
      unitIntervalUniformMeasure unitIntervalUniformMeasure := by
  intro hExt
  -- Step 1: Split `unitIntervalUniformMeasure` into halves on `(0, 1/2)` and `(1/2, 1)`.
  let A₁ : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
  let A₂ : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  let μ₁ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict A₁
  let μ₂ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict A₂
  have hofhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]
  have hhalf_sub : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ≥0∞) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hofhalf]
  have h12_mul2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h2_mul12 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
    rw [mul_comm, h12_mul2]
  have hsplit : (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ = unitIntervalUniformMeasure := by
    simp only [μ₁, μ₂, smul_smul, h12_mul2, one_smul]
    rw [unitIntervalUniformMeasure_def]
    ext s hs
    rw [add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
      Measure.restrict_apply hs]
    have hdisj : Disjoint (s ∩ A₁) (s ∩ A₂) := by
      refine disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      linarith [hx1.2.2, hx2.2.1]
    have hunion : (s ∩ A₁) ∪ (s ∩ A₂) = (s ∩ Ioo 0 1) \ {1 / 2} := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_Ioo, mem_sdiff, mem_singleton_iff, A₁, A₂]
      constructor
      · rintro (⟨hx, h0, hlt⟩ | ⟨hx, hgt, h1⟩)
        · exact ⟨⟨hx, h0, by linarith⟩, by linarith⟩
        · exact ⟨⟨hx, by linarith, h1⟩, by linarith⟩
      · rintro ⟨⟨hx, h0, h1⟩, hne⟩
        rcases lt_trichotomy x (1 / 2 : ℝ) with hlt | rfl | hgt
        · exact Or.inl ⟨hx, h0, hlt⟩
        · exact False.elim (hne rfl)
        · exact Or.inr ⟨hx, hgt, h1⟩
    rw [← measure_union hdisj (hs.inter measurableSet_Ioo), hunion,
      measure_sdiff_null (measure_singleton _)]
  have hm1_univ : μ₁ univ = 1 := by
    simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioo, A₁]
    rw [sub_zero, hofhalf, h2_mul12]
  have hm2_univ : μ₂ univ = 1 := by
    simp only [μ₂, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioo, A₂]
    rw [hhalf_sub, h2_mul12]
  have : IsProbabilityMeasure μ₁ := ⟨hm1_univ⟩
  have : IsProbabilityMeasure μ₂ := ⟨hm2_univ⟩
  -- Step 2: Write the product as the midpoint of block-diagonal and block-antidiagonal couplings.
  let ζ₁ : Measure (ℝ × ℝ) := (1 / 2 : ℝ≥0∞) • μ₁.prod μ₁ + (1 / 2 : ℝ≥0∞) • μ₂.prod μ₂
  let ζ₂ : Measure (ℝ × ℝ) := (1 / 2 : ℝ≥0∞) • μ₁.prod μ₂ + (1 / 2 : ℝ≥0∞) • μ₂.prod μ₁
  have hc₁ : TauCeti.IsCoupling ζ₁ unitIntervalUniformMeasure unitIntervalUniformMeasure := by
    rw [← hsplit]
    exact ((TauCeti.isCoupling_prod μ₁ μ₁).smul (1 / 2 : ℝ≥0∞)).add
      ((TauCeti.isCoupling_prod μ₂ μ₂).smul (1 / 2 : ℝ≥0∞))
  have hc₂ : TauCeti.IsCoupling ζ₂ unitIntervalUniformMeasure unitIntervalUniformMeasure := by
    have h2 := ((TauCeti.isCoupling_prod μ₁ μ₂).smul (1 / 2 : ℝ≥0∞)).add
      ((TauCeti.isCoupling_prod μ₂ μ₁).smul (1 / 2 : ℝ≥0∞))
    rw [hsplit] at h2
    rw [add_comm ((1 / 2 : ℝ≥0∞) • μ₂) _, hsplit] at h2
    exact h2
  have hcomb : unitIntervalUniformMeasure.prod unitIntervalUniformMeasure =
      ENNReal.ofReal (1 / 2 : ℝ) • ζ₁ + ENNReal.ofReal (1 - (1 / 2 : ℝ)) • ζ₂ := by
    rw [hofhalf, hhalf_sub]
    have hsp (a b : ℝ≥0∞) (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
        (a • ρ₁).prod (b • ρ₂) = (a * b) • ρ₁.prod ρ₂ := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    have hfin12 (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ρ) := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
      exact ENNReal.inv_lt_top.mpr (by norm_num)
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • μ₁) := hfin12 μ₁
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • μ₂) := hfin12 μ₂
    calc
      unitIntervalUniformMeasure.prod unitIntervalUniformMeasure
          = ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂).prod
              ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) := by rw [hsplit]
      _ = (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • (μ₁.prod μ₁ + μ₂.prod μ₂)) +
            (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • (μ₁.prod μ₂ + μ₂.prod μ₁)) := by
          rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
            hsp _ _ μ₁ μ₁, hsp _ _ μ₁ μ₂, hsp _ _ μ₂ μ₁, hsp _ _ μ₂ μ₂]
          ext s
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
      _ = (1 / 2 : ℝ≥0∞) • ζ₁ + (1 / 2 : ℝ≥0∞) • ζ₂ := by
          simp only [ζ₁, ζ₂, smul_add]
  -- Step 3: Compare masses on `A₁ ×ˢ A₂` (`0` vs `1/4`) to contradict extremity.
  obtain ⟨hz1, _⟩ := (isExtremeCoupling_iff.mp hExt).2 (by norm_num) (by norm_num) hc₁ hc₂ hcomb
  have heval := congrArg (fun ρ : Measure (ℝ × ℝ) ↦ ρ (A₁ ×ˢ A₂)) hz1
  have hlhs : ζ₁ (A₁ ×ˢ A₂) = 0 := by
    have hempty : A₁ ∩ A₂ = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and, A₁, A₂]
      intro h1 h2
      linarith [h1.2, h2]
    have hdisj1 : μ₁ A₂ = 0 := by
      simp only [μ₁, smul_apply, smul_eq_mul]
      rw [Measure.restrict_apply measurableSet_Ioo, inter_comm, hempty, measure_empty, mul_zero]
    have hdisj2 : μ₂ A₁ = 0 := by
      simp only [μ₂, smul_apply, smul_eq_mul]
      rw [Measure.restrict_apply measurableSet_Ioo, hempty, measure_empty, mul_zero]
    simp [ζ₁, Measure.prod_prod, hdisj1, hdisj2]
  have hrhs : (unitIntervalUniformMeasure.prod unitIntervalUniformMeasure) (A₁ ×ˢ A₂) =
      (1 / 4 : ℝ≥0∞) := by
    have hA1 : unitIntervalUniformMeasure A₁ = 1 / 2 := by
      rw [unitIntervalUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo]
      have hinter : A₁ ∩ Set.Ioo (0 : ℝ) 1 = A₁ :=
        inter_eq_left.mpr fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
      rw [hinter, Real.volume_Ioo, sub_zero, hofhalf]
    have hA2 : unitIntervalUniformMeasure A₂ = 1 / 2 := by
      rw [unitIntervalUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo]
      have hinter : A₂ ∩ Set.Ioo (0 : ℝ) 1 = A₂ :=
        inter_eq_left.mpr fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
      rw [hinter, Real.volume_Ioo, hhalf_sub]
    rw [Measure.prod_prod, hA1, hA2, one_div, one_div,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [hlhs, hrhs] at heval
  have hne : (0 : ℝ≥0∞) ≠ 1 / 4 := by
    rw [one_div]
    exact (ENNReal.inv_pos.mpr (by norm_num)).ne
  exact hne heval

end Witnesses

/-! ### Unit-Circle Arclength Measure, Chord Intersection, Affine Span, and Barycenter -/

section CircleAndSphere

/-- Canonical unit-circle arclength probability measure on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, defined as
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))`. -/
def circleUniformMeasure : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))

lemma circleUniformMeasure_def :
    circleUniformMeasure =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rfl

instance isProbabilityMeasure_circleUniformMeasure :
    IsProbabilityMeasure circleUniformMeasure := by
  rw [circleUniformMeasure_def]
  infer_instance

/-- In any finite-dimensional real inner product space of dimension at least `2`, the uniform
sphere measure `TauCeti.Probability.uniformSphereMeasure E` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    NullSingletonClass (TauCeti.Probability.uniformSphereMeasure E) := by
  refine ⟨fun x₀ ↦ ?_⟩
  let v : E := x₀.val
  have hvnorm : ‖v‖ = 1 := by simp [v]
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hvnorm
    norm_num at hvnorm
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪v, (u : E)⟫
  have hfm : Measurable f := (continuous_const.inner continuous_subtype_val).measurable
  have hmem : ⟪v, (x₀ : E)⟫ = 1 := by
    change ⟪v, v⟫ = 1
    rw [real_inner_self_eq_norm_sq, hvnorm, one_pow]
  have hsub : ({x₀} : Set (Metric.sphere (0 : E) 1)) ⊆ f ⁻¹' {1} := by
    intro y hy
    rcases mem_singleton_iff.mp hy with rfl
    exact mem_singleton_iff.mpr hmem
  have hle : TauCeti.Probability.uniformSphereMeasure E {x₀} ≤
      ((TauCeti.Probability.uniformSphereMeasure E).map f) {1} := by
    rw [Measure.map_apply hfm (measurableSet_singleton 1)]
    exact measure_mono hsub
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
  have hbeta : NullSingletonClass
      (betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
        (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
    rw [betaMeasure]
    infer_instance
  have hinj : Function.Injective (fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x)) := by
    intro a b hab
    dsimp only at hab
    rw [hvnorm] at hab
    linarith
  have hnull : NullSingletonClass
      ((betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
        (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x))) :=
    Measure.nullSingletonClass_map_of_injective (by fun_prop) hinj
  rw [← hmap] at hnull
  have hz : ((TauCeti.Probability.uniformSphereMeasure E).map f) {1} = 0 :=
    hnull.measure_singleton 1
  exact le_antisymm (hle.trans_eq hz) zero_le

instance nullSingletonClass_circleUniformMeasure :
    NullSingletonClass circleUniformMeasure := by
  rw [circleUniformMeasure_def]
  exact nullSingletonClass_uniformSphereMeasure (by simp)

/-- Any affine subspace of dimension at most `1` in a finite-dimensional real inner product space
meets any sphere `Metric.sphere c r` in at most two points. -/
theorem exists_subset_pair_inter_sphere_of_finrank_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : AffineSubspace ℝ E)
    (hL : Module.finrank ℝ L.direction ≤ 1) (c : E) (r : ℝ) :
    ∃ p q : E, (L : Set E) ∩ Metric.sphere c r ⊆ {p, q} := by
  -- Step 1: Handle empty or zero-dimensional affine subspaces directly.
  rcases Set.eq_empty_or_nonempty (L : Set E) with hEmpty | ⟨p₀, hp₀⟩
  · refine ⟨0, 0, ?_⟩
    rw [hEmpty, empty_inter]
    exact empty_subset _
  by_cases hdir : L.direction = ⊥
  · refine ⟨p₀, p₀, fun x hx ↦ ?_⟩
    have hmem : x -ᵥ p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hx.1 hp₀
    rw [hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
    simp [hmem]
  -- Step 2: Parametrize the 1-dimensional line `p₀ + t • v` and derive the quadratic equation.
  have hpos : 0 < Module.finrank ℝ L.direction :=
    Module.finrank_pos_iff.mpr ((Submodule.nontrivial_iff_ne_bot).mpr hdir)
  have hfin1 : Module.finrank ℝ L.direction = 1 := le_antisymm hL hpos
  obtain ⟨v₀, hv₀_ne, hv₀_span⟩ := finrank_eq_one_iff'.mp hfin1
  let v : E := (v₀ : E)
  have hv_ne : v ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  let T : Set ℝ := {t : ℝ | p₀ + t • v ∈ Metric.sphere c r}
  have hparam : ∀ x ∈ (L : Set E) ∩ Metric.sphere c r, ∃ t ∈ T, x = p₀ + t • v := by
    intro x ⟨hxL, hxS⟩
    have hdiff : x -ᵥ p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hxL hp₀
    obtain ⟨t, ht⟩ := hv₀_span ⟨x -ᵥ p₀, hdiff⟩
    have hxeq : x = p₀ + t • v := by
      have ht' : t • v = x - p₀ := by simpa [v, vsub_eq_sub] using congrArg Subtype.val ht
      rw [ht', add_sub_cancel]
    refine ⟨t, ?_, hxeq⟩
    simpa [T, ← hxeq] using hxS
  have hquad : ∀ t ∈ T, ‖v‖ ^ 2 * t ^ 2 + (2 * ⟪p₀ - c, v⟫) * t +
      (‖p₀ - c‖ ^ 2 - r ^ 2) = 0 := by
    intro t ht
    have hdist : ‖(p₀ - c) + t • v‖ = r := by
      simpa [T, mem_sphere_iff_norm, add_sub_right_comm] using ht
    have hsq : ‖(p₀ - c) + t • v‖ ^ 2 = r ^ 2 := by rw [hdist]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hsq
    linarith
  -- Step 3: Show a nondegenerate quadratic over `ℝ` has at most two solutions in `T`.
  have hvsq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  have hT_sub : ∃ t₁ t₂ : ℝ, T ⊆ {t₁, t₂} := by
    by_cases hT0 : T.Nonempty
    · obtain ⟨t₁, ht₁⟩ := hT0
      by_cases hT1 : ∃ t₂ ∈ T, t₂ ≠ t₁
      · obtain ⟨t₂, ht₂, hne⟩ := hT1
        refine ⟨t₁, t₂, fun t₃ ht₃ ↦ ?_⟩
        by_cases h31 : t₃ = t₁
        · exact Or.inl h31
        · have h1 := hquad t₁ ht₁
          have h2 := hquad t₂ ht₂
          have h3 := hquad t₃ ht₃
          have hd21 : (t₂ - t₁) * (‖v‖ ^ 2 * (t₂ + t₁) + 2 * ⟪p₀ - c, v⟫) = 0 := by
            linear_combination h2 - h1
          have hd31 : (t₃ - t₁) * (‖v‖ ^ 2 * (t₃ + t₁) + 2 * ⟪p₀ - c, v⟫) = 0 := by
            linear_combination h3 - h1
          have hsum2 : ‖v‖ ^ 2 * (t₂ + t₁) + 2 * ⟪p₀ - c, v⟫ = 0 :=
            (mul_eq_zero.mp hd21).resolve_left (sub_ne_zero.mpr hne)
          have hsum3 : ‖v‖ ^ 2 * (t₃ + t₁) + 2 * ⟪p₀ - c, v⟫ = 0 :=
            (mul_eq_zero.mp hd31).resolve_left (sub_ne_zero.mpr h31)
          have hdiff32 : ‖v‖ ^ 2 * (t₃ - t₂) = 0 := by linear_combination hsum3 - hsum2
          exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hdiff32).resolve_left hvsq))
      · refine ⟨t₁, t₁, fun t ht ↦ ?_⟩
        by_contra hnot
        have hne : t ≠ t₁ := fun heq ↦ hnot (by simp [heq])
        exact hT1 ⟨t, ht, hne⟩
    · refine ⟨0, 0, fun t ht ↦ False.elim (hT0 ⟨t, ht⟩)⟩
  obtain ⟨t₁, t₂, ht₁₂⟩ := hT_sub
  refine ⟨p₀ + t₁ • v, p₀ + t₂ • v, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := hparam x hx
  rcases ht₁₂ ht with rfl | rfl <;> simp

/-- Under any atomless (`NullSingletonClass`) measure `η` on `EuclideanSpace ℝ (Fin 2)`, every
proper affine subspace `L ≠ ⊤` meets the unit circle in an `η`-null set. -/
theorem measure_inter_sphere_eq_zero_of_affineSubspace_ne_top
    (η : Measure (EuclideanSpace ℝ (Fin 2))) [NullSingletonClass η]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : L ≠ ⊤) :
    η ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  by_cases hEmpty : (L : Set (EuclideanSpace ℝ (Fin 2))) = ∅
  · simp [hEmpty]
  have hne : L.direction ≠ ⊤ := fun htop ↦
    hL ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (Set.nonempty_iff_ne_empty.mpr hEmpty)).mp htop)
  have hlt : Module.finrank ℝ L.direction < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.finrank_lt hne
  rw [finrank_euclideanSpace_fin] at hlt
  obtain ⟨p, q, hpq⟩ :=
    exists_subset_pair_inter_sphere_of_finrank_le_one L (Nat.lt_succ_iff.mp hlt) 0 1
  have hfin : ({p, q} : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
    (Set.finite_singleton q).insert p
  exact measure_mono_null hpq (hfin.measure_zero η)

/-- For any atomless probability measure `η` on `EuclideanSpace ℝ (Fin 2)` supported on the unit
circle `Metric.sphere 0 1`, every set `S` of full `η`-measure (`η Sᶜ = 0`) has full affine span
`affineSpan ℝ S = ⊤`. -/
theorem affineSpan_eq_top_of_ae_mem_of_sphere
    (η : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure η] [NullSingletonClass η]
    (hsph : η (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : η Sᶜ = 0) :
    affineSpan ℝ S = ⊤ := by
  by_contra hne
  have hsub : S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      (affineSpan ℝ S : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    inter_subset_inter_left _ (subset_affineSpan ℝ S)
  have hnull : η (S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 :=
    measure_mono_null hsub (measure_inter_sphere_eq_zero_of_affineSubspace_ne_top η hne)
  have hcompl : η (S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null hS hsph
  have huniv : η univ = 0 := by
    have hle : η univ ≤ η (S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) +
        η (S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
      (measure_mono fun x _ ↦ em _).trans (measure_union_le _ _)
    rw [hnull, hcompl, add_zero] at hle
    exact le_antisymm hle zero_le
  exact IsProbabilityMeasure.ne_zero η (Measure.measure_univ_eq_zero.mp huniv)

/-- Under the hypotheses of `affineSpan_eq_top_of_ae_mem_of_sphere`, any full-measure subset `S`
also has full vector span `vectorSpan ℝ S = ⊤`. -/
theorem vectorSpan_eq_top_of_ae_mem_of_sphere
    (η : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure η] [NullSingletonClass η]
    (hsph : η (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : η Sᶜ = 0) :
    vectorSpan ℝ S = ⊤ := by
  rw [← direction_affineSpan ℝ S,
    affineSpan_eq_top_of_ae_mem_of_sphere η hsph hS, AffineSubspace.direction_top]

/-- Strict triangle inequality for the barycenter of an atomless (`NullSingletonClass`)
probability measure `η` supported on the unit sphere `Metric.sphere (0 : E) 1`: `‖∫ u, u ∂η‖ < 1`.
-/
theorem norm_integral_lt_one_of_nullSingletonClass_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (η : Measure E) [IsProbabilityMeasure η]
    [NullSingletonClass η] (hsph : η (Metric.sphere (0 : E) 1)ᶜ = 0) :
    ‖∫ u, u ∂η‖ < 1 := by
  have hae_sph : ∀ᵐ u ∂η, ‖u‖ = 1 := by
    filter_upwards [ae_iff.mpr hsph] with u hu
    simpa [mem_sphere_zero_iff_norm] using hu
  have hint_id : Integrable (fun u : E ↦ u) η := by
    refine Integrable.of_bound (continuous_id.aestronglyMeasurable) 1 ?_
    filter_upwards [hae_sph] with u hu
    rw [hu]
  have hle : ‖∫ u, u ∂η‖ ≤ 1 := by
    calc ‖∫ u, u ∂η‖
        ≤ ∫ u, ‖u‖ ∂η := norm_integral_le_integral_norm _
      _ = ∫ _ : E, (1 : ℝ) ∂η := integral_congr_ae hae_sph
      _ = 1 := by simp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set m : E := ∫ u, u ∂η
  have hm_sq : ‖m‖ ^ 2 = 1 := by rw [heq, one_pow]
  have hint_inner : ∫ u, ⟪m, u⟫ ∂η = 1 := by
    have hcomm : ⟪m, ∫ u, u ∂η⟫ = ∫ u, ⟪m, u⟫ ∂η := by
      simpa using (ContinuousLinearMap.integral_comp_comm (innerSL ℝ m) hint_id).symm
    rw [← hcomm]
    change ⟪m, m⟫ = 1
    rw [real_inner_self_eq_norm_sq, hm_sq]
  have hae_nonneg : (fun _ ↦ (0 : ℝ)) ≤ᵐ[η] fun u ↦ 1 - ⟪m, u⟫ := by
    filter_upwards [hae_sph] with u hu
    have hcs : ⟪m, u⟫ ≤ ‖m‖ * ‖u‖ := real_inner_le_norm m u
    rw [heq, hu, mul_one] at hcs
    linarith
  have hint_diff : Integrable (fun u ↦ 1 - ⟪m, u⟫) η :=
    (integrable_const (1 : ℝ)).sub ((innerSL ℝ m).integrable_comp hint_id)
  have hint_zero : ∫ u, (1 - ⟪m, u⟫) ∂η = 0 := by
    have h1 : ∫ u, (1 - (innerSL ℝ m) u) ∂η = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) ((innerSL ℝ m).integrable_comp hint_id),
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        show (∫ u, (innerSL ℝ m) u ∂η) = ∫ u, ⟪m, u⟫ ∂η from rfl, hint_inner, sub_self]
    exact h1
  have hae_one : ∀ᵐ u ∂η, ⟪m, u⟫ = 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_diff).mp hint_zero]
      with u hu
    linarith [show 1 - ⟪m, u⟫ = 0 from hu]
  have hae_eq : ∀ᵐ u ∂η, u = m := by
    filter_upwards [hae_sph, hae_one] with u hu_norm hu_inn
    have hdist_sq : ‖u - m‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, hm_sq, real_inner_comm m u, hu_inn]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist_sq))
  have hm_compl : η {m}ᶜ = 0 := by
    rw [show ({m}ᶜ : Set E) = {a | ¬ a = m} by ext a; simp]
    exact ae_iff.mp hae_eq
  have hm_sing : η {m} = 0 := measure_singleton m
  have huniv : η univ = 0 := by
    have hle' : η univ ≤ η {m} + η {m}ᶜ :=
      (measure_mono fun u _ ↦ em _).trans (measure_union_le _ _)
    rw [hm_sing, hm_compl, add_zero] at hle'
    exact le_antisymm hle' zero_le
  exact IsProbabilityMeasure.ne_zero η (Measure.measure_univ_eq_zero.mp huniv)

end CircleAndSphere

/-! ### Sphere Barycenter and Full-Span Consequences -/

section CircleBarycenterSpan

private lemma cond_sphere_barycenter_and_span
    (κ : Kernel (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hκ : ∀ᵐ x ∂circleUniformMeasure,
      IsProbabilityMeasure (κ x) ∧ NullSingletonClass (κ x)) :
    ∀ᵐ x ∂circleUniformMeasure,
      ‖∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (u : EuclideanSpace ℝ (Fin 2)) ∂κ x‖ < 1 ∧
        ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          κ x Sᶜ = 0 →
            affineSpan ℝ ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S) = ⊤ ∧
              vectorSpan ℝ ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S) = ⊤ := by
  filter_upwards [hκ] with x ⟨hxprob, hxnull⟩
  let η : Measure (EuclideanSpace ℝ (Fin 2)) := (κ x).map Subtype.val
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
      hxprob
  have : NullSingletonClass (κ x) := hxnull
  have : NullSingletonClass η :=
    Measure.nullSingletonClass_map_of_injective continuous_subtype_val.measurable
      Subtype.val_injective
  have hsph : η (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
    rw [Measure.map_apply continuous_subtype_val.measurable
      Metric.isClosed_sphere.measurableSet.compl]
    have hempty : (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = ∅ := by
      ext u
      simp
    rw [hempty, measure_empty]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · have hint : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (u : EuclideanSpace ℝ (Fin 2)) ∂κ x = ∫ w : EuclideanSpace ℝ (Fin 2), w ∂η :=
      (integral_map continuous_subtype_val.measurable.aemeasurable
        continuous_id.aestronglyMeasurable).symm
    rw [hint]
    exact norm_integral_lt_one_of_nullSingletonClass_sphere η hsph
  · have hSc : η ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S)ᶜ = 0 := by
      obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS
      have hUm : MeasurableSet
          (((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            EuclideanSpace ℝ (Fin 2)) '' T) ∪
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ) :=
        ((MeasurableEmbedding.subtype_coe
          Metric.isClosed_sphere.measurableSet).measurableSet_image.mpr hTm).union
          Metric.isClosed_sphere.measurableSet.compl
      have hsub : ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S)ᶜ ⊆
          ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' T) ∪
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
        intro y hy
        by_cases hys : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
        · left
          refine ⟨⟨y, hys⟩, hST ?_, rfl⟩
          intro hmem
          exact hy ⟨⟨y, hys⟩, hmem, rfl⟩
        · exact Or.inr hys
      have hle : η ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S)ᶜ ≤
          η (((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' T) ∪
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ) :=
        measure_mono hsub
      rw [Measure.map_apply continuous_subtype_val.measurable hUm] at hle
      have hpre : (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
          (((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' T) ∪
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ) = T := by
        ext u
        simp
      rw [hpre, hT0] at hle
      exact le_antisymm hle zero_le
    exact ⟨affineSpan_eq_top_of_ae_mem_of_sphere η hsph hSc,
      vectorSpan_eq_top_of_ae_mem_of_sphere η hsph hSc⟩

/-- Any measure `ζ` on `S¹ × S¹` with `circleUniformMeasure` marginals and atomless conditionals
has conditional kernels `κ₁, κ₂` whose fibers almost surely have barycenter norm `< 1` and
assign full affine and vector span `⊤` to every full-measure subset of `S¹`. -/
theorem hasAtomlessConditionals_condKernel_barycenter_and_span
    {ζ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hc : TauCeti.IsCoupling ζ circleUniformMeasure circleUniformMeasure)
    (ha : HasAtomlessConditionals ζ) :
    (∃ κ₁ : Kernel (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsFiniteKernel κ₁ ∧ ζ.IsCondKernel κ₁ ∧
        ∀ᵐ x ∂circleUniformMeasure,
          ‖∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (u : EuclideanSpace ℝ (Fin 2)) ∂κ₁ x‖ < 1 ∧
            ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
              κ₁ x Sᶜ = 0 →
                affineSpan ℝ ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S) = ⊤ ∧
                  vectorSpan ℝ ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S) = ⊤) ∧
    (∃ κ₂ : Kernel (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsFiniteKernel κ₂ ∧ (ζ.map Prod.swap).IsCondKernel κ₂ ∧
        ∀ᵐ y ∂circleUniformMeasure,
          ‖∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (u : EuclideanSpace ℝ (Fin 2)) ∂κ₂ y‖ < 1 ∧
            ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
              κ₂ y Sᶜ = 0 →
                affineSpan ℝ ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S) = ⊤ ∧
                  vectorSpan ℝ ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' S) = ⊤) := by
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨hfin, ⟨κ₁, hκ₁fin, hκ₁cond, hκ₁ae⟩, ⟨κ₂, hκ₂fin, hκ₂cond, hκ₂ae⟩⟩ :=
    hasAtomlessConditionals_iff.mp ha
  have : IsFiniteMeasure ζ := hfin
  have : IsFiniteKernel κ₁ := hκ₁fin
  have : IsFiniteKernel κ₂ := hκ₂fin
  have hae₁_eq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₁
    hκ₁cond.disintegrate.symm
  have hae₂_eq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₂
    hκ₂cond.disintegrate.symm
  rw [hc.fst_eq] at hκ₁ae hae₁_eq
  rw [Measure.fst_map_swap, hc.snd_eq] at hae₂_eq
  rw [hc.snd_eq] at hκ₂ae
  refine ⟨⟨κ₁, hκ₁fin, hκ₁cond, cond_sphere_barycenter_and_span κ₁ ?_⟩,
    ⟨κ₂, hκ₂fin, hκ₂cond, cond_sphere_barycenter_and_span κ₂ ?_⟩⟩
  · filter_upwards [hκ₁ae, hae₁_eq] with x hx heq
    exact ⟨by rw [heq]; infer_instance, hx⟩
  · filter_upwards [hκ₂ae, hae₂_eq] with y hy heq
    exact ⟨by rw [heq]; infer_instance, hy⟩

end CircleBarycenterSpan

end PaperLib.ProbabilityTheory
