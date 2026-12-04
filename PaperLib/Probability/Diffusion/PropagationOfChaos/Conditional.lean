module

public import PaperLib.Probability.Diffusion.PropagationOfChaos.Basic
public import TauCeti.MeasureTheory.Measure.ProductKernel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.UniformOn
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Conditional Propagation of Chaos on Polish Borel Spaces

This module establishes conditional propagation of chaos on Polish Borel spaces—strictly
generalizing locally compact formulations—for triangular particle arrays coupled to a macro state.

## Main definitions

* `PaperLib.ProbabilityTheory.IsConvenientArray`: convenient triangular arrays excluding a
  distinguished index `i₀ n` with almost-everywhere continuous conditional joint law
  `condJointLaw η ∘ X`.
* `PaperLib.ProbabilityTheory.SatisfiesCondPropagationOfChaos`: conditional propagation of chaos
  for a convenient triangular array toward a limit `(X, η)`.

## Main results

* `PaperLib.ProbabilityTheory.IsConvenientArray.isExchangeableExcluding`,
  `PaperLib.ProbabilityTheory.IsConvenientArray.dependsContinuouslyOn`,
  `PaperLib.ProbabilityTheory.isConvenientArray_of_ae_continuousAt`:
  projections and continuity constructor for convenient arrays.
* `PaperLib.ProbabilityTheory.map_triple_eq_bind_of_condIndepFun`:
  bridge from conditional independence `CondIndepFun` and regular conditional distributions
  `condDistrib` to the conditional product mixture law `(μ'.map X).bind (x ↦ δ_x ⊗ (η x ⊗ η x))`.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_bind_dirac_prod_pair`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_bind_dirac_prod_pi`:
  probability-measure instances for conditional product mixtures.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_jointEmpiricalMeasure_of_triple`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_prefix_of_jointEmpiricalMeasure`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_jointEmpiricalMeasure_iff_forall_marginals`:
  conditional propagation of chaos on Polish Borel spaces: triple (`k = 3`, i.e.
  `(Xn n, Yn n j₁, Yn n j₂)`) sufficiency for `(Xn n, jointEmpiricalMeasure (Xn n) (Yn n)) →ᵈ
  (X, condJointLaw η ∘ X)`, forward convergence of arbitrary `r`-tuples avoiding `i₀ n`, and full
  equivalence.

## References

* Olav Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005.
  DOI: `10.1007/0-387-28861-9`.
* Alain-Sol Sznitman, *Topics in Propagation of Chaos*, in École d'Été de Probabilités de
  Saint-Flour XIX — 1989, Lecture Notes in Mathematics 1464, Springer, 1991, pp. 165–251.
  DOI: `10.1007/bfb0085169`.
* Stéphane Mischler, Clément Mouhot, and Bernt Wennberg, *A new approach to quantitative
  propagation of chaos for drift, diffusion and jump processes*, Probability Theory and Related
  Fields 161 (2013), no. 1–2, 1–59. DOI: `10.1007/s00440-013-0542-8`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction TopologicalSpace Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Convenient Arrays and Conditional Propagation of Chaos Predicates -/

section ConvenientAndCPC

/-- A triangular array `(Xn, Yn)` with distinguished excluded indices `i₀` is convenient with
respect to a limit macro variable `X` and conditional kernel `η : α → ProbabilityMeasure β` if each
row `(Xn n, Yn n)` is exchangeable excluding `i₀ n` under `μ n` and the conditional joint law
`condJointLaw η ∘ X` depends continuously on `X` under `μ'`. -/
def IsConvenientArray {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {κ : ℕ → Type*} {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    (Xn : (n : ℕ) → Ω n → α) (Yn : (n : ℕ) → κ n → Ω n → β) (i₀ : (n : ℕ) → κ n)
    (X : Ω' → α) (η : α → ProbabilityMeasure β)
    (μ : (n : ℕ) → Measure (Ω n)) (μ' : Measure Ω') : Prop :=
  (∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n)) ∧
    DependsContinuouslyOn (fun ω' ↦ condJointLaw η (X ω')) X μ'

theorem isConvenientArray_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {κ : ℕ → Type*} {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    (Xn : (n : ℕ) → Ω n → α) (Yn : (n : ℕ) → κ n → Ω n → β) (i₀ : (n : ℕ) → κ n)
    (X : Ω' → α) (η : α → ProbabilityMeasure β)
    (μ : (n : ℕ) → Measure (Ω n)) (μ' : Measure Ω') :
    IsConvenientArray Xn Yn i₀ X η μ μ' =
      ((∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n)) ∧
        DependsContinuouslyOn (fun ω' ↦ condJointLaw η (X ω')) X μ') := by
  rfl

theorem isConvenientArray_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {κ : ℕ → Type*} {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → κ n → Ω n → β} {i₀ : (n : ℕ) → κ n}
    {X : Ω' → α} {η : α → ProbabilityMeasure β}
    {μ : (n : ℕ) → Measure (Ω n)} {μ' : Measure Ω'} :
    IsConvenientArray Xn Yn i₀ X η μ μ' ↔
      (∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n)) ∧
        DependsContinuouslyOn (fun ω' ↦ condJointLaw η (X ω')) X μ' := by
  exact Iff.rfl

/-- Rowwise index-excluding exchangeability extracted from `IsConvenientArray`. -/
theorem IsConvenientArray.isExchangeableExcluding {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {κ : ℕ → Type*} {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → κ n → Ω n → β} {i₀ : (n : ℕ) → κ n}
    {X : Ω' → α} {η : α → ProbabilityMeasure β}
    {μ : (n : ℕ) → Measure (Ω n)} {μ' : Measure Ω'}
    (h : IsConvenientArray Xn Yn i₀ X η μ μ') (n : ℕ) :
    IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n) := by
  exact h.1 n

/-- Continuous dependence of `condJointLaw η ∘ X` on `X` extracted from `IsConvenientArray`. -/
theorem IsConvenientArray.dependsContinuouslyOn {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {κ : ℕ → Type*} {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → κ n → Ω n → β} {i₀ : (n : ℕ) → κ n}
    {X : Ω' → α} {η : α → ProbabilityMeasure β}
    {μ : (n : ℕ) → Measure (Ω n)} {μ' : Measure Ω'}
    (h : IsConvenientArray Xn Yn i₀ X η μ μ') :
    DependsContinuouslyOn (fun ω' ↦ condJointLaw η (X ω')) X μ' := by
  exact h.2

/-- Constructor for `IsConvenientArray` from a measurable `(μ'.map X)`-almost-everywhere continuous
conditional kernel `η : α → ProbabilityMeasure β`. -/
theorem isConvenientArray_of_ae_continuousAt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {κ : ℕ → Type*} {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [PseudoMetrizableSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → κ n → Ω n → β} {i₀ : (n : ℕ) → κ n}
    {X : Ω' → α} {η : α → ProbabilityMeasure β}
    {μ : (n : ℕ) → Measure (Ω n)} {μ' : Measure Ω'}
    (hexch : ∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n))
    (hη_meas : Measurable η) (hη_cont : ∀ᵐ x ∂(μ'.map X), ContinuousAt η x) :
    IsConvenientArray Xn Yn i₀ X η μ μ' := by
  rw [isConvenientArray_iff]
  exact ⟨hexch, (dependsContinuouslyOn_iff _ _ _).mpr
    ⟨condJointLaw η, measurable_condJointLaw hη_meas,
      hη_cont.mono fun _ hx ↦ continuousAt_condJointLaw hx, EventuallyEq.rfl⟩⟩

/-- A triangular array `(Xn, Yn)` with excluded indices `i₀` satisfies conditional propagation of
chaos with limit `(X, η)` if it is convenient and `(Xn n, jointEmpiricalMeasure (Xn n) (Yn n))`
converges in distribution to `(X, condJointLaw η ∘ X)`. -/
def SatisfiesCondPropagationOfChaos {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α] [StandardBorelSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] [StandardBorelSpace β]
    (Xn : (n : ℕ) → Ω n → α) (Yn : (n : ℕ) → κ n → Ω n → β) (i₀ : (n : ℕ) → κ n)
    (X : Ω' → α) (η : α → ProbabilityMeasure β) : Prop :=
  IsConvenientArray Xn Yn i₀ X η μ μ' ∧
    TendstoInDistribution
      (fun n ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)))
      atTop (fun ω' ↦ (X ω', condJointLaw η (X ω'))) μ μ'

theorem satisfiesCondPropagationOfChaos_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α] [StandardBorelSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] [StandardBorelSpace β]
    (Xn : (n : ℕ) → Ω n → α) (Yn : (n : ℕ) → κ n → Ω n → β) (i₀ : (n : ℕ) → κ n)
    (X : Ω' → α) (η : α → ProbabilityMeasure β) :
    SatisfiesCondPropagationOfChaos (μ := μ) (μ' := μ') Xn Yn i₀ X η =
      (IsConvenientArray Xn Yn i₀ X η μ μ' ∧
        TendstoInDistribution
          (fun n ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)))
          atTop (fun ω' ↦ (X ω', condJointLaw η (X ω'))) μ μ') := by
  rfl

theorem satisfiesCondPropagationOfChaos_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α] [StandardBorelSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] [StandardBorelSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → κ n → Ω n → β} {i₀ : (n : ℕ) → κ n}
    {X : Ω' → α} {η : α → ProbabilityMeasure β} :
    SatisfiesCondPropagationOfChaos (μ := μ) (μ' := μ') Xn Yn i₀ X η ↔
      IsConvenientArray Xn Yn i₀ X η μ μ' ∧
        TendstoInDistribution
          (fun n ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)))
          atTop (fun ω' ↦ (X ω', condJointLaw η (X ω'))) μ μ' := by
  exact Iff.rfl

end ConvenientAndCPC

/-! ### 2. Conditional Independence Bridge and Conditional Product Mixtures -/

section CondIndepBridge

/-- If `Y₁` and `Y₂` are conditionally independent given `X` under `μ'` and both regular conditional
distributions `condDistrib Y₁ X μ'` and `condDistrib Y₂ X μ'` agree `(μ'.map X)`-almost everywhere
with `η : α → ProbabilityMeasure β`, then the joint law of `(X, Y₁, Y₂)` equals the conditional
product mixture `(μ'.map X).bind (x ↦ δ_x ⊗ (η x ⊗ η x))`. -/
theorem map_triple_eq_bind_of_condIndepFun
    {Ω' α β : Type*} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω' → α} {Y₁ Y₂ : Ω' → β} {η : α → ProbabilityMeasure β}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hindep : Y₁ ⟂ᵢ[X, hX; μ'] Y₂)
    (hcond₁ : ∀ᵐ x ∂(μ'.map X), condDistrib Y₁ X μ' x = (η x : Measure β))
    (hcond₂ : ∀ᵐ x ∂(μ'.map X), condDistrib Y₂ X μ' x = (η x : Measure β)) :
    μ'.map (fun ω ↦ (X ω, Y₁ ω, Y₂ ω)) =
      (μ'.map X).bind
        (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β))) := by
  rw [(condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY₁ hY₂ hX).mp hindep]
  refine Measure.bind_congr_right ?_
  filter_upwards [hcond₁, hcond₂] with x hx₁ hx₂
  simp [Kernel.prod_apply, Kernel.id_apply, hx₁, hx₂]

/-- Measurability of the binary product map `(ν₁, ν₂) ↦ ν₁.prod ν₂` on `ProbabilityMeasure`. -/
private lemma measurable_probabilityMeasure_prod {E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] :
    Measurable (fun p : ProbabilityMeasure E₁ × ProbabilityMeasure E₂ ↦ p.1.prod p.2) :=
  ProbabilityMeasure.measurable_fun_prod.subtype_mk

private lemma aemeasurable_dirac_prod_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μX : Measure α} {η : α → ProbabilityMeasure β} (r : ℕ) (hη : AEMeasurable η μX) :
    AEMeasurable (fun x : α ↦ (Measure.dirac x).prod
      ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) : Measure (Fin r → β))) μX := by
  have hd : Measurable (diracProba : α → ProbabilityMeasure α) :=
    Measure.measurable_dirac.subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp_aemeasurable
    (hd.aemeasurable.prodMk
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi.comp_aemeasurable
        (AEMeasurable.of_eval fun _ ↦ hη)))

private lemma aemeasurable_dirac_prod_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μX : Measure α} {η : α → ProbabilityMeasure β} (hη : AEMeasurable η μX) :
    AEMeasurable (fun x : α ↦ (Measure.dirac x).prod
      ((η x : Measure β).prod (η x : Measure β))) μX := by
  have hd : Measurable (diracProba : α → ProbabilityMeasure α) :=
    Measure.measurable_dirac.subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp_aemeasurable
    (hd.aemeasurable.prodMk
      (measurable_probabilityMeasure_prod.comp_aemeasurable (hη.prodMk hη)))

/-- When `η : α → ProbabilityMeasure β` is `(μ'.map X)`-a.e. measurable, the `r`-fold conditional
product mixture `(μ'.map X).bind (x ↦ δ_x ⊗ (η x)^{⊗ Fin r})` is a probability measure. -/
theorem isProbabilityMeasure_bind_dirac_prod_pi
    {Ω' α β : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω' → α} {η : α → ProbabilityMeasure β} (r : ℕ)
    (hX : AEMeasurable X μ') (hη : AEMeasurable η (μ'.map X)) :
    IsProbabilityMeasure ((μ'.map X).bind (fun x ↦
      (Measure.dirac x).prod
        ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) : Measure (Fin r → β)))) := by
  have _ : IsProbabilityMeasure (μ'.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact MeasureTheory.isProbabilityMeasure_bind (aemeasurable_dirac_prod_pi r hη)
    (ae_of_all _ fun x ↦ ((diracProba x).prod (ProbabilityMeasure.pi fun _ : Fin r ↦ η x)).prop)

/-- When `η : α → ProbabilityMeasure β` is `(μ'.map X)`-a.e. measurable, the binary conditional
product mixture `(μ'.map X).bind (x ↦ δ_x ⊗ (η x ⊗ η x))` is a probability measure. -/
theorem isProbabilityMeasure_bind_dirac_prod_pair
    {Ω' α β : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω' → α} {η : α → ProbabilityMeasure β}
    (hX : AEMeasurable X μ') (hη : AEMeasurable η (μ'.map X)) :
    IsProbabilityMeasure ((μ'.map X).bind
      (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β)))) := by
  have _ : IsProbabilityMeasure (μ'.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact MeasureTheory.isProbabilityMeasure_bind (aemeasurable_dirac_prod_pair hη)
    (ae_of_all _ fun x ↦ ((diracProba x).prod ((η x).prod (η x))).prop)

end CondIndepBridge

/-! ### 3. Conditional Propagation of Chaos on Polish Borel Spaces -/

section ConditionalPropagationOfChaos

/-- Helper: clamping a real number to `[a, b]` as a bounded continuous function `ℝ →ᵇ ℝ`. -/
private def clampBCF (a b : ℝ) (hab : a ≤ b) : ℝ →ᵇ ℝ :=
  ⟨⟨fun r ↦ max a (min b r), continuous_const.max (continuous_const.min continuous_id)⟩,
    b - a, fun r₁ r₂ ↦ by
      have hr (r : ℝ) : a ≤ max a (min b r) ∧ max a (min b r) ≤ b :=
        ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hr r₁).1, (hr r₂).2], by linarith [(hr r₁).2, (hr r₂).1]⟩⟩

private lemma clampBCF_eq_self {a b r : ℝ} (hab : a ≤ b) (ha : a ≤ r) (hb : r ≤ b) :
    clampBCF a b hab r = r := by
  change max a (min b r) = r
  rw [min_eq_right hb, max_eq_right ha]

/-- Helper: from `DependsContinuouslyOn (condJointLaw η ∘ X) X μ'` on Polish Borel spaces, extract
a measurable `(μ'.map X)`-a.e. continuous kernel `η₀ : α → ProbabilityMeasure β` agreeing with `η`
along `X` almost surely. -/
private lemma exists_measurable_ae_continuous_version_of_dependsContinuouslyOn
    {Ω' α β : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {X : Ω' → α} {η : α → ProbabilityMeasure β}
    (hdep : DependsContinuouslyOn (fun ω' ↦ condJointLaw η (X ω')) X μ') :
    ∃ η₀ : α → ProbabilityMeasure β,
      Measurable η₀ ∧
      (∀ᵐ x ∂(μ'.map X), ContinuousAt η₀ x) ∧
      (fun ω' ↦ η₀ (X ω')) =ᵐ[μ'] (fun ω' ↦ η (X ω')) ∧
      (fun ω' ↦ condJointLaw η₀ (X ω')) =ᵐ[μ'] (fun ω' ↦ condJointLaw η (X ω')) := by
  obtain ⟨φ, hφ_meas, hφ_cont, hφ_eq⟩ := (dependsContinuouslyOn_iff _ _ _).mp hdep
  let proj₂ : ProbabilityMeasure (α × β) → ProbabilityMeasure β := fun ρ ↦ ρ.map Prod.snd
  have hproj₂_cont : Continuous proj₂ :=
    ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd
  let η₀ : α → ProbabilityMeasure β := proj₂ ∘ φ
  have hη₀_ae : (fun ω' ↦ η₀ (X ω')) =ᵐ[μ'] (fun ω' ↦ η (X ω')) := by
    filter_upwards [hφ_eq] with ω' hω'
    change (φ (X ω')).map Prod.snd = η (X ω')
    have hω'' : φ (X ω') = condJointLaw η (X ω') := hω'.symm
    rw [hω'', condJointLaw_eq_map]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  exact ⟨η₀, hproj₂_cont.measurable.comp hφ_meas,
    hφ_cont.mono fun _ hx ↦ hproj₂_cont.continuousAt.comp hx, hη₀_ae,
    hη₀_ae.mono fun _ hω' ↦ by simp [hω']⟩

/-- Helper: non-asymptotic conditional empirical variance expansion bound for an array `(X, Y)`
exchangeable excluding `i₀` against a measurable centering function `g : α → ℝ`. -/
private lemma abs_integral_cond_empirical_sub_sq_le
    {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    {m : ℕ} [NeZero m] {X : Ω → α} {Y : Fin m → Ω → β} {i₀ j₁ j₂ : Fin m}
    (hX : AEMeasurable X μ) (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexch : IsExchangeableExcluding X Y i₀ μ)
    (hj₁₂ : j₁ ≠ j₂) (hj₁₀ : j₁ ≠ i₀) (hj₂₀ : j₂ ≠ i₀)
    (f : β →ᵇ ℝ) {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ ‖f‖) :
    |∫ ω, (∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure β) -
        g (X ω)) ^ 2 ∂μ -
      (∫ z, f z.2.1 * f z.2.2 ∂(μ.map (fun ω ↦ (X ω, Y j₁ ω, Y j₂ ω))) -
        2 * ∫ z, g z.1 * f z.2 ∂(μ.map (fun ω ↦ (X ω, Y j₁ ω))) +
        ∫ x, (g x) ^ 2 ∂(μ.map X))| ≤
      10 * ‖f‖ ^ 2 / (m : ℝ) := by
  let S : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f (Y i ω)
  have hS_eq (ω : Ω) :
      ∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure β) =
        S ω := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable]
    simp [S, Fintype.card_fin]
  simp_rw [hS_eq]
  have hf_ae (i : Fin m) : AEMeasurable (fun ω ↦ f (Y i ω)) μ :=
    f.continuous.measurable.comp_aemeasurable (hY i)
  have hgX_ae : AEMeasurable (fun ω ↦ g (X ω)) μ := hg_meas.comp_aemeasurable hX
  have hf_bd (y : β) : |f y| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
  have hgX2_int : Integrable (fun ω ↦ (g (X ω)) ^ 2) μ :=
    Integrable.of_bound (hgX_ae.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd (X ω)) 2)
  have hprod_bd (i₁ i₂ : Fin m) (ω : Ω) : ‖f (Y i₁ ω) * f (Y i₂ ω)‖ ≤ ‖f‖ ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hcross_bd (i : Fin m) (ω : Ω) : ‖g (X ω) * f (Y i ω)‖ ≤ ‖f‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hg_bdd (X ω)) (hf_bd _) (abs_nonneg _) (norm_nonneg _)
  have hprod_int (i₁ i₂ : Fin m) : Integrable (fun ω ↦ f (Y i₁ ω) * f (Y i₂ ω)) μ :=
    Integrable.of_bound ((hf_ae i₁).mul (hf_ae i₂)).aestronglyMeasurable (‖f‖ ^ 2)
      (ae_of_all _ (hprod_bd i₁ i₂))
  have hcross_int (i : Fin m) : Integrable (fun ω ↦ g (X ω) * f (Y i ω)) μ :=
    Integrable.of_bound (hgX_ae.mul (hf_ae i)).aestronglyMeasurable (‖f‖ ^ 2)
      (ae_of_all _ (hcross_bd i))
  have hS2_pt : (fun ω ↦ (S ω) ^ 2) = fun ω ↦
      ((m : ℝ)⁻¹) ^ 2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, f (Y i₁ ω) * f (Y i₂ ω) := by
    funext ω; dsimp only [S]; rw [mul_pow, sq (∑ i : Fin m, f (Y i ω)), Finset.sum_mul_sum]
  have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) μ := by
    rw [hS2_pt]; exact (integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂).const_mul _
  have hgS_pt : (fun ω ↦ g (X ω) * S ω) = fun ω ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, g (X ω) * f (Y i ω) := by
    funext ω; dsimp only [S]; rw [← mul_assoc, mul_comm (g (X ω)), mul_assoc, Finset.mul_sum]
  have hgS_int : Integrable (fun ω ↦ g (X ω) * S ω) μ := by
    rw [hgS_pt]; exact (integrable_finsetSum _ fun i _ ↦ hcross_int i).const_mul _
  have hexpand : ∫ ω, (S ω - g (X ω)) ^ 2 ∂μ =
      ∫ ω, (S ω) ^ 2 ∂μ - 2 * ∫ ω, g (X ω) * S ω ∂μ + ∫ ω, (g (X ω)) ^ 2 ∂μ := by
    have h1 (ω : Ω) : (S ω - g (X ω)) ^ 2 =
        ((S ω) ^ 2 - 2 * (g (X ω) * S ω)) + (g (X ω)) ^ 2 := by ring
    simp_rw [h1]
    rw [show ∫ ω, ((S ω) ^ 2 - 2 * (g (X ω) * S ω)) + (g (X ω)) ^ 2 ∂μ =
          ∫ ω, ((S ω) ^ 2 - 2 * (g (X ω) * S ω)) ∂μ + ∫ ω, (g (X ω)) ^ 2 ∂μ from
        integral_add (hS2_int.sub (hgS_int.const_mul 2)) hgX2_int,
      show ∫ ω, ((S ω) ^ 2 - 2 * (g (X ω) * S ω)) ∂μ =
          ∫ ω, (S ω) ^ 2 ∂μ - ∫ ω, 2 * (g (X ω) * S ω) ∂μ from
        integral_sub hS2_int (hgS_int.const_mul 2), integral_const_mul]
  have hg2_map : ∫ ω, (g (X ω)) ^ 2 ∂μ = ∫ x, (g x) ^ 2 ∂(μ.map X) :=
    (integral_map hX (hg_meas.pow_const 2).aestronglyMeasurable).symm
  let p₂ : ℝ := ∫ z, f z.2.1 * f z.2.2 ∂(μ.map (fun ω ↦ (X ω, Y j₁ ω, Y j₂ ω)))
  let p₁ : ℝ := ∫ z, g z.1 * f z.2 ∂(μ.map (fun ω ↦ (X ω, Y j₁ ω)))
  have hp₂_meas : Measurable (fun z : α × β × β ↦ f z.2.1 * f z.2.2) :=
    (f.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (f.continuous.measurable.comp (measurable_snd.comp measurable_snd))
  have hp₁_meas : Measurable (fun z : α × β ↦ g z.1 * f z.2) :=
    (hg_meas.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  have hint_bd {h : Ω → ℝ} (hbd : ∀ ω, ‖h ω‖ ≤ ‖f‖ ^ 2) : |∫ ω, h ω ∂μ| ≤ ‖f‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all _ hbd)).trans ?_)
    simp [probReal_univ]
  have hp₂_bound : |p₂| ≤ ‖f‖ ^ 2 := by
    dsimp only [p₂]
    rw [integral_map (hX.prodMk ((hY j₁).prodMk (hY j₂))) hp₂_meas.aestronglyMeasurable]
    exact hint_bd (hprod_bd j₁ j₂)
  have hp₁_bound : |p₁| ≤ ‖f‖ ^ 2 := by
    dsimp only [p₁]
    rw [integral_map (hX.prodMk (hY j₁)) hp₁_meas.aestronglyMeasurable]
    exact hint_bd (hcross_bd j₁)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hgS_diff : |∫ ω, g (X ω) * S ω ∂μ - p₁| ≤ 2 * ‖f‖ ^ 2 / (m : ℝ) := by
    have hgS_eval : ∫ ω, g (X ω) * S ω ∂μ =
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, g (X ω) * f (Y i ω) ∂μ := by
      rw [hgS_pt, integral_const_mul, integral_finsetSum _ fun i _ ↦ hcross_int i]
    have hp₁_rw : p₁ = (m : ℝ)⁻¹ * ∑ _i : Fin m, p₁ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    rw [hgS_eval]
    conv_lhs => rw [← sub_zero p₁, hp₁_rw, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hm_pos.le)).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase1 : ∑ i ∈ Finset.univ.erase i₀, |∫ ω, g (X ω) * f (Y i ω) ∂μ - p₁| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have heq : ∫ ω, g (X ω) * f (Y i ω) ∂μ = p₁ := by
        rw [← integral_map (hX.prodMk (hY i)) hp₁_meas.aestronglyMeasurable,
          hexch.map_pair_eq hX hY (Finset.mem_erase.mp hi).1 hj₁₀]
      simp [heq]
    rw [herase1, add_zero]
    have hdiff_i₀ : |∫ ω, g (X ω) * f (Y i₀ ω) ∂μ - p₁| ≤ 2 * ‖f‖ ^ 2 := by
      linarith [abs_sub (∫ ω, g (X ω) * f (Y i₀ ω) ∂μ) p₁, hint_bd (hcross_bd i₀), hp₁_bound]
    exact (mul_le_mul_of_nonneg_left hdiff_i₀ (inv_nonneg.mpr hm_pos.le)).trans_eq (by ring)
  have hS2_diff : |∫ ω, (S ω) ^ 2 ∂μ - p₂| ≤ 6 * ‖f‖ ^ 2 / (m : ℝ) := by
    have hS2_eval : ∫ ω, (S ω) ^ 2 ∂μ =
        ((m : ℝ)⁻¹) ^ 2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ := by
      rw [hS2_pt, integral_const_mul, integral_finsetSum _ fun i₁ _ ↦
        integrable_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂]
      exact congrArg _ (Finset.sum_congr rfl fun i₁ _ ↦
        integral_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂)
    have hp₂_rw : p₂ = ((m : ℝ)⁻¹) ^ 2 * ∑ _i₁ : Fin m, ∑ _i₂ : Fin m, p₂ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    have hterm_bd (i₁ i₂ : Fin m) : |∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ - p₂| ≤ 2 * ‖f‖ ^ 2 := by
      linarith [abs_sub (∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ) p₂, hint_bd (hprod_bd i₁ i₂), hp₂_bound]
    have hoff_eq (i₁ i₂ : Fin m) (h12 : i₁ ≠ i₂) (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) :
        ∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ - p₂ = 0 := by
      refine sub_eq_zero.mpr ?_
      rw [← integral_map (hX.prodMk ((hY i₁).prodMk (hY i₂))) hp₂_meas.aestronglyMeasurable,
        hexch.map_triple_eq hX hY h12 hj₁₂ h10 h20 hj₁₀ hj₂₀]
    rw [hS2_eval]
    conv_lhs => rw [← sub_zero p₂, hp₂_rw, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrow_i₀ :
        |∑ i₂ : Fin m, ∫ ω, f (Y i₀ ω) * f (Y i₂ ω) ∂μ - ∑ _i₂ : Fin m, p₂| ≤
          (m : ℝ) * (2 * ‖f‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i₂ _ ↦ hterm_bd i₀ i₂).trans_eq ?_)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrow_other : ∀ i₁ ∈ Finset.univ.erase i₀,
        |∑ i₂ : Fin m, ∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ - ∑ _i₂ : Fin m, p₂| ≤
          4 * ‖f‖ ^ 2 := fun i₁ hi₁ ↦ by
      have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩)]
      have hrest0 : ∑ i₂ ∈ (Finset.univ.erase i₀).erase i₁,
          |∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ - p₂| = 0 :=
        Finset.sum_eq_zero fun i₂ hi₂ ↦ by
          rw [hoff_eq i₁ i₂ (Finset.mem_erase.mp hi₂).1.symm hi₁_ne
            (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1, abs_zero]
      rw [hrest0, add_zero]
      linarith [hterm_bd i₁ i₀, hterm_bd i₁ i₁]
    have herase_card : ((Finset.univ.erase i₀).card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i₀)).trans_eq (Fintype.card_fin m)
    have hsum_erase : ∑ i₁ ∈ Finset.univ.erase i₀,
        |∑ i₂ : Fin m, ∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ - ∑ _i₂ : Fin m, p₂| ≤
        (m : ℝ) * (4 * ‖f‖ ^ 2) :=
      (Finset.sum_le_sum hrow_other).trans <| by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right herase_card (by positivity)
    calc
      ((m : ℝ)⁻¹) ^ 2 *
          (|∑ i₂ : Fin m, ∫ ω, f (Y i₀ ω) * f (Y i₂ ω) ∂μ - ∑ _i₂ : Fin m, p₂| +
            ∑ i₁ ∈ Finset.univ.erase i₀,
              |∑ i₂ : Fin m, ∫ ω, f (Y i₁ ω) * f (Y i₂ ω) ∂μ - ∑ _i₂ : Fin m, p₂|)
          ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * (2 * ‖f‖ ^ 2) + (m : ℝ) * (4 * ‖f‖ ^ 2)) := by gcongr
      _ = 6 * ‖f‖ ^ 2 / (m : ℝ) := by field_simp [hm_ne]; ring
  rw [hexpand, hg2_map]
  have halg : ∫ ω, S ω ^ 2 ∂μ - 2 * ∫ ω, g (X ω) * S ω ∂μ + ∫ x, g x ^ 2 ∂(μ.map X) -
      (p₂ - 2 * p₁ + ∫ x, g x ^ 2 ∂(μ.map X)) =
      (∫ ω, S ω ^ 2 ∂μ - p₂) - 2 * (∫ ω, g (X ω) * S ω ∂μ - p₁) := by ring
  rw [halg]
  have htri := abs_sub (∫ ω, S ω ^ 2 ∂μ - p₂) (2 * (∫ ω, g (X ω) * S ω ∂μ - p₁))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  have hcomb : 6 * ‖f‖ ^ 2 / (m : ℝ) + 2 * (2 * ‖f‖ ^ 2 / (m : ℝ)) =
      10 * ‖f‖ ^ 2 / (m : ℝ) := by ring
  linarith

/-- Helper: under triple convergence `(Xn n, Yn n j₁, Yn n j₂) →ᵈ (μ'.map X).bind (x ↦ δ_x ⊗ η₀ x
⊗ η₀ x)` with measurable `(μ'.map X)`-a.e. continuous `η₀`, the conditional empirical `L²` error
`E[(∫ f dL_n - ∫ f d(η₀ (Xn n)))^2]` converges to `0` for every `f : β →ᵇ ℝ`. -/
private lemma tendsto_integral_cond_empirical_sub_sq_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {i₀ j₁ j₂ : (n : ℕ) → Fin (m n)}
    {X : Ω' → α} {η₀ : α → ProbabilityMeasure β}
    (hXn : ∀ n, AEMeasurable (Xn n) (μ n)) (hYn : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hX : AEMeasurable X μ') (hexch : ∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n))
    (hη₀_meas : Measurable η₀) (hη₀_cont : ∀ᵐ x ∂(μ'.map X), ContinuousAt η₀ x)
    (hj₁₂ : ∀ᶠ n in atTop, j₁ n ≠ j₂ n) (hj₁₀ : ∀ᶠ n in atTop, j₁ n ≠ i₀ n)
    (hj₂₀ : ∀ᶠ n in atTop, j₂ n ≠ i₀ n)
    (htriple :
      have _ := isProbabilityMeasure_bind_dirac_prod_pair hX hη₀_meas.aemeasurable
      TendstoInDistribution
        (fun n ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω)) atTop
        (id : α × β × β → α × β × β) μ
        ((μ'.map X).bind
          (fun x ↦ (Measure.dirac x).prod ((η₀ x : Measure β).prod (η₀ x : Measure β)))))
    (f : β →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ ω,
        (∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω) : Measure β) -
          ∫ y, f y ∂(η₀ (Xn n ω) : Measure β)) ^ 2 ∂(μ n))
      atTop (𝓝 0) := by
  let M₃ : Measure (α × β × β) := (μ'.map X).bind
    (fun x ↦ (Measure.dirac x).prod ((η₀ x : Measure β).prod (η₀ x : Measure β)))
  have _ : IsProbabilityMeasure M₃ :=
    isProbabilityMeasure_bind_dirac_prod_pair hX hη₀_meas.aemeasurable
  have _ : IsProbabilityMeasure (μ'.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hK₃_ae := aemeasurable_dirac_prod_pair (μX := μ'.map X) hη₀_meas.aemeasurable
  let g : α → ℝ := fun x ↦ ∫ y, f y ∂(η₀ x : Measure β)
  have hg_cont_int : Continuous (fun ν : ProbabilityMeasure β ↦ ∫ y, f y ∂(ν : Measure β)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hg_meas : Measurable g := hg_cont_int.measurable.comp hη₀_meas
  have hg_bdd (x : α) : |g x| ≤ ‖f‖ :=
    abs_integral_boundedContinuousFunction_le_norm (η₀ x : Measure β) f
  have hg_cont : ∀ᵐ x ∂(μ'.map X), ContinuousAt g x :=
    hη₀_cont.mono fun _ hx ↦ hg_cont_int.continuousAt.comp hx
  have hterm_n : ∀ᶠ n in atTop,
      |∫ ω, (∫ y, f y
          ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω) : Measure β) -
          g (Xn n ω)) ^ 2 ∂(μ n) -
        (∫ z, f z.2.1 * f z.2.2 ∂((μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω))) -
          2 * ∫ z, g z.1 * f z.2 ∂((μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω))) +
          ∫ x, (g x) ^ 2 ∂((μ n).map (Xn n)))| ≤
      10 * ‖f‖ ^ 2 / (m n : ℝ) := by
    filter_upwards [hj₁₂, hj₁₀, hj₂₀] with n h12 h10 h20
    exact abs_integral_cond_empirical_sub_sq_le (hXn n) (hYn n) (hexch n) h12 h10 h20
      f hg_meas hg_bdd
  let c : ℝ := ∫ x, (g x) ^ 2 ∂(μ'.map X)
  let f₂ : (α × β × β) →ᵇ ℝ :=
    (f.compContinuous ⟨fun z : α × β × β ↦ z.2.1, continuous_fst.comp continuous_snd⟩) *
      (f.compContinuous ⟨fun z : α × β × β ↦ z.2.2, continuous_snd.comp continuous_snd⟩)
  have hf₂_tend : Tendsto (fun n ↦ ∫ z, f z.2.1 * f z.2.2
      ∂((μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω)))) atTop (𝓝 c) := by
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      htriple.forall_aemeasurable htriple.aemeasurable_limit).mp htriple f₂
    have hlim_M₃ : ∫ z, f₂ (id z) ∂M₃ = c := by
      simp only [id_eq, M₃]
      rw [Measure.integral_bind hK₃_ae (f₂.integrable _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_prod _ (f₂.integrable _)]
      simp only [f₂, mul_apply, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk, integral_dirac]
      rw [integral_prod_mul, sq]
    rw [hlim_M₃] at h1
    exact h1.congr fun n ↦ (integral_map (htriple.forall_aemeasurable n)
      f₂.continuous.aestronglyMeasurable).symm
  have hM₃_fst : M₃.map Prod.fst = μ'.map X := by
    dsimp only [M₃]
    rw [Measure.map_bind hK₃_ae measurable_fst.aemeasurable]
    have h1 : (fun x : α ↦ ((Measure.dirac x).prod
        ((η₀ x : Measure β).prod (η₀ x : Measure β))).map Prod.fst) = Measure.dirac := by
      funext x; rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [h1, Measure.bind_dirac]
  have hcross_tend : Tendsto (fun n ↦
      ∫ z, g z.1 * f z.2 ∂((μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω)))) atTop (𝓝 c) := by
    let ψ_cross : α × β × β → ℝ := fun z ↦ g z.1 * f z.2.1
    have hψ_meas : Measurable ψ_cross :=
      (hg_meas.comp measurable_fst).mul
        (f.continuous.measurable.comp (measurable_fst.comp measurable_snd))
    have hψ_bd (z : α × β × β) : |ψ_cross z| ≤ ‖f‖ ^ 2 := by
      dsimp only [ψ_cross]; rw [abs_mul, sq]
      exact mul_le_mul (hg_bdd z.1)
        (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _)
        (abs_nonneg _) (norm_nonneg _)
    have hψ_cont : ∀ᵐ z ∂M₃, ContinuousAt ψ_cross z := by
      have hpull : ∀ᵐ x ∂(M₃.map Prod.fst), ContinuousAt g x := by rwa [hM₃_fst]
      filter_upwards [((ae_map_iff measurable_fst.aemeasurable
        (IsGδ.setOfPred_continuousAt g).measurableSet).mp hpull).mono
        fun z hz ↦ hz.comp continuous_fst.continuousAt] with z hz
      exact hz.mul (f.continuous.comp (continuous_fst.comp continuous_snd)).continuousAt
    have hψ_td := htriple.comp_of_ae_continuousAt hψ_meas (by simpa [Measure.map_id] using hψ_cont)
    have hle_ab : -(‖f‖ ^ 2) ≤ ‖f‖ ^ 2 := by nlinarith [sq_nonneg ‖f‖]
    let clip : ℝ →ᵇ ℝ := clampBCF (-(‖f‖ ^ 2)) (‖f‖ ^ 2) hle_ab
    have hclip_eq (z : α × β × β) : clip (ψ_cross z) = ψ_cross z :=
      clampBCF_eq_self hle_ab (abs_le.mp (hψ_bd z)).1 (abs_le.mp (hψ_bd z)).2
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hψ_td.forall_aemeasurable hψ_td.aemeasurable_limit).mp hψ_td clip
    have hlim_cross : ∫ z, clip ((ψ_cross ∘ id) z) ∂M₃ = c := by
      simp_rw [Function.comp_apply, id_eq, hclip_eq]; dsimp only [M₃]
      have hψ_int {ν : Measure (α × β × β)} [IsProbabilityMeasure ν] : Integrable ψ_cross ν :=
        Integrable.of_bound hψ_meas.aestronglyMeasurable (‖f‖ ^ 2)
          (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hψ_bd z)
      rw [Measure.integral_bind hK₃_ae hψ_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have _ : IsProbabilityMeasure
          ((Measure.dirac x).prod ((η₀ x : Measure β).prod (η₀ x : Measure β))) :=
        ((diracProba x).prod ((η₀ x).prod (η₀ x))).prop
      rw [integral_prod _ hψ_int]; simp only [integral_dirac]
      change ∫ p : β × β, g x * f p.1 ∂(η₀ x : Measure β).prod (η₀ x : Measure β) = (g x) ^ 2
      have hp_int : Integrable (fun p : β × β ↦ f p.1)
          ((η₀ x : Measure β).prod (η₀ x : Measure β)) :=
        (f.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable _
      rw [integral_const_mul, integral_prod _ hp_int]
      simp only [integral_const, probReal_univ, one_smul]
      change g x * g x = (g x) ^ 2; ring
    rw [hlim_cross] at h1
    refine h1.congr fun n ↦ ?_
    simp_rw [Function.comp_apply, hclip_eq]
    exact (integral_map ((hXn n).prodMk (hYn n (j₁ n)))
      ((hg_meas.comp measurable_fst).mul
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable).symm
  have hg2_tend : Tendsto (fun n ↦ ∫ x, (g x) ^ 2 ∂((μ n).map (Xn n))) atTop (𝓝 c) := by
    let ψ_mac : α × β × β → ℝ := fun z ↦ (g z.1) ^ 2
    have hψ_meas : Measurable ψ_mac := (hg_meas.pow_const 2).comp measurable_fst
    have hψ_cont : ∀ᵐ z ∂M₃, ContinuousAt ψ_mac z := by
      have hpull : ∀ᵐ x ∂(M₃.map Prod.fst), ContinuousAt (fun x ↦ (g x) ^ 2) x := by
        rw [hM₃_fst]; exact hg_cont.mono fun x hx ↦ hx.pow 2
      exact ((ae_map_iff measurable_fst.aemeasurable
        (IsGδ.setOfPred_continuousAt (fun x ↦ (g x) ^ 2)).measurableSet).mp hpull).mono
        fun z hz ↦ hz.comp continuous_fst.continuousAt
    have hψ_td := htriple.comp_of_ae_continuousAt hψ_meas (by simpa [Measure.map_id] using hψ_cont)
    let clip : ℝ →ᵇ ℝ := clampBCF 0 (‖f‖ ^ 2) (sq_nonneg _)
    have hclip_eq (z : α × β × β) : clip (ψ_mac z) = ψ_mac z :=
      clampBCF_eq_self (sq_nonneg _) (sq_nonneg _) (by
        dsimp only [ψ_mac]; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd z.1) 2)
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hψ_td.forall_aemeasurable hψ_td.aemeasurable_limit).mp hψ_td clip
    have hlim_mac : ∫ z, clip ((ψ_mac ∘ id) z) ∂M₃ = c := by
      simp_rw [Function.comp_apply, id_eq, hclip_eq]; dsimp only [ψ_mac, c]
      rw [← hM₃_fst, integral_map measurable_fst.aemeasurable
        (hg_meas.pow_const 2).aestronglyMeasurable]
    rw [hlim_mac] at h1
    refine h1.congr fun n ↦ ?_
    simp_rw [Function.comp_apply, hclip_eq]
    exact (integral_map (hXn n) (hg_meas.pow_const 2).aestronglyMeasurable).symm
  have hmain_zero : Tendsto (fun n ↦
      ∫ z, f z.2.1 * f z.2.2 ∂((μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω))) -
        2 * ∫ z, g z.1 * f z.2 ∂((μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω))) +
        ∫ x, (g x) ^ 2 ∂((μ n).map (Xn n))) atTop (𝓝 0) := by
    have hlim := (hf₂_tend.sub (hcross_tend.const_mul 2)).add hg2_tend
    rwa [show c - 2 * c + c = 0 by ring] at hlim
  have herr_zero : Tendsto (fun n ↦ 10 * ‖f‖ ^ 2 / (m n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hmain_zero.sub herr_zero) (by simpa using hmain_zero.add herr_zero)
    (hterm_n.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).2])
    (hterm_n.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).1])

/-- Helper: tightness of the sequence of pushforward laws `(μ n).map (g n)` from convergence in
distribution of a triple `T n` along a continuous projection `π` satisfying `g n = π ∘ T n`. -/
private lemma isTightMeasureSet_range_of_triple_proj
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    {M : Measure E} [IsProbabilityMeasure M]
    {T : (n : ℕ) → Ω n → E} {g : (n : ℕ) → Ω n → F} {π : E → F}
    (hg : ∀ n, AEMeasurable (g n) (μ n)) (hπ : Continuous π)
    (hT : TendstoInDistribution T atTop (id : E → E) μ M)
    (heq : ∀ n ω, π (T n ω) = g n ω) :
    IsTightMeasureSet (range fun n ↦ (μ n).map (g n)) := by
  let μF : ℕ → ProbabilityMeasure F := fun n ↦
    ⟨(μ n).map (g n), (Measure.isProbabilityMeasure_map_iff (hg n)).mpr inferInstance⟩
  let μF_lim : ProbabilityMeasure F :=
    ⟨M.map π, (Measure.isProbabilityMeasure_map_iff hπ.measurable.aemeasurable).mpr inferInstance⟩
  have hμF_tend : Tendsto μF atTop (𝓝 μF_lim) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    let fπ : E →ᵇ ℝ := f.compContinuous ⟨π, hπ⟩
    have hfπ := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hT.forall_aemeasurable hT.aemeasurable_limit).mp hT fπ
    have hlim : ∫ z, fπ (id z) ∂M = ∫ y, f y ∂(M.map π) :=
      (integral_map hπ.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
    rw [hlim] at hfπ
    refine hfπ.congr fun n ↦ ?_
    simp_rw [fπ, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, heq n]
    exact (integral_map (hg n) f.continuous.aestronglyMeasurable).symm
  exact (TauCeti.isTightMeasureSet_range_of_tendsto hμF_tend).subset fun _ ⟨n, hn⟩ ↦ ⟨n, hn⟩

/-- Helper: rowwise `AEMeasurable` property of `empiricalMeasureOfFintype (Yn n ·)`. -/
private lemma aemeasurable_empiricalMeasureOfFintype_row
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ β : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace β] {Y : κ → Ω → β} (hY : ∀ j, AEMeasurable (Y j) μ) :
    AEMeasurable (fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω)) μ :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp_aemeasurable
    (AEMeasurable.of_eval hY)

/-- Helper: tightness of the joint laws `(Xn n, empiricalMeasureOfFintype (Yn n ·))` under
convenience and triple convergence. -/
private lemma isTightMeasureSet_prodMk_empiricalMeasure_of_triple
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {i₀ j₁ j₂ : (n : ℕ) → Fin (m n)} {M₃ : Measure (α × β × β)} [IsProbabilityMeasure M₃]
    (hXn : ∀ n, AEMeasurable (Xn n) (μ n)) (hYn : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hexch : ∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n))
    (hj₁₀ : ∀ᶠ n in atTop, j₁ n ≠ i₀ n)
    (htriple : TendstoInDistribution
      (fun n ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω)) atTop
      (id : α × β × β → α × β × β) μ M₃) :
    IsTightMeasureSet (range fun n ↦ (μ n).map
      (fun ω ↦ (Xn n ω, TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)))) := by
  have hL_ae (n : ℕ) := aemeasurable_empiricalMeasureOfFintype_row (hYn n)
  have hTightX := isTightMeasureSet_range_of_triple_proj hXn continuous_fst htriple
    (fun _ _ ↦ rfl)
  have hTightY := isTightMeasureSet_range_of_triple_proj (fun n ↦ hYn n (j₁ n))
    (continuous_fst.comp continuous_snd) htriple (fun _ _ ↦ rfl)
  have hTightL := isTightMeasureSet_empiricalMeasure_of_excluding hm hXn hYn hexch hj₁₀ hTightY
  refine IsTightMeasureSet.prodMk (hTightX.subset ?_) (hTightL.subset ?_)
  · rintro _ ⟨π, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hXn n).prodMk (hL_ae n))]; rfl⟩
  · rintro _ ⟨π, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      ((hXn n).prodMk (hL_ae n))]; rfl⟩

/-- Helper: identify any ultrafilter cluster limit `Λ` of `(Xn n, empiricalMeasureOfFintype (Yn n))`
with `μ'.map (ω' ↦ (X ω', η₀ (X ω')))`. -/
private lemma eq_law_prodMk_of_ultrafilter_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {X : Ω' → α} {η₀ : α → ProbabilityMeasure β}
    (hXn : ∀ n, AEMeasurable (Xn n) (μ n)) (hYn : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hX : AEMeasurable X μ') (hη₀_meas : Measurable η₀)
    (hη₀_cont : ∀ᵐ x ∂(μ'.map X), ContinuousAt η₀ x)
    (hXn_tend : TendstoInDistribution Xn atTop X μ μ')
    {U : Ultrafilter ℕ} (hU_le : (U : Filter ℕ) ≤ atTop)
    {μs : ℕ → ProbabilityMeasure (α × ProbabilityMeasure β)}
    (hμs_eq : ∀ n, (μs n).toMeasure = (μ n).map
      (fun ω ↦ (Xn n ω, TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω))))
    {Λ : ProbabilityMeasure (α × ProbabilityMeasure β)} (hΛ : Tendsto μs (U : Filter ℕ) (𝓝 Λ))
    (hvar0 : ∀ f : β →ᵇ ℝ, Tendsto (fun n ↦ ∫ ω,
        (∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω) : Measure β) -
          ∫ y, f y ∂(η₀ (Xn n ω) : Measure β)) ^ 2 ∂(μ n)) atTop (𝓝 0)) :
    Λ.toMeasure = μ'.map (fun ω' ↦ (X ω', η₀ (X ω'))) := by
  let L : (n : ℕ) → Ω n → ProbabilityMeasure β :=
    fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)
  have hL_ae (n : ℕ) : AEMeasurable (L n) (μ n) :=
    aemeasurable_empiricalMeasureOfFintype_row (hYn n)
  have hΛ_fst : Λ.toMeasure.map Prod.fst = μ'.map X := by
    let hproj : Continuous (fun ρ : ProbabilityMeasure (α × ProbabilityMeasure β) ↦
        ρ.map Prod.fst) :=
      ProbabilityMeasure.continuous_map_of_measurable continuous_fst measurable_fst
    let μX : ℕ → ProbabilityMeasure α := fun n ↦
      ⟨(μ n).map (Xn n), (Measure.isProbabilityMeasure_map_iff (hXn n)).mpr inferInstance⟩
    let μX_lim : ProbabilityMeasure α :=
      ⟨μ'.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩
    have h1 : Tendsto μX (U : Filter ℕ) (𝓝 (Λ.map Prod.fst)) := by
      refine ((hproj.tendsto Λ).comp hΛ).congr fun n ↦ ?_
      apply ProbabilityMeasure.toMeasure_injective
      change ((μs n).map Prod.fst).toMeasure = (μ n).map (Xn n)
      rw [ProbabilityMeasure.toMeasure_map, hμs_eq n,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          ((hXn n).prodMk (hL_ae n))]
      rfl
    have heq := congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique h1 (hXn_tend.tendsto.mono_left hU_le))
    simpa [ProbabilityMeasure.toMeasure_map, μX_lim] using heq
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := (hΛ.mapClusterPt.mono hU_le).tendsto_subseq
  have hΛ_ae_eq : (fun p : α × ProbabilityMeasure β ↦ p.2) =ᵐ[Λ.toMeasure]
      fun p ↦ η₀ p.1 := by
    refine ae_eq_probabilityMeasure_of_forall_integral_ae_eq fun f ↦ ?_
    let Ψ : α × ProbabilityMeasure β → ℝ :=
      fun p ↦ (∫ y, f y ∂(p.2 : Measure β) - ∫ y, f y ∂(η₀ p.1 : Measure β)) ^ 2
    have hg_cont_int : Continuous (fun ν : ProbabilityMeasure β ↦ ∫ y, f y ∂(ν : Measure β)) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    have hΨ_meas : Measurable Ψ :=
      ((hg_cont_int.measurable.comp measurable_snd).sub
        ((hg_cont_int.measurable.comp hη₀_meas).comp measurable_fst)).pow_const 2
    have hΨ_cont : ∀ᵐ p ∂Λ.toMeasure, ContinuousAt Ψ p := by
      have hpull : ∀ᵐ x ∂(Λ.toMeasure.map Prod.fst), ContinuousAt η₀ x := by rwa [hΛ_fst]
      filter_upwards [((ae_map_iff measurable_fst.aemeasurable
        (IsGδ.setOfPred_continuousAt η₀).measurableSet).mp hpull).mono
        fun p hp ↦ hp.comp continuous_fst.continuousAt] with p hp
      exact ((hg_cont_int.continuousAt.comp continuous_snd.continuousAt).sub
        (hg_cont_int.continuousAt.comp hp)).pow 2
    have hmap_Ψ := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
      hφ_tend hΨ_meas hΨ_cont
    let clip : ℝ →ᵇ ℝ := clampBCF 0 (4 * ‖f‖ ^ 2) (by positivity)
    have hclip_Ψ (p : α × ProbabilityMeasure β) : clip (Ψ p) = Ψ p := by
      refine clampBCF_eq_self (by positivity) (sq_nonneg _) ?_
      dsimp only [Ψ]
      have hsub_le : |∫ y, f y ∂(p.2 : Measure β) - ∫ y, f y ∂(η₀ p.1 : Measure β)| ≤ 2 * ‖f‖ := by
        linarith [abs_sub (∫ y, f y ∂(p.2 : Measure β)) (∫ y, f y ∂(η₀ p.1 : Measure β)),
          abs_integral_boundedContinuousFunction_le_norm (p.2 : Measure β) f,
          abs_integral_boundedContinuousFunction_le_norm (η₀ p.1 : Measure β) f]
      calc
        (∫ y, f y ∂(p.2 : Measure β) - ∫ y, f y ∂(η₀ p.1 : Measure β)) ^ 2
            = |∫ y, f y ∂(p.2 : Measure β) - ∫ y, f y ∂(η₀ p.1 : Measure β)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * ‖f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub_le 2
        _ = 4 * ‖f‖ ^ 2 := by ring
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap_Ψ) clip
    have h1_lhs : (fun k ↦ ∫ r, clip r ∂(((μs ∘ φ) k).map Ψ).toMeasure) =
        fun k ↦ ∫ ω, Ψ (Xn (φ k) ω, L (φ k) ω) ∂(μ (φ k)) := by
      funext k; dsimp only [Function.comp_apply]
      rw [ProbabilityMeasure.toMeasure_map, hμs_eq (φ k),
        integral_map hΨ_meas.aemeasurable clip.continuous.aestronglyMeasurable]
      simp_rw [hclip_Ψ]
      exact integral_map ((hXn (φ k)).prodMk (hL_ae (φ k))) hΨ_meas.aestronglyMeasurable
    have h1_rhs : ∫ r, clip r ∂(Λ.map Ψ).toMeasure = ∫ p, Ψ p ∂Λ.toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hΨ_meas.aemeasurable clip.continuous.aestronglyMeasurable]
      simp_rw [hclip_Ψ]
    rw [h1_lhs, h1_rhs] at h1
    have hΨ_zero : ∫ p, Ψ p ∂Λ.toMeasure = 0 :=
      tendsto_nhds_unique h1 ((hvar0 f).comp hφ_mono.tendsto_atTop)
    have hΨ_int : Integrable Ψ Λ.toMeasure := by
      rw [show Ψ = fun p ↦ clip (Ψ p) from funext fun p ↦ (hclip_Ψ p).symm]
      exact Integrable.of_bound (clip.continuous.measurable.comp hΨ_meas).aestronglyMeasurable
        ‖clip‖ (ae_of_all _ fun p ↦ clip.norm_coe_le_norm _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hΨ_int).mp hΨ_zero
    filter_upwards [hae0] with p hp using sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have hid_ae : (fun p : α × ProbabilityMeasure β ↦ p) =ᵐ[Λ.toMeasure]
      (fun p ↦ (p.1, η₀ p.1)) :=
    hΛ_ae_eq.mono fun p (hp : p.2 = η₀ p.1) ↦ Prod.ext rfl hp
  have hgraph : Measurable (fun x : α ↦ (x, η₀ x)) := measurable_id.prodMk hη₀_meas
  calc
    Λ.toMeasure = Λ.toMeasure.map (fun p : α × ProbabilityMeasure β ↦ p) := Measure.map_id.symm
    _ = Λ.toMeasure.map (fun p : α × ProbabilityMeasure β ↦ (p.1, η₀ p.1)) :=
      Measure.map_congr hid_ae
    _ = (Λ.toMeasure.map Prod.fst).map (fun x : α ↦ (x, η₀ x)) :=
      (Measure.map_map hgraph measurable_fst).symm
    _ = (μ'.map X).map (fun x : α ↦ (x, η₀ x)) := by rw [hΛ_fst]
    _ = μ'.map (fun ω' ↦ (X ω', η₀ (X ω'))) :=
      AEMeasurable.map_map_of_aemeasurable hgraph.aemeasurable hX

/-- **Conditional Propagation of Chaos (triple sufficiency on Polish Borel spaces)**: for a
convenient triangular array `(Xn, Yn)` with excluded indices `i₀` and `m n → ∞`, if a single triple
`(Xn n, Yn n (j₁ n), Yn n (j₂ n))` of eventually distinct indices avoiding `i₀ n` converges in
distribution to the conditional product mixture law `(μ'.map X).bind (x ↦ δ_x ⊗ (η x ⊗ η x))`,
then `(Xn n, jointEmpiricalMeasure (Xn n) (Yn n))` converges in distribution to
`(X, condJointLaw η ∘ X)`. -/
theorem tendstoInDistribution_jointEmpiricalMeasure_of_triple
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {i₀ j₁ j₂ : (n : ℕ) → Fin (m n)} {X : Ω' → α} {η : α → ProbabilityMeasure β}
    (hXn : ∀ n, AEMeasurable (Xn n) (μ n)) (hYn : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hX : AEMeasurable X μ') (hη : AEMeasurable η (μ'.map X))
    (hconv : IsConvenientArray Xn Yn i₀ X η μ μ')
    (hj₁₂ : ∀ᶠ n in atTop, j₁ n ≠ j₂ n) (hj₁₀ : ∀ᶠ n in atTop, j₁ n ≠ i₀ n)
    (hj₂₀ : ∀ᶠ n in atTop, j₂ n ≠ i₀ n)
    (htriple :
      have _ := isProbabilityMeasure_bind_dirac_prod_pair hX hη
      TendstoInDistribution
        (fun n ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω)) atTop
        (id : α × β × β → α × β × β) μ
        ((μ'.map X).bind
          (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β))))) :
    TendstoInDistribution
      (fun n ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)))
      atTop (fun ω' ↦ (X ω', condJointLaw η (X ω'))) μ μ' := by
  have _ : IsProbabilityMeasure ((μ'.map X).bind
      (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β)))) :=
    isProbabilityMeasure_bind_dirac_prod_pair hX hη
  obtain ⟨η₀, hη₀_meas, hη₀_cont, hη₀_ae, hcond_ae⟩ :=
    exists_measurable_ae_continuous_version_of_dependsContinuouslyOn hconv.dependsContinuouslyOn
  have hη₀_map_ae : η₀ =ᵐ[μ'.map X] η := by
    have hη_mk := hη.ae_eq_mk
    have hdiag : MeasurableSet {x : α | η₀ x = hη.mk η x} :=
      (isClosed_diagonal (X := ProbabilityMeasure β)).measurableSet.preimage
        (hη₀_meas.prodMk hη.measurable_mk)
    refine (?_ : η₀ =ᵐ[μ'.map X] hη.mk η).trans hη_mk.symm
    change ∀ᵐ x ∂(μ'.map X), η₀ x = hη.mk η x
    rw [ae_map_iff hX hdiag]
    filter_upwards [hη₀_ae, ae_of_ae_map hX hη_mk] with _ h1 h2 using h1.trans h2
  have hM₃_eq : (μ'.map X).bind
      (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β))) =
      (μ'.map X).bind
        (fun x ↦ (Measure.dirac x).prod ((η₀ x : Measure β).prod (η₀ x : Measure β))) :=
    Measure.bind_congr_right
      (hη₀_map_ae.symm.mono fun x (hx : η x = η₀ x) ↦ by dsimp only; rw [hx])
  have htriple₀ :
      have _ := isProbabilityMeasure_bind_dirac_prod_pair hX hη₀_meas.aemeasurable
      TendstoInDistribution
        (fun n ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω)) atTop
        (id : α × β × β → α × β × β) μ
        ((μ'.map X).bind
          (fun x ↦ (Measure.dirac x).prod ((η₀ x : Measure β).prod (η₀ x : Measure β)))) := by
    have _ := isProbabilityMeasure_bind_dirac_prod_pair hX hη₀_meas.aemeasurable
    refine ⟨htriple.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_eq : (⟨((μ'.map X).bind
        (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β)))).map id,
        inferInstance⟩ : ProbabilityMeasure (α × β × β)) =
        ⟨((μ'.map X).bind
          (fun x ↦ (Measure.dirac x).prod ((η₀ x : Measure β).prod (η₀ x : Measure β)))).map id,
          inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simp [hM₃_eq])
    simpa only [hlim_eq] using htriple.tendsto
  let L : (n : ℕ) → Ω n → ProbabilityMeasure β :=
    fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)
  have hL_ae (n : ℕ) : AEMeasurable (L n) (μ n) :=
    aemeasurable_empiricalMeasureOfFintype_row (hYn n)
  have hvar0 (f : β →ᵇ ℝ) :
      Tendsto (fun n ↦ ∫ ω,
          (∫ y, f y ∂(L n ω : Measure β) - ∫ y, f y ∂(η₀ (Xn n ω) : Measure β)) ^ 2 ∂(μ n))
        atTop (𝓝 0) :=
    tendsto_integral_cond_empirical_sub_sq_zero hm hXn hYn hX hconv.isExchangeableExcluding
      hη₀_meas hη₀_cont hj₁₂ hj₁₀ hj₂₀ htriple₀ f
  have hXn_tend : TendstoInDistribution Xn atTop X μ μ' := by
    have _ : IsProbabilityMeasure (μ'.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hXn hX]; intro f
    let f₁ : (α × β × β) →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      htriple.forall_aemeasurable htriple.aemeasurable_limit).mp htriple f₁
    have hlim : ∫ z, f₁ (id z) ∂((μ'.map X).bind
        (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β)))) =
        ∫ ω', f (X ω') ∂μ' := by
      simp only [id_eq]
      rw [Measure.integral_bind (aemeasurable_dirac_prod_pair hη) (f₁.integrable _)]
      have hpt (x : α) : ∫ z, f₁ z ∂((Measure.dirac x).prod
          ((η x : Measure β).prod (η x : Measure β))) = f x := by
        rw [integral_prod _ (f₁.integrable _)]; simp [f₁, integral_dirac, probReal_univ]
      simp_rw [hpt]; exact integral_map hX f.continuous.aestronglyMeasurable
    rwa [hlim] at h1
  have hTight : IsTightMeasureSet (range fun n ↦ (μ n).map (fun ω ↦ (Xn n ω, L n ω))) :=
    isTightMeasureSet_prodMk_empiricalMeasure_of_triple hm hXn hYn
      hconv.isExchangeableExcluding hj₁₀ htriple
  let μs : ℕ → ProbabilityMeasure (α × ProbabilityMeasure β) := fun n ↦
    ⟨(μ n).map (fun ω ↦ (Xn n ω, L n ω)),
      (Measure.isProbabilityMeasure_map_iff ((hXn n).prodMk (hL_ae n))).mpr inferInstance⟩
  let μlim : ProbabilityMeasure (α × ProbabilityMeasure β) :=
    ⟨μ'.map (fun ω' ↦ (X ω', η₀ (X ω'))),
      (Measure.isProbabilityMeasure_map_iff
        (hX.prodMk (hη₀_meas.comp_aemeasurable hX))).mpr inferInstance⟩
  have hμs_tend : Tendsto μs atTop (𝓝 μlim) :=
    tendsto_probabilityMeasure_of_isTightMeasureSet_of_ultrafilter hTight fun U Λ hU_le hΛ ↦
      ProbabilityMeasure.toMeasure_injective
        (eq_law_prodMk_of_ultrafilter_limit hXn hYn hX hη₀_meas hη₀_cont hXn_tend hU_le
          (fun _ ↦ rfl) hΛ hvar0)
  have hpairL_tend : TendstoInDistribution (fun n ω ↦ (Xn n ω, L n ω)) atTop
      (fun ω' ↦ (X ω', η₀ (X ω'))) μ μ' :=
    ⟨fun n ↦ (hXn n).prodMk (hL_ae n), hX.prodMk (hη₀_meas.comp_aemeasurable hX), hμs_tend⟩
  let Ψ : α × ProbabilityMeasure β → α × ProbabilityMeasure (α × β) :=
    fun p ↦ (p.1, (diracProba p.1).prod p.2)
  have hΨ_cont : Continuous Ψ :=
    continuous_fst.prodMk (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd))
  have hae_joint : ∀ n, AEMeasurable
      (fun ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω))) (μ n) := fun n ↦
    (hXn n).prodMk (by
      have hd : Measurable (diracProba : α → ProbabilityMeasure α) :=
        Measure.measurable_dirac.subtype_mk
      have heq : (fun ω ↦ jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)) =
          fun ω ↦ (diracProba (Xn n ω)).prod (L n ω) :=
        funext fun _ ↦ jointEmpiricalMeasure_eq_diracProba_prod _ _
      rw [heq]
      exact measurable_probabilityMeasure_prod.comp_aemeasurable
        ((hd.comp_aemeasurable (hXn n)).prodMk (hL_ae n)))
  exact (hpairL_tend.continuous_comp hΨ_cont).congr' hae_joint
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦
      Prod.ext rfl (jointEmpiricalMeasure_eq_diracProba_prod _ _).symm)
    (hcond_ae.mono fun ω' hω' ↦ Prod.ext rfl ((condJointLaw_def η₀ (X ω')).symm.trans hω'))

/-- **Conditional Propagation of Chaos (joint-empirical-to-`r`-marginal convergence on Polish Borel
spaces)**: if `(Xn, Yn)` is exchangeable excluding `i₀` with `m n → ∞` and
`(Xn n, jointEmpiricalMeasure (Xn n) (Yn n)) →ᵈ (X, condJointLaw η ∘ X)`, then for every `r : ℕ`
and every index family `k n : Fin r → Fin (m n)` that is eventually injective and eventually avoids
`i₀ n`, the tuple `(Xn n, (Yn n (k n j))_{j : Fin r})` converges in distribution to the conditional
product mixture `(μ'.map X).bind (x ↦ δ_x ⊗ (η x)^{⊗ Fin r})`. -/
theorem tendstoInDistribution_prefix_of_jointEmpiricalMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {i₀ : (n : ℕ) → Fin (m n)} {X : Ω' → α} {η : α → ProbabilityMeasure β}
    (hXn : ∀ n, AEMeasurable (Xn n) (μ n)) (hYn : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hX : AEMeasurable X μ') (hη : AEMeasurable η (μ'.map X))
    (hexch : ∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n))
    (hjoint : TendstoInDistribution
      (fun n ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)))
      atTop (fun ω' ↦ (X ω', condJointLaw η (X ω'))) μ μ')
    {r : ℕ} {k : (n : ℕ) → Fin r → Fin (m n)}
    (hk_inj : ∀ᶠ n in atTop, Function.Injective (k n))
    (hk_ne : ∀ᶠ n in atTop, ∀ j : Fin r, k n j ≠ i₀ n) :
    have _ := isProbabilityMeasure_bind_dirac_prod_pi r hX hη
    TendstoInDistribution (fun n ω ↦ (Xn n ω, fun j : Fin r ↦ Yn n (k n j) ω)) atTop
      (id : α × (Fin r → β) → α × (Fin r → β)) μ
      ((μ'.map X).bind (fun x ↦
        (Measure.dirac x).prod ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) :
          Measure (Fin r → β)))) := by
  have _ : IsProbabilityMeasure ((μ'.map X).bind (fun x ↦
      (Measure.dirac x).prod ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) :
        Measure (Fin r → β)))) :=
    isProbabilityMeasure_bind_dirac_prod_pi r hX hη
  have hae_k : ∀ n, AEMeasurable (fun ω ↦ (Xn n ω, fun j : Fin r ↦ Yn n (k n j) ω)) (μ n) :=
    fun n ↦ (hXn n).prodMk (AEMeasurable.of_eval fun j ↦ hYn n (k n j))
  let projL : α × ProbabilityMeasure (α × β) → α × ProbabilityMeasure β :=
    fun p ↦ (p.1, p.2.map Prod.snd)
  have hprojL_cont : Continuous projL :=
    continuous_fst.prodMk
      ((ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd).comp
        continuous_snd)
  have hpairL := hjoint.continuous_comp hprojL_cont
  have hpairL_eq : (fun n ↦ projL ∘ fun ω ↦
      (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω))) =
      fun n ω ↦ (Xn n ω, TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)) := by
    funext n ω; dsimp only [projL, Function.comp_apply]; congr 1
    rw [jointEmpiricalMeasure_eq_diracProba_prod]
    apply ProbabilityMeasure.toMeasure_injective
    have hd : (diracProba (Xn n ω)).toMeasure = Measure.dirac (Xn n ω) := rfl
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, hd,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hpairL_lim_eq : (projL ∘ fun ω' ↦ (X ω', condJointLaw η (X ω'))) =
      fun ω' ↦ (X ω', η (X ω')) := by
    funext ω'; dsimp only [projL, Function.comp_apply]; congr 1
    rw [condJointLaw_eq_map]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  rw [hpairL_eq, hpairL_lim_eq] at hpairL
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hae_k aemeasurable_id]
  intro f
  let ψ : α × ProbabilityMeasure β →ᵇ ℝ :=
    ⟨⟨fun p ↦ ∫ z, f (p.1, z) ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ p.2) : Measure (Fin r → β)),
        by
          have h1 : Continuous (fun p : α × ProbabilityMeasure β ↦
              (diracProba p.1).prod (ProbabilityMeasure.pi fun _ : Fin r ↦ p.2)) :=
            ProbabilityMeasure.continuous_prod.comp
              ((continuous_diracProba.comp continuous_fst).prodMk
                (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_snd)))
          refine ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
            h1).congr fun p ↦ ?_
          dsimp only [Function.comp_apply]
          have hd : (diracProba p.1).toMeasure = Measure.dirac p.1 := rfl
          rw [ProbabilityMeasure.toMeasure_prod, hd, integral_prod _ (f.integrable _)]
          simp [integral_dirac]⟩,
      2 * ‖f‖,
      fun p₁ p₂ ↦ by
        have hbd (p : α × ProbabilityMeasure β) :
            |∫ z, f (p.1, z) ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ p.2) :
              Measure (Fin r → β))| ≤ ‖f‖ := by
          have hle := abs_integral_boundedContinuousFunction_le_norm
            (((diracProba p.1).prod (ProbabilityMeasure.pi fun _ : Fin r ↦ p.2)) :
              Measure (α × (Fin r → β))) f
          have hd : (diracProba p.1).toMeasure = Measure.dirac p.1 := rfl
          rw [ProbabilityMeasure.toMeasure_prod, hd, integral_prod _ (f.integrable _)] at hle
          simpa [integral_dirac] using hle
        rw [Real.dist_eq]
        linarith [abs_sub
          (∫ z, f (p₁.1, z) ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ p₁.2) : Measure (Fin r → β)))
          (∫ z, f (p₂.1, z) ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ p₂.2) : Measure (Fin r → β))),
          hbd p₁, hbd p₂]⟩
  have hψ_tend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hpairL.forall_aemeasurable hpairL.aemeasurable_limit).mp hpairL ψ
  have hψ_lim : ∫ ω', ψ (X ω', η (X ω')) ∂μ' =
      ∫ q, f q ∂((μ'.map X).bind (fun x ↦
        (Measure.dirac x).prod ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) :
          Measure (Fin r → β)))) := by
    rw [Measure.integral_bind (aemeasurable_dirac_prod_pi r hη) (f.integrable _)]
    have hpt (x : α) : ∫ q, f q ∂((Measure.dirac x).prod
        ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) : Measure (Fin r → β))) = ψ (x, η x) := by
      rw [integral_prod _ (f.integrable _)]; simp [ψ, integral_dirac]
    simp_rw [hpt]
    exact (integral_map hX (ψ.continuous.aestronglyMeasurable.comp_aemeasurable
      (measurable_id.aemeasurable.prodMk hη))).symm
  rw [hψ_lim] at hψ_tend
  have hdiff : ∀ᶠ n in atTop,
      |∫ ω, f (Xn n ω, fun j ↦ Yn n (k n j) ω) ∂(μ n) -
        ∫ ω, ψ (Xn n ω, TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω))
          ∂(μ n)| ≤
      2 * ‖f‖ * (((r * r : ℝ) + (r : ℝ)) / (m n : ℝ)) := by
    filter_upwards [hk_inj, hk_ne] with n hkn_inj hkn_ne
    let U : Measure (Fin r → Fin (m n)) :=
      Measure.pi fun _ : Fin r ↦ uniformOn (Set.univ : Set (Fin (m n)))
    have hU_unif : U = uniformOn (Set.univ : Set (Fin r → Fin (m n))) := by
      dsimp only [U]; rw [← uniformOn_pi, Set.pi_univ]
    have hU_prob : IsProbabilityMeasure U := by rw [hU_unif]; infer_instance
    have hwr_int :
        ∫ ω, ψ (Xn n ω, TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)) ∂(μ n) =
          ∫ idx, (∫ ω, f (Xn n ω, fun j ↦ Yn n (idx j) ω) ∂(μ n)) ∂U := by
      have hpt (ω : Ω n) :
          ψ (Xn n ω, TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)) =
            ∫ idx, f (Xn n ω, fun j ↦ Yn n (idx j) ω) ∂U := by
        change ∫ z, f (Xn n ω, z) ∂((ProbabilityMeasure.pi fun _ : Fin r ↦
          TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)).toMeasure) = _
        have hf_slice : AEStronglyMeasurable (fun z : Fin r → β ↦ f (Xn n ω, z))
            (U.map fun k i ↦ Yn n (k i) ω) :=
          (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        rw [TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn, ← hU_unif,
          integral_map (measurable_of_countable _).aemeasurable hf_slice]
      simp_rw [hpt]
      have hprod_meas : AEStronglyMeasurable
          (fun p : Ω n × (Fin r → Fin (m n)) ↦ f (Xn n p.1, fun j ↦ Yn n (p.2 j) p.1))
          ((μ n).prod U) := by
        have hread : Measurable (fun p : (α × (Fin (m n) → β)) × (Fin r → Fin (m n)) ↦
            (p.1.1, fun j : Fin r ↦ p.1.2 (p.2 j))) :=
          (measurable_fst.comp measurable_fst).prodMk <|
            Measurable.of_eval fun j ↦
              (measurable_from_prod_countable_left (f := fun q : (Fin (m n) → β) × Fin (m n) ↦
                q.1 q.2) measurable_pi_apply).comp
                ((measurable_snd.comp measurable_fst).prodMk
                  ((measurable_pi_apply j).comp measurable_snd))
        have h1 : AEMeasurable (fun p : Ω n × (Fin r → Fin (m n)) ↦
            ((Xn n p.1, fun i ↦ Yn n i p.1), p.2)) ((μ n).prod U) :=
          (((hXn n).prodMk (AEMeasurable.of_eval (hYn n))).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
        exact f.continuous.aestronglyMeasurable.comp_aemeasurable (hread.comp_aemeasurable h1)
      exact integral_integral_swap
        (Integrable.of_bound hprod_meas ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _))
    let c : ℝ := ∫ ω, f (Xn n ω, fun j ↦ Yn n (k n j) ω) ∂(μ n)
    let g : (Fin r → Fin (m n)) → ℝ :=
      fun idx ↦ ∫ ω, f (Xn n ω, fun j ↦ Yn n (idx j) ω) ∂(μ n)
    let bad : Set (Fin r → Fin (m n)) :=
      {idx | ¬ Function.Injective idx} ∪ ⋃ j : Fin r, {idx | idx j = i₀ n}
    have hg_eq (idx : Fin r → Fin (m n)) (hgood : idx ∉ bad) : g idx = c := by
      have hidx_inj : Function.Injective idx := by by_contra hnot; exact hgood (Or.inl hnot)
      have hidx_ne : ∀ j, idx j ≠ i₀ n := fun j hj ↦ hgood (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))
      dsimp only [g, c]
      rw [← integral_map ((hXn n).prodMk (AEMeasurable.of_eval fun j ↦ hYn n (idx j)))
          f.continuous.aestronglyMeasurable,
        ← integral_map (hae_k n) f.continuous.aestronglyMeasurable,
        (hexch n).map_comp_eq_of_injective (hXn n) (hYn n) hidx_inj hkn_inj hidx_ne hkn_ne]
    have hg_bound (idx : Fin r → Fin (m n)) : |g idx| ≤ ‖f‖ := by
      dsimp only [g]
      rw [← integral_map ((hXn n).prodMk (AEMeasurable.of_eval fun j ↦ hYn n (idx j)))
        f.continuous.aestronglyMeasurable]
      have _ : IsProbabilityMeasure ((μ n).map (fun ω ↦ (Xn n ω, fun j ↦ Yn n (idx j) ω))) :=
        (Measure.isProbabilityMeasure_map_iff
          ((hXn n).prodMk (AEMeasurable.of_eval fun j ↦ hYn n (idx j)))).mpr inferInstance
      exact abs_integral_boundedContinuousFunction_le_norm _ f
    have hg_int : Integrable g U :=
      Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun idx ↦ by simpa only [Real.norm_eq_abs] using hg_bound idx)
    have hbad_meas : MeasurableSet bad := (Set.toFinite _).measurableSet
    have hbad_le : U.real bad ≤ ((r * r : ℝ) + (r : ℝ)) / (m n : ℝ) := by
      have h1 : U.real {idx : Fin r → Fin (m n) | ¬ Function.Injective idx} ≤
          (r * r : ℝ) / (m n : ℝ) :=
        measureReal_not_injective_le measurable_id.aemeasurable (by rw [Measure.map_id'])
      have h2 (j : Fin r) : U.real {idx : Fin r → Fin (m n) | idx j = i₀ n} ≤ 1 / (m n : ℝ) := by
        have hproj : U.map (Function.eval j) = uniformOn (Set.univ : Set (Fin (m n))) :=
          (MeasureTheory.measurePreserving_eval
            (fun _ : Fin r ↦ uniformOn (Set.univ : Set (Fin (m n)))) j).map_eq
        have hmeas_ev : U {idx : Fin r → Fin (m n) | idx j = i₀ n} =
            uniformOn (Set.univ : Set (Fin (m n))) {i₀ n} := by
          rw [← hproj, Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _)]; rfl
        rw [Measure.real, hmeas_ev, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
          ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      have hunion : U.real (⋃ j : Fin r, {idx : Fin r → Fin (m n) | idx j = i₀ n}) ≤
          (r : ℝ) / (m n : ℝ) := by
        have hb : (⋃ j : Fin r, {idx : Fin r → Fin (m n) | idx j = i₀ n}) =
            ⋃ j ∈ (Finset.univ : Finset (Fin r)), {idx | idx j = i₀ n} := by simp
        rw [hb]
        refine (measureReal_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ h2 j).trans_eq ?_)
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      exact (measureReal_union_le _ _).trans ((add_le_add h1 hunion).trans_eq (add_div _ _ _).symm)
    rw [hwr_int, abs_sub_comm]
    change |∫ idx, g idx ∂U - c| ≤ 2 * ‖f‖ * (((r * r : ℝ) + (r : ℝ)) / (m n : ℝ))
    have hc_int : ∫ _ : Fin r → Fin (m n), c ∂U = c := by simp [probReal_univ]
    rw [← hc_int, ← integral_sub hg_int (integrable_const c), ← Real.norm_eq_abs]
    have hzero : ∫ idx in badᶜ, |g idx - c| ∂U = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun idx hidx ↦ by simp [hg_eq idx hidx]
    calc
      ‖∫ idx, (g idx - c) ∂U‖ ≤ ∫ idx, |g idx - c| ∂U := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun idx ↦ g idx - c)
      _ = ∫ idx in bad, |g idx - c| ∂U + ∫ idx in badᶜ, |g idx - c| ∂U :=
        (integral_add_compl hbad_meas (hg_int.sub (integrable_const c)).norm).symm
      _ = ∫ idx in bad, |g idx - c| ∂U := by rw [hzero, add_zero]
      _ ≤ ∫ _ in bad, (2 * ‖f‖) ∂U :=
        setIntegral_mono_on (hg_int.sub (integrable_const c)).norm.integrableOn
          integrableOn_const hbad_meas fun idx _ ↦ by
            linarith [abs_sub (g idx) c, hg_bound idx, hg_bound (k n)]
      _ = 2 * ‖f‖ * U.real bad := by
        simp [integral_const, measureReal_restrict_apply, mul_comm]
      _ ≤ 2 * ‖f‖ * (((r * r : ℝ) + (r : ℝ)) / (m n : ℝ)) := by gcongr
  have herr_zero :
      Tendsto (fun n ↦ 2 * ‖f‖ * (((r * r : ℝ) + (r : ℝ)) / (m n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)).const_mul
      (2 * ‖f‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hψ_tend.sub herr_zero) (by simpa using hψ_tend.add herr_zero)
    (hdiff.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).2])
    (hdiff.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).1])

/-- **Conditional Propagation of Chaos (full equivalence on Polish Borel spaces)**: for a convenient
triangular array `(Xn, Yn)` with excluded indices `i₀` and `m n → ∞`, convergence in distribution
`(Xn n, jointEmpiricalMeasure (Xn n) (Yn n)) →ᵈ (X, condJointLaw η ∘ X)` is equivalent to
convergence of `(Xn n, (Yn n (k n j))_{j : Fin r})` to the conditional product mixture
`(μ'.map X).bind (x ↦ δ_x ⊗ (η x)^{⊗ Fin r})` for every `r : ℕ` and every eventually injective
index tuple `k n : Fin r → Fin (m n)` eventually avoiding `i₀ n`. -/
theorem tendstoInDistribution_jointEmpiricalMeasure_iff_forall_marginals
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Ω n → α} {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {i₀ : (n : ℕ) → Fin (m n)} {X : Ω' → α} {η : α → ProbabilityMeasure β}
    (hXn : ∀ n, AEMeasurable (Xn n) (μ n)) (hYn : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hX : AEMeasurable X μ') (hη : AEMeasurable η (μ'.map X))
    (hconv : IsConvenientArray Xn Yn i₀ X η μ μ') :
    TendstoInDistribution
        (fun n ω ↦ (Xn n ω, jointEmpiricalMeasure (Xn n ω) (fun j ↦ Yn n j ω)))
        atTop (fun ω' ↦ (X ω', condJointLaw η (X ω'))) μ μ' ↔
      ∀ (r : ℕ) (k : (n : ℕ) → Fin r → Fin (m n)),
        (∀ᶠ n in atTop, Function.Injective (k n)) →
        (∀ᶠ n in atTop, ∀ j : Fin r, k n j ≠ i₀ n) →
          have _ := isProbabilityMeasure_bind_dirac_prod_pi r hX hη
          TendstoInDistribution (fun n ω ↦ (Xn n ω, fun j : Fin r ↦ Yn n (k n j) ω)) atTop
            (id : α × (Fin r → β) → α × (Fin r → β)) μ
            ((μ'.map X).bind (fun x ↦
              (Measure.dirac x).prod ((ProbabilityMeasure.pi fun _ : Fin r ↦ η x) :
                Measure (Fin r → β)))) := by
  refine ⟨fun hjoint r k hk_inj hk_ne ↦
      tendstoInDistribution_prefix_of_jointEmpiricalMeasure hm hXn hYn hX hη
        hconv.isExchangeableExcluding hjoint hk_inj hk_ne,
    fun hall ↦ ?_⟩
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop 3))
  have hex_pair (n : ℕ) (h3 : 3 ≤ m n) :
      ∃ j₁ j₂ : Fin (m n), j₁ ≠ j₂ ∧ j₁ ≠ i₀ n ∧ j₂ ≠ i₀ n := by
    have hcard : 2 ≤ (Finset.univ.erase (i₀ n)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase (i₀ n)).card)
    exact ⟨j₁, j₂, hne, (Finset.mem_erase.mp hj₁).1, (Finset.mem_erase.mp hj₂).1⟩
  let j₁ : (n : ℕ) → Fin (m n) := fun n ↦ if h : 3 ≤ m n then (hex_pair n h).choose else i₀ n
  let j₂ : (n : ℕ) → Fin (m n) :=
    fun n ↦ if h : 3 ≤ m n then (hex_pair n h).choose_spec.choose else i₀ n
  have hj_prop : ∀ᶠ n in atTop, j₁ n ≠ j₂ n ∧ j₁ n ≠ i₀ n ∧ j₂ n ≠ i₀ n := by
    filter_upwards [eventually_ge_atTop N₃] with n hn
    have h3 : 3 ≤ m n := hN₃ n hn
    simpa [j₁, j₂, h3] using (hex_pair n h3).choose_spec.choose_spec
  have hj₁₂ : ∀ᶠ n in atTop, j₁ n ≠ j₂ n := hj_prop.mono fun _ h ↦ h.1
  have hj₁₀ : ∀ᶠ n in atTop, j₁ n ≠ i₀ n := hj_prop.mono fun _ h ↦ h.2.1
  have hj₂₀ : ∀ᶠ n in atTop, j₂ n ≠ i₀ n := hj_prop.mono fun _ h ↦ h.2.2
  let k₂ : (n : ℕ) → Fin 2 → Fin (m n) := fun n a ↦ if a = 0 then j₁ n else j₂ n
  have hk₂_inj : ∀ᶠ n in atTop, Function.Injective (k₂ n) := by
    filter_upwards [hj₁₂] with n hn a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [k₂] using hab) hn
    · exact absurd (by simpa [k₂] using hab.symm) hn
    · rfl
  have hk₂_ne : ∀ᶠ n in atTop, ∀ a : Fin 2, k₂ n a ≠ i₀ n := by
    filter_upwards [hj₁₀, hj₂₀] with n h1 h2 a
    fin_cases a <;> simp [k₂, h1, h2]
  have _ := isProbabilityMeasure_bind_dirac_prod_pi 2 hX hη
  have _ := isProbabilityMeasure_bind_dirac_prod_pair hX hη
  let Φ : α × (Fin 2 → β) → α × β × β := fun p ↦ (p.1, p.2 0, p.2 1)
  have hΦ_cont : Continuous Φ :=
    continuous_fst.prodMk
      (((continuous_apply 0).comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_snd))
  have htriple0 := (hall 2 k₂ hk₂_inj hk₂_ne).continuous_comp hΦ_cont
  have hmap_Φ : ((μ'.map X).bind (fun x ↦
      (Measure.dirac x).prod ((ProbabilityMeasure.pi fun _ : Fin 2 ↦ η x) :
        Measure (Fin 2 → β)))).map Φ =
      (μ'.map X).bind
        (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β))) := by
    rw [Measure.map_bind (aemeasurable_dirac_prod_pi 2 hη) hΦ_cont.measurable.aemeasurable]
    refine Measure.bind_congr_right (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hΦ_prod : Φ = Prod.map id (MeasurableEquiv.finTwoArrow : (Fin 2 → β) ≃ᵐ β × β) := rfl
    rw [hΦ_prod, ← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.finTwoArrow.measurable),
      Measure.map_id, ProbabilityMeasure.toMeasure_pi]
    exact congrArg ((Measure.dirac x).prod)
      (MeasureTheory.measurePreserving_finTwoArrow (η x : Measure β)).map_eq
  refine tendstoInDistribution_jointEmpiricalMeasure_of_triple hm hXn hYn hX hη hconv
    hj₁₂ hj₁₀ hj₂₀ ⟨fun n ↦ (hXn n).prodMk ((hYn n (j₁ n)).prodMk (hYn n (j₂ n))),
      aemeasurable_id, ?_⟩
  have hlim_eq : (⟨(((μ'.map X).bind (fun x ↦
      (Measure.dirac x).prod ((ProbabilityMeasure.pi fun _ : Fin 2 ↦ η x) :
        Measure (Fin 2 → β)))).map (Φ ∘ id)), inferInstance⟩ : ProbabilityMeasure (α × β × β)) =
      ⟨((μ'.map X).bind
        (fun x ↦ (Measure.dirac x).prod ((η x : Measure β).prod (η x : Measure β)))).map id,
        inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simpa [Measure.map_id] using hmap_Φ)
  have hfun_eq : (fun n ↦ (⟨(μ n).map (Φ ∘ fun ω ↦ (Xn n ω, fun j ↦ Yn n (k₂ n j) ω)),
      inferInstance⟩ : ProbabilityMeasure (α × β × β))) =
      fun n ↦ ⟨(μ n).map (fun ω ↦ (Xn n ω, Yn n (j₁ n) ω, Yn n (j₂ n) ω)), inferInstance⟩ :=
    funext fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl
  simpa only [hfun_eq, hlim_eq] using htriple0.tendsto

end ConditionalPropagationOfChaos

end PaperLib.ProbabilityTheory
