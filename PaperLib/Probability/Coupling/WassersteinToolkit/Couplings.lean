module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix
public import TauCeti.MeasureTheory.OptimalTransport.Gluing

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Ergonomic Discrete and Continuous Measure Couplings

This module provides a unified probability-coupling toolkit bridging `TauCeti`'s optimal-transport
coupling and gluing infrastructure (`TauCeti.IsCoupling`, `TauCeti.Coupling`,
`TauCeti.TransportMatrix`, `TauCeti.Measure.glue`) and `PaperLib`'s maximal and monotone
coupling theory (`ProbabilityTheory.dobrushinCoupling`, `ProbabilityTheory.IsMonotoneCoupling`).

## Main declarations

* `ProbabilityTheory.CouplingToolkit.IsProbCoupling`: ergonomic predicate stating that a joint
  measure `γ` on `X × Y` is a probability measure with marginals `γ.fst = μ` and `γ.snd = ν`,
  with two-way bridges to `TauCeti.IsCoupling` and `TauCeti.Coupling`.
* `ProbabilityTheory.CouplingToolkit.indepCoupling`,
  `ProbabilityTheory.CouplingToolkit.pushforwardCoupling`,
  `ProbabilityTheory.CouplingToolkit.mapProdCoupling`: canonical independent product, deterministic
  pushforward, and random-variable law couplings with marginal and expectation formulas.
* `ProbabilityTheory.CouplingToolkit.exists_gluing_standardBorel`,
  `ProbabilityTheory.CouplingToolkit.exists_gluing_polish`,
  `ProbabilityTheory.CouplingToolkit.exists_gluing_countable_middle`,
  `ProbabilityTheory.CouplingToolkit.glueTransportMatrix`: gluing lemmas on standard Borel/Polish,
  countable-middle, and finite transport-matrix spaces.
* `ProbabilityTheory.CouplingToolkit.discreteTVDist`,
  `ProbabilityTheory.CouplingToolkit.maximalTVCoupling_finite`: probabilistic total variation
  distance on finite spaces (`(1/2) ∑ |p(x) - q(x)|`), coupling lower bound, and exact maximal
  TV coupling attainment `γ {(x, y) | x ≠ y} = discreteTVDist p q`.
* `ProbabilityTheory.CouplingToolkit.IsFirstOrderDomFinite`,
  `ProbabilityTheory.CouplingToolkit.strassen_monotone_coupling_finite`: Strassen's monotone
  coupling theorem on linearly ordered finite spaces characterizing first-order stochastic
  dominance via upper-tail comparison, reversed CDF comparison, and monotone expectations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal BigOperators

namespace ProbabilityTheory.CouplingToolkit

/-! ### 1. Ergonomic Probability Couplings and `TauCeti` Bridge -/

section IsProbCoupling

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- A measure `γ` on `X × Y` is a **probability coupling** of `μ` and `ν` if `γ` is a probability
measure whose first and second marginals are `μ` and `ν`, respectively. -/
def IsProbCoupling (γ : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν

/-- Definitional unfolding of `IsProbCoupling`. -/
theorem isProbCoupling_def (γ : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) :
    IsProbCoupling γ μ ν = (IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν) := by
  rfl

/-- Characterization of `IsProbCoupling` by probability mass and marginals. -/
@[simp, grind =]
theorem isProbCoupling_iff {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    IsProbCoupling γ μ ν ↔ IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν := by
  rfl

/-- Bridge between `IsProbCoupling` and `TauCeti.IsCoupling`. -/
theorem isProbCoupling_iff_isCoupling {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    IsProbCoupling γ μ ν ↔ IsProbabilityMeasure γ ∧ TauCeti.IsCoupling γ μ ν :=
  ⟨fun ⟨hγ, hfst, hsnd⟩ ↦ ⟨hγ, ⟨hfst, hsnd⟩⟩, fun ⟨hγ, h⟩ ↦ ⟨hγ, h.fst_eq, h.snd_eq⟩⟩

/-- Every probability coupling is a probability measure on the product space. -/
theorem IsProbCoupling.isProbabilityMeasure {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h : IsProbCoupling γ μ ν) : IsProbabilityMeasure γ :=
  h.1

/-- Every probability coupling is a `TauCeti.IsCoupling`. -/
theorem IsProbCoupling.isCoupling {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h : IsProbCoupling γ μ ν) : TauCeti.IsCoupling γ μ ν :=
  ⟨h.2.1, h.2.2⟩

/-- The first marginal of a probability coupling `γ` of `μ` and `ν` is `μ`. -/
theorem IsProbCoupling.fst_eq {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h : IsProbCoupling γ μ ν) : γ.fst = μ :=
  h.2.1

/-- The second marginal of a probability coupling `γ` of `μ` and `ν` is `ν`. -/
theorem IsProbCoupling.snd_eq {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h : IsProbCoupling γ μ ν) : γ.snd = ν :=
  h.2.2

/-- The left marginal of a probability coupling is a probability measure. -/
theorem IsProbCoupling.isProbabilityMeasure_left {γ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsProbCoupling γ μ ν) : IsProbabilityMeasure μ := by
  have : IsProbabilityMeasure γ := h.isProbabilityMeasure
  rw [← h.fst_eq]
  infer_instance

/-- The right marginal of a probability coupling is a probability measure. -/
theorem IsProbCoupling.isProbabilityMeasure_right {γ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsProbCoupling γ μ ν) : IsProbabilityMeasure ν := by
  have : IsProbabilityMeasure γ := h.isProbabilityMeasure
  rw [← h.snd_eq]
  infer_instance

/-- Constructing `IsProbCoupling` from `TauCeti.IsCoupling` and a probability left marginal. -/
theorem isProbCoupling_of_isCoupling {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] (h : TauCeti.IsCoupling γ μ ν) :
    IsProbCoupling γ μ ν :=
  ⟨h.isProbabilityMeasure, h.fst_eq, h.snd_eq⟩

/-- Swapping coordinates turns a probability coupling of `(μ, ν)` into one of `(ν, μ)`. -/
theorem IsProbCoupling.swap {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h : IsProbCoupling γ μ ν) : IsProbCoupling (γ.map Prod.swap) ν μ := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  exact isProbCoupling_of_isCoupling h.isCoupling.swap

/-- Pushing forward a probability coupling by measurable maps preserves `IsProbCoupling`. -/
theorem IsProbCoupling.map {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (h : IsProbCoupling γ μ ν) {f : X → X'} {g : Y → Y'}
    (hf : Measurable f) (hg : Measurable g) :
    IsProbCoupling (γ.map (Prod.map f g)) (μ.map f) (ν.map g) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact isProbCoupling_of_isCoupling (h.isCoupling.map hf hg)

/-- Expectation of a first-coordinate observable under a probability coupling equals its
expectation under the left marginal. -/
theorem IsProbCoupling.integral_comp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (h : IsProbCoupling γ μ ν)
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    ∫ z, f z.1 ∂γ = ∫ x, f x ∂μ :=
  h.isCoupling.integral_comp_fst hf

/-- Expectation of a second-coordinate observable under a probability coupling equals its
expectation under the right marginal. -/
theorem IsProbCoupling.integral_comp_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (h : IsProbCoupling γ μ ν)
    {g : Y → E} (hg : AEStronglyMeasurable g ν) :
    ∫ z, g z.2 ∂γ = ∫ y, g y ∂ν :=
  h.isCoupling.integral_comp_snd hg

/-- Package a probability coupling `IsProbCoupling γ μ.toMeasure ν.toMeasure` into `TauCeti`'s
bundled `TauCeti.Coupling μ ν`. -/
def IsProbCoupling.toTauCetiCoupling {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : Measure (X × Y)} (h : IsProbCoupling γ μ.toMeasure ν.toMeasure) :
    TauCeti.Coupling μ ν :=
  ⟨⟨γ, h.isProbabilityMeasure⟩, h.isCoupling⟩

/-- Every bundled `TauCeti.Coupling μ ν` satisfies `IsProbCoupling`. -/
theorem isProbCoupling_ofTauCetiCoupling {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (π : TauCeti.Coupling μ ν) :
    IsProbCoupling (π.1 : Measure (X × Y)) μ.toMeasure ν.toMeasure :=
  isProbCoupling_of_isCoupling π.2

end IsProbCoupling

/-! ### 2. Canonical Couplings: Independent, Pushforward, and Random-Variable Couplings -/

section CanonicalCouplings

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **independent coupling** of two measures `μ` and `ν`, given by the product measure
`μ.prod ν`. -/
def indepCoupling (μ : Measure X) (ν : Measure Y) : Measure (X × Y) :=
  μ.prod ν

/-- Definitional unfolding of `indepCoupling`. -/
theorem indepCoupling_def (μ : Measure X) (ν : Measure Y) :
    indepCoupling μ ν = μ.prod ν := by
  rfl

/-- The first marginal of `indepCoupling μ ν` is `μ` when `ν` is a probability measure. -/
@[simp, grind =]
theorem indepCoupling_fst (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] :
    (indepCoupling μ ν).fst = μ := by
  simp [indepCoupling]

/-- The second marginal of `indepCoupling μ ν` is `ν` when `μ` is a probability measure. -/
@[simp, grind =]
theorem indepCoupling_snd (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [SFinite ν] : (indepCoupling μ ν).snd = ν := by
  simp [indepCoupling]

/-- For probability measures `μ` and `ν`, `indepCoupling μ ν` is a probability coupling of `μ`
and `ν`. -/
theorem isProbCoupling_indepCoupling (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbCoupling (indepCoupling μ ν) μ ν :=
  isProbCoupling_of_isCoupling (TauCeti.isCoupling_prod μ ν)

/-- Swapping coordinates maps `indepCoupling μ ν` to `indepCoupling ν μ`. -/
@[simp]
theorem indepCoupling_swap (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    (indepCoupling μ ν).map Prod.swap = indepCoupling ν μ :=
  Measure.prod_swap

/-- The **deterministic pushforward coupling** `(id, T)_# μ` of `μ` with `μ.map T`. -/
def pushforwardCoupling (μ : Measure X) (T : X → Y) : Measure (X × Y) :=
  μ.map fun x ↦ (x, T x)

/-- Definitional unfolding of `pushforwardCoupling`. -/
theorem pushforwardCoupling_def (μ : Measure X) (T : X → Y) :
    pushforwardCoupling μ T = μ.map fun x ↦ (x, T x) := by
  rfl

/-- The deterministic pushforward coupling of the identity map is `μ.diagonalCoupling`. -/
@[simp, grind =]
theorem pushforwardCoupling_id (μ : Measure X) :
    pushforwardCoupling μ id = μ.diagonalCoupling := by
  have hdiag : Measurable fun x : X ↦ (x, id x) := measurable_id.prodMk measurable_id
  refine Measure.ext fun s hs ↦ ?_
  rw [pushforwardCoupling, Measure.map_apply hdiag hs, Measure.diagonalCoupling_apply μ hs]
  rfl

/-- First marginal of `pushforwardCoupling μ T` when `T` is `μ`-a.e. measurable. -/
@[simp]
theorem pushforwardCoupling_fst {μ : Measure X} {T : X → Y} (hT : AEMeasurable T μ) :
    (pushforwardCoupling μ T).fst = μ := by
  have hprod : AEMeasurable (fun x : X ↦ (x, T x)) μ := aemeasurable_id.prodMk hT
  rw [pushforwardCoupling, Measure.fst,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hprod]
  exact Measure.map_id

/-- Second marginal of `pushforwardCoupling μ T` when `T` is `μ`-a.e. measurable. -/
@[simp]
theorem pushforwardCoupling_snd {μ : Measure X} {T : X → Y} (hT : AEMeasurable T μ) :
    (pushforwardCoupling μ T).snd = μ.map T := by
  have hprod : AEMeasurable (fun x : X ↦ (x, T x)) μ := aemeasurable_id.prodMk hT
  rw [pushforwardCoupling, Measure.snd,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hprod]
  rfl

/-- The pushforward coupling `(id, T)_# μ` is a probability coupling of `μ` and `ν` whenever `μ`
is a probability measure and `T` pushes `μ` forward to `ν`. -/
theorem isProbCoupling_pushforwardCoupling {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] {T : X → Y} (hT : AEMeasurable T μ) (hmap : μ.map T = ν) :
    IsProbCoupling (pushforwardCoupling μ T) μ ν := by
  refine isProbCoupling_of_isCoupling ?_
  exact TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id hT (by simp) hmap

/-- Lebesgue integration against a deterministic pushforward coupling. -/
theorem lintegral_pushforwardCoupling {μ : Measure X} {T : X → Y} (hT : AEMeasurable T μ)
    {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (pushforwardCoupling μ T)) :
    ∫⁻ z, f z ∂(pushforwardCoupling μ T) = ∫⁻ x, f (x, T x) ∂μ :=
  lintegral_map' hf (aemeasurable_id.prodMk hT)

/-- Bochner integration against a deterministic pushforward coupling. -/
theorem integral_pushforwardCoupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {T : X → Y} (hT : AEMeasurable T μ)
    {f : X × Y → E} (hf : AEStronglyMeasurable f (pushforwardCoupling μ T)) :
    ∫ z, f z ∂(pushforwardCoupling μ T) = ∫ x, f (x, T x) ∂μ :=
  integral_map (aemeasurable_id.prodMk hT) hf

/-- The joint-law coupling `(ξ, η)_# P` induced by a pair of random variables on a common
probability space `(Ω, P)`. -/
def mapProdCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : Ω → X) (η : Ω → Y) : Measure (X × Y) :=
  P.map fun ω ↦ (ξ ω, η ω)

/-- Definitional unfolding of `mapProdCoupling`. -/
theorem mapProdCoupling_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : Ω → X) (η : Ω → Y) :
    mapProdCoupling P ξ η = P.map fun ω ↦ (ξ ω, η ω) := by
  rfl

/-- Random variables `ξ` with law `μ` and `η` with law `ν` on a common probability space `(Ω, P)`
induce a probability coupling `mapProdCoupling P ξ η` of `μ` and `ν`. -/
theorem isProbCoupling_mapProdCoupling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → X} {η : Ω → Y} {μ : Measure X} {ν : Measure Y}
    (hξ : HasLaw ξ μ P) (hη : HasLaw η ν P) :
    IsProbCoupling (mapProdCoupling P ξ η) μ ν := by
  have : IsProbabilityMeasure μ := ⟨by
    rw [← hξ.map_eq, Measure.map_apply_of_aemeasurable hξ.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  exact isProbCoupling_of_isCoupling
    (TauCeti.isCoupling_map_prodMk_of_aemeasurable hξ.aemeasurable hη.aemeasurable
      hξ.map_eq hη.map_eq)

end CanonicalCouplings

/-! ### 3. Gluing Lemmas on Standard Borel, Polish, Countable, and Finite Spaces -/

section Gluing

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **Gluing lemma on standard Borel spaces.** Given probability couplings `π₁` of `(μ, ν)` and
`π₂` of `(ν, ρ)` with `Z` standard Borel, there exists a joint probability measure `γ` on
`X × Y × Z` whose `(X, Y)`-projection is `π₁`, whose `(Y, Z)`-projection is `π₂`, and whose
`(X, Z)`-projection is a probability coupling of `(μ, ρ)`. -/
theorem exists_gluing_standardBorel [StandardBorelSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    {π₁ : Measure (X × Y)} {π₂ : Measure (Y × Z)}
    (h₁ : IsProbCoupling π₁ μ ν) (h₂ : IsProbCoupling π₂ ν ρ) :
    ∃ γ : Measure (X × Y × Z),
      IsProbabilityMeasure γ ∧
      γ.map (Prod.map id Prod.fst) = π₁ ∧
      γ.snd = π₂ ∧
      IsProbCoupling (γ.map (Prod.map id Prod.snd)) μ ρ := by
  have : IsProbabilityMeasure π₂ := h₂.isProbabilityMeasure
  have : IsProbabilityMeasure μ := h₁.isProbabilityMeasure_left
  have hmatch : π₁.snd = π₂.fst := h₁.snd_eq.trans h₂.fst_eq.symm
  obtain ⟨γ, hγ₁, hγ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁ π₂ hmatch
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    rw [← Measure.snd_univ, hγ₂, measure_univ]⟩
  refine ⟨γ, hγ_prob, hγ₁, hγ₂, ?_⟩
  refine isProbCoupling_of_isCoupling ⟨?_, ?_⟩
  · rw [MeasureTheory.Measure.fst_map_prodMap_id_snd hγ₁, h₁.fst_eq]
  · rw [MeasureTheory.Measure.snd_map_prodMap_id_snd hγ₂, h₂.snd_eq]

/-- **Gluing lemma on Polish spaces.** Convenience specialization of
`exists_gluing_standardBorel` when `Z` is a Borel Polish space. -/
theorem exists_gluing_polish [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    {π₁ : Measure (X × Y)} {π₂ : Measure (Y × Z)}
    (h₁ : IsProbCoupling π₁ μ ν) (h₂ : IsProbCoupling π₂ ν ρ) :
    ∃ γ : Measure (X × Y × Z),
      IsProbabilityMeasure γ ∧
      γ.map (Prod.map id Prod.fst) = π₁ ∧
      γ.snd = π₂ ∧
      IsProbCoupling (γ.map (Prod.map id Prod.snd)) μ ρ :=
  exists_gluing_standardBorel h₁ h₂

/-- **Gluing lemma with a countable discrete middle space.** Works for completely arbitrary
measurable outer spaces `X` and `Z` (in particular, all finite spaces). -/
theorem exists_gluing_countable_middle [Countable Y] [MeasurableSingletonClass Y]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    {π₁ : Measure (X × Y)} {π₂ : Measure (Y × Z)}
    (h₁ : IsProbCoupling π₁ μ ν) (h₂ : IsProbCoupling π₂ ν ρ) :
    ∃ γ : Measure (X × Y × Z),
      IsProbabilityMeasure γ ∧
      γ.map (Prod.map id Prod.fst) = π₁ ∧
      γ.snd = π₂ ∧
      IsProbCoupling (γ.map (Prod.map id Prod.snd)) μ ρ := by
  have : IsProbabilityMeasure π₂ := h₂.isProbabilityMeasure
  have : IsProbabilityMeasure μ := h₁.isProbabilityMeasure_left
  have hmatch : π₁.snd = π₂.fst := h₁.snd_eq.trans h₂.fst_eq.symm
  obtain ⟨γ, hγ₁, hγ₂⟩ := MeasureTheory.Measure.exists_glue_of_countable_middle π₁ π₂ hmatch
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    rw [← Measure.snd_univ, hγ₂, measure_univ]⟩
  refine ⟨γ, hγ_prob, hγ₁, hγ₂, ?_⟩
  refine isProbCoupling_of_isCoupling ⟨?_, ?_⟩
  · rw [MeasureTheory.Measure.fst_map_prodMap_id_snd hγ₁, h₁.fst_eq]
  · rw [MeasureTheory.Measure.snd_map_prodMap_id_snd hγ₂, h₂.snd_eq]

end Gluing

section FiniteTransportGluing

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- **Explicit finite transport-matrix gluing (Chapman–Kolmogorov composition).**
Given transport matrices `A : TransportMatrix p q` and `B : TransportMatrix q r` on finite spaces,
their glued composition `(A ∘ B)(x, z) = ∑ y, A(x, y) * B(y, z) * (q y)⁻¹` (with `0 * 0⁻¹ = 0`)
is a transport matrix from `p` to `r`. -/
def glueTransportMatrix {p : PMF X} {q : PMF Y} {r : PMF Z}
    (A : TauCeti.TransportMatrix p q) (B : TauCeti.TransportMatrix q r) :
    TauCeti.TransportMatrix p r where
  matrix x z := ∑ y : Y, A x y * B y z * (q y)⁻¹
  row_sum x := by
    rw [Finset.sum_comm]
    calc
      ∑ y : Y, ∑ z : Z, A x y * B y z * (q y)⁻¹
          = ∑ y : Y, A x y * (∑ z : Z, B y z) * (q y)⁻¹ := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ y : Y, A x y * (q y * (q y)⁻¹) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [B.row_sum y, mul_assoc]
      _ = ∑ y : Y, A x y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rcases eq_or_ne (q y) 0 with hq | hq
            · have hA0 : A x y = 0 := le_antisymm ((A.apply_le_col x y).trans_eq hq) zero_le
              simp [hA0]
            · rw [ENNReal.mul_inv_cancel hq (PMF.apply_ne_top q y), mul_one]
      _ = p x := A.row_sum x
  col_sum z := by
    rw [Finset.sum_comm]
    calc
      ∑ y : Y, ∑ x : X, A x y * B y z * (q y)⁻¹
          = ∑ y : Y, (∑ x : X, A x y) * B y z * (q y)⁻¹ := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = ∑ y : Y, B y z * (q y * (q y)⁻¹) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [A.col_sum y]
            ring
      _ = ∑ y : Y, B y z := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rcases eq_or_ne (q y) 0 with hq | hq
            · have hB0 : B y z = 0 := le_antisymm ((B.apply_le_row y z).trans_eq hq) zero_le
              simp [hB0]
            · rw [ENNReal.mul_inv_cancel hq (PMF.apply_ne_top q y), mul_one]
      _ = r z := B.col_sum z

/-- Entrywise formula for `glueTransportMatrix`. -/
@[simp, grind =]
theorem glueTransportMatrix_apply {p : PMF X} {q : PMF Y} {r : PMF Z}
    (A : TauCeti.TransportMatrix p q) (B : TauCeti.TransportMatrix q r) (x : X) (z : Z) :
    glueTransportMatrix A B x z = ∑ y : Y, A x y * B y z * (q y)⁻¹ := by
  rfl

/-- The measure induced by `glueTransportMatrix A B` is a probability coupling of `p.toMeasure`
and `r.toMeasure`. -/
theorem isProbCoupling_glueTransportMatrix [MeasurableSpace X] [MeasurableSpace Z]
    {p : PMF X} {q : PMF Y} {r : PMF Z}
    (A : TauCeti.TransportMatrix p q) (B : TauCeti.TransportMatrix q r) :
    IsProbCoupling (glueTransportMatrix A B).toPMF.toMeasure p.toMeasure r.toMeasure :=
  isProbCoupling_of_isCoupling (glueTransportMatrix A B).isCoupling_toPMF_toMeasure

end FiniteTransportGluing

/-! ### 4. Total Variation Distance and Maximal TV Coupling on Finite Spaces -/

section MaximalTVCoupling

variable {X : Type*} [Fintype X]

/-- The **probabilistic total variation distance** between two probability mass functions on a
finite state space: `TV(p, q) = (1/2) ∑ x, |p(x) - q(x)|`. -/
def discreteTVDist (p q : PMF X) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal|

/-- Definitional unfolding of `discreteTVDist`. -/
theorem discreteTVDist_def (p q : PMF X) :
    discreteTVDist p q = (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by
  rfl

/-- `discreteTVDist` is nonnegative. -/
theorem discreteTVDist_nonneg (p q : PMF X) : 0 ≤ discreteTVDist p q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `discreteTVDist p p = 0`. -/
@[simp, grind =]
theorem discreteTVDist_self (p : PMF X) : discreteTVDist p p = 0 := by
  simp [discreteTVDist]

/-- `discreteTVDist` is symmetric. -/
theorem discreteTVDist_comm (p q : PMF X) : discreteTVDist p q = discreteTVDist q p := by
  simp only [discreteTVDist, abs_sub_comm]

/-- Triangle inequality for `discreteTVDist`. -/
theorem discreteTVDist_triangle (p q r : PMF X) :
    discreteTVDist p r ≤ discreteTVDist p q + discreteTVDist q r := by
  simp only [discreteTVDist, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
  exact abs_sub_le (p x).toReal (q x).toReal (r x).toReal

/-- Sum of real point masses of a finite `PMF` equals `1`. -/
private lemma sum_pmf_toReal (p : PMF X) : ∑ x : X, (p x).toReal = 1 := by
  have htsum : ∑' x : X, p x = 1 := p.tsum_coe
  rw [tsum_fintype] at htsum
  have h1 := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), ENNReal.toReal_one] at h1
  exact h1

/-- Overlap-complement identity: `discreteTVDist p q = 1 - ∑ x, min (p x) (q x)`. -/
theorem discreteTVDist_eq_one_sub_sum_min (p q : PMF X) :
    discreteTVDist p q = 1 - ∑ x : X, min (p x).toReal (q x).toReal := by
  have hpoint : ∀ x : X,
      |(p x).toReal - (q x).toReal| =
        (p x).toReal + (q x).toReal - 2 * min (p x).toReal (q x).toReal := fun x ↦ by
    rcases le_total (p x).toReal (q x).toReal with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp only [discreteTVDist, hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_pmf_toReal]
  ring

/-- `discreteTVDist p q ≤ 1`. -/
theorem discreteTVDist_le_one (p q : PMF X) : discreteTVDist p q ≤ 1 := by
  rw [discreteTVDist_eq_one_sub_sum_min]
  have hmin : 0 ≤ ∑ x : X, min (p x).toReal (q x).toReal :=
    Finset.sum_nonneg fun x _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  linarith

/-- `discreteTVDist p q = 0` if and only if `p = q`. -/
@[simp, grind =]
theorem discreteTVDist_eq_zero_iff (p q : PMF X) : discreteTVDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsum : ∑ x : X, |(p x).toReal - (q x).toReal| = 0 := by
      simp only [discreteTVDist] at h
      linarith
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ abs_nonneg _).mp hsum
    ext x
    have hx : (p x).toReal = (q x).toReal :=
      sub_eq_zero.mp (abs_eq_zero.mp (hpt x (Finset.mem_univ x)))
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp hx
  · rintro rfl
    exact discreteTVDist_self p

/-- Exact bridge between `discreteTVDist` and Mathlib's `L¹`-normalized `MeasureTheory.tvDist`:
`discreteTVDist p q = (1/2) * tvDist p.toMeasure q.toMeasure`. -/
theorem discreteTVDist_eq_half_tvDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    discreteTVDist p q = (1 / 2 : ℝ) * MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, discreteTVDist]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

/-- Coupling inequality on finite spaces: for every probability coupling `γ` of `p` and `q`,
`discreteTVDist p q ≤ γ.real {(x, y) | x ≠ y}`. -/
theorem discreteTVDist_le_measureReal_ne [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : PMF X} {γ : Measure (X × X)} (hγ : IsProbCoupling γ p.toMeasure q.toMeasure) :
    discreteTVDist p q ≤ γ.real {z : X × X | z.1 ≠ z.2} := by
  have : MeasurableEq X := by
    classical
    refine ⟨?_⟩
    have hdiag : (Set.diagonal X : Set (X × X)) = ⋃ x : X, {(x, x)} := by
      ext ⟨a, b⟩
      simp [Set.mem_diagonal_iff, eq_comm]
    rw [hdiag]
    exact MeasurableSet.iUnion fun x ↦ measurableSet_singleton (x, x)
  have hcompl : ({z : X × X | z.1 ≠ z.2} : Set (X × X)) = (Set.diagonal X)ᶜ := by
    ext ⟨a, b⟩
    simp [Set.mem_diagonal_iff]
  rw [hcompl, discreteTVDist_eq_half_tvDist]
  have hle := ProbabilityTheory.tvDist_le_two_mul_measureReal_compl_diagonal hγ.isCoupling
  linarith

/-- **Maximal total-variation coupling on finite spaces.** For any two probability mass functions
`p` and `q` on a finite discrete measurable space `X`, there exists a probability coupling `γ` of
`p.toMeasure` and `q.toMeasure` achieving `γ.real {(x, y) | x ≠ y} = discreteTVDist p q` exactly,
which is minimal among all probability couplings of `p` and `q`. -/
theorem maximalTVCoupling_finite [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    ∃ γ : Measure (X × X),
      IsProbCoupling γ p.toMeasure q.toMeasure ∧
      γ.real {z : X × X | z.1 ≠ z.2} = discreteTVDist p q ∧
      ∀ π : Measure (X × X), IsProbCoupling π p.toMeasure q.toMeasure →
        γ.real {z : X × X | z.1 ≠ z.2} ≤ π.real {z : X × X | z.1 ≠ z.2} := by
  have : MeasurableEq X := by
    classical
    refine ⟨?_⟩
    have hdiag : (Set.diagonal X : Set (X × X)) = ⋃ x : X, {(x, x)} := by
      ext ⟨a, b⟩
      simp [Set.mem_diagonal_iff, eq_comm]
    rw [hdiag]
    exact MeasurableSet.iUnion fun x ↦ measurableSet_singleton (x, x)
  have hcompl : ({z : X × X | z.1 ≠ z.2} : Set (X × X)) = (Set.diagonal X)ᶜ := by
    ext ⟨a, b⟩
    simp [Set.mem_diagonal_iff]
  refine ⟨ProbabilityTheory.dobrushinCoupling p.toMeasure q.toMeasure, ?_, ?_, ?_⟩
  · exact isProbCoupling_of_isCoupling
      (ProbabilityTheory.isCoupling_dobrushinCoupling (by simp))
  · rw [hcompl, discreteTVDist_eq_half_tvDist]
    have htv := ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal
      (μ := p.toMeasure) (ν := q.toMeasure) (by simp)
    linarith
  · intro π hπ
    have htv := ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal
      (μ := p.toMeasure) (ν := q.toMeasure) (by simp)
    have hle := ProbabilityTheory.tvDist_le_two_mul_measureReal_compl_diagonal hπ.isCoupling
    rw [hcompl]
    linarith

end MaximalTVCoupling

/-- Equivalent formulation of `maximalTVCoupling_finite` directly in terms of Mathlib's
`MeasureTheory.tvDist`. -/
theorem maximalTVCoupling_finite_half_tvDist {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    ∃ γ : Measure (X × X),
      IsProbCoupling γ p.toMeasure q.toMeasure ∧
      γ.real {z : X × X | z.1 ≠ z.2} =
        (1 / 2 : ℝ) * MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨γ, hγ, heq, _⟩ := maximalTVCoupling_finite p q
  exact ⟨γ, hγ, heq.trans (discreteTVDist_eq_half_tvDist p q)⟩

/-! ### 5. Strassen Monotone Coupling on Linearly Ordered Finite Spaces -/

section StrassenMonotone

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **First-order stochastic dominance on a linearly ordered finite space:** `p` is stochastically
dominated by `q` if every upper tail satisfies `p({x | t ≤ x}) ≤ q({x | t ≤ x})`. -/
def IsFirstOrderDomFinite (p q : PMF X) : Prop :=
  ∀ t : X, ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (p x).toReal ≤
    ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (q x).toReal

/-- Definitional unfolding of `IsFirstOrderDomFinite`. -/
theorem isFirstOrderDomFinite_def (p q : PMF X) :
    IsFirstOrderDomFinite p q =
      (∀ t : X, ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (p x).toReal ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (q x).toReal) := by
  rfl

/-- Characterization of `IsFirstOrderDomFinite` via upper-tail sums. -/
@[simp, grind =]
theorem isFirstOrderDomFinite_iff {p q : PMF X} :
    IsFirstOrderDomFinite p q ↔
      ∀ t : X, ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (p x).toReal ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (q x).toReal := by
  rfl

omit [Fintype X] [LinearOrder X] in
/-- Helper: real measure of a finite set under `p.toMeasure`. -/
private lemma pmf_toMeasure_real_set [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (s : Finset X) :
    p.toMeasure.real (s : Set X) = ∑ x ∈ s, (p x).toReal := by
  rw [Measure.real, p.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x)]

/-- On a linearly ordered finite space, upper-tail domination is equivalent to reversed CDF
domination (`∀ t, F_q(t) ≤ F_p(t)`). -/
theorem isFirstOrderDomFinite_iff_cdf_le (p q : PMF X) :
    IsFirstOrderDomFinite p q ↔
      ∀ t : X, ∑ x ∈ Finset.univ.filter (fun x ↦ x ≤ t), (q x).toReal ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ x ≤ t), (p x).toReal := by
  constructor
  · intro hdom t
    have hsplit : ∀ r : PMF X,
        (∑ x ∈ Finset.univ.filter (fun x ↦ x ≤ t), (r x).toReal) +
          (∑ x ∈ Finset.univ.filter (fun x ↦ t < x), (r x).toReal) = 1 := fun r ↦ by
      rw [← Finset.sum_union]
      · convert sum_pmf_toReal r using 1
        congr 1
        ext x
        simp [le_or_gt]
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact not_lt_of_ge hx₁ hx₂
    by_cases hgt : (Finset.univ.filter (fun x : X ↦ t < x)).Nonempty
    · let t' : X := (Finset.univ.filter (fun x : X ↦ t < x)).min' hgt
      have hset : Finset.univ.filter (fun x : X ↦ t < x) =
          Finset.univ.filter (fun x : X ↦ t' ≤ x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact Finset.min'_le _ x (by simp [hx])
        · intro hx
          have ht' : t < t' := by
            have hmem := Finset.min'_mem (Finset.univ.filter (fun x : X ↦ t < x)) hgt
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
          exact lt_of_lt_of_le ht' hx
      have htail := hdom t'
      rw [← hset] at htail
      linarith [hsplit p, hsplit q]
    · rw [Finset.not_nonempty_iff_eq_empty] at hgt
      have hp := hsplit p
      have hq := hsplit q
      rw [hgt, Finset.sum_empty, add_zero] at hp hq
      linarith
  · intro hcdf t
    have hsplit : ∀ r : PMF X,
        (∑ x ∈ Finset.univ.filter (fun x ↦ x < t), (r x).toReal) +
          (∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (r x).toReal) = 1 := fun r ↦ by
      rw [← Finset.sum_union]
      · convert sum_pmf_toReal r using 1
        congr 1
        ext x
        simp [lt_or_ge]
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact not_lt_of_ge hx₂ hx₁
    by_cases hlt : (Finset.univ.filter (fun x : X ↦ x < t)).Nonempty
    · let t' : X := (Finset.univ.filter (fun x : X ↦ x < t)).max' hlt
      have hset : Finset.univ.filter (fun x : X ↦ x < t) =
          Finset.univ.filter (fun x : X ↦ x ≤ t') := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact Finset.le_max' _ x (by simp [hx])
        · intro hx
          have ht' : t' < t := by
            have hmem := Finset.max'_mem (Finset.univ.filter (fun x : X ↦ x < t)) hlt
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
          exact lt_of_le_of_lt hx ht'
      have hc := hcdf t'
      rw [← hset] at hc
      linarith [hsplit p, hsplit q]
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt
      have hp := hsplit p
      have hq := hsplit q
      rw [hlt, Finset.sum_empty, zero_add] at hp hq
      linarith

/-- Bridge between `IsFirstOrderDomFinite p q` and `ProbabilityTheory.IsStochasticallyDominated`
on linearly ordered finite spaces. -/
theorem isFirstOrderDomFinite_iff_isStochasticallyDominated
    [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) :
    IsFirstOrderDomFinite p q ↔
      ProbabilityTheory.IsStochasticallyDominated p.toMeasure q.toMeasure := by
  classical
  rw [ProbabilityTheory.isStochasticallyDominated_iff]
  constructor
  · intro hdom
    refine ⟨by simp, fun U _ hU ↦ ?_⟩
    by_cases hne : U.Nonempty
    · let Ufin : Finset X := U.toFinset
      have hUfin_ne : Ufin.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, Set.mem_toFinset.mpr hx⟩
      let t : X := Ufin.min' hUfin_ne
      have hU_eq : U = ((Finset.univ.filter (fun x : X ↦ t ≤ x)) : Set X) := by
        ext x
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact Finset.min'_le Ufin x (Set.mem_toFinset.mpr hx)
        · intro hx
          have ht : t ∈ U := Set.mem_toFinset.mp (Finset.min'_mem Ufin hUfin_ne)
          exact hU hx ht
      rw [hU_eq]
      have hle_real : p.toMeasure.real ((Finset.univ.filter (fun x ↦ t ≤ x)) : Set X) ≤
          q.toMeasure.real ((Finset.univ.filter (fun x ↦ t ≤ x)) : Set X) := by
        rw [pmf_toMeasure_real_set, pmf_toMeasure_real_set]
        exact hdom t
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hle_real
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · intro ⟨_, hU⟩ t
    have hupper : IsUpperSet (Set.Ici t) := IsUpperSet.Ici t
    have hmeas : MeasurableSet (Set.Ici t) := (Set.toFinite (Set.Ici t)).measurableSet
    have hle := hU hmeas hupper
    have hset : (Set.Ici t) = ((Finset.univ.filter (fun x : X ↦ t ≤ x)) : Set X) := by
      ext x; simp
    rw [hset] at hle
    have hreal : p.toMeasure.real ((Finset.univ.filter (fun x : X ↦ t ≤ x)) : Set X) ≤
        q.toMeasure.real ((Finset.univ.filter (fun x : X ↦ t ≤ x)) : Set X) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle
    rwa [pmf_toMeasure_real_set, pmf_toMeasure_real_set] at hreal

/-- **Strassen's monotone coupling theorem on linearly ordered finite spaces.**
For probability mass functions `p` and `q` on a linearly ordered finite discrete measurable space,
the following four conditions are equivalent:
1. There exists a monotone probability coupling `γ` of `p` and `q` (`γ {(x, y) | ¬ x ≤ y} = 0`).
2. `p` is first-order stochastically dominated by `q` (`IsFirstOrderDomFinite p q`).
3. The CDF of `q` is pointwise bounded by the CDF of `p`.
4. Every monotone observable `f : X → ℝ` satisfies `𝔼_p[f] ≤ 𝔼_q[f]`. -/
theorem strassen_monotone_coupling_finite [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    [∃ γ : Measure (X × X),
        IsProbCoupling γ p.toMeasure q.toMeasure ∧ γ {z : X × X | ¬ z.1 ≤ z.2} = 0,
      IsFirstOrderDomFinite p q,
      ∀ t : X, ∑ x ∈ Finset.univ.filter (fun x ↦ x ≤ t), (q x).toReal ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ x ≤ t), (p x).toReal,
      ∀ f : X → ℝ, Monotone f →
        ∑ x : X, (p x).toReal * f x ≤ ∑ x : X, (q x).toReal * f x].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [isFirstOrderDomFinite_iff_isStochasticallyDominated,
      ← ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated]
    constructor
    · rintro ⟨γ, hγ, hzero⟩
      exact ⟨γ, ProbabilityTheory.isMonotoneCoupling_iff.mpr ⟨hγ.isCoupling, ae_iff.mpr hzero⟩⟩
    · rintro ⟨γ, hγ⟩
      exact ⟨γ, isProbCoupling_of_isCoupling hγ.isCoupling, ae_iff.mp hγ.ae_le⟩
  tfae_have 2 ↔ 3 := isFirstOrderDomFinite_iff_cdf_le p q
  tfae_have 2 → 4 := by
    intro hdom f hf
    rw [isFirstOrderDomFinite_iff_isStochasticallyDominated] at hdom
    have hint := hdom.integral_le_of_monotone_of_finite hf
    rw [PMF.integral_eq_sum, PMF.integral_eq_sum] at hint
    simpa only [smul_eq_mul] using hint
  tfae_have 4 → 2 := by
    intro hexp t
    let f : X → ℝ := fun x ↦ if t ≤ x then 1 else 0
    have hf : Monotone f := by
      intro x y hxy
      dsimp only [f]
      split_ifs with hx hy
      · exact le_rfl
      · exact absurd (hx.trans hxy) hy
      · exact zero_le_one
      · exact le_rfl
    have hle := hexp f hf
    have hsum : ∀ r : PMF X,
        ∑ x : X, (r x).toReal * f x =
          ∑ x ∈ Finset.univ.filter (fun x ↦ t ≤ x), (r x).toReal := fun r ↦ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [f]
      split_ifs <;> ring
    rwa [hsum p, hsum q] at hle
  tfae_finish

end StrassenMonotone

/-! ### 6. Non-Degenerate Witnesses -/

section Witnesses

private noncomputable def twoPointPMF (a b : ℝ≥0∞) (h : a + b = 1) : PMF Bool :=
  PMF.ofFintype (fun x : Bool ↦ if x then a else b) (by rw [Fintype.sum_bool]; simpa using h)

/-- Concrete non-degenerate maximal TV coupling witness on `Bool`: between `(3/4, 1/4)` and
`(1/4, 3/4)`, the total variation distance is `1/2`, strictly less than `1`, and strictly
achieved by a probability coupling. -/
theorem exists_maximalTVCoupling_bool_witness :
    ∃ (p q : PMF Bool) (γ : Measure (Bool × Bool)),
      p ≠ q ∧
      IsProbCoupling γ p.toMeasure q.toMeasure ∧
      discreteTVDist p q = (1 / 2 : ℝ) ∧
      γ.real {z : Bool × Bool | z.1 ≠ z.2} = (1 / 2 : ℝ) := by
  have hp1 : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 3]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hq1 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by rw [add_comm]; exact hp1
  let p : PMF Bool := twoPointPMF (1 / 4) (3 / 4) hp1
  let q : PMF Bool := twoPointPMF (3 / 4) (1 / 4) hq1
  obtain ⟨γ, hγ, heq, _⟩ := maximalTVCoupling_finite p q
  have h14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
  have h34 : ((3 / 4 : ℝ≥0∞)).toReal = (3 / 4 : ℝ) := by norm_num
  have htv : discreteTVDist p q = (1 / 2 : ℝ) := by
    rw [discreteTVDist_def, Fintype.sum_bool]
    simp only [p, q, twoPointPMF, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, h14, h34]
    norm_num
  have hne : p ≠ q := by
    intro h
    have h0 : discreteTVDist p q = 0 := (discreteTVDist_eq_zero_iff p q).mpr h
    linarith
  exact ⟨p, q, γ, hne, hγ, htv, heq.trans htv⟩

/-- Concrete non-degenerate Strassen monotone coupling witness on `Bool`: `(3/4, 1/4)` is
strictly first-order dominated by `(1/4, 3/4)` and admits a monotone probability coupling,
whereas the reverse domination fails. -/
theorem exists_strassen_monotone_bool_witness :
    ∃ (p q : PMF Bool) (γ : Measure (Bool × Bool)),
      p ≠ q ∧
      IsFirstOrderDomFinite p q ∧
      ¬ IsFirstOrderDomFinite q p ∧
      IsProbCoupling γ p.toMeasure q.toMeasure ∧
      γ {z : Bool × Bool | ¬ z.1 ≤ z.2} = 0 := by
  have hp1 : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 3]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hq1 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by rw [add_comm]; exact hp1
  let p : PMF Bool := twoPointPMF (1 / 4) (3 / 4) hp1
  let q : PMF Bool := twoPointPMF (3 / 4) (1 / 4) hq1
  have h14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
  have h34 : ((3 / 4 : ℝ≥0∞)).toReal = (3 / 4 : ℝ) := by norm_num
  have htf : ¬ (true ≤ false) := by decide
  have hdom : IsFirstOrderDomFinite p q := by
    intro t
    cases t
    · simp only [Finset.sum_filter, Fintype.sum_bool, Bool.false_le, ↓reduceIte,
        p, q, twoPointPMF, PMF.ofFintype_apply, Bool.false_eq_true, h14, h34]
      norm_num
    · simp only [Finset.sum_filter, Fintype.sum_bool, le_refl, ↓reduceIte, htf,
        p, q, twoPointPMF, PMF.ofFintype_apply, h14, h34]
      norm_num
  have hndom : ¬ IsFirstOrderDomFinite q p := by
    intro h
    have htrue := h true
    simp only [Finset.sum_filter, Fintype.sum_bool, le_refl, ↓reduceIte, htf,
      p, q, twoPointPMF, PMF.ofFintype_apply, h14, h34] at htrue
    norm_num at htrue
  have hne : p ≠ q := fun h ↦ hndom (h ▸ hdom)
  obtain ⟨γ, hγ, hmono⟩ := ((strassen_monotone_coupling_finite p q).out 1 2).mpr hdom
  exact ⟨p, q, γ, hne, hdom, hndom, hγ, hmono⟩

end Witnesses

end ProbabilityTheory.CouplingToolkit

end
