/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Perron.Barrier

import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Dirichlet-Regular Domains and Harmonic Measure

This module defines Dirichlet regularity `PaperLib.InnerProductSpace.IsDirichletRegular` via Perron
barriers and constructs the Dirichlet harmonic measure
`PaperLib.InnerProductSpace.dirichletHarmonicMeasure` on a bounded Dirichlet-regular open subset
`Ω` of a nontrivial finite-dimensional real inner product space `E` by applying the
Riesz--Markov--Kakutani representation theorem to the unique continuous Dirichlet solution operator
on `C(frontier Ω, ℝ)` and pushing forward to `E`.

We prove that `dirichletHarmonicMeasure Ω a` is a Borel probability measure concentrated on
`frontier Ω` that reproduces continuous harmonic extensions on `closure Ω` and solves the continuous
Dirichlet problem with interior harmonicity in `a ∈ Ω`. Using inner and outer regularity together
with Urysohn cutoffs, we establish the open-frontier harmonic majorant inequality, weighted
subdomain monotonicity across shared regular frontier pieces, and uniform Harnack comparability of
harmonic measure across compact subsets of preconnected domains.

## Main definitions

* `PaperLib.InnerProductSpace.IsDirichletRegular`: every frontier point of `Ω` admits a Perron
  barrier.
* `PaperLib.InnerProductSpace.dirichletHarmonicMeasure`: the Dirichlet harmonic measure on `E`
  pushed forward from `frontier Ω`.

## Main results

* `PaperLib.InnerProductSpace.eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier`: uniqueness of
  continuous solutions to the Dirichlet problem on bounded open sets.
* `PaperLib.InnerProductSpace.exists_regular_measure_frontier_integral_eq`: Riesz--Markov--Kakutani
  representation of interior harmonic evaluation on `frontier Ω`.
* `PaperLib.InnerProductSpace.isProbabilityMeasure_dirichletHarmonicMeasure`,
  `PaperLib.InnerProductSpace.dirichletHarmonicMeasure_compl_frontier`,
  `PaperLib.InnerProductSpace.ae_mem_frontier_dirichletHarmonicMeasure`: probability normalization
  and frontier concentration.
* `PaperLib.InnerProductSpace.integral_dirichletHarmonicMeasure_eq_of_harmonicOnNhd`,
  `PaperLib.InnerProductSpace.exists_harmonicOnNhd_eq_integral_dirichletHarmonicMeasure`,
  `PaperLib.InnerProductSpace.harmonicOnNhd_integral_dirichletHarmonicMeasure`: reproduction of
  continuous harmonic functions, Dirichlet solvability, and interior harmonicity.
* `PaperLib.InnerProductSpace.dirichletHarmonicMeasure_real_le_of_harmonicOnNhd`: open-frontier
  harmonic majorant bound `(dirichletHarmonicMeasure Ω a).real (frontier Ω ∩ U) ≤ H a`.
* `PaperLib.InnerProductSpace.exists_harmonicOnNhd_between_compact_open`,
  `PaperLib.InnerProductSpace.setIntegral_dirichletHarmonicMeasure_mono_subdomain`,
  `PaperLib.InnerProductSpace.dirichletHarmonicMeasure_real_mono_subdomain`: Urysohn harmonic
  interpolation and subdomain monotonicity on shared frontier pieces.
* `PaperLib.InnerProductSpace.exists_harnack_dirichletHarmonicMeasure`,
  `PaperLib.InnerProductSpace.exists_harnack_dirichletHarmonicMeasure_real`: uniform Harnack
  comparability of harmonic measures across compact subsets of preconnected domains.

## References

* J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge University Press, 2005,
  DOI: `10.1017/cbo9780511546617`.
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995,
  DOI: `10.1017/cbo9780511623776`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal

namespace PaperLib.InnerProductSpace

private lemma continuousOn_extend_subtype {X : Type*} [TopologicalSpace X] {s : Set X}
    (f : C(s, ℝ)) :
    ContinuousOn (Function.extend (Subtype.val : s → X) f 0) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hres : s.domRestrict (Function.extend (Subtype.val : s → X) f 0) = f := by
    ext x
    exact Subtype.val_injective.extend_apply f 0 x
  rw [hres]
  exact f.continuous

section RegularityAndDefinition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A subset `Ω` of a finite-dimensional real inner product space is *Dirichlet-regular* if every
point of `frontier Ω` admits a Perron barrier relative to `Ω`. -/
def IsDirichletRegular (Ω : Set E) : Prop :=
  ∀ ξ ∈ frontier Ω, ∃ w, TauCeti.IsBarrier Ω ξ w

/-- Definitional unfolding of `PaperLib.InnerProductSpace.IsDirichletRegular`. -/
theorem isDirichletRegular_def (Ω : Set E) :
    IsDirichletRegular Ω = ∀ ξ ∈ frontier Ω, ∃ w, TauCeti.IsBarrier Ω ξ w := by
  rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsDirichletRegular` in terms of Perron barriers
at every frontier point. -/
theorem isDirichletRegular_iff {Ω : Set E} :
    IsDirichletRegular Ω ↔ ∀ ξ ∈ frontier Ω, ∃ w, TauCeti.IsBarrier Ω ξ w := by
  exact Iff.rfl

/-- The empty set has empty frontier and is vacuously Dirichlet-regular. -/
theorem isDirichletRegular_empty : IsDirichletRegular (∅ : Set E) := by
  simp [isDirichletRegular_iff]

/-- Uniqueness on `closure Ω` for functions harmonic on a bounded open set `Ω` in a nontrivial
finite-dimensional real inner product space and continuous on `closure Ω` that agree on
`frontier Ω`. -/
theorem eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u₁ u₂ : E → ℝ}
    (hu₁ : HarmonicOnNhd u₁ Ω) (hu₂ : HarmonicOnNhd u₂ Ω)
    (huc₁ : ContinuousOn u₁ (closure Ω)) (huc₂ : ContinuousOn u₂ (closure Ω))
    (hfr : EqOn u₁ u₂ (frontier Ω)) : EqOn u₁ u₂ (closure Ω) := by
  intro x hx
  exact le_antisymm
    (hu₁.subharmonicOn.le_of_le_frontier hΩ hb huc₁ hu₂ huc₂
      (fun y hy ↦ (show u₁ y = u₂ y from hfr hy).le) x hx)
    (hu₂.subharmonicOn.le_of_le_frontier hΩ hb huc₂ hu₁ huc₁
      (fun y hy ↦ (show u₁ y = u₂ y from hfr hy).ge) x hx)

private lemma exists_dirichlet_ext {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hreg : IsDirichletRegular Ω) (f : C(frontier Ω, ℝ)) :
    ∃ u : E → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧
      ∀ x : frontier Ω, u x = f x := by
  obtain ⟨u, hu, huc, huf⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb hreg
      (continuousOn_extend_subtype f)
  refine ⟨u, hu, huc, fun x ↦ ?_⟩
  rw [huf x.2]
  exact Subtype.val_injective.extend_apply f 0 x

/-- **Riesz--Markov--Kakutani representation on `frontier Ω`.** On a bounded Dirichlet-regular open
set `Ω` in a nontrivial finite-dimensional real inner product space `E`, interior evaluation at
`a ∈ Ω` is represented by integration against a regular Borel measure on `frontier Ω` for every
function harmonic on `Ω` and continuous on `closure Ω`. -/
theorem exists_regular_measure_frontier_integral_eq [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {a : E} (ha : a ∈ Ω) :
    ∃ μ₀ : Measure (frontier Ω), μ₀.Regular ∧
      ∀ u : E → ℝ, HarmonicOnNhd u Ω → ContinuousOn u (closure Ω) →
        ∫ x : frontier Ω, u x ∂μ₀ = u a := by
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hKfr
  have hacl : a ∈ closure Ω := subset_closure ha
  let sol : C(frontier Ω, ℝ) → E → ℝ := fun f ↦ (exists_dirichlet_ext hΩ hb hreg f).choose
  have hsol_spec (f : C(frontier Ω, ℝ)) :
      HarmonicOnNhd (sol f) Ω ∧ ContinuousOn (sol f) (closure Ω) ∧
        ∀ x : frontier Ω, sol f x = f x :=
    (exists_dirichlet_ext hΩ hb hreg f).choose_spec
  have hsol_eq (f : C(frontier Ω, ℝ)) {v : E → ℝ} (hv : HarmonicOnNhd v Ω)
      (hvc : ContinuousOn v (closure Ω)) (hvf : ∀ x : frontier Ω, v x = f x) :
      v a = sol f a := by
    obtain ⟨hu, huc, huf⟩ := hsol_spec f
    exact eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hΩ hb hv hu hvc huc
      (fun z hz ↦ (hvf ⟨z, hz⟩).trans (huf ⟨z, hz⟩).symm) hacl
  let L : C(frontier Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun f := sol f a
      map_add' f₁ f₂ := by
        obtain ⟨hu₁, huc₁, huf₁⟩ := hsol_spec f₁
        obtain ⟨hu₂, huc₂, huf₂⟩ := hsol_spec f₂
        exact (hsol_eq (f₁ + f₂) (hu₁.add hu₂) (huc₁.add huc₂) fun x ↦ by
          simp [huf₁ x, huf₂ x]).symm
      map_smul' c f := by
        obtain ⟨hu, huc, huf⟩ := hsol_spec f
        simpa using (hsol_eq (c • f) hu.const_smul (huc.const_smul c) fun x ↦ by
          simp [huf x]).symm }
  have hL_pos : ∀ f : C(frontier Ω, ℝ), 0 ≤ f → 0 ≤ L f := fun f hf ↦ by
    obtain ⟨hu, huc, huf⟩ := hsol_spec f
    exact (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier hΩ hb continuousOn_const
      hu huc (fun z hz ↦ by rw [huf ⟨z, hz⟩]; exact hf ⟨z, hz⟩) a hacl
  obtain ⟨μ₀, hμ₀_reg, hμ₀_int⟩ := LinearMap.exists_regular_integral_eq L hL_pos
  refine ⟨μ₀, hμ₀_reg, fun u hu huc ↦ ?_⟩
  let f : C(frontier Ω, ℝ) :=
    ⟨(frontier Ω).domRestrict u, continuousOn_iff_continuous_domRestrict.1
      (huc.mono frontier_subset_closure)⟩
  have hfun : (fun x : frontier Ω ↦ u x) = f := rfl
  rw [hfun, hμ₀_int f]
  exact (hsol_eq f hu huc fun x ↦ by rfl).symm

/-- The *Dirichlet harmonic measure* on `E` associated with a subset `Ω ⊆ E` and an evaluation point
`a ∈ E`: when `E` is nontrivial, `Ω` is a bounded Dirichlet-regular open set, and `a ∈ Ω`, this is
the pushforward to `E` of the regular Borel measure on `frontier Ω` representing interior harmonic
evaluation at `a`; outside that regime, it is the zero measure. -/
noncomputable def dirichletHarmonicMeasure (Ω : Set E) (a : E) : Measure E := by
  classical
  exact if h : Nontrivial E ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsDirichletRegular Ω ∧ a ∈ Ω then
    (have := h.1;
      exists_regular_measure_frontier_integral_eq h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose.map
      Subtype.val
  else 0

/-- On a bounded Dirichlet-regular open set `Ω` in a nontrivial finite-dimensional real inner
product space `E` and `a ∈ Ω`, `dirichletHarmonicMeasure Ω a` is the pushforward to `E` of the
regular Borel measure on `frontier Ω` representing interior harmonic evaluation at `a`. -/
theorem dirichletHarmonicMeasure_def [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {a : E} (ha : a ∈ Ω) :
    dirichletHarmonicMeasure Ω a =
      (exists_regular_measure_frontier_integral_eq hΩ hb hreg ha).choose.map Subtype.val := by
  classical
  have hcond : Nontrivial E ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsDirichletRegular Ω ∧ a ∈ Ω :=
    ⟨inferInstance, hΩ, hb, hreg, ha⟩
  exact dite_eq_left hcond

private lemma dirichletHarmonicMeasure_eq_zero_of_not {Ω : Set E} {a : E}
    (h : ¬ (Nontrivial E ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsDirichletRegular Ω ∧ a ∈ Ω)) :
    dirichletHarmonicMeasure Ω a = 0 := by
  classical
  exact dite_eq_right h

/-- Outside `Ω`, `dirichletHarmonicMeasure Ω a` vanishes identically. -/
@[simp]
theorem dirichletHarmonicMeasure_of_notMem {Ω : Set E} {a : E} (ha : a ∉ Ω) :
    dirichletHarmonicMeasure Ω a = 0 := by
  exact dirichletHarmonicMeasure_eq_zero_of_not fun h ↦ ha h.2.2.2.2

/-- `dirichletHarmonicMeasure Ω a` assigns zero mass to the complement of `frontier Ω`. -/
@[simp]
theorem dirichletHarmonicMeasure_compl_frontier (Ω : Set E) (a : E) :
    dirichletHarmonicMeasure Ω a (frontier Ω)ᶜ = 0 := by
  classical
  by_cases h : Nontrivial E ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsDirichletRegular Ω ∧ a ∈ Ω
  · have := h.1
    rw [dirichletHarmonicMeasure_def h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
      Measure.map_apply measurable_subtype_coe isClosed_frontier.measurableSet.compl]
    have hemp : (Subtype.val : frontier Ω → E) ⁻¹' (frontier Ω)ᶜ = ∅ := by
      ext ⟨x, hx⟩
      simp
    rw [hemp, measure_empty]
  · rw [dirichletHarmonicMeasure_eq_zero_of_not h]
    simp

/-- Almost every point with respect to `dirichletHarmonicMeasure Ω a` belongs to `frontier Ω`. -/
theorem ae_mem_frontier_dirichletHarmonicMeasure (Ω : Set E) (a : E) :
    ∀ᵐ z ∂dirichletHarmonicMeasure Ω a, z ∈ frontier Ω := by
  rw [ae_iff]
  exact dirichletHarmonicMeasure_compl_frontier Ω a

end RegularityAndDefinition

section NontrivialDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_frontier_measure_eq [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω) {a : E} (ha : a ∈ Ω) :
    ∃ μ₀ : Measure (frontier Ω), dirichletHarmonicMeasure Ω a = μ₀.map Subtype.val ∧
      IsProbabilityMeasure μ₀ ∧ μ₀.Regular ∧
      (∀ u : E → ℝ, HarmonicOnNhd u Ω → ContinuousOn u (closure Ω) →
        ∫ x : frontier Ω, u x ∂μ₀ = u a) ∧
      ∀ f : C(frontier Ω, ℝ), ∃ u : E → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧
        (∀ x : frontier Ω, u x = f x) ∧ ∫ x : frontier Ω, f x ∂μ₀ = u a := by
  let hex := exists_regular_measure_frontier_integral_eq hΩ hb hreg ha
  let μ₀ : Measure (frontier Ω) := hex.choose
  obtain ⟨hμ₀_reg, hμ₀_int⟩ := hex.choose_spec
  have hmap : dirichletHarmonicMeasure Ω a = μ₀.map Subtype.val :=
    dirichletHarmonicMeasure_def hΩ hb hreg ha
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hKfr
  have : μ₀.Regular := hμ₀_reg
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    have h1 := hμ₀_int (fun _ ↦ 1) (harmonicOnNhd_const 1) continuousOn_const
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
    exact (ENNReal.toReal_eq_one_iff (μ₀ univ)).1 h1
  refine ⟨μ₀, hmap, hprob, hμ₀_reg, hμ₀_int, fun f ↦ ?_⟩
  obtain ⟨u, hu, huc, huf⟩ := exists_dirichlet_ext hΩ hb hreg f
  refine ⟨u, hu, huc, huf, ?_⟩
  have hcongr : (fun x : frontier Ω ↦ f x) = fun x : frontier Ω ↦ u x := by
    ext x
    exact (huf x).symm
  rw [hcongr, hμ₀_int u hu huc]

/-- On a bounded Dirichlet-regular open set `Ω` in a nontrivial finite-dimensional real inner
product space `E`, `dirichletHarmonicMeasure Ω a` is a probability measure for every `a ∈ Ω`. -/
theorem isProbabilityMeasure_dirichletHarmonicMeasure [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {a : E} (ha : a ∈ Ω) : IsProbabilityMeasure (dirichletHarmonicMeasure Ω a) := by
  obtain ⟨μ₀, hmap, hprob, -⟩ := exists_frontier_measure_eq hΩ hb hreg ha
  exact ⟨by
    rw [hmap, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      hprob.measure_univ]⟩

/-- `dirichletHarmonicMeasure Ω a` is always a finite Borel measure on `E`. -/
instance instIsFiniteMeasureDirichletHarmonicMeasure (Ω : Set E) (a : E) :
    IsFiniteMeasure (dirichletHarmonicMeasure Ω a) := by
  classical
  by_cases h : Nontrivial E ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsDirichletRegular Ω ∧ a ∈ Ω
  · have := h.1
    have := isProbabilityMeasure_dirichletHarmonicMeasure h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    infer_instance
  · rw [dirichletHarmonicMeasure_eq_zero_of_not h]
    infer_instance

/-- **Harmonic reproduction.** Every function harmonic on a bounded Dirichlet-regular open set `Ω`
and continuous on `closure Ω` equals its integral against `dirichletHarmonicMeasure Ω a` at each
interior point `a ∈ Ω`. -/
theorem integral_dirichletHarmonicMeasure_eq_of_harmonicOnNhd [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {u : E → ℝ} (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    {a : E} (ha : a ∈ Ω) :
    ∫ z, u z ∂dirichletHarmonicMeasure Ω a = u a := by
  obtain ⟨μ₀, hmap, -, -, hμ₀_int, -⟩ := exists_frontier_measure_eq hΩ hb hreg ha
  have hemb : MeasurableEmbedding (Subtype.val : frontier Ω → E) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  rw [hmap, hemb.integral_map]
  exact hμ₀_int u hu huc

/-- **Integral representation of the Dirichlet solution.** For continuous boundary data `g` on
`frontier Ω` of a bounded Dirichlet-regular open set `Ω`, there exists a function `u` harmonic on
`Ω`, continuous on `closure Ω`, agreeing with `g` on `frontier Ω`, and represented at every `a ∈ Ω`
by `∫ z, g z ∂dirichletHarmonicMeasure Ω a`. -/
theorem exists_harmonicOnNhd_eq_integral_dirichletHarmonicMeasure [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {g : E → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : E → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) ∧
      ∀ a ∈ Ω, u a = ∫ z, g z ∂dirichletHarmonicMeasure Ω a := by
  obtain ⟨u, hu, huc, hug⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb hreg hg
  refine ⟨u, hu, huc, hug, fun a ha ↦ ?_⟩
  have hae : u =ᵐ[dirichletHarmonicMeasure Ω a] g :=
    (ae_mem_frontier_dirichletHarmonicMeasure Ω a).mono fun z hz ↦ hug hz
  rw [← integral_congr_ae hae, integral_dirichletHarmonicMeasure_eq_of_harmonicOnNhd hΩ hb hreg hu
    huc ha]

/-- **Interior harmonicity of harmonic-measure integrals.** For any `g : E → ℝ` continuous on
`frontier Ω`, the map `a ↦ ∫ z, g z ∂dirichletHarmonicMeasure Ω a` is harmonic on `Ω`. -/
theorem harmonicOnNhd_integral_dirichletHarmonicMeasure [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {g : E → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    HarmonicOnNhd (fun a ↦ ∫ z, g z ∂dirichletHarmonicMeasure Ω a) Ω := by
  obtain ⟨u, hu, -, -, hueq⟩ :=
    exists_harmonicOnNhd_eq_integral_dirichletHarmonicMeasure hΩ hb hreg hg
  intro a ha
  refine (harmonicAt_congr_nhds ?_).2 (hu a ha)
  filter_upwards [hΩ.mem_nhds ha] with x hx
  exact (hueq x hx).symm

private lemma integrable_dirichletHarmonicMeasure_of_continuousOn {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {g : E → ℝ} (hg : ContinuousOn g (frontier Ω)) (a : E) :
    Integrable g (dirichletHarmonicMeasure Ω a) := by
  classical
  by_cases h : Nontrivial E ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsDirichletRegular Ω ∧ a ∈ Ω
  · have := h.1
    obtain ⟨μ₀, hmap, hprob, -⟩ := exists_frontier_measure_eq h.2.1 hb h.2.2.2.1 h.2.2.2.2
    have hKfr : IsCompact (frontier Ω) :=
      hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hKfr
    have hemb : MeasurableEmbedding (Subtype.val : frontier Ω → E) :=
      MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
    rw [hmap, hemb.integrable_map_iff]
    exact (continuousOn_iff_continuous_domRestrict.1 hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [dirichletHarmonicMeasure_eq_zero_of_not h]
    exact integrable_zero_measure

/-- **Open-frontier harmonic majorant inequality.** If `U ⊆ E` is open and `H : E → ℝ` is harmonic
on `Ω`, continuous on `closure Ω`, nonnegative on `frontier Ω`, and at least `1` on
`frontier Ω ∩ U`, then `(dirichletHarmonicMeasure Ω a).real (frontier Ω ∩ U) ≤ H a` for every
`a ∈ Ω`. -/
theorem dirichletHarmonicMeasure_real_le_of_harmonicOnNhd [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : HarmonicOnNhd H Ω)
    (hHc : ContinuousOn H (closure Ω)) (hH0 : ∀ z ∈ frontier Ω, 0 ≤ H z)
    (hH1 : ∀ z ∈ frontier Ω ∩ U, 1 ≤ H z) {a : E} (ha : a ∈ Ω) :
    (dirichletHarmonicMeasure Ω a).real (frontier Ω ∩ U) ≤ H a := by
  have hacl : a ∈ closure Ω := subset_closure ha
  have hHa0 : 0 ≤ H a :=
    (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier hΩ hb continuousOn_const hH hHc
      hH0 a hacl
  obtain ⟨μ₀, hmap, hprob, hμ₀_reg, -, hμ₀_cont⟩ := exists_frontier_measure_eq hΩ hb hreg ha
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hKfr
  have : μ₀.Regular := hμ₀_reg
  let V : Set (frontier Ω) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hmeas_eq : (dirichletHarmonicMeasure Ω a) (frontier Ω ∩ U) = μ₀ V := by
    rw [hmap, Measure.map_apply measurable_subtype_coe
      (isClosed_frontier.measurableSet.inter hU.measurableSet)]
    congr 1
    ext ⟨z, hz⟩
    simp [V]
  suffices hle : μ₀ V ≤ ENNReal.ofReal (H a) by
    rw [measureReal_def, hmeas_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hHa0)
  rw [hV.measure_eq_iSup_isCompact μ₀]
  refine iSup₂_le fun F hFV ↦ iSup_le fun hF ↦ ?_
  obtain ⟨χ, hχ0, hχ1, hχIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hV.isClosed_compl hF.isClosed
      (disjoint_compl_left_iff_subset.2 hFV)
  obtain ⟨u, hu, huc, huf, huint⟩ := hμ₀_cont χ
  have huH : u a ≤ H a :=
    hu.subharmonicOn.le_of_le_frontier hΩ hb huc hH hHc (fun z hz ↦ by
      rw [huf ⟨z, hz⟩]
      by_cases hzU : z ∈ U
      · exact (hχIcc ⟨z, hz⟩).2.trans (hH1 z ⟨hz, hzU⟩)
      · have hzVc : (⟨z, hz⟩ : frontier Ω) ∈ Vᶜ := hzU
        rw [hχ0 hzVc]
        exact hH0 z hz) a hacl
  have hF_real : μ₀.real F ≤ H a := by
    rw [← setIntegral_one_eq_measureReal, ← integral_indicator hF.isClosed.measurableSet]
    refine (integral_mono ?_ ?_ fun x ↦ ?_).trans (huint.trans_le huH)
    · exact (integrable_const (1 : ℝ)).indicator hF.isClosed.measurableSet
    · exact χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · by_cases hx : x ∈ F
      · simp [hx, hχ1 hx]
      · simp [hx, (hχIcc x).1]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ F)]
  exact ENNReal.ofReal_le_ofReal hF_real

/-- **Urysohn harmonic interpolation between closed frontier pieces and open sets.** Given a closed
subset `K ⊆ frontier Ω`, an open neighborhood `U ⊇ K`, and a continuous nonnegative weight
`Φ : E → ℝ`, there exists `H` harmonic on `Ω` and continuous on `closure Ω` such that `0 ≤ H` on
`closure Ω`, `H = Φ` on `K`, and `H a ≤ ∫ z in frontier Ω ∩ U, Φ z ∂dirichletHarmonicMeasure Ω a`
for every `a ∈ Ω`. -/
theorem exists_harmonicOnNhd_between_compact_open [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    {K U : Set E} (hKfr : K ⊆ frontier Ω) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {Φ : E → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ z, 0 ≤ Φ z) :
    ∃ H : E → ℝ, HarmonicOnNhd H Ω ∧ ContinuousOn H (closure Ω) ∧
      (∀ z ∈ closure Ω, 0 ≤ H z) ∧ (∀ z ∈ K, H z = Φ z) ∧
      ∀ a ∈ Ω, H a ≤ ∫ z in frontier Ω ∩ U, Φ z ∂dirichletHarmonicMeasure Ω a := by
  obtain ⟨χ, hχ0, hχ1, hχIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
      (disjoint_compl_left_iff_subset.2 hKU)
  let g : E → ℝ := fun z ↦ χ z * Φ z
  have hgc : Continuous g := χ.continuous.mul hΦc
  obtain ⟨H, hH, hHc, hHg, hHint⟩ :=
    exists_harmonicOnNhd_eq_integral_dirichletHarmonicMeasure hΩ hb hreg hgc.continuousOn
  have hH0 : ∀ z ∈ closure Ω, 0 ≤ H z := fun z hz ↦
    (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier hΩ hb continuousOn_const hH hHc
      (fun y hy ↦ by rw [hHg hy]; exact mul_nonneg (hχIcc y).1 (hΦ0 y)) z hz
  have hHK : ∀ z ∈ K, H z = Φ z := fun z hz ↦ by
    rw [hHg (hKfr hz), show g z = χ z * Φ z from rfl, hχ1 hz, Pi.one_apply, one_mul]
  refine ⟨H, hH, hHc, hH0, hHK, fun a ha ↦ ?_⟩
  have hmeas : MeasurableSet (frontier Ω ∩ U) :=
    isClosed_frontier.measurableSet.inter hU.measurableSet
  rw [hHint a ha, ← integral_indicator hmeas]
  refine integral_mono_ae
    (integrable_dirichletHarmonicMeasure_of_continuousOn hb hgc.continuousOn a)
    ((integrable_dirichletHarmonicMeasure_of_continuousOn hb hΦc.continuousOn a).indicator hmeas) ?_
  filter_upwards [ae_mem_frontier_dirichletHarmonicMeasure Ω a] with z hz
  by_cases hzU : z ∈ U
  · have hz' : z ∈ frontier Ω ∩ U := ⟨hz, hzU⟩
    simp only [indicator_of_mem hz', g]
    exact mul_le_of_le_one_left (hΦ0 z) (hχIcc z).2
  · have hz' : z ∉ frontier Ω ∩ U := fun h ↦ hzU h.2
    have hzUc : z ∈ Uᶜ := hzU
    simp [indicator_of_notMem hz', g, hχ0 hzUc]

/-- **Weighted subdomain monotonicity of harmonic measure.** Let `Ω₁ ⊆ Ω₂` be bounded
Dirichlet-regular open sets, `a ∈ Ω₁`, `K ⊆ frontier Ω₁ ∩ frontier Ω₂` be closed, `U ⊇ K` be open,
and `Φ : E → ℝ` be continuous and nonnegative. Then
`∫ z in K, Φ z ∂dirichletHarmonicMeasure Ω₁ a ≤
∫ z in frontier Ω₂ ∩ U, Φ z ∂dirichletHarmonicMeasure Ω₂ a`. -/
theorem setIntegral_dirichletHarmonicMeasure_mono_subdomain [Nontrivial E] {Ω₁ Ω₂ : Set E}
    (hsub : Ω₁ ⊆ Ω₂) (hΩ₁ : IsOpen Ω₁) (hb₁ : Bornology.IsBounded Ω₁)
    (hreg₁ : IsDirichletRegular Ω₁) (hΩ₂ : IsOpen Ω₂) (hb₂ : Bornology.IsBounded Ω₂)
    (hreg₂ : IsDirichletRegular Ω₂) {a : E} (ha : a ∈ Ω₁) {K U : Set E}
    (hKfr : K ⊆ frontier Ω₁ ∩ frontier Ω₂) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {Φ : E → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ z, 0 ≤ Φ z) :
    ∫ z in K, Φ z ∂dirichletHarmonicMeasure Ω₁ a ≤
      ∫ z in frontier Ω₂ ∩ U, Φ z ∂dirichletHarmonicMeasure Ω₂ a := by
  obtain ⟨H, hH, hHc, hH0, hHK, hHle⟩ :=
    exists_harmonicOnNhd_between_compact_open hΩ₂ hb₂ hreg₂
      (hKfr.trans inter_subset_right) hK hU hKU hΦc hΦ0
  have hcl : closure Ω₁ ⊆ closure Ω₂ := closure_mono hsub
  have hHa : ∫ z, H z ∂dirichletHarmonicMeasure Ω₁ a = H a :=
    integral_dirichletHarmonicMeasure_eq_of_harmonicOnNhd hΩ₁ hb₁ hreg₁ (hH.mono hsub)
      (hHc.mono hcl) ha
  refine (le_of_le_of_eq ?_ hHa).trans (hHle a (hsub ha))
  rw [← integral_indicator hK.measurableSet]
  refine integral_mono_ae
    ((integrable_dirichletHarmonicMeasure_of_continuousOn hb₁ hΦc.continuousOn a).indicator
      hK.measurableSet)
    (integrable_dirichletHarmonicMeasure_of_continuousOn hb₁
      (hHc.mono (frontier_subset_closure.trans hcl)) a) ?_
  filter_upwards [ae_mem_frontier_dirichletHarmonicMeasure Ω₁ a] with z hz
  by_cases hzK : z ∈ K
  · simp [indicator_of_mem hzK, hHK z hzK]
  · simp [indicator_of_notMem hzK, hH0 z (hcl (frontier_subset_closure hz))]

/-- **Subdomain monotonicity on open neighborhoods of shared closed frontier pieces.** For bounded
Dirichlet-regular open sets `Ω₁ ⊆ Ω₂`, `a ∈ Ω₁`, closed `K ⊆ frontier Ω₁ ∩ frontier Ω₂`, and open
`U ⊇ K`, `(dirichletHarmonicMeasure Ω₁ a).real K ≤
(dirichletHarmonicMeasure Ω₂ a).real (frontier Ω₂ ∩ U)`. -/
theorem dirichletHarmonicMeasure_real_mono_subdomain_open [Nontrivial E] {Ω₁ Ω₂ : Set E}
    (hsub : Ω₁ ⊆ Ω₂) (hΩ₁ : IsOpen Ω₁) (hb₁ : Bornology.IsBounded Ω₁)
    (hreg₁ : IsDirichletRegular Ω₁) (hΩ₂ : IsOpen Ω₂) (hb₂ : Bornology.IsBounded Ω₂)
    (hreg₂ : IsDirichletRegular Ω₂) {a : E} (ha : a ∈ Ω₁) {K U : Set E}
    (hKfr : K ⊆ frontier Ω₁ ∩ frontier Ω₂) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    (dirichletHarmonicMeasure Ω₁ a).real K ≤
      (dirichletHarmonicMeasure Ω₂ a).real (frontier Ω₂ ∩ U) := by
  have h := setIntegral_dirichletHarmonicMeasure_mono_subdomain hsub hΩ₁ hb₁ hreg₁ hΩ₂ hb₂ hreg₂
    ha hKfr hK hU hKU (continuous_const (y := (1 : ℝ))) (fun _ ↦ zero_le_one)
  simpa only [setIntegral_one_eq_measureReal] using h

/-- **Exact subdomain monotonicity on shared closed frontier pieces.** For bounded Dirichlet-regular
open sets `Ω₁ ⊆ Ω₂`, `a ∈ Ω₁`, and closed `K ⊆ frontier Ω₁ ∩ frontier Ω₂`,
`(dirichletHarmonicMeasure Ω₁ a).real K ≤ (dirichletHarmonicMeasure Ω₂ a).real K`. -/
theorem dirichletHarmonicMeasure_real_mono_subdomain [Nontrivial E] {Ω₁ Ω₂ : Set E}
    (hsub : Ω₁ ⊆ Ω₂) (hΩ₁ : IsOpen Ω₁) (hb₁ : Bornology.IsBounded Ω₁)
    (hreg₁ : IsDirichletRegular Ω₁) (hΩ₂ : IsOpen Ω₂) (hb₂ : Bornology.IsBounded Ω₂)
    (hreg₂ : IsDirichletRegular Ω₂) {a : E} (ha : a ∈ Ω₁) {K : Set E}
    (hKfr : K ⊆ frontier Ω₁ ∩ frontier Ω₂) (hK : IsClosed K) :
    (dirichletHarmonicMeasure Ω₁ a).real K ≤ (dirichletHarmonicMeasure Ω₂ a).real K := by
  obtain ⟨μ₂, hmap₂, hprob₂, hreg_μ₂, -⟩ :=
    exists_frontier_measure_eq hΩ₂ hb₂ hreg₂ (hsub ha)
  have hKfr₂ : IsCompact (frontier Ω₂) :=
    hb₂.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω₂) := isCompact_iff_compactSpace.1 hKfr₂
  have : μ₂.Regular := hreg_μ₂
  let S : Set (frontier Ω₂) := Subtype.val ⁻¹' K
  have hmeasK : (dirichletHarmonicMeasure Ω₂ a) K = μ₂ S := by
    rw [hmap₂, Measure.map_apply measurable_subtype_coe hK.measurableSet]
  suffices hle : (dirichletHarmonicMeasure Ω₁ a) K ≤ μ₂ S by
    rw [measureReal_def, measureReal_def, hmeasK]
    exact ENNReal.toReal_mono (measure_ne_top μ₂ S) hle
  rw [S.measure_eq_iInf_isOpen μ₂]
  refine le_iInf₂ fun V hSV ↦ le_iInf fun hVo ↦ ?_
  obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.1 hVo
  have hKU : K ⊆ U := fun z hz ↦ hSV (a := ⟨z, (hKfr hz).2⟩) hz
  have hreal := dirichletHarmonicMeasure_real_mono_subdomain_open hsub hΩ₁ hb₁ hreg₁ hΩ₂ hb₂
    hreg₂ ha hKfr hK hUo hKU
  have hmeasU : (dirichletHarmonicMeasure Ω₂ a) (frontier Ω₂ ∩ U) =
      μ₂ (Subtype.val ⁻¹' U) := by
    rw [hmap₂, Measure.map_apply measurable_subtype_coe
      (isClosed_frontier.measurableSet.inter hUo.measurableSet)]
    congr 1
    ext ⟨z, hz⟩
    simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top (dirichletHarmonicMeasure Ω₁ a) K),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ (Subtype.val ⁻¹' U))]
  rw [measureReal_def, measureReal_def, hmeasU] at hreal
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Uniform Harnack comparability for harmonic measure.** Let `Ω` be a bounded preconnected
Dirichlet-regular open set in a nontrivial finite-dimensional real inner product space `E`, let
`K ⊆ Ω` be compact, and fix `a₀ ∈ Ω`. There exists `C ≥ 0` such that for every `a ∈ K` and every
measurable set `B ⊆ E`,
`dirichletHarmonicMeasure Ω a B ≤ ENNReal.ofReal C * dirichletHarmonicMeasure Ω a₀ B`. -/
theorem exists_harnack_dirichletHarmonicMeasure [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    (hconn : IsPreconnected Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a₀ : E} (ha₀ : a₀ ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ B : Set E, MeasurableSet B →
      dirichletHarmonicMeasure Ω a B ≤ ENNReal.ofReal C * dirichletHarmonicMeasure Ω a₀ B := by
  have hK' : IsCompact (K ∪ {a₀}) := hK.union isCompact_singleton
  have hK'Ω : K ∪ {a₀} ⊆ Ω := union_subset hKΩ (singleton_subset_iff.2 ha₀)
  obtain ⟨C, hC, hHarn⟩ := hK'.harnack_inequality hΩ hconn hK'Ω
  refine ⟨C, hC, fun a haK B hB ↦ ?_⟩
  have ha : a ∈ Ω := hKΩ haK
  obtain ⟨μ_a, hmap_a, hprob_a, hreg_a, -, hcont_a⟩ :=
    exists_frontier_measure_eq hΩ hb hreg ha
  obtain ⟨μ₀, hmap₀, hprob₀, hreg₀, hμ₀_int, -⟩ :=
    exists_frontier_measure_eq hΩ hb hreg ha₀
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hKfr
  have : μ_a.Regular := hreg_a
  have : μ₀.Regular := hreg₀
  -- Step 1: Harnack comparison on nonnegative continuous functions on `frontier Ω`.
  have hcont_le (f : C(frontier Ω, ℝ)) (hf0 : ∀ x, 0 ≤ f x) :
      ∫ x, f x ∂μ_a ≤ C * ∫ x, f x ∂μ₀ := by
    obtain ⟨u, hu, huc, huf, huint_a⟩ := hcont_a f
    have hu0 : ∀ z ∈ closure Ω, 0 ≤ u z := fun z hz ↦
      (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier hΩ hb continuousOn_const
        hu huc (fun y hy ↦ by rw [huf ⟨y, hy⟩]; exact hf0 ⟨y, hy⟩) z hz
    have huint₀ : ∫ x, f x ∂μ₀ = u a₀ := by
      have hcongr : (fun x : frontier Ω ↦ f x) = fun x : frontier Ω ↦ u x := by
        ext x
        exact (huf x).symm
      rw [hcongr, hμ₀_int u hu huc]
    rw [huint_a, huint₀]
    exact hHarn u hu (fun z hz ↦ hu0 z (subset_closure hz))
      a (mem_union_left _ haK) a₀ (mem_union_right _ (mem_singleton a₀))
  -- Step 2: Harnack comparison on open subsets of `frontier Ω` via inner regularity + Urysohn.
  have hopen_le (V : Set (frontier Ω)) (hV : IsOpen V) :
      μ_a V ≤ ENNReal.ofReal C * μ₀ V := by
    rw [hV.measure_eq_iSup_isCompact μ_a]
    refine iSup₂_le fun F hFV ↦ iSup_le fun hF ↦ ?_
    obtain ⟨f, hf0, hf1, hfIcc⟩ :=
      exists_continuous_zero_one_of_isClosed hV.isClosed_compl hF.isClosed
        (disjoint_compl_left_iff_subset.2 hFV)
    have hf_int (ν : Measure (frontier Ω)) [IsFiniteMeasure ν] : Integrable f ν :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_le : μ_a.real F ≤ ∫ x, f x ∂μ_a := by
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hF.isClosed.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hF.isClosed.measurableSet)
        (hf_int μ_a) fun x ↦ ?_
      by_cases hx : x ∈ F
      · simp [hx, hf1 hx]
      · simp [hx, (hfIcc x).1]
    have hV_ge : ∫ x, f x ∂μ₀ ≤ μ₀.real V := by
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hV.measurableSet]
      refine integral_mono (hf_int μ₀)
        ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ V
      · simp [hx, (hfIcc x).2]
      · have hxVc : x ∈ Vᶜ := hx
        simp [hx, hf0 hxVc]
    have hreal : μ_a.real F ≤ C * μ₀.real V :=
      hF_le.trans ((hcont_le f fun x ↦ (hfIcc x).1).trans (mul_le_mul_of_nonneg_left hV_ge hC))
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_a F),
      ← ENNReal.ofReal_toReal (measure_ne_top μ₀ V), ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Step 3: Outer regularity on `S = Subtype.val ⁻¹' B`.
  let S : Set (frontier Ω) := Subtype.val ⁻¹' B
  rw [hmap_a, hmap₀, Measure.map_apply measurable_subtype_coe hB,
    Measure.map_apply measurable_subtype_coe hB]
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have huniv := hopen_le univ isOpen_univ
    simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at huniv ⊢
    exact measure_mono_null (subset_univ S) huniv
  · set c : ℝ≥0∞ := ENNReal.ofReal C
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hCpos).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm c, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
      S.measure_eq_iInf_isOpen μ₀]
    refine le_iInf₂ fun V hSV ↦ le_iInf fun hVo ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm _ c]
    exact (measure_mono hSV).trans (hopen_le V hVo)

/-- **Real-valued Harnack comparability for harmonic measure.** On a bounded preconnected
Dirichlet-regular open set `Ω` in a nontrivial finite-dimensional real inner product space `E`,
for every compact `K ⊆ Ω` and `a₀ ∈ Ω` there exists `C ≥ 0` such that
`(dirichletHarmonicMeasure Ω a).real B ≤ C * (dirichletHarmonicMeasure Ω a₀).real B` for all
`a ∈ K` and measurable `B ⊆ E`. -/
theorem exists_harnack_dirichletHarmonicMeasure_real [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hreg : IsDirichletRegular Ω)
    (hconn : IsPreconnected Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a₀ : E} (ha₀ : a₀ ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ B : Set E, MeasurableSet B →
      (dirichletHarmonicMeasure Ω a).real B ≤ C * (dirichletHarmonicMeasure Ω a₀).real B := by
  obtain ⟨C, hC, hle⟩ := exists_harnack_dirichletHarmonicMeasure hΩ hb hreg hconn hK hKΩ ha₀
  refine ⟨C, hC, fun a haK B hB ↦ ?_⟩
  have hfin : ENNReal.ofReal C * dirichletHarmonicMeasure Ω a₀ B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)
  have htoReal := ENNReal.toReal_mono hfin (hle a haK B hB)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← measureReal_def, ← measureReal_def]
    at htoReal

end NontrivialDomain

end PaperLib.InnerProductSpace
