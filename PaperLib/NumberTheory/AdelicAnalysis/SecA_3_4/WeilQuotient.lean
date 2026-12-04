module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Polish

/-!
# Weil's Quotient Haar Measure Construction and Uniqueness

This module establishes Weil's quotient Haar measure construction and uniqueness for locally
compact Hausdorff second-countable commutative topological groups in the two settings needed in
adelic harmonic analysis:

1. **Split short exact sequences**: given a continuous homomorphism `φ : G →* Q` with a continuous
   homomorphic section `s : Q →* G` (`Function.RightInverse s φ`), `H := φ.ker`, and Haar measures
   `μG` on `G` and `μQ` on `Q`, there is a unique Haar measure `μH = splitKernelHaarMeasure` on
   `H` such that the splitting `G ≃ₜ* H × Q` carries `μG` to `μH.prod μQ`. We prove Weil's
   disintegration formula, uniqueness, and independence of the choice of continuous section `s`.
   We also construct the canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`.
2. **Quotients by discrete subgroups**: given a discrete subgroup `Γ : Subgroup G` (or additive
   subgroup `Λ : AddSubgroup A`) and a Haar measure `μG`, there is a unique Haar measure on the
   quotient `G ⧸ Γ` (resp. `A ⧸ Λ`) satisfying Weil's summation-integration formula with counting
   measure on the discrete fiber. We connect it to `IsFundamentalDomain` and
   `QuotientMeasureEqMeasurePreimage`, and prove commutation between splitting a short exact
   sequence and taking a discrete quotient inside the kernel.

## Main declarations

- **Split short exact sequences**:
  `splitKernelEquiv`, `splitKernelHaarMeasure`, `isHaarMeasure_splitKernelHaarMeasure`,
  `map_splitKernelEquiv_eq_prod`, `measurePreserving_splitKernelEquiv`,
  `lintegral_eq_lintegral_splitKernelHaarMeasure`, `splitKernelHaarMeasure_unique`,
  `splitKernelHaarMeasure_eq_of_section`.
- **Canonical Haar measure on `ℝ≥0ˣ`**:
  `expToNNRealUnits`, `nnrealUnitsMulHaar`, `isHaarMeasure_nnrealUnitsMulHaar`,
  `nnrealUnitsMulHaar_Icc`, `lintegral_nnrealUnitsMulHaar`.
- **Multiplicative discrete quotients**:
  `quotientSum`, `discreteQuotientHaarMeasure`, `isHaarMeasure_discreteQuotientHaarMeasure`,
  `lintegral_eq_lintegral_discreteQuotientHaarMeasure`, `discreteQuotientHaarMeasure_unique`,
  `quotientMeasureEqMeasurePreimage_discreteQuotientHaarMeasure`,
  `discreteQuotientHaarMeasure_univ_eq_of_isFundamentalDomain`.
- **Additive discrete quotients**:
  `addQuotientSum`, `addDiscreteQuotientHaarMeasure`,
  `isAddHaarMeasure_addDiscreteQuotientHaarMeasure`,
  `lintegral_eq_lintegral_addDiscreteQuotientHaarMeasure`,
  `addDiscreteQuotientHaarMeasure_unique`,
  `addQuotientMeasureEqMeasurePreimage_addDiscreteQuotientHaarMeasure`,
  `addDiscreteQuotientHaarMeasure_univ_eq_of_isAddFundamentalDomain`.
- **Commutation of split kernel and discrete quotient**:
  `splitQuotientEquiv`, `map_splitQuotientEquiv_discreteQuotientHaarMeasure`,
  `discreteQuotientHaarMeasure_splitKernelHaarMeasure_eq`.

## Source correspondence

- Weil's quotient measure theorem (Theorem D.1.2.1) for split short exact sequences and quotients
  by discrete subgroups in adelic analysis (Section A.3.4).
-/

public section

open Filter Set TopologicalSpace Function MeasureTheory Measure
open scoped ENNReal NNReal Pointwise Topology

namespace AdelicAnalysis

/-! ### Auxiliary topological and Borel helpers -/

/-- A locally compact Hausdorff second-countable topological group is Polish. -/
@[to_additive add_polishSpace_of_lca /-- A locally compact Hausdorff second-countable additive
topological group is Polish. -/]
theorem polishSpace_of_lca {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    PolishSpace G := by
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have : IsLeftUniformGroup G := ⟨rfl⟩
  have : CompleteSpace G := IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have : (uniformity G).IsCountablyGenerated := by
    rw [uniformity_eq_comap_inv_mul_nhds_one G]
    infer_instance
  have : TopologicalSpace.IsCompletelyMetrizableSpace G :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact ⟨⟩

/-- A discrete subgroup of a second-countable topological group is countable. -/
@[to_additive add_countable_of_discreteTopology /-- A discrete additive subgroup of a
second-countable additive topological group is countable. -/]
private theorem countable_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] : Countable Γ :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- The kernel `φ.ker` of a continuous homomorphism into a T1 space is closed. -/
theorem isClosed_ker_of_continuous {G Q : Type*} [Group G] [Group Q]
    [TopologicalSpace G] [TopologicalSpace Q] [T1Space Q] (φ : G →* Q) (hφ : Continuous φ) :
    IsClosed (φ.ker : Set G) := by
  change IsClosed (φ ⁻¹' {1})
  exact isClosed_singleton.preimage hφ

/-- A subgroup of a second-countable topological space is second-countable. -/
private theorem secondCountableTopology_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H : Subgroup G) : SecondCountableTopology H :=
  Subtype.secondCountableTopology (H : Set G)

/-- Pushing forward a discrete subgroup `Γ ≤ φ.ker` along `φ.ker.subtype` yields a discrete
subgroup of `G`. -/
theorem discreteTopology_map_subtype {G Q : Type*} [Group G] [Group Q]
    [TopologicalSpace G] (φ : G →* Q) (Γ : Subgroup φ.ker) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.map φ.ker.subtype) := by
  have hmem_ker : ∀ g : Γ.map φ.ker.subtype, g.1 ∈ φ.ker := fun g ↦ by
    obtain ⟨h, _, hh⟩ := g.2
    exact hh ▸ h.2
  have hmem_Γ : ∀ g : Γ.map φ.ker.subtype, (⟨g.1, hmem_ker g⟩ : φ.ker) ∈ Γ := fun g ↦ by
    obtain ⟨h, hΓ, hh⟩ := g.2
    have heq : (⟨g.1, hmem_ker g⟩ : φ.ker) = h := Subtype.ext hh.symm
    rw [heq]
    exact hΓ
  let e : Γ ≃ₜ Γ.map φ.ker.subtype :=
    { toFun := fun γ ↦ ⟨γ.1.1, ⟨γ.1, γ.2, rfl⟩⟩
      invFun := fun g ↦ ⟨⟨g.1, hmem_ker g⟩, hmem_Γ g⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.symm.isEmbedding.discreteTopology

/-! ### Section 1: Split Short Exact Sequences of LCA Groups -/

section SplitExactEquiv

variable {G Q : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup Q] [TopologicalSpace Q]

/-- Given a continuous homomorphism `φ : G →* Q` with continuous homomorphic section `s : Q →* G`
(`Function.RightInverse s φ`), the topological group isomorphism `G ≃ₜ* φ.ker × Q` sending
`g ↦ (⟨g * (s (φ g))⁻¹, _⟩, φ g)` with inverse `(h, q) ↦ h.1 * s q`. -/
def splitKernelEquiv (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G) (hs_cont : Continuous s)
    (hs : Function.RightInverse s φ) : G ≃ₜ* φ.ker × Q :=
  ContinuousMulEquiv.kerProdOfRightInverse
    (⟨φ, hφ⟩ : G →ₜ* Q) (⟨s, hs_cont⟩ : Q →ₜ* G) hs (fun _ ↦ Iff.rfl)

@[simp]
theorem coe_splitKernelEquiv_fst (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G)
    (hs_cont : Continuous s) (hs : Function.RightInverse s φ) (g : G) :
    ((splitKernelEquiv φ hφ s hs_cont hs g).1 : G) = g * (s (φ g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst
    (⟨φ, hφ⟩ : G →ₜ* Q) (⟨s, hs_cont⟩ : Q →ₜ* G) hs (fun _ ↦ Iff.rfl) g

@[simp]
theorem splitKernelEquiv_snd (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G)
    (hs_cont : Continuous s) (hs : Function.RightInverse s φ) (g : G) :
    (splitKernelEquiv φ hφ s hs_cont hs g).2 = φ g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd
    (⟨φ, hφ⟩ : G →ₜ* Q) (⟨s, hs_cont⟩ : Q →ₜ* G) hs (fun _ ↦ Iff.rfl) g

@[simp]
theorem splitKernelEquiv_symm_apply (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G)
    (hs_cont : Continuous s) (hs : Function.RightInverse s φ) (p : φ.ker × Q) :
    (splitKernelEquiv φ hφ s hs_cont hs).symm p = p.1.1 * s p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply
    (⟨φ, hφ⟩ : G →ₜ* Q) (⟨s, hs_cont⟩ : Q →ₜ* G) hs (fun _ ↦ Iff.rfl) p

end SplitExactEquiv

section SplitExactHaar

variable {G Q : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- The canonical Haar measure on `φ.ker` determined by Haar measures `μG` on `G` and `μQ` on `Q`
for a split short exact sequence `1 → φ.ker → G → Q → 1`: it is the unique Haar measure `μH` on
`φ.ker` such that `μG.map (splitKernelEquiv φ hφ s hs_cont hs) = μH.prod μQ`. -/
noncomputable def splitKernelHaarMeasure (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] : Measure φ.ker :=
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  let e := splitKernelEquiv φ hφ s hs_cont hs
  have : IsHaarMeasure (μG.map e) := e.isHaarMeasure_map μG
  have : IsHaarMeasure ((Measure.haar : Measure φ.ker).prod μQ) :=
    Measure.prod.instIsHaarMeasure _ _
  (haarScalarFactor (μG.map e) ((Measure.haar : Measure φ.ker).prod μQ)) •
    (Measure.haar : Measure φ.ker)

/-- `splitKernelHaarMeasure` is a Haar measure on `φ.ker`. -/
theorem isHaarMeasure_splitKernelHaarMeasure (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] :
    IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  let e := splitKernelEquiv φ hφ s hs_cont hs
  have : IsHaarMeasure (μG.map e) := e.isHaarMeasure_map μG
  have : IsHaarMeasure ((Measure.haar : Measure φ.ker).prod μQ) :=
    Measure.prod.instIsHaarMeasure _ _
  have hc : haarScalarFactor (μG.map e) ((Measure.haar : Measure φ.ker).prod μQ) ≠ 0 :=
    (haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  rw [splitKernelHaarMeasure]
  exact IsHaarMeasure.nnreal_smul (Measure.haar : Measure φ.ker) hc

/-- The pushforward of `μG` along `splitKernelEquiv` equals the product of
`splitKernelHaarMeasure` and `μQ`. -/
theorem map_splitKernelEquiv_eq_prod (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] :
    μG.map (splitKernelEquiv φ hφ s hs_cont hs) =
      (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ).prod μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  let e := splitKernelEquiv φ hφ s hs_cont hs
  have : IsHaarMeasure (μG.map e) := e.isHaarMeasure_map μG
  have : IsHaarMeasure ((Measure.haar : Measure φ.ker).prod μQ) :=
    Measure.prod.instIsHaarMeasure _ _
  have h := isMulLeftInvariant_eq_smul (μG.map e) ((Measure.haar : Measure φ.ker).prod μQ)
  rw [h, splitKernelHaarMeasure, Measure.prod_smul_left]

/-- The topological splitting `splitKernelEquiv` is measure-preserving from `μG` to
`(splitKernelHaarMeasure ...).prod μQ`. -/
theorem measurePreserving_splitKernelEquiv (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] :
    MeasurePreserving (splitKernelEquiv φ hφ s hs_cont hs) μG
      ((splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ).prod μQ) where
  measurable := (splitKernelEquiv φ hφ s hs_cont hs).continuous.measurable
  map_eq := map_splitKernelEquiv_eq_prod φ hφ s hs_cont hs μG μQ

/-- **Weil's disintegration formula for split short exact sequences**: for every measurable
`f : G → ℝ≥0∞`, `∫⁻ g, f g ∂μG = ∫⁻ q, ∫⁻ h : φ.ker, f (h.1 * s q) ∂μH ∂μQ`. -/
theorem lintegral_eq_lintegral_splitKernelHaarMeasure (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂μG =
      ∫⁻ q, ∫⁻ h : φ.ker, f (h.1 * s q)
        ∂(splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) ∂μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
    isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  let e := splitKernelEquiv φ hφ s hs_cont hs
  let μH := splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  have hcomp : Measurable (fun p : φ.ker × Q ↦ f (e.symm p)) :=
    hf.comp e.symm.continuous.measurable
  calc
    ∫⁻ g, f g ∂μG
        = ∫⁻ g, f (e.symm (e g)) ∂μG := by simp
    _ = ∫⁻ p, f (e.symm p) ∂(μG.map e) :=
        (lintegral_map hcomp e.continuous.measurable).symm
    _ = ∫⁻ p, f (e.symm p) ∂(μH.prod μQ) := by
        rw [map_splitKernelEquiv_eq_prod φ hφ s hs_cont hs μG μQ]
    _ = ∫⁻ q, ∫⁻ h : φ.ker, f (e.symm (h, q)) ∂μH ∂μQ :=
        lintegral_prod_symm _ hcomp.aemeasurable
    _ = ∫⁻ q, ∫⁻ h : φ.ker, f (h.1 * s q) ∂μH ∂μQ := by
        simp [e, splitKernelEquiv_symm_apply]

/-- **Uniqueness of `splitKernelHaarMeasure`**: any Haar measure `μH` on `φ.ker` satisfying
`μG.map (splitKernelEquiv φ hφ s hs_cont hs) = μH.prod μQ` equals `splitKernelHaarMeasure`. -/
theorem splitKernelHaarMeasure_unique_of_map_eq (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ]
    {μH : Measure φ.ker}
    (hmap : μG.map (splitKernelEquiv φ hφ s hs_cont hs) = μH.prod μQ) :
    μH = splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
    isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  have hprod : μH.prod μQ = (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ).prod μQ := by
    rw [← hmap, map_splitKernelEquiv_eq_prod φ hφ s hs_cont hs μG μQ]
  obtain ⟨K⟩ := PositiveCompacts.nonempty' (α := Q)
  have hKpos : μQ K ≠ 0 := (measure_pos_of_nonempty_interior μQ K.interior_nonempty).ne'
  have hKfin : μQ K ≠ ∞ := K.isCompact.measure_lt_top.ne
  ext A hA
  have hAK := congrArg (fun ν : Measure (φ.ker × Q) ↦ ν (A ×ˢ (K : Set Q))) hprod
  simp only [Measure.prod_prod] at hAK
  exact (ENNReal.mul_left_inj hKpos hKfin).mp hAK

/-- **Uniqueness of `splitKernelHaarMeasure`** via Weil's disintegration formula: any Haar
measure `μH` on `φ.ker` satisfying Weil's formula for all measurable `f : G → ℝ≥0∞` equals
`splitKernelHaarMeasure`. -/
theorem splitKernelHaarMeasure_unique (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ]
    {μH : Measure φ.ker} [IsHaarMeasure μH]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = ∫⁻ q, ∫⁻ h : φ.ker, f (h.1 * s q) ∂μH ∂μQ) :
    μH = splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  apply splitKernelHaarMeasure_unique_of_map_eq φ hφ s hs_cont hs μG μQ
  let e := splitKernelEquiv φ hφ s hs_cont hs
  ext S hS
  have hmeas : Measurable (S.indicator (fun _ : φ.ker × Q ↦ (1 : ℝ≥0∞)) ∘ e) :=
    (measurable_const.indicator hS).comp e.continuous.measurable
  have h1 := hweil (S.indicator (fun _ : φ.ker × Q ↦ (1 : ℝ≥0∞)) ∘ e) hmeas
  have hmap_int : ∫⁻ p, S.indicator (fun _ : φ.ker × Q ↦ (1 : ℝ≥0∞)) p ∂(μG.map e) =
      ∫⁻ g, (S.indicator (fun _ : φ.ker × Q ↦ (1 : ℝ≥0∞)) ∘ e) g ∂μG :=
    lintegral_map (measurable_const.indicator hS) e.continuous.measurable
  rw [← hmap_int, lintegral_indicator hS, setLIntegral_one] at h1
  rw [h1]
  have h2 : ∀ q : Q, ∀ h : φ.ker,
      (S.indicator (fun _ : φ.ker × Q ↦ (1 : ℝ≥0∞)) ∘ e) (h.1 * s q) =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h, q) := by
    intro q h
    have heq : h.1 * s q = e.symm (h, q) :=
      (splitKernelEquiv_symm_apply φ hφ s hs_cont hs (h, q)).symm
    rw [Function.comp_apply, heq, e.apply_symm_apply]
  simp_rw [h2]
  rw [← lintegral_prod_symm _ (measurable_const.indicator hS).aemeasurable,
    lintegral_indicator hS, setLIntegral_one]

/-- **Section independence**: `splitKernelHaarMeasure` does not depend on the choice of continuous
homomorphic section `s : Q →* G` of `φ`. -/
theorem splitKernelHaarMeasure_eq_of_section (φ : G →* Q) (hφ : Continuous φ)
    (s₁ : Q →* G) (hs₁_cont : Continuous s₁) (hs₁ : Function.RightInverse s₁ φ)
    (s₂ : Q →* G) (hs₂_cont : Continuous s₂) (hs₂ : Function.RightInverse s₂ φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] :
    splitKernelHaarMeasure φ hφ s₁ hs₁_cont hs₁ μG μQ =
      splitKernelHaarMeasure φ hφ s₂ hs₂_cont hs₂ μG μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s₁ hs₁_cont hs₁ μG μQ) :=
    isHaarMeasure_splitKernelHaarMeasure φ hφ s₁ hs₁_cont hs₁ μG μQ
  apply splitKernelHaarMeasure_unique φ hφ s₂ hs₂_cont hs₂ μG μQ
  intro f hf
  rw [lintegral_eq_lintegral_splitKernelHaarMeasure φ hφ s₁ hs₁_cont hs₁ μG μQ hf]
  refine lintegral_congr fun q ↦ ?_
  let k : φ.ker := ⟨s₂ q * (s₁ q)⁻¹, by simp [MonoidHom.mem_ker, hs₁ q, hs₂ q]⟩
  have hshift : ∀ h : φ.ker, f (h.1 * s₂ q) = f ((h * k).1 * s₁ q) := by
    intro h
    congr 1
    change h.1 * s₂ q = (h.1 * (s₂ q * (s₁ q)⁻¹)) * s₁ q
    rw [mul_assoc, inv_mul_cancel_right]
  simp_rw [hshift]
  exact (lintegral_mul_right_eq_self (fun h : φ.ker ↦ f (h.1 * s₁ q)) k).symm

end SplitExactHaar

section QuotientKernelIntegral

variable {G Q : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [CommGroup Q] [TopologicalSpace Q] [T2Space Q]

/-- Fiberwise kernel integral on `G ⧸ φ.ker` with respect to a Haar measure `μH` on `φ.ker`. -/
noncomputable def quotientKernelIntegral (φ : G →* Q) (hφ : Continuous φ)
    (μH : Measure φ.ker) [IsHaarMeasure μH] (f : G → ℝ≥0∞) : G ⧸ φ.ker → ℝ≥0∞ :=
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  Quotient.lift (fun x : G ↦ ∫⁻ h : φ.ker, f (x * h.1) ∂μH) fun x y hxy ↦ by
    have hxy' : x⁻¹ * y ∈ φ.ker := (QuotientGroup.leftRel_apply (s := φ.ker)).mp hxy
    let k : φ.ker := ⟨x⁻¹ * y, hxy'⟩
    have hmul : ∀ h : φ.ker, f (y * h.1) = f (x * (k * h).1) := fun h ↦ by
      congr 1
      change y * h.1 = x * ((x⁻¹ * y) * h.1)
      rw [← mul_assoc, mul_inv_cancel_left]
    simp_rw [hmul]
    exact (lintegral_mul_left_eq_self (fun h : φ.ker ↦ f (x * h.1)) k).symm

@[simp]
theorem quotientKernelIntegral_mk (φ : G →* Q) (hφ : Continuous φ)
    (μH : Measure φ.ker) [IsHaarMeasure μH] (f : G → ℝ≥0∞) (x : G) :
    quotientKernelIntegral φ hφ μH f (QuotientGroup.mk x) =
      ∫⁻ h : φ.ker, f (x * h.1) ∂μH := by
  rw [quotientKernelIntegral]
  rfl

end QuotientKernelIntegral

section SplitExactQuotientHaar

variable {G Q : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q]

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] [SecondCountableTopology Q] in
private lemma lintegral_quotientKernelIntegral_map_symm (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs : Function.RightInverse s φ) (μQ : Measure Q)
    (eQ : G ⧸ φ.ker ≃ₜ* Q) (heQ : ∀ x : G, eQ (QuotientGroup.mk x) = φ x)
    (μH : Measure φ.ker) [IsHaarMeasure μH] {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : G ⧸ φ.ker, quotientKernelIntegral φ hφ μH f q ∂(μQ.map eQ.symm) =
      ∫⁻ t : Q, ∫⁻ h : φ.ker, f (h.1 * s t) ∂μH ∂μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (φ.ker : Set G) := isClosed_ker_of_continuous φ hφ
  have : BorelSpace (G ⧸ φ.ker) := QuotientGroup.borelSpace
  have hmeas_q : Measurable (quotientKernelIntegral φ hφ μH f) := by
    rw [QuotientGroup.measurable_from_quotient]
    have hcomp_meas : Measurable (fun p : G × φ.ker ↦ f (p.1 * p.2.1)) :=
      hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).measurable
    have heq : (quotientKernelIntegral φ hφ μH f ∘ QuotientGroup.mk) =
        fun x : G ↦ ∫⁻ h : φ.ker, f (x * h.1) ∂μH :=
      funext fun x ↦ quotientKernelIntegral_mk φ hφ μH f x
    rw [heq]
    exact hcomp_meas.lintegral_prod_right'
  have hmeQ : Measurable (eQ.symm : Q → G ⧸ φ.ker) := eQ.symm.continuous.measurable
  rw [lintegral_map hmeas_q hmeQ]
  refine lintegral_congr fun t ↦ ?_
  have hsymm : eQ.symm t = QuotientGroup.mk (s t) := by
    apply eQ.injective
    rw [eQ.apply_symm_apply, heQ (s t), hs t]
  rw [hsymm, quotientKernelIntegral_mk]
  refine lintegral_congr fun h ↦ ?_
  rw [mul_comm (s t) h.1]

/-- **Intrinsic Weil quotient disintegration formula**: for a split short exact sequence
`1 → φ.ker → G → Q → 1`, integrating `f` against `μG` equals integrating the `φ.ker`-fiber
integrals over `G ⧸ φ.ker` with respect to `μQ` transported along `G ⧸ φ.ker ≃ₜ* Q`. -/
theorem lintegral_eq_lintegral_quotient_splitKernelHaarMeasure (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ]
    (eQ : G ⧸ φ.ker ≃ₜ* Q) (heQ : ∀ x : G, eQ (QuotientGroup.mk x) = φ x)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
      isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
    ∫⁻ g, f g ∂μG =
      ∫⁻ q : G ⧸ φ.ker, quotientKernelIntegral φ hφ
        (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) f q
        ∂(μQ.map eQ.symm) := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (φ.ker : Set G) := isClosed_ker_of_continuous φ hφ
  have : BorelSpace (G ⧸ φ.ker) := QuotientGroup.borelSpace
  have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
    isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  dsimp only
  rw [lintegral_quotientKernelIntegral_map_symm φ hφ s hs μQ eQ heQ _ hf,
    lintegral_eq_lintegral_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ hf]

/-- **Intrinsic uniqueness of `splitKernelHaarMeasure`**: any Haar measure `μH` on `φ.ker`
satisfying Weil's quotient disintegration formula with respect to `G ⧸ φ.ker ≃ₜ* Q` equals
`splitKernelHaarMeasure`. -/
theorem splitKernelHaarMeasure_unique_of_quotient (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ]
    (eQ : G ⧸ φ.ker ≃ₜ* Q) (heQ : ∀ x : G, eQ (QuotientGroup.mk x) = φ x)
    {μH : Measure φ.ker} [IsHaarMeasure μH]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG =
        ∫⁻ q : G ⧸ φ.ker, quotientKernelIntegral φ hφ μH f q ∂(μQ.map eQ.symm)) :
    μH = splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  apply splitKernelHaarMeasure_unique φ hφ s hs_cont hs μG μQ
  intro f hf
  rw [hweil f hf, lintegral_quotientKernelIntegral_map_symm φ hφ s hs μQ eQ heQ μH hf]

end SplitExactQuotientHaar

/-! ### Section 1b: Canonical Multiplicative Haar Measure `dt / t` on `ℝ≥0ˣ` -/

section NNRealUnitsHaar

/-- The exponential isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`, sending `Multiplicative.ofAdd t` to
`exp t`. -/
noncomputable def expToNNRealUnits : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x := Units.mk0 ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
    (by
      intro h
      have h' : Real.exp (Multiplicative.toAdd x) = 0 := congrArg NNReal.toReal h
      exact (Real.exp_ne_zero _) h')
  invFun u := Multiplicative.ofAdd (Real.log (u.val : ℝ))
  left_inv x := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd x))) = x
    simp
  right_inv u := by
    ext
    change Real.exp (Real.log (u.val : ℝ)) = (u.val : ℝ)
    exact Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero u).bot_lt)
  map_mul' x y := by
    ext
    change Real.exp (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    exact Real.exp_add _ _
  continuous_toFun := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    exact (Real.continuous_exp.comp continuous_id).subtype_mk _
  continuous_invFun := by
    refine Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp Units.continuous_val) fun u ↦ ?_
    exact (NNReal.coe_pos.mpr (Units.ne_zero u).bot_lt).ne'

@[simp]
theorem coe_expToNNRealUnits (x : Multiplicative ℝ) :
    ((expToNNRealUnits x : ℝ≥0) : ℝ) = Real.exp (Multiplicative.toAdd x) := by
  rw [expToNNRealUnits]
  rfl

@[simp]
theorem expToNNRealUnits_symm_apply (u : ℝ≥0ˣ) :
    Multiplicative.toAdd (expToNNRealUnits.symm u) = Real.log (u.val : ℝ) := by
  rw [expToNNRealUnits]
  rfl

/-- `ℝ≥0ˣ` is second countable. -/
instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- `ℝ≥0ˣ` is a Borel space with its standard measurable space induced from `ℝ≥0`. -/
instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ where
  measurable_eq := by
    have hemb : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0) := Units.isEmbedding_val₀
    change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
    rw [BorelSpace.measurable_eq (α := ℝ≥0)]
    have h1 := borel_comap (f := (Units.val : ℝ≥0ˣ → ℝ≥0)) (t := inferInstance)
    rw [← hemb.isInducing.eq_induced] at h1
    exact h1.symm

private theorem continuous_expToNNRealUnits_ofAdd :
    Continuous (fun t : ℝ ↦ expToNNRealUnits (Multiplicative.ofAdd t)) := by
  refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
  refine (Real.continuous_exp.subtype_mk (fun t ↦ (Real.exp_pos t).le)).congr fun t ↦ ?_
  ext
  exact (coe_expToNNRealUnits (Multiplicative.ofAdd t)).symm

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, defined as the pushforward of
Lebesgue measure on `ℝ` under the exponential map. -/
noncomputable def nnrealUnitsMulHaar : Measure ℝ≥0ˣ :=
  (volume : Measure ℝ).map (fun t : ℝ ↦ expToNNRealUnits (Multiplicative.ofAdd t))

/-- `nnrealUnitsMulHaar` is a Haar measure on `ℝ≥0ˣ`. -/
instance isHaarMeasure_nnrealUnitsMulHaar : IsHaarMeasure nnrealUnitsMulHaar := by
  let f : ℝ → ℝ≥0ˣ := fun t ↦ expToNNRealUnits (Multiplicative.ofAdd t)
  have hf_cont : Continuous f := continuous_expToNNRealUnits_ofAdd
  have hf_meas : Measurable f := hf_cont.measurable
  have hmul_inv : IsMulLeftInvariant nnrealUnitsMulHaar := ⟨fun a ↦ by
    rw [nnrealUnitsMulHaar, Measure.map_map (measurable_const_mul a) hf_meas]
    have hcomp : ((a * ·) ∘ f) = f ∘ (Real.log (a.val : ℝ) + ·) := by
      ext t
      change (((a * expToNNRealUnits (Multiplicative.ofAdd t) : ℝ≥0ˣ).val : ℝ≥0) : ℝ) =
        (((expToNNRealUnits (Multiplicative.ofAdd (Real.log (a.val : ℝ) + t)) : ℝ≥0ˣ).val :
          ℝ≥0) : ℝ)
      rw [Units.val_mul, NNReal.coe_mul, coe_expToNNRealUnits, coe_expToNNRealUnits,
        toAdd_ofAdd, toAdd_ofAdd, Real.exp_add,
        Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero a).bot_lt)]
    rw [hcomp, ← Measure.map_map hf_meas (measurable_const_add _), map_add_left_eq_self]⟩
  have hfin : IsFiniteMeasureOnCompacts nnrealUnitsMulHaar := ⟨fun K hK ↦ by
    rw [nnrealUnitsMulHaar, Measure.map_apply hf_meas hK.isClosed.measurableSet]
    have hpre_eq : f ⁻¹' K = (fun u ↦ Multiplicative.toAdd (expToNNRealUnits.symm u)) '' K := by
      ext t
      constructor
      · intro ht
        refine ⟨f t, ht, ?_⟩
        simp [f]
      · rintro ⟨u, hu, rfl⟩
        change expToNNRealUnits (expToNNRealUnits.symm u) ∈ K
        simpa using hu
    rw [hpre_eq]
    have hcont_inv : Continuous (fun u : ℝ≥0ˣ ↦ Multiplicative.toAdd (expToNNRealUnits.symm u)) :=
      expToNNRealUnits.symm.continuous
    exact (hK.image hcont_inv).measure_lt_top⟩
  have hpos : IsOpenPosMeasure nnrealUnitsMulHaar := ⟨fun U hU hne ↦ by
    rw [nnrealUnitsMulHaar, Measure.map_apply hf_meas hU.measurableSet]
    obtain ⟨u, hu⟩ := hne
    have hmem : Multiplicative.toAdd (expToNNRealUnits.symm u) ∈ f ⁻¹' U := by
      change expToNNRealUnits (expToNNRealUnits.symm u) ∈ U
      simpa using hu
    exact ((hU.preimage hf_cont).measure_pos volume ⟨_, hmem⟩).ne'⟩
  exact {}

/-- Integration against `nnrealUnitsMulHaar` equals Lebesgue integration after the exponential
change of variables `t ↦ exp t`. -/
theorem lintegral_nnrealUnitsMulHaar {f : ℝ≥0ˣ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂nnrealUnitsMulHaar =
      ∫⁻ t : ℝ, f (expToNNRealUnits (Multiplicative.ofAdd t)) ∂volume :=
  lintegral_map hf continuous_expToNNRealUnits_ofAdd.measurable

/-- For `0 < a ≤ b`, the `nnrealUnitsMulHaar`-measure of `{u : ℝ≥0ˣ | a ≤ u ∧ u ≤ b}` is
`ENNReal.ofReal (Real.log (b / a))`. -/
theorem nnrealUnitsMulHaar_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    nnrealUnitsMulHaar {u : ℝ≥0ˣ | a ≤ (u.val : ℝ) ∧ (u.val : ℝ) ≤ b} =
      ENNReal.ofReal (Real.log (b / a)) := by
  have hmeas_coe : Measurable (fun u : ℝ≥0ˣ ↦ (u.val : ℝ)) :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  have hS : MeasurableSet {u : ℝ≥0ˣ | a ≤ (u.val : ℝ) ∧ (u.val : ℝ) ≤ b} :=
    hmeas_coe measurableSet_Icc
  rw [nnrealUnitsMulHaar, Measure.map_apply continuous_expToNNRealUnits_ofAdd.measurable hS]
  have hpre : (fun t : ℝ ↦ expToNNRealUnits (Multiplicative.ofAdd t)) ⁻¹'
      {u : ℝ≥0ˣ | a ≤ (u.val : ℝ) ∧ (u.val : ℝ) ≤ b} = Icc (Real.log a) (Real.log b) := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq, coe_expToNNRealUnits, toAdd_ofAdd, mem_Icc,
      Real.log_le_iff_le_exp ha, Real.le_log_iff_exp_le (ha.trans_le hab)]
  rw [hpre, Real.volume_Icc, Real.log_div (ha.trans_le hab).ne' ha.ne']

end NNRealUnitsHaar

/-! ### Section 2: Quotient by a Discrete Subgroup (Multiplicative and Additive) -/

section QuotientSumBasic

variable {G : Type*} [CommGroup G]

/-- The discrete fiber sum `quotientSum Γ f (QuotientGroup.mk x) = ∑' γ : Γ, f (x * γ)` for a
function `f : G → ℝ≥0∞` and a subgroup `Γ : Subgroup G`. -/
@[to_additive addQuotientSum /-- The discrete fiber sum
`addQuotientSum Λ f (QuotientAddGroup.mk x) = ∑' γ : Λ, f (x + γ)` for a function `f : A → ℝ≥0∞`
and an additive subgroup `Λ : AddSubgroup A`. -/]
noncomputable def quotientSum (Γ : Subgroup G) (f : G → ℝ≥0∞) : G ⧸ Γ → ℝ≥0∞ :=
  Quotient.lift (fun x : G ↦ ∑' γ : Γ, f (x * γ.1)) fun x y hxy ↦ by
    have hxy' : x⁻¹ * y ∈ Γ := (QuotientGroup.leftRel_apply (s := Γ)).mp hxy
    let γ₀ : Γ := ⟨x⁻¹ * y, hxy'⟩
    have hmul : ∀ γ : Γ, y * γ.1 = x * (γ₀ * γ).1 := by
      intro γ
      simp [γ₀, mul_assoc]
    simp_rw [hmul]
    exact ((Equiv.mulLeft γ₀).tsum_eq (fun γ : Γ ↦ f (x * γ.1))).symm

@[to_additive (attr := simp) addQuotientSum_mk]
theorem quotientSum_mk (Γ : Subgroup G) (f : G → ℝ≥0∞) (x : G) :
    quotientSum Γ f (QuotientGroup.mk x) = ∑' γ : Γ, f (x * γ.1) := by rw [quotientSum]; rfl

@[to_additive addQuotientSum_zero]
private theorem quotientSum_zero (Γ : Subgroup G) (q : G ⧸ Γ) :
    quotientSum Γ (0 : G → ℝ≥0∞) q = 0 :=
  QuotientGroup.induction_on q fun x ↦ by simp [quotientSum_mk]

@[to_additive addQuotientSum_add]
private theorem quotientSum_add (Γ : Subgroup G) (f g : G → ℝ≥0∞) (q : G ⧸ Γ) :
    quotientSum Γ (f + g) q = quotientSum Γ f q + quotientSum Γ g q :=
  QuotientGroup.induction_on q fun x ↦ by simp [quotientSum_mk, tsum_add]

@[to_additive addQuotientSum_const_mul]
private theorem quotientSum_const_mul (Γ : Subgroup G) (c : ℝ≥0∞) (f : G → ℝ≥0∞) (q : G ⧸ Γ) :
    quotientSum Γ (fun x ↦ c * f x) q = c * quotientSum Γ f q :=
  QuotientGroup.induction_on q fun x ↦ by simp [quotientSum_mk, ENNReal.tsum_mul_left]

@[to_additive addQuotientSum_iSup]
private theorem quotientSum_iSup (Γ : Subgroup G) {f : ℕ → G → ℝ≥0∞}
    (hf : Monotone f) (q : G ⧸ Γ) :
    quotientSum Γ (fun x ↦ ⨆ n, f n x) q = ⨆ n, quotientSum Γ (f n) q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    simp only [quotientSum_mk]
    let _ : MeasurableSpace Γ := ⊤
    have _ : MeasurableSingletonClass Γ := ⟨fun _ ↦ trivial⟩
    have h1 : (∑' γ : Γ, ⨆ n, f n (x * γ.1)) =
        ∫⁻ γ : Γ, (⨆ n, f n (x * γ.1)) ∂Measure.count := (lintegral_count _).symm
    have h2 : ∀ n, (∑' γ : Γ, f n (x * γ.1)) =
        ∫⁻ γ : Γ, f n (x * γ.1) ∂Measure.count := fun n ↦ (lintegral_count _).symm
    rw [h1]
    simp_rw [h2]
    exact lintegral_iSup (fun _ _ _ ↦ trivial) (fun _ _ hnm γ ↦ hf hnm (x * γ.1))

@[to_additive addQuotientSum_comp_add_left]
private theorem quotientSum_comp_mul_left (Γ : Subgroup G) (g : G) (f : G → ℝ≥0∞) (q : G ⧸ Γ) :
    quotientSum Γ (fun x ↦ f (g * x)) q = quotientSum Γ f ((g : G ⧸ Γ) * q) :=
  QuotientGroup.induction_on q fun x ↦ by
    change ∑' γ : Γ, f (g * (x * γ.1)) = ∑' γ : Γ, f ((g * x) * γ.1)
    simp_rw [mul_assoc]

/-- If `K` satisfies `(K⁻¹ * K) ∩ Γ = {1}`, then `quotientSum Γ (K.indicator 1)` is the indicator
of `QuotientGroup.mk '' K`. -/
@[to_additive addQuotientSum_indicator_eq_image]
private theorem quotientSum_indicator_eq_image (Γ : Subgroup G) {K : Set G}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x⁻¹ * y ∈ Γ → x = y) (q : G ⧸ Γ) :
    quotientSum Γ (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) q =
      ((QuotientGroup.mk : G → G ⧸ Γ) '' K).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    by_cases hmem : (QuotientGroup.mk x : G ⧸ Γ) ∈ (QuotientGroup.mk : G → G ⧸ Γ) '' K
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨y, hyK, hyx⟩ := hmem
      have hxy : x⁻¹ * y ∈ Γ := QuotientGroup.eq.mp hyx.symm
      let γ₀ : Γ := ⟨x⁻¹ * y, hxy⟩
      have hγ₀ : x * γ₀.1 = y := by simp [γ₀]
      rw [quotientSum_mk, tsum_eq_single γ₀]
      · rw [hγ₀, Set.indicator_of_mem hyK]
      · intro γ hγ
        apply Set.indicator_of_notMem
        intro hmemK
        apply hγ
        have hrel : (x * γ.1)⁻¹ * (x * γ₀.1) ∈ Γ := by
          have : (x * γ.1)⁻¹ * (x * γ₀.1) = γ.1⁻¹ * γ₀.1 := by
            rw [mul_inv_rev, mul_assoc, ← mul_assoc x⁻¹ x, inv_mul_cancel, one_mul]
          rw [this]
          exact Γ.mul_mem (Γ.inv_mem γ.2) γ₀.2
        have heq := hK (x * γ.1) hmemK (x * γ₀.1) (hγ₀ ▸ hyK) hrel
        exact Subtype.ext (mul_left_cancel heq)
    · rw [Set.indicator_of_notMem hmem, quotientSum_mk]
      refine tsum_eq_zero_iff.mpr fun γ ↦ Set.indicator_of_notMem ?_ _
      intro hmemK
      apply hmem
      refine ⟨x * γ.1, hmemK, ?_⟩
      exact QuotientGroup.eq.mpr (by simp [γ.2])

end QuotientSumBasic

section DiscreteQuotient

variable {G : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- `quotientSum` preserves measurability when `Γ` is discrete. -/
@[to_additive measurable_addQuotientSum]
private theorem measurable_quotientSum (Γ : Subgroup G) [DiscreteTopology Γ]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (quotientSum Γ f) := by
  have : Countable Γ := countable_of_discreteTopology Γ
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  rw [QuotientGroup.measurable_from_quotient]
  exact Measurable.tsum fun γ : Γ ↦ hf.comp (measurable_mul_const γ.1)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Existence of a compact neighborhood `K` of `1` with nonempty interior such that
`(K⁻¹ * K) ∩ Γ = {1}`. -/
@[to_additive]
private theorem exists_compact_nhds_one_disjoint_discrete (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∃ K : PositiveCompacts G, ∀ x ∈ K, ∀ y ∈ K, x⁻¹ * y ∈ Γ → x = y := by
  have h1 : ({(1 : Γ)} : Set Γ) ∈ 𝓝 (1 : Γ) := isOpen_discrete _ |>.mem_nhds rfl
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at h1
  obtain ⟨U, hU_nhds, hU_sub⟩ := h1
  have hcont : ContinuousAt (fun p : G × G ↦ p.1⁻¹ * p.2) (1, 1) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt
  have hpre : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    hcont.preimage_mem_nhds (by simpa using hU_nhds)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hpre
  let V := interior (V₁ ∩ V₂)
  have hV_open : IsOpen V := isOpen_interior
  have h1V : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV₁ hV₂)
  obtain ⟨K, hK_comp, hK_int1, hK_sub⟩ := exists_compact_subset hV_open h1V
  have hK_int : (interior K).Nonempty := ⟨1, hK_int1⟩
  refine ⟨⟨⟨K, hK_comp⟩, hK_int⟩, fun x hx y hy hxy ↦ ?_⟩
  have hxV : x ∈ V₁ := (interior_subset (hK_sub hx)).1
  have hyV : y ∈ V₂ := (interior_subset (hK_sub hy)).2
  have hmemU : x⁻¹ * y ∈ U := hV_sub (show (x, y) ∈ V₁ ×ˢ V₂ from ⟨hxV, hyV⟩)
  have hmem1 : (⟨x⁻¹ * y, hxy⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := hU_sub hmemU
  have heq1 : x⁻¹ * y = 1 := congrArg Subtype.val hmem1
  exact inv_mul_eq_one.mp heq1

/-- Countable additivity of the lifted quotient set function. -/
@[to_additive]
private theorem liftQuotientMeasure_iUnion (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ₀ : Measure (G ⧸ Γ)) (f : ℕ → Set G) (hf : ∀ n, MeasurableSet (f n))
    (hdisj : Pairwise (Disjoint on f)) :
    ∫⁻ q : G ⧸ Γ, quotientSum Γ ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞))) q ∂μ₀ =
      ∑' n, ∫⁻ q : G ⧸ Γ, quotientSum Γ ((f n).indicator (fun _ ↦ (1 : ℝ≥0∞))) q ∂μ₀ := by
  have : Countable Γ := countable_of_discreteTopology Γ
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  have hpt : ∀ q : G ⧸ Γ,
      quotientSum Γ ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞))) q =
        ∑' n, quotientSum Γ ((f n).indicator (fun _ ↦ (1 : ℝ≥0∞))) q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [quotientSum_mk]
      have hstep : ∀ γ : Γ,
          (⋃ n, f n).indicator (fun _ : G ↦ (1 : ℝ≥0∞)) (x * γ.1) =
            ∑' n, (f n).indicator (fun _ : G ↦ (1 : ℝ≥0∞)) (x * γ.1) := fun γ ↦ by
        by_cases hx : x * γ.1 ∈ ⋃ n, f n
        · rw [Set.indicator_of_mem hx]
          obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
          rw [tsum_eq_single n₀]
          · rw [Set.indicator_of_mem hn₀]
          · intro n hn
            exact Set.indicator_of_notMem (fun hmem ↦
              Set.disjoint_left.mp (hdisj hn) hmem hn₀) _
        · rw [Set.indicator_of_notMem hx]
          symm
          refine tsum_eq_zero_iff.mpr fun n ↦ Set.indicator_of_notMem ?_ _
          exact fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨n, hmem⟩)
      simp_rw [hstep]
      exact tsum_comm
  simp_rw [hpt]
  exact lintegral_tsum fun n ↦
    (measurable_quotientSum Γ (measurable_const.indicator (hf n))).aemeasurable

/-- Lifting a measure `μ₀` on `G ⧸ Γ` to `G` via
`ν(A) = ∫⁻ q, quotientSum Γ (A.indicator 1) q ∂μ₀`. -/
@[to_additive]
private noncomputable def liftQuotientMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ₀ : Measure (G ⧸ Γ)) : Measure G :=
  Measure.ofMeasurable
    (fun A _ ↦ ∫⁻ q : G ⧸ Γ, quotientSum Γ (A.indicator (fun _ ↦ (1 : ℝ≥0∞))) q ∂μ₀)
    (by
      have hzero : ∀ q, quotientSum Γ ((∅ : Set G).indicator (fun _ ↦ (1 : ℝ≥0∞))) q = 0 :=
        fun q ↦ by
          rw [Set.indicator_empty]
          exact quotientSum_zero Γ q
      simp_rw [hzero]
      exact lintegral_zero)
    (liftQuotientMeasure_iUnion Γ μ₀)

@[to_additive]
private theorem liftQuotientMeasure_apply (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ₀ : Measure (G ⧸ Γ)) {A : Set G} (hA : MeasurableSet A) :
    liftQuotientMeasure Γ μ₀ A =
      ∫⁻ q : G ⧸ Γ, quotientSum Γ (A.indicator (fun _ ↦ (1 : ℝ≥0∞))) q ∂μ₀ :=
  Measure.ofMeasurable_apply A hA

@[to_additive]
private theorem lintegral_liftQuotientMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ₀ : Measure (G ⧸ Γ)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(liftQuotientMeasure Γ μ₀) = ∫⁻ q : G ⧸ Γ, quotientSum Γ f q ∂μ₀ := by
  have : Countable Γ := countable_of_discreteTopology Γ
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  refine Measurable.ennreal_induction
    (motive := fun g ↦ ∫⁻ x, g x ∂(liftQuotientMeasure Γ μ₀) =
      ∫⁻ q : G ⧸ Γ, quotientSum Γ g q ∂μ₀)
    ?_ ?_ ?_ hf
  · intro c s hs
    rw [lintegral_indicator_const hs, liftQuotientMeasure_apply Γ μ₀ hs]
    have hmul : s.indicator (fun _ : G ↦ c) =
        fun x ↦ c * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hmul]
    simp_rw [quotientSum_const_mul]
    rw [lintegral_const_mul _ (measurable_quotientSum Γ (measurable_const.indicator hs))]
  · intro g₁ g₂ _ hg₁ hg₂ ih₁ ih₂
    simp_rw [Pi.add_apply]
    rw [lintegral_add_left hg₁, ih₁, ih₂]
    simp_rw [quotientSum_add]
    rw [lintegral_add_left (measurable_quotientSum Γ hg₁)]
  · intro g hg_meas hg_mono ih
    rw [lintegral_iSup hg_meas hg_mono]
    simp_rw [ih, quotientSum_iSup Γ hg_mono]
    exact (lintegral_iSup (fun n ↦ measurable_quotientSum Γ (hg_meas n))
      (fun n m hnm q ↦ by
        induction q using QuotientGroup.induction_on with
        | H x => exact tsum_le_tsum fun γ ↦ hg_mono hnm (x * γ.1))).symm

@[to_additive]
private theorem isHaarMeasure_liftQuotientMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ₀ : Measure (G ⧸ Γ)) [IsHaarMeasure μ₀] :
    IsHaarMeasure (liftQuotientMeasure Γ μ₀) := by
  have : Countable Γ := countable_of_discreteTopology Γ
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  have : IsMulLeftInvariant (liftQuotientMeasure Γ μ₀) := by
    refine ⟨fun g ↦ ?_⟩
    ext A hA
    rw [Measure.map_apply (measurable_const_mul g) hA,
      liftQuotientMeasure_apply Γ μ₀ (measurable_const_mul g hA),
      liftQuotientMeasure_apply Γ μ₀ hA]
    have hind : ((g * ·) ⁻¹' A).indicator (fun _ : G ↦ (1 : ℝ≥0∞)) =
        fun x ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g * x) := by
      ext x
      by_cases hx : g * x ∈ A <;> simp [hx]
    rw [hind]
    simp_rw [quotientSum_comp_mul_left]
    exact lintegral_mul_left_eq_self _ (g : G ⧸ Γ)
  obtain ⟨K, hK_disj⟩ := exists_compact_nhds_one_disjoint_discrete (G := G) Γ
  have hK_meas : MeasurableSet (K : Set G) := K.isCompact.measurableSet
  have hπK_comp : IsCompact ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G)) :=
    K.isCompact.image QuotientGroup.continuous_mk
  have hπK_int : (interior ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G))).Nonempty := by
    obtain ⟨x, hx⟩ := K.interior_nonempty
    exact ⟨QuotientGroup.mk x, interior_maximal (image_mono interior_subset)
      (QuotientGroup.isOpenMap_coe _ isOpen_interior) ⟨x, hx, rfl⟩⟩
  have hval : liftQuotientMeasure Γ μ₀ K =
      μ₀ ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G)) := by
    rw [liftQuotientMeasure_apply Γ μ₀ hK_meas]
    simp_rw [quotientSum_indicator_eq_image Γ hK_disj]
    rw [lintegral_indicator hπK_comp.measurableSet, setLIntegral_one]
  refine isHaarMeasure_of_isCompact_nonempty_interior (liftQuotientMeasure Γ μ₀) K K.isCompact
    K.interior_nonempty ?_ ?_
  · rw [hval]
    exact (measure_pos_of_nonempty_interior μ₀ hπK_int).ne'
  · rw [hval]
    exact hπK_comp.measure_lt_top.ne

/-- The canonical quotient Haar measure on `G ⧸ Γ` associated with a Haar measure `μG` on `G` and
counting measure on a discrete subgroup `Γ : Subgroup G`. -/
@[to_additive addDiscreteQuotientHaarMeasure /-- The canonical additive quotient Haar measure on
`A ⧸ Λ` associated with an additive Haar measure `μA` on `A` and counting measure on a discrete
additive subgroup `Λ : AddSubgroup A`. -/]
noncomputable def discreteQuotientHaarMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μG : Measure G) [IsHaarMeasure μG] : Measure (G ⧸ Γ) :=
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  let μ₀ : Measure (G ⧸ Γ) := Measure.haar
  have : IsHaarMeasure (liftQuotientMeasure Γ μ₀) := isHaarMeasure_liftQuotientMeasure Γ μ₀
  (haarScalarFactor μG (liftQuotientMeasure Γ μ₀)) • μ₀

/-- `discreteQuotientHaarMeasure Γ μG` is a Haar measure on `G ⧸ Γ`. -/
@[to_additive isAddHaarMeasure_addDiscreteQuotientHaarMeasure /--
`addDiscreteQuotientHaarMeasure Λ μA` is an additive Haar measure on `A ⧸ Λ`. -/]
theorem isHaarMeasure_discreteQuotientHaarMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μG : Measure G) [IsHaarMeasure μG] :
    IsHaarMeasure (discreteQuotientHaarMeasure Γ μG) := by
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  let μ₀ : Measure (G ⧸ Γ) := Measure.haar
  have : IsHaarMeasure (liftQuotientMeasure Γ μ₀) := isHaarMeasure_liftQuotientMeasure Γ μ₀
  have hc : haarScalarFactor μG (liftQuotientMeasure Γ μ₀) ≠ 0 :=
    (haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  rw [discreteQuotientHaarMeasure]
  exact IsHaarMeasure.nnreal_smul μ₀ hc

/-- **Weil's formula for discrete quotients**: for every measurable `f : G → ℝ≥0∞`,
`∫⁻ x, f x ∂μG = ∫⁻ q : G ⧸ Γ, quotientSum Γ f q ∂(discreteQuotientHaarMeasure Γ μG)`. -/
@[to_additive lintegral_eq_lintegral_addDiscreteQuotientHaarMeasure /-- **Weil's formula for
additive discrete quotients**: for every measurable `f : A → ℝ≥0∞`,
`∫⁻ x, f x ∂μA = ∫⁻ q : A ⧸ Λ, addQuotientSum Λ f q ∂(addDiscreteQuotientHaarMeasure Λ μA)`. -/]
theorem lintegral_eq_lintegral_discreteQuotientHaarMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μG : Measure G) [IsHaarMeasure μG] {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μG =
      ∫⁻ q : G ⧸ Γ, quotientSum Γ f q ∂(discreteQuotientHaarMeasure Γ μG) := by
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  let μ₀ : Measure (G ⧸ Γ) := Measure.haar
  have : IsHaarMeasure (liftQuotientMeasure Γ μ₀) := isHaarMeasure_liftQuotientMeasure Γ μ₀
  have hμG : μG = (haarScalarFactor μG (liftQuotientMeasure Γ μ₀)) • liftQuotientMeasure Γ μ₀ :=
    isMulLeftInvariant_eq_smul μG (liftQuotientMeasure Γ μ₀)
  conv_lhs => rw [hμG]
  rw [lintegral_smul_measure, lintegral_liftQuotientMeasure Γ μ₀ hf,
    discreteQuotientHaarMeasure, lintegral_smul_measure]

/-- **Uniqueness of `discreteQuotientHaarMeasure`**: any Haar measure `μQ` on `G ⧸ Γ` satisfying
Weil's formula for all measurable `f : G → ℝ≥0∞` equals `discreteQuotientHaarMeasure Γ μG`. -/
@[to_additive addDiscreteQuotientHaarMeasure_unique /-- **Uniqueness of
`addDiscreteQuotientHaarMeasure`**: any additive Haar measure `μQ` on `A ⧸ Λ` satisfying Weil's
formula for all measurable `f : A → ℝ≥0∞` equals `addDiscreteQuotientHaarMeasure Λ μA`. -/]
theorem discreteQuotientHaarMeasure_unique (Γ : Subgroup G) [DiscreteTopology Γ]
    (μG : Measure G) [IsHaarMeasure μG] {μQ : Measure (G ⧸ Γ)} [IsHaarMeasure μQ]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ q : G ⧸ Γ, quotientSum Γ f q ∂μQ) :
    μQ = discreteQuotientHaarMeasure Γ μG := by
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  have : IsHaarMeasure (discreteQuotientHaarMeasure Γ μG) :=
    isHaarMeasure_discreteQuotientHaarMeasure Γ μG
  obtain ⟨K, hK_disj⟩ := exists_compact_nhds_one_disjoint_discrete (G := G) Γ
  have hK_meas : MeasurableSet (K : Set G) := K.isCompact.measurableSet
  have hπK_comp : IsCompact ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G)) :=
    K.isCompact.image QuotientGroup.continuous_mk
  have hπK_int : (interior ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G))).Nonempty := by
    obtain ⟨x, hx⟩ := K.interior_nonempty
    exact ⟨QuotientGroup.mk x, interior_maximal (image_mono interior_subset)
      (QuotientGroup.isOpenMap_coe _ isOpen_interior) ⟨x, hx, rfl⟩⟩
  have h1 := hweil ((K : Set G).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator hK_meas)
  have h2 := lintegral_eq_lintegral_discreteQuotientHaarMeasure Γ μG
    (f := (K : Set G).indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hK_meas)
  simp_rw [quotientSum_indicator_eq_image Γ hK_disj,
    lintegral_indicator hπK_comp.measurableSet, setLIntegral_one] at h1 h2
  have heq : μQ ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G)) =
      discreteQuotientHaarMeasure Γ μG ((QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G)) := by
    rw [← h1, h2]
  set c : ℝ≥0 := haarScalarFactor μQ (discreteQuotientHaarMeasure Γ μG)
  have hsmul : μQ = c • discreteQuotientHaarMeasure Γ μG :=
    isMulLeftInvariant_eq_smul μQ (discreteQuotientHaarMeasure Γ μG)
  have hc : (c : ℝ≥0∞) = 1 := by
    let S : Set (G ⧸ Γ) := (QuotientGroup.mk : G → G ⧸ Γ) '' (K : Set G)
    have hmul : (c : ℝ≥0∞) * discreteQuotientHaarMeasure Γ μG S =
        1 * discreteQuotientHaarMeasure Γ μG S := by
      calc
        (c : ℝ≥0∞) * discreteQuotientHaarMeasure Γ μG S
            = (c • discreteQuotientHaarMeasure Γ μG) S := by
              rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
        _ = μQ S := by rw [← hsmul]
        _ = discreteQuotientHaarMeasure Γ μG S := heq
        _ = 1 * discreteQuotientHaarMeasure Γ μG S := (one_mul _).symm
    exact (ENNReal.mul_left_inj
      (measure_pos_of_nonempty_interior _ hπK_int).ne' hπK_comp.measure_lt_top.ne).mp hmul
  rw [hsmul]
  have hc1 : c = 1 := NNReal.coe_injective (by simpa using congrArg ENNReal.toReal hc)
  rw [hc1, one_smul]

/-- `discreteQuotientHaarMeasure Γ μG` satisfies `QuotientMeasureEqMeasurePreimage μG`. -/
@[to_additive addQuotientMeasureEqMeasurePreimage_addDiscreteQuotientHaarMeasure /--
`addDiscreteQuotientHaarMeasure Λ μA` satisfies `AddQuotientMeasureEqMeasurePreimage μA`. -/]
theorem quotientMeasureEqMeasurePreimage_discreteQuotientHaarMeasure (Γ : Subgroup G)
    [DiscreteTopology Γ] (μG : Measure G) [IsHaarMeasure μG] :
    QuotientMeasureEqMeasurePreimage μG (discreteQuotientHaarMeasure Γ μG) := by
  have : Countable Γ := countable_of_discreteTopology Γ
  have : PolishSpace G := polishSpace_of_lca
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (G ⧸ Γ) := QuotientGroup.borelSpace
  refine ⟨fun 𝓕 h𝓕 ↦ ?_⟩
  let π : G → G ⧸ Γ := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  ext U hU
  change discreteQuotientHaarMeasure Γ μG U = Measure.map π (μG.restrict 𝓕) U
  rw [Measure.map_apply hπ hU, Measure.restrict_apply (hπ hU)]
  obtain ⟨𝓕₀, h𝓕₀_sub, h𝓕₀_meas, h𝓕₀_ae⟩ :=
    h𝓕.nullMeasurableSet.exists_measurable_subset_ae_eq
  have h𝓕₀_fd : IsFundamentalDomain Γ.op 𝓕₀ μG := by
    refine
      { nullMeasurableSet := h𝓕₀_meas.nullMeasurableSet
        ae_covers := ?_
        aedisjoint := fun a b hab ↦
          (h𝓕.aedisjoint hab).mono (smul_set_mono h𝓕₀_sub) (smul_set_mono h𝓕₀_sub) }
    have hnull : μG (⋃ γ : Γ.op, γ • (𝓕 \ 𝓕₀)) = 0 := by
      refine measure_iUnion_null fun γ ↦ ?_
      have hsmul : μG (γ • (𝓕 \ 𝓕₀)) = μG (𝓕 \ 𝓕₀) := measure_smul μG γ _
      rw [hsmul]
      exact measure_mono_null (fun x hx ↦ hx) (ae_eq_set.mp h𝓕₀_ae.symm).1
    filter_upwards [h𝓕.ae_covers, compl_mem_ae_iff.mpr hnull] with x ⟨γ, hγ⟩ hx'
    refine ⟨γ, by_contra fun hnot ↦ hx' <| Set.mem_iUnion.mpr ⟨γ⁻¹, ?_⟩⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; exact ⟨hγ, hnot⟩
  have hmeas_int : MeasurableSet (π ⁻¹' U ∩ 𝓕₀) := (hπ hU).inter h𝓕₀_meas
  have h_eq_fd : μG (π ⁻¹' U ∩ 𝓕) = μG (π ⁻¹' U ∩ 𝓕₀) :=
    measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl h𝓕₀_ae.symm)
  rw [h_eq_fd]
  have hweil := lintegral_eq_lintegral_discreteQuotientHaarMeasure Γ μG
    (f := (π ⁻¹' U ∩ 𝓕₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hmeas_int)
  rw [lintegral_indicator hmeas_int, setLIntegral_one] at hweil
  rw [hweil]
  have hae_sum : ∀ᵐ q ∂(discreteQuotientHaarMeasure Γ μG),
      quotientSum Γ ((π ⁻¹' U ∩ 𝓕₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) q =
        U.indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
    let B₁ : Set G := {x | ¬ ∃ γ : Γ.op, γ • x ∈ 𝓕₀}
    let B₂ : Set G := ⋃ (γ₁ : Γ.op) (γ₂ : Γ.op) (_ : γ₁ ≠ γ₂),
      (γ₁⁻¹ • 𝓕₀) ∩ (γ₂⁻¹ • 𝓕₀)
    have hB₁_null : μG B₁ = 0 := ae_iff.mp h𝓕₀_fd.ae_covers
    have hB₂_null : μG B₂ = 0 := by
      refine measure_iUnion_null fun γ₁ ↦ measure_iUnion_null fun γ₂ ↦
        measure_iUnion_null fun hne ↦ ?_
      exact h𝓕₀_fd.aedisjoint (fun h ↦ hne (inv_injective h))
    let B : Set G := B₁ ∪ B₂
    have hB_null : μG B = 0 := measure_union_null hB₁_null hB₂_null
    let E : Set G := toMeasurable μG B
    have hE_meas : MeasurableSet E := measurableSet_toMeasurable μG B
    have hE_null : μG E = 0 := by rw [measure_toMeasurable]; exact hB_null
    have hE_int := lintegral_eq_lintegral_discreteQuotientHaarMeasure Γ μG
      (f := E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hE_meas)
    rw [lintegral_indicator hE_meas, setLIntegral_one, hE_null] at hE_int
    have hae_zero : ∀ᵐ q ∂(discreteQuotientHaarMeasure Γ μG),
        quotientSum Γ (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) q = 0 :=
      (lintegral_eq_zero_iff (measurable_quotientSum Γ (measurable_const.indicator hE_meas))).mp
        hE_int.symm
    filter_upwards [hae_zero] with q hq
    induction q using QuotientGroup.induction_on with
    | H x =>
      have hx_notE : x ∉ E := by
        intro hxE
        have hpos : (1 : ℝ≥0∞) ≤ quotientSum Γ (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (π x) := by
          rw [quotientSum_mk]
          calc
            (1 : ℝ≥0∞) = E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * (1 : Γ).1) := by
              simp [Set.indicator_of_mem hxE]
            _ ≤ ∑' γ : Γ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * γ.1) :=
              le_tsum (fun γ : Γ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * γ.1)) (1 : Γ)
        rw [hq] at hpos
        exact absurd hpos (by simp)
      have hx_notB : x ∉ B := fun hxB ↦ hx_notE (subset_toMeasurable μG B hxB)
      have hx_cov : ∃ γ : Γ.op, γ • x ∈ 𝓕₀ := by
        by_contra h
        exact hx_notB (Or.inl h)
      obtain ⟨γ₀, hγ₀⟩ := hx_cov
      let γ₀' : Γ := ⟨MulOpposite.unop γ₀.1, γ₀.2⟩
      have hγ₀_mem : x * γ₀'.1 ∈ 𝓕₀ := hγ₀
      have huniq : ∀ γ : Γ, x * γ.1 ∈ 𝓕₀ → γ = γ₀' := by
        intro γ hγ
        by_contra hne
        apply hx_notB
        let γop : Γ.op := ⟨MulOpposite.op γ.1, γ.2⟩
        have hne_op : γop ≠ γ₀ := fun heq ↦ hne (Subtype.ext (by
          have h1 : MulOpposite.op γ.1 = γ₀.1 := congrArg Subtype.val heq
          exact congrArg MulOpposite.unop h1))
        refine Or.inr (Set.mem_iUnion.mpr ⟨γop, Set.mem_iUnion.mpr ⟨γ₀,
          Set.mem_iUnion.mpr ⟨hne_op, ?_⟩⟩⟩)
        refine ⟨?_, ?_⟩
        · rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
          exact hγ
        · rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
          exact hγ₀
      by_cases hxU : π x ∈ U
      · rw [Set.indicator_of_mem hxU, quotientSum_mk, tsum_eq_single γ₀']
        · have hqeq : π (x * γ₀'.1) = π x := QuotientGroup.mk_mul_of_mem x γ₀'.2
          have hmem : x * γ₀'.1 ∈ π ⁻¹' U ∩ 𝓕₀ := ⟨by simpa [hqeq] using hxU, hγ₀_mem⟩
          rw [Set.indicator_of_mem hmem]
        · intro γ hγ
          apply Set.indicator_of_notMem
          intro hmem
          exact hγ (huniq γ hmem.2)
      · rw [Set.indicator_of_notMem hxU, quotientSum_mk]
        refine tsum_eq_zero_iff.mpr fun γ ↦ Set.indicator_of_notMem ?_ _
        intro hmem
        have hqeq : π (x * γ.1) = π x := QuotientGroup.mk_mul_of_mem x γ.2
        exact hxU (hqeq ▸ hmem.1)
  rw [lintegral_congr_ae hae_sum, lintegral_indicator hU, setLIntegral_one]

/-- If `𝓕` is a fundamental domain for `Γ.op` acting on `G` with respect to `μG`, then the total
mass of `discreteQuotientHaarMeasure Γ μG` equals `μG 𝓕`. -/
@[to_additive addDiscreteQuotientHaarMeasure_univ_eq_of_isAddFundamentalDomain /-- If `𝓕` is an
additive fundamental domain for `Λ.op` acting on `A` with respect to `μA`, then the total mass of
`addDiscreteQuotientHaarMeasure Λ μA` equals `μA 𝓕`. -/]
theorem discreteQuotientHaarMeasure_univ_eq_of_isFundamentalDomain (Γ : Subgroup G)
    [DiscreteTopology Γ] (μG : Measure G) [IsHaarMeasure μG]
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μG) :
    discreteQuotientHaarMeasure Γ μG Set.univ = μG 𝓕 := by
  have : QuotientMeasureEqMeasurePreimage μG (discreteQuotientHaarMeasure Γ μG) :=
    quotientMeasureEqMeasurePreimage_discreteQuotientHaarMeasure Γ μG
  rw [h𝓕.projection_respects_measure_apply (discreteQuotientHaarMeasure Γ μG) MeasurableSet.univ,
    Set.preimage_univ, Set.univ_inter]

end DiscreteQuotient

/-! ### Section 3: Commutation of Split Kernel and Discrete Quotient -/

section CommutationEquiv

variable {G Q : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup Q] [TopologicalSpace Q]

/-- Given a split short exact sequence `1 → φ.ker → G → Q → 1` with continuous section `s` and a
subgroup `Γ ≤ φ.ker`, the canonical topological group isomorphism
`(G ⧸ Γ.map φ.ker.subtype) ≃ₜ* (φ.ker ⧸ Γ) × Q`. -/
def splitQuotientEquiv (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G) (hs_cont : Continuous s)
    (hs : Function.RightInverse s φ) (Γ : Subgroup φ.ker) :
    (G ⧸ Γ.map φ.ker.subtype) ≃ₜ* (φ.ker ⧸ Γ) × Q where
  toFun := Quotient.lift
    (fun g : G ↦ (QuotientGroup.mk (splitKernelEquiv φ hφ s hs_cont hs g).1, φ g))
    fun g₁ g₂ h12 ↦ by
      have h12' : g₁⁻¹ * g₂ ∈ Γ.map φ.ker.subtype :=
        (QuotientGroup.leftRel_apply (s := Γ.map φ.ker.subtype)).mp h12
      obtain ⟨γ, hγ, hγeq⟩ := h12'
      have hφeq : φ g₁ = φ g₂ := by
        have : φ (g₁⁻¹ * g₂) = 1 := by rw [← hγeq]; exact γ.2
        rw [map_mul, map_inv, inv_mul_eq_one] at this
        exact this
      ext
      · apply QuotientGroup.eq.mpr
        have hval : (((splitKernelEquiv φ hφ s hs_cont hs g₁).1⁻¹ *
            (splitKernelEquiv φ hφ s hs_cont hs g₂).1 : φ.ker) : G) = γ.1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_splitKernelEquiv_fst, hφeq,
            mul_inv_rev, inv_inv]
          rw [mul_assoc (s (φ g₂)), ← mul_assoc g₁⁻¹, ← hγeq]
          simp only [Subgroup.subtype_apply]
          rw [mul_comm (s (φ g₂)), mul_assoc, inv_mul_cancel, mul_one]
        have heq : (splitKernelEquiv φ hφ s hs_cont hs g₁).1⁻¹ *
            (splitKernelEquiv φ hφ s hs_cont hs g₂).1 = γ := Subtype.ext hval
        rwa [heq]
      · exact hφeq
  invFun p := Quotient.lift (fun h : φ.ker ↦ QuotientGroup.mk (h.1 * s p.2))
    (fun h₁ h₂ h12 ↦ by
      have h12' : h₁⁻¹ * h₂ ∈ Γ := (QuotientGroup.leftRel_apply (s := Γ)).mp h12
      apply QuotientGroup.eq.mpr
      refine ⟨h₁⁻¹ * h₂, h12', ?_⟩
      simp only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_inv_rev, mul_assoc (s p.2)⁻¹, ← mul_assoc h₁.1⁻¹,
        mul_comm (s p.2)⁻¹, mul_assoc, mul_inv_cancel, mul_one]) p.1
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      change QuotientGroup.mk ((splitKernelEquiv φ hφ s hs_cont hs g).1.1 * s (φ g)) =
        QuotientGroup.mk g
      simp
  right_inv p := by
    rcases p with ⟨qh, q⟩
    induction qh using QuotientGroup.induction_on with
    | H h =>
      change (QuotientGroup.mk (splitKernelEquiv φ hφ s hs_cont hs (h.1 * s q)).1,
        φ (h.1 * s q)) = (QuotientGroup.mk h, q)
      have hφ_val : φ (h.1 * s q) = q := by
        rw [map_mul, h.2, one_mul, hs q]
      ext
      · apply congrArg QuotientGroup.mk
        ext
        rw [coe_splitKernelEquiv_fst, hφ_val, mul_inv_cancel_right]
      · exact hφ_val
  map_mul' q₁ q₂ := by
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        change (QuotientGroup.mk (splitKernelEquiv φ hφ s hs_cont hs (g₁ * g₂)).1, φ (g₁ * g₂)) =
          (QuotientGroup.mk (splitKernelEquiv φ hφ s hs_cont hs g₁).1 *
            QuotientGroup.mk (splitKernelEquiv φ hφ s hs_cont hs g₂).1, φ g₁ * φ g₂)
        ext
        · rw [map_mul, Prod.fst_mul, QuotientGroup.mk_mul]
        · exact map_mul φ g₁ g₂
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk (Γ.map φ.ker.subtype)).continuous_iff]
    exact (QuotientGroup.continuous_mk.comp
      (continuous_fst.comp (splitKernelEquiv φ hφ s hs_cont hs).continuous)).prodMk hφ
  continuous_invFun := by
    have hq₁ : IsOpenQuotientMap (QuotientGroup.mk : φ.ker → φ.ker ⧸ Γ) :=
      QuotientGroup.isOpenQuotientMap_mk
    have hq₂ : IsOpenQuotientMap (id : Q → Q) := IsOpenQuotientMap.id
    have hq := hq₁.prodMap hq₂
    rw [← hq.continuous_comp_iff]
    exact QuotientGroup.continuous_mk.comp
      ((continuous_subtype_val.comp continuous_fst).mul (hs_cont.comp continuous_snd))

@[simp]
theorem splitQuotientEquiv_mk (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G)
    (hs_cont : Continuous s) (hs : Function.RightInverse s φ) (Γ : Subgroup φ.ker) (g : G) :
    splitQuotientEquiv φ hφ s hs_cont hs Γ (QuotientGroup.mk g) =
      (QuotientGroup.mk (splitKernelEquiv φ hφ s hs_cont hs g).1, φ g) := by
  rw [splitQuotientEquiv]
  rfl

@[simp]
theorem splitQuotientEquiv_symm_mk (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G)
    (hs_cont : Continuous s) (hs : Function.RightInverse s φ) (Γ : Subgroup φ.ker)
    (h : φ.ker) (q : Q) :
    (splitQuotientEquiv φ hφ s hs_cont hs Γ).symm (QuotientGroup.mk h, q) =
      QuotientGroup.mk (h.1 * s q) := by
  rw [splitQuotientEquiv]
  rfl

/-- Given `φ : G →* Q` and `Γ ≤ φ.ker`, the descended homomorphism
`G ⧸ Γ.map φ.ker.subtype →* Q`. -/
def quotientLiftHom (φ : G →* Q) (Γ : Subgroup φ.ker) :
    G ⧸ Γ.map φ.ker.subtype →* Q :=
  QuotientGroup.lift (Γ.map φ.ker.subtype) φ (by rintro _ ⟨h, _, rfl⟩; exact h.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Q] in
@[simp]
theorem quotientLiftHom_mk (φ : G →* Q) (Γ : Subgroup φ.ker) (g : G) :
    quotientLiftHom φ Γ (QuotientGroup.mk g) = φ g := by
  rw [quotientLiftHom]
  rfl

omit [IsTopologicalGroup G] in
/-- Continuity of `quotientLiftHom`. -/
theorem continuous_quotientLiftHom (φ : G →* Q) (hφ : Continuous φ) (Γ : Subgroup φ.ker) :
    Continuous (quotientLiftHom φ Γ) :=
  (QuotientGroup.isQuotientMap_mk (Γ.map φ.ker.subtype)).continuous_iff.mpr hφ

/-- The canonical topological group isomorphism between `φ.ker ⧸ Γ` and the kernel of
`quotientLiftHom φ Γ`. -/
def quotientKerEquiv (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G) (hs_cont : Continuous s)
    (hs : Function.RightInverse s φ) (Γ : Subgroup φ.ker) :
    φ.ker ⧸ Γ ≃ₜ* (quotientLiftHom φ Γ).ker :=
  let E := splitQuotientEquiv φ hφ s hs_cont hs Γ
  have hmem : ∀ qh : φ.ker ⧸ Γ, E.symm (qh, 1) ∈ (quotientLiftHom φ Γ).ker := fun qh ↦ by
    refine Quotient.inductionOn qh fun h ↦ ?_
    change quotientLiftHom φ Γ (E.symm (QuotientGroup.mk h, 1)) = 1
    rw [splitQuotientEquiv_symm_mk, quotientLiftHom_mk, map_mul, map_one, map_one, mul_one]
    exact h.2
  { toFun := fun qh ↦ ⟨E.symm (qh, 1), hmem qh⟩
    invFun := fun k ↦ (E k.1).1
    left_inv := fun qh ↦ by
      change (E (E.symm (qh, 1))).1 = qh
      rw [E.apply_symm_apply]
    right_inv := fun k ↦ by
      rcases k with ⟨q, hq⟩
      apply Subtype.ext
      change E.symm ((E q).1, 1) = q
      have hsnd : (E q).2 = 1 := by
        revert hq
        refine Quotient.inductionOn q fun g hq ↦ ?_
        change (E (QuotientGroup.mk g)).2 = 1
        rw [splitQuotientEquiv_mk]
        exact hq
      have hpair : ((E q).1, (1 : Q)) = E q := Prod.ext rfl hsnd.symm
      rw [hpair, E.symm_apply_apply]
    map_mul' := fun q₁ q₂ ↦ by
      apply Subtype.ext
      change E.symm (q₁ * q₂, 1) = E.symm (q₁, 1) * E.symm (q₂, 1)
      rw [← map_mul, Prod.mk_mul_mk, mul_one]
    continuous_toFun :=
      (E.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    continuous_invFun := continuous_fst.comp (E.continuous.comp continuous_subtype_val) }

@[simp]
theorem coe_quotientKerEquiv_apply (φ : G →* Q) (hφ : Continuous φ) (s : Q →* G)
    (hs_cont : Continuous s) (hs : Function.RightInverse s φ) (Γ : Subgroup φ.ker)
    (qh : φ.ker ⧸ Γ) :
    ((quotientKerEquiv φ hφ s hs_cont hs Γ qh : G ⧸ Γ.map φ.ker.subtype)) =
      (splitQuotientEquiv φ hφ s hs_cont hs Γ).symm (qh, 1) := by
  rw [quotientKerEquiv]
  rfl

end CommutationEquiv

section CommutationHaar

variable {G Q : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **Commutation of split kernel and discrete quotient**: if `1 → φ.ker → G → Q → 1` splits via
a continuous section `s : Q →* G`, and `Γ ≤ φ.ker` is a discrete subgroup, then pushing forward
`discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG` along `splitQuotientEquiv` yields the
product of `discreteQuotientHaarMeasure Γ (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ)`
and `μQ`. -/
theorem map_splitQuotientEquiv_discreteQuotientHaarMeasure (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (Γ : Subgroup φ.ker) [DiscreteTopology Γ]
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] :
    have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
    have : SecondCountableTopology φ.ker := Subtype.secondCountableTopology (φ.ker : Set G)
    have : DiscreteTopology (Γ.map φ.ker.subtype) := discreteTopology_map_subtype φ Γ
    have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
      isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
    (discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG).map
      (splitQuotientEquiv φ hφ s hs_cont hs Γ) =
      (discreteQuotientHaarMeasure Γ
        (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ)).prod μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : DiscreteTopology (Γ.map φ.ker.subtype) := discreteTopology_map_subtype φ Γ
  have : PolishSpace G := polishSpace_of_lca
  have : PolishSpace φ.ker := polishSpace_of_lca
  have : IsClosed (Γ : Set φ.ker) := Subgroup.isClosed_of_discreteTopology
  have : IsClosed ((Γ.map φ.ker.subtype : Subgroup G) : Set G) :=
    Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (φ.ker ⧸ Γ) := QuotientGroup.borelSpace
  have : BorelSpace (G ⧸ Γ.map φ.ker.subtype) := QuotientGroup.borelSpace
  let μH := splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  have : IsHaarMeasure μH := isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  let μHbar := discreteQuotientHaarMeasure Γ μH
  have : IsHaarMeasure μHbar := isHaarMeasure_discreteQuotientHaarMeasure Γ μH
  let μGbar := discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG
  have : IsHaarMeasure μGbar :=
    isHaarMeasure_discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG
  have : IsHaarMeasure (μHbar.prod μQ) := Measure.prod.instIsHaarMeasure _ _
  let E := splitQuotientEquiv φ hφ s hs_cont hs Γ
  let ν : Measure (G ⧸ Γ.map φ.ker.subtype) := (μHbar.prod μQ).map E.symm
  have : IsHaarMeasure ν := E.symm.isHaarMeasure_map (μHbar.prod μQ)
  have hν_eq : ν = μGbar := by
    apply discreteQuotientHaarMeasure_unique (Γ.map φ.ker.subtype) μG
    intro f hf
    have hq_meas : Measurable (quotientSum (Γ.map φ.ker.subtype) f) :=
      measurable_quotientSum (Γ.map φ.ker.subtype) hf
    have hEsymm : Measurable (E.symm : (φ.ker ⧸ Γ) × Q → G ⧸ Γ.map φ.ker.subtype) :=
      E.symm.continuous.measurable
    change ∫⁻ x, f x ∂μG =
      ∫⁻ q, quotientSum (Γ.map φ.ker.subtype) f q ∂((μHbar.prod μQ).map (E.symm : _ → _))
    rw [lintegral_map hq_meas hEsymm,
      lintegral_prod_symm (fun p : (φ.ker ⧸ Γ) × Q ↦
        quotientSum (Γ.map φ.ker.subtype) f (E.symm p)) (hq_meas.comp hEsymm).aemeasurable]
    rw [lintegral_eq_lintegral_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ hf]
    refine lintegral_congr fun q ↦ ?_
    have hfq : Measurable (fun h : φ.ker ↦ f (h.1 * s q)) :=
      hf.comp ((continuous_subtype_val.mul continuous_const).measurable)
    rw [lintegral_eq_lintegral_discreteQuotientHaarMeasure Γ μH hfq]
    refine lintegral_congr fun qh ↦ ?_
    induction qh using QuotientGroup.induction_on with
    | H h =>
      rw [splitQuotientEquiv_symm_mk, quotientSum_mk, quotientSum_mk]
      have hmem_ker : ∀ g : Γ.map φ.ker.subtype, g.1 ∈ φ.ker := fun g ↦
        let ⟨k, _, hk⟩ := g.2; hk ▸ k.2
      have hmem_Γ : ∀ g : Γ.map φ.ker.subtype, (⟨g.1, hmem_ker g⟩ : φ.ker) ∈ Γ := fun g ↦ by
        obtain ⟨k, hk, heq⟩ := g.2
        rwa [show (⟨g.1, hmem_ker g⟩ : φ.ker) = k from Subtype.ext heq.symm]
      let eΓ : Γ ≃ Γ.map φ.ker.subtype :=
        { toFun := fun γ ↦ ⟨γ.1.1, ⟨γ.1, γ.2, rfl⟩⟩
          invFun := fun g ↦ ⟨⟨g.1, hmem_ker g⟩, hmem_Γ g⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
      rw [← eΓ.tsum_eq (fun g : Γ.map φ.ker.subtype ↦ f ((h.1 * s q) * g.1))]
      refine tsum_congr fun γ ↦ congrArg f ?_
      change (h.1 * γ.1.1) * s q = (h.1 * s q) * γ.1.1
      rw [mul_assoc, mul_comm γ.1.1 (s q), ← mul_assoc]
  change μGbar.map E = μHbar.prod μQ; rw [← hν_eq]
  change ((μHbar.prod μQ).map (E.symm : _ → _)).map (E : _ → _) = μHbar.prod μQ
  rw [Measure.map_map (f := (E.symm : _ → _)) (g := (E : _ → _))
    E.continuous.measurable E.symm.continuous.measurable,
    show ((E : _ → _) ∘ (E.symm : _ → _)) = id from funext E.apply_symm_apply, Measure.map_id]

/-- **Commutation of split kernel and discrete quotient** stated directly as an equality between
`discreteQuotientHaarMeasure Γ (splitKernelHaarMeasure ...)` and `splitKernelHaarMeasure` of
`discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG`, transported along `quotientKerEquiv`. -/
theorem discreteQuotientHaarMeasure_splitKernelHaarMeasure_eq (φ : G →* Q) (hφ : Continuous φ)
    (s : Q →* G) (hs_cont : Continuous s) (hs : Function.RightInverse s φ)
    (Γ : Subgroup φ.ker) [DiscreteTopology Γ]
    (μG : Measure G) (μQ : Measure Q) [IsHaarMeasure μG] [IsHaarMeasure μQ] :
    have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
    have : SecondCountableTopology φ.ker := Subtype.secondCountableTopology (φ.ker : Set G)
    have : DiscreteTopology (Γ.map φ.ker.subtype) := discreteTopology_map_subtype φ Γ
    have : PolishSpace G := polishSpace_of_lca
    have : IsClosed ((Γ.map φ.ker.subtype : Subgroup G) : Set G) :=
      Subgroup.isClosed_of_discreteTopology
    have : BorelSpace (G ⧸ Γ.map φ.ker.subtype) := QuotientGroup.borelSpace
    have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
      isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
    have : IsHaarMeasure (discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG) :=
      isHaarMeasure_discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG
    (discreteQuotientHaarMeasure Γ
      (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ)).map
        (quotientKerEquiv φ hφ s hs_cont hs Γ) =
      splitKernelHaarMeasure (quotientLiftHom φ Γ) (continuous_quotientLiftHom φ hφ Γ)
        ((QuotientGroup.mk' (Γ.map φ.ker.subtype)).comp s)
        (QuotientGroup.continuous_mk.comp hs_cont)
        (fun q ↦ by rw [MonoidHom.comp_apply, QuotientGroup.coe_mk', quotientLiftHom_mk, hs q])
        (discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG) μQ := by
  have : LocallyCompactSpace φ.ker := (isClosed_ker_of_continuous φ hφ).locallyCompactSpace
  have : SecondCountableTopology φ.ker := secondCountableTopology_subgroup φ.ker
  have : DiscreteTopology (Γ.map φ.ker.subtype) := discreteTopology_map_subtype φ Γ
  have : PolishSpace G := polishSpace_of_lca
  have : PolishSpace φ.ker := polishSpace_of_lca
  have : IsClosed (Γ : Set φ.ker) := Subgroup.isClosed_of_discreteTopology
  have : IsClosed ((Γ.map φ.ker.subtype : Subgroup G) : Set G) :=
    Subgroup.isClosed_of_discreteTopology
  have : BorelSpace (φ.ker ⧸ Γ) := QuotientGroup.borelSpace
  have : BorelSpace (G ⧸ Γ.map φ.ker.subtype) := QuotientGroup.borelSpace
  let φ' := quotientLiftHom φ Γ
  have hφ' : Continuous φ' := continuous_quotientLiftHom φ hφ Γ
  let s' := (QuotientGroup.mk' (Γ.map φ.ker.subtype)).comp s
  have hs'_cont : Continuous s' := QuotientGroup.continuous_mk.comp hs_cont
  have hs' : Function.RightInverse s' φ' := fun q ↦ by
    change quotientLiftHom φ Γ (QuotientGroup.mk (s q)) = q
    rw [quotientLiftHom_mk, hs q]
  let ι := quotientKerEquiv φ hφ s hs_cont hs Γ
  have : IsHaarMeasure (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ) :=
    isHaarMeasure_splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ
  have : IsHaarMeasure (discreteQuotientHaarMeasure Γ
      (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ)) :=
    isHaarMeasure_discreteQuotientHaarMeasure Γ _
  have : IsHaarMeasure (discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG) :=
    isHaarMeasure_discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG
  have : LocallyCompactSpace φ'.ker := (isClosed_ker_of_continuous φ' hφ').locallyCompactSpace
  have : SecondCountableTopology φ'.ker := secondCountableTopology_subgroup φ'.ker
  have : IsHaarMeasure ((discreteQuotientHaarMeasure Γ
      (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ)).map ι) :=
    ι.isHaarMeasure_map _
  change (discreteQuotientHaarMeasure Γ
      (splitKernelHaarMeasure φ hφ s hs_cont hs μG μQ)).map ι =
    splitKernelHaarMeasure φ' hφ' s' hs'_cont hs'
      (discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG) μQ
  apply splitKernelHaarMeasure_unique_of_map_eq φ' hφ' s' hs'_cont hs'
    (discreteQuotientHaarMeasure (Γ.map φ.ker.subtype) μG) μQ
  have hcomp : (splitKernelEquiv φ' hφ' s' hs'_cont hs' : G ⧸ Γ.map φ.ker.subtype → φ'.ker × Q) =
      (Prod.map ι id) ∘ (splitQuotientEquiv φ hφ s hs_cont hs Γ) := by
    ext q
    · induction q using QuotientGroup.induction_on with
      | H g =>
        change ((splitKernelEquiv φ' hφ' s' hs'_cont hs' (QuotientGroup.mk g)).1 :
            G ⧸ Γ.map φ.ker.subtype) =
          (ι (splitQuotientEquiv φ hφ s hs_cont hs Γ (QuotientGroup.mk g)).1 :
            G ⧸ Γ.map φ.ker.subtype)
        rw [coe_splitKernelEquiv_fst, splitQuotientEquiv_mk, coe_quotientKerEquiv_apply,
          splitQuotientEquiv_symm_mk]
        change QuotientGroup.mk g * (QuotientGroup.mk (s (quotientLiftHom φ Γ
            (QuotientGroup.mk g))))⁻¹ =
          QuotientGroup.mk ((splitKernelEquiv φ hφ s hs_cont hs g).1.1 * s 1)
        simp [quotientLiftHom_mk, map_one, mul_one, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · induction q using QuotientGroup.induction_on with
      | H g =>
        change (splitKernelEquiv φ' hφ' s' hs'_cont hs' (QuotientGroup.mk g)).2 =
          (splitQuotientEquiv φ hφ s hs_cont hs Γ (QuotientGroup.mk g)).2
        rw [splitKernelEquiv_snd, splitQuotientEquiv_mk, quotientLiftHom_mk]
  rw [hcomp, ← Measure.map_map (f := (splitQuotientEquiv φ hφ s hs_cont hs Γ : _ → _))
      (g := Prod.map (ι : _ → _) id)
      (ι.continuous.prodMap continuous_id).measurable
      (splitQuotientEquiv φ hφ s hs_cont hs Γ).continuous.measurable,
    map_splitQuotientEquiv_discreteQuotientHaarMeasure φ hφ s hs_cont hs Γ μG μQ,
    ← Measure.map_prod_map (f := (ι : _ → _)) (g := id) _ _ ι.continuous.measurable measurable_id,
    Measure.map_id]

end CommutationHaar

end AdelicAnalysis
