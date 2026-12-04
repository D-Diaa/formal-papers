module

public import PaperLib.GroupTheory.BoundedCohomology.AmenableQuotient
public import PaperLib.GroupTheory.GroupCohomology.FiveTerm

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction

/-!
# Non-Extendable Homogeneous Quasimorphisms and Second Real Cohomology of Free Abelian Groups

Degree-`2` ordinary inflation–restriction under `Subsingleton (Additive N →+ ℝ)`, the canonical
cohomological embedding `HQM(N)^G / i*(HQM(G)) →ₗ[ℝ] H²(G ⧸ N, ℝ)` across discrete amenable
quotients, and the explicit computation `H²(ℤⁿ, ℝ) ≃ₗ[ℝ] ℝ^{n(n-1)/2}`.

## Main declarations

* `groupCohomology.restrictionTwoMap`,
  `groupCohomology.comparisonMap_boundedCohomologyRestriction_two`,
  `groupCohomology.inflationTwoMap`, `groupCohomology.inflationTwoMap_injective`,
  `groupCohomology.range_inflationTwoMap_eq_ker_restrictionTwoMap`,
  `groupCohomology.inflationTwoEquivKerRestriction`.
* `groupCohomology.nonExtendableHQMQuotient`, `groupCohomology.conjInvariantHQMToH2`,
  `groupCohomology.ker_conjInvariantHQMToH2`, `groupCohomology.range_conjInvariantHQMToH2`,
  `groupCohomology.nonExtendableHQMEquivInterRange`,
  `groupCohomology.nonExtendableHQMToH2Quotient`,
  `groupCohomology.nonExtendableHQMToH2Quotient_injective`,
  `groupCohomology.nonExtendableHQMToH2OfSurjective`,
  `groupCohomology.nonExtendableHQMToH2OfSurjective_injective`.
* `groupCohomology.freeAbelianGen`, `groupCohomology.freeAbelianBilinearCocycle`,
  `groupCohomology.h2FreeAbelianLinearEquiv`, `groupCohomology.instModuleFiniteH2FreeAbelian`,
  `groupCohomology.instModuleFreeH2FreeAbelian`,
  `groupCohomology.finrank_groupCohomology_two_freeAbelian`,
  `groupCohomology.nontrivial_groupCohomology_two_freeAbelian_two`.
-/

@[expose] public section

open CategoryTheory Finset

namespace groupCohomology

/-! ### 1. Ordinary Degree-2 Inflation–Restriction Isomorphism (`H¹(N, ℝ) = 0`) -/

section OrdinaryInflationRestriction

variable {G : Type} [Group G] (N : Subgroup G)

/-- Degree-`2` ordinary restriction map `H²(G, ℝ) →ₗ[ℝ] H²(N, ℝ)` for trivial real coefficients. -/
noncomputable def restrictionTwoMap :
    groupCohomology (Rep.trivial ℝ G ℝ) 2 →ₗ[ℝ] groupCohomology (Rep.trivial ℝ N ℝ) 2 :=
  (groupCohomology.map N.subtype (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
    Rep.res N.subtype (Rep.trivial ℝ G ℝ) ⟶ Rep.trivial ℝ N ℝ) 2).hom

/-- Definitional unfolding of `restrictionTwoMap`. -/
theorem restrictionTwoMap_def :
    restrictionTwoMap N = (groupCohomology.map N.subtype (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.res N.subtype (Rep.trivial ℝ G ℝ) ⟶ Rep.trivial ℝ N ℝ) 2).hom := rfl

/-- `comparisonMap` intertwines `boundedCohomologyRestriction N 2` and `restrictionTwoMap N`. -/
theorem comparisonMap_boundedCohomologyRestriction_two
    (α : BoundedCohomology (Representation.trivial ℝ G ℝ) 2) :
    comparisonMap (Representation.trivial ℝ N ℝ) 2 (boundedCohomologyRestriction N 2 α) =
      restrictionTwoMap N (comparisonMap (Representation.trivial ℝ G ℝ) 2 α) :=
  comparisonMap_boundedCohomologyPullback N.subtype 2 α

private lemma isZero_H1_of_subsingleton_addHom (hN : Subsingleton (Additive N →+ ℝ)) :
    Limits.IsZero (groupCohomology (Rep.trivial ℝ N ℝ) 1) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  have hsub : Subsingleton (groupCohomology (Rep.trivial ℝ N ℝ) 1) :=
    (H1IsoOfIsTrivial (Rep.trivial ℝ N ℝ)).toLinearEquiv.toEquiv.subsingleton
  exact hsub.elim x 0

variable [N.Normal]

/-- Degree-`2` ordinary inflation map `H²(G ⧸ N, ℝ) →ₗ[ℝ] H²(G, ℝ)` for trivial `ℝ`-modules. -/
noncomputable def inflationTwoMap :
    groupCohomology (Rep.trivial ℝ (G ⧸ N) ℝ) 2 →ₗ[ℝ] groupCohomology (Rep.trivial ℝ G ℝ) 2 :=
  (groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
    Rep.res (QuotientGroup.mk' N) (Rep.trivial ℝ (G ⧸ N) ℝ) ⟶ Rep.trivial ℝ G ℝ) 2).hom

/-- Definitional unfolding of `inflationTwoMap`. -/
theorem inflationTwoMap_def :
    inflationTwoMap N =
      (groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
        Rep.res (QuotientGroup.mk' N) (Rep.trivial ℝ (G ⧸ N) ℝ) ⟶ Rep.trivial ℝ G ℝ) 2).hom :=
  rfl

/-- Under `Subsingleton (Additive N →+ ℝ)`, `inflationTwoMap N : H²(G ⧸ N, ℝ) → H²(G, ℝ)` is
injective. -/
theorem inflationTwoMap_injective (hN : Subsingleton (Additive N →+ ℝ)) :
    Function.Injective (inflationTwoMap N) := by
  let φ : Rep.res (QuotientGroup.mk' N) (Rep.trivial ℝ (G ⧸ N) ℝ) ⟶ Rep.trivial ℝ G ℝ :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hφ_range : LinearMap.range φ.hom.toLinearMap = Representation.invariants
      ((Rep.trivial ℝ G ℝ).ρ.comp (QuotientGroup.mk' N).ker.subtype) := by
    ext r; simp only [LinearMap.mem_range, Representation.mem_invariants, φ]
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨r, rfl⟩⟩
  exact TauCeti.groupCohomology.map_succ_injective_of_extension (A := Rep.trivial ℝ G ℝ)
    (π := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) (φ := φ) Function.injective_id
    hφ_range (ι := N.subtype) Subtype.val_injective
    (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']) (ψ := 𝟙 (Rep.trivial ℝ N ℝ))
    Function.bijective_id 1 fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; exact isZero_H1_of_subsingleton_addHom N hN

/-- Under `Subsingleton (Additive N →+ ℝ)`, `range(inflationTwoMap N) = ker(restrictionTwoMap N)`.
-/
theorem range_inflationTwoMap_eq_ker_restrictionTwoMap (hN : Subsingleton (Additive N →+ ℝ)) :
    LinearMap.range (inflationTwoMap N) = LinearMap.ker (restrictionTwoMap N) := by
  let φ : Rep.res (QuotientGroup.mk' N) (Rep.trivial ℝ (G ⧸ N) ℝ) ⟶ Rep.trivial ℝ G ℝ :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hφ_range : LinearMap.range φ.hom.toLinearMap = Representation.invariants
      ((Rep.trivial ℝ G ℝ).ρ.comp (QuotientGroup.mk' N).ker.subtype) := by
    ext r; simp only [LinearMap.mem_range, Representation.mem_invariants, φ]
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨r, rfl⟩⟩
  exact TauCeti.groupCohomology.range_map_succ_eq_ker_map_succ (A := Rep.trivial ℝ G ℝ)
    (π := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) (φ := φ) Function.injective_id
    hφ_range (ι := N.subtype) Subtype.val_injective
    (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']) (ψ := 𝟙 (Rep.trivial ℝ N ℝ))
    Function.bijective_id 1 fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; exact isZero_H1_of_subsingleton_addHom N hN

/-- Under `Subsingleton (Additive N →+ ℝ)`, inflation induces an `ℝ`-linear isomorphism
`H²(G ⧸ N, ℝ) ≃ₗ[ℝ] ker(i* : H²(G, ℝ) → H²(N, ℝ))`. -/
noncomputable def inflationTwoEquivKerRestriction (hN : Subsingleton (Additive N →+ ℝ)) :
    groupCohomology (Rep.trivial ℝ (G ⧸ N) ℝ) 2 ≃ₗ[ℝ] LinearMap.ker (restrictionTwoMap N) :=
  (LinearEquiv.ofInjective (inflationTwoMap N) (inflationTwoMap_injective N hN)).trans
    (LinearEquiv.ofEq _ _ (range_inflationTwoMap_eq_ker_restrictionTwoMap N hN))

/-- Definitional unfolding of `inflationTwoEquivKerRestriction`. -/
theorem inflationTwoEquivKerRestriction_def (hN : Subsingleton (Additive N →+ ℝ)) :
    inflationTwoEquivKerRestriction N hN =
      (LinearEquiv.ofInjective (inflationTwoMap N) (inflationTwoMap_injective N hN)).trans
        (LinearEquiv.ofEq _ _ (range_inflationTwoMap_eq_ker_restrictionTwoMap N hN)) := rfl

/-- Coercing `inflationTwoEquivKerRestriction N hN x` recovers `inflationTwoMap N x`. -/
@[simp, grind =] theorem coe_inflationTwoEquivKerRestriction_apply
    (hN : Subsingleton (Additive N →+ ℝ)) (x : groupCohomology (Rep.trivial ℝ (G ⧸ N) ℝ) 2) :
    (inflationTwoEquivKerRestriction N hN x : groupCohomology (Rep.trivial ℝ G ℝ) 2) =
      inflationTwoMap N x := rfl

end OrdinaryInflationRestriction

/-! ### 2. Embedding of Non-Extendable Homogeneous Quasimorphisms -/

section NonExtendableHQM

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

/-- Quotient vector space `HQM(N)^G / i*(HQM(G))` of `G`-invariant homogeneous quasimorphisms on
`N` modulo those extending to `G`. -/
abbrev nonExtendableHQMQuotient : Type :=
  (conjInvariantHQM N : Type) ⧸ LinearMap.range (hqmRestrictionMap N)

/-- Definitional unfolding of `nonExtendableHQMQuotient`. -/
theorem nonExtendableHQMQuotient_def :
    nonExtendableHQMQuotient N =
      ((conjInvariantHQM N : Type) ⧸ LinearMap.range (hqmRestrictionMap N)) := rfl

/-- Canonical `ℝ`-linear map `HQM(N)^G →ₗ[ℝ] H²(G, ℝ)` sending `φ` to `comp²((i_b*)⁻¹(δ(φ)))`. -/
noncomputable def conjInvariantHQMToH2
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] :
    conjInvariantHQM N →ₗ[ℝ] groupCohomology (Rep.trivial ℝ G ℝ) 2 :=
  (comparisonMap (Representation.trivial ℝ G ℝ) 2).comp
    ((boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N).symm.toLinearMap.comp
      (hqmDefectMapConjInvariants N))

/-- Definitional unfolding of `conjInvariantHQMToH2`. -/
theorem conjInvariantHQMToH2_def
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)] :
    conjInvariantHQMToH2 N = (comparisonMap (Representation.trivial ℝ G ℝ) 2).comp
      ((boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N).symm.toLinearMap.comp
        (hqmDefectMapConjInvariants N)) := rfl

/-- Pointwise evaluation of `conjInvariantHQMToH2 N` on `φ : conjInvariantHQM N`. -/
@[simp, grind =] theorem conjInvariantHQMToH2_apply
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (φ : conjInvariantHQM N) :
    conjInvariantHQMToH2 N φ =
      comparisonMap (Representation.trivial ℝ G ℝ) 2
        ((boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N).symm
          (hqmDefectMapConjInvariants N φ)) := rfl

/-- Kernel of `conjInvariantHQMToH2 N` equals `range(hqmRestrictionMap N)` under
`Subsingleton (Additive N →+ ℝ)`. -/
theorem ker_conjInvariantHQMToH2
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    LinearMap.ker (conjInvariantHQMToH2 N) = LinearMap.range (hqmRestrictionMap N) := by
  ext φ; rw [LinearMap.mem_ker, LinearMap.mem_range, conjInvariantHQMToH2_def, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  set e := boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N
  constructor
  · intro h0
    have hmem : e.symm (hqmDefectMapConjInvariants N φ) ∈ LinearMap.range (hqmDefectMap G) := by
      rw [range_hqmDefectMap_eq_ker_comparisonMap G]; exact h0
    rcases hmem with ⟨ψ, hψ⟩; refine ⟨ψ, ?_⟩
    apply hqmDefectMapConjInvariants_injective_of_subsingleton_addHom N hN
    rw [← boundedCohomologyRestrictionToConjInvariants_hqmDefectMap N ψ,
      ← boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient_apply N, hψ,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨ψ, rfl⟩
    have hinv : e.symm (hqmDefectMapConjInvariants N (hqmRestrictionMap N ψ)) =
        hqmDefectMap G ψ := e.injective <| by
      rw [LinearEquiv.apply_symm_apply,
        boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient_apply,
        boundedCohomologyRestrictionToConjInvariants_hqmDefectMap]
    rw [hinv, comparisonMap_hqmDefectMap]

/-- Range of `conjInvariantHQMToH2 N` equals `range(comp²_G) ⊓ range(q*)` under
`Subsingleton (Additive N →+ ℝ)`. -/
theorem range_conjInvariantHQMToH2
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    LinearMap.range (conjInvariantHQMToH2 N) =
      LinearMap.range (comparisonMap (Representation.trivial ℝ G ℝ) 2) ⊓
        LinearMap.range (inflationTwoMap N) := by
  rw [range_inflationTwoMap_eq_ker_restrictionTwoMap N hN]
  set e := boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient N
  ext x; rw [LinearMap.mem_range, Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨⟨e.symm (hqmDefectMapConjInvariants N φ), rfl⟩, ?_⟩
    rw [conjInvariantHQMToH2_def, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, ← comparisonMap_boundedCohomologyRestriction_two N,
      show boundedCohomologyRestriction N 2 (e.symm (hqmDefectMapConjInvariants N φ)) =
        (hqmDefectMapConjInvariants N φ).1 from
        congrArg Subtype.val (e.apply_symm_apply (hqmDefectMapConjInvariants N φ)),
      range_hqmDefectMapConjInvariants_le_ker_comparisonMap N φ]
  · rintro ⟨⟨α, rfl⟩, hres0⟩
    have hcompN : comparisonMap (Representation.trivial ℝ N ℝ) 2 (e α).1 = 0 := by
      rw [boundedCohomologyTwoEquivConjInvariantsOfAmenableQuotient_apply,
        coe_boundedCohomologyRestrictionToConjInvariants_apply,
        comparisonMap_boundedCohomologyRestriction_two N, hres0]
    obtain ⟨φ, hφ⟩ :=
      (range_hqmDefectMapConjInvariants_eq_ker_comparisonMap_of_subsingleton_addHom N hN (e α)).mp
        hcompN
    refine ⟨φ, ?_⟩
    rw [conjInvariantHQMToH2_def, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, hφ, LinearEquiv.symm_apply_apply]

/-- Canonical `ℝ`-linear isomorphism between `HQM(N)^G / i*(HQM(G))` and
`range(comp²_G) ⊓ range(q*) ⊆ H²(G, ℝ)` when `G ⧸ N` is discrete amenable and
`Subsingleton (Additive N →+ ℝ)`. -/
noncomputable def nonExtendableHQMEquivInterRange
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    nonExtendableHQMQuotient N ≃ₗ[ℝ]
      (LinearMap.range (comparisonMap (Representation.trivial ℝ G ℝ) 2) ⊓
        LinearMap.range (inflationTwoMap N) :
          Submodule ℝ (groupCohomology (Rep.trivial ℝ G ℝ) 2)) :=
  (Submodule.quotEquivOfEq _ _ (ker_conjInvariantHQMToH2 N hN).symm).trans
    ((conjInvariantHQMToH2 N).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (range_conjInvariantHQMToH2 N hN)))

/-- Definitional unfolding of `nonExtendableHQMEquivInterRange`. -/
theorem nonExtendableHQMEquivInterRange_def
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    nonExtendableHQMEquivInterRange N hN =
      (Submodule.quotEquivOfEq _ _ (ker_conjInvariantHQMToH2 N hN).symm).trans
        ((conjInvariantHQMToH2 N).quotKerEquivRange.trans
          (LinearEquiv.ofEq _ _ (range_conjInvariantHQMToH2 N hN))) := rfl

/-- Evaluation of `nonExtendableHQMEquivInterRange N hN` on a coset `Submodule.Quotient.mk φ`. -/
@[simp, grind =] theorem coe_nonExtendableHQMEquivInterRange_mk
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) (φ : conjInvariantHQM N) :
    (nonExtendableHQMEquivInterRange N hN (Submodule.Quotient.mk φ) :
      groupCohomology (Rep.trivial ℝ G ℝ) 2) = conjInvariantHQMToH2 N φ := rfl

/-- Submodule inclusion `range(comp²_G) ⊓ range(q*) ≤ ker(i*)` under
`Subsingleton (Additive N →+ ℝ)`. -/
theorem interRange_le_ker_restrictionTwoMap (hN : Subsingleton (Additive N →+ ℝ)) :
    LinearMap.range (comparisonMap (Representation.trivial ℝ G ℝ) 2) ⊓
      LinearMap.range (inflationTwoMap N) ≤ LinearMap.ker (restrictionTwoMap N) := by
  rw [← range_inflationTwoMap_eq_ker_restrictionTwoMap N hN]; exact inf_le_right

/-- Canonical `ℝ`-linear map `HQM(N)^G / i*(HQM(G)) →ₗ[ℝ] H²(G ⧸ N, ℝ)` obtained by lifting
`nonExtendableHQMEquivInterRange` back through degree-`2` inflation. -/
noncomputable def nonExtendableHQMToH2Quotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    nonExtendableHQMQuotient N →ₗ[ℝ] groupCohomology (Rep.trivial ℝ (G ⧸ N) ℝ) 2 :=
  (inflationTwoEquivKerRestriction N hN).symm.toLinearMap.comp
    ((Submodule.inclusion (interRange_le_ker_restrictionTwoMap N hN)).comp
      (nonExtendableHQMEquivInterRange N hN).toLinearMap)

/-- Definitional unfolding of `nonExtendableHQMToH2Quotient`. -/
theorem nonExtendableHQMToH2Quotient_def
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    nonExtendableHQMToH2Quotient N hN =
      (inflationTwoEquivKerRestriction N hN).symm.toLinearMap.comp
        ((Submodule.inclusion (interRange_le_ker_restrictionTwoMap N hN)).comp
          (nonExtendableHQMEquivInterRange N hN).toLinearMap) := rfl

/-- Composing `nonExtendableHQMToH2Quotient` with `inflationTwoMap` recovers
`nonExtendableHQMEquivInterRange`. -/
@[simp] theorem inflationTwoMap_nonExtendableHQMToH2Quotient
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) (x : nonExtendableHQMQuotient N) :
    inflationTwoMap N (nonExtendableHQMToH2Quotient N hN x) =
      (nonExtendableHQMEquivInterRange N hN x : groupCohomology (Rep.trivial ℝ G ℝ) 2) := by
  rw [nonExtendableHQMToH2Quotient_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← coe_inflationTwoEquivKerRestriction_apply N hN,
    LinearEquiv.apply_symm_apply]; rfl

/-- **Embedding theorem for non-extendable quasimorphisms**: if `N ◁ G` has discrete amenable
quotient `G ⧸ N` and `Subsingleton (Additive N →+ ℝ)`, then
`nonExtendableHQMToH2Quotient N hN : HQM(N)^G / i*(HQM(G)) →ₗ[ℝ] H²(G ⧸ N, ℝ)` is injective. -/
theorem nonExtendableHQMToH2Quotient_injective
    [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] [TauCeti.Amenable (G ⧸ N)]
    (hN : Subsingleton (Additive N →+ ℝ)) :
    Function.Injective (nonExtendableHQMToH2Quotient N hN) :=
  (inflationTwoEquivKerRestriction N hN).symm.injective.comp
    ((Submodule.inclusion_injective (interRange_le_ker_restrictionTwoMap N hN)).comp
      (nonExtendableHQMEquivInterRange N hN).injective)

/-- If `q : G →* H` is a surjective homomorphism onto a discrete amenable group `H`, then the
discrete quotient `G ⧸ q.ker` is also amenable. -/
theorem amenable_quotient_ker {H : Type} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] [TauCeti.Amenable H] (q : G →* H) (hq : Function.Surjective q)
    [TopologicalSpace (G ⧸ q.ker)] [DiscreteTopology (G ⧸ q.ker)] :
    TauCeti.Amenable (G ⧸ q.ker) := by
  let ec : G ⧸ q.ker ≃ₜ* H :=
    { toMulEquiv := QuotientGroup.quotientKerEquivOfSurjective q hq
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ec.amenable_iff.mpr inferInstance

/-- Transport of `nonExtendableHQMToH2Quotient` along any surjective group homomorphism
`q : G →* H` with discrete amenable codomain `H` and `Subsingleton (Additive q.ker →+ ℝ)`. -/
noncomputable def nonExtendableHQMToH2OfSurjective {H : Type} [Group H]
    [TopologicalSpace H] [DiscreteTopology H] [TauCeti.Amenable H]
    (q : G →* H) (hq : Function.Surjective q) (hker : Subsingleton (Additive q.ker →+ ℝ)) :
    nonExtendableHQMQuotient q.ker →ₗ[ℝ] groupCohomology (Rep.trivial ℝ H ℝ) 2 :=
  let _ : TopologicalSpace (G ⧸ q.ker) := ⊥
  have _ : DiscreteTopology (G ⧸ q.ker) := ⟨rfl⟩
  have _ : TauCeti.Amenable (G ⧸ q.ker) := amenable_quotient_ker q hq
  ((groupCohomology.mapIso (A := Rep.trivial ℝ H ℝ) (B := Rep.trivial ℝ (G ⧸ q.ker) ℝ)
      (QuotientGroup.quotientKerEquivOfSurjective q hq) (LinearEquiv.refl ℝ ℝ) (fun _ ↦ rfl)
      2).toLinearEquiv).toLinearMap.comp (nonExtendableHQMToH2Quotient q.ker hker)

/-- Definitional unfolding of `nonExtendableHQMToH2OfSurjective`. -/
theorem nonExtendableHQMToH2OfSurjective_def {H : Type} [Group H]
    [TopologicalSpace H] [DiscreteTopology H] [TauCeti.Amenable H]
    (q : G →* H) (hq : Function.Surjective q) (hker : Subsingleton (Additive q.ker →+ ℝ)) :
    nonExtendableHQMToH2OfSurjective q hq hker =
      let _ : TopologicalSpace (G ⧸ q.ker) := ⊥
      have _ : DiscreteTopology (G ⧸ q.ker) := ⟨rfl⟩
      have _ : TauCeti.Amenable (G ⧸ q.ker) := amenable_quotient_ker q hq
      ((groupCohomology.mapIso (A := Rep.trivial ℝ H ℝ) (B := Rep.trivial ℝ (G ⧸ q.ker) ℝ)
          (QuotientGroup.quotientKerEquivOfSurjective q hq) (LinearEquiv.refl ℝ ℝ) (fun _ ↦ rfl)
          2).toLinearEquiv).toLinearMap.comp (nonExtendableHQMToH2Quotient q.ker hker) := rfl

/-- For any surjective group homomorphism `q : G →* H` onto a discrete amenable group `H` with
`Subsingleton (Additive q.ker →+ ℝ)`, `nonExtendableHQMToH2OfSurjective q hq hker` is injective. -/
theorem nonExtendableHQMToH2OfSurjective_injective {H : Type} [Group H]
    [TopologicalSpace H] [DiscreteTopology H] [TauCeti.Amenable H]
    (q : G →* H) (hq : Function.Surjective q) (hker : Subsingleton (Additive q.ker →+ ℝ)) :
    Function.Injective (nonExtendableHQMToH2OfSurjective q hq hker) := by
  let _ : TopologicalSpace (G ⧸ q.ker) := ⊥
  have _ : DiscreteTopology (G ⧸ q.ker) := ⟨rfl⟩
  have _ : TauCeti.Amenable (G ⧸ q.ker) := amenable_quotient_ker q hq
  exact ((groupCohomology.mapIso (A := Rep.trivial ℝ H ℝ) (B := Rep.trivial ℝ (G ⧸ q.ker) ℝ)
      (QuotientGroup.quotientKerEquivOfSurjective q hq) (LinearEquiv.refl ℝ ℝ) (fun _ ↦ rfl)
      2).toLinearEquiv).injective.comp (nonExtendableHQMToH2Quotient_injective q.ker hker)

end NonExtendableHQM

/-! ### 3. Second Real Cohomology of Free Abelian Groups `ℤⁿ` -/

section FreeAbelianH2

/-- Standard `i`-th generator `e_i` of the free abelian group `Fin n → Multiplicative ℤ`. -/
def freeAbelianGen (n : ℕ) (i : Fin n) : Fin n → Multiplicative ℤ :=
  fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1

/-- Definitional unfolding of `freeAbelianGen`. -/
theorem freeAbelianGen_def (n : ℕ) (i : Fin n) :
    freeAbelianGen n i = fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1 := rfl

@[simp] theorem freeAbelianGen_apply_self (n : ℕ) (i : Fin n) :
    freeAbelianGen n i i = Multiplicative.ofAdd (1 : ℤ) := by simp [freeAbelianGen]

@[simp] theorem freeAbelianGen_apply_ne (n : ℕ) {i j : Fin n} (h : j ≠ i) :
    freeAbelianGen n i j = 1 := by simp [freeAbelianGen, h]

/-- Bilinear `2`-cocycle on `ℤⁿ` attached to `a : {p : Fin n × Fin n // p.1 < p.2} → ℝ`. -/
noncomputable def freeAbelianBilinearCocycle (n : ℕ) :
    ({p : Fin n × Fin n // p.1 < p.2} → ℝ) →ₗ[ℝ]
      cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) where
  toFun a :=
    ⟨fun uv ↦ ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        a p * ((uv.1 p.1.1).toAdd : ℝ) * ((uv.2 p.1.2).toAdd : ℝ),
      (mem_cocycles₂_def _).mpr fun u v w ↦ by
        change (∑ p : {p : Fin n × Fin n // p.1 < p.2},
            a p * ((v p.1.1).toAdd : ℝ) * ((w p.1.2).toAdd : ℝ)) -
          (∑ p : {p : Fin n × Fin n // p.1 < p.2},
            a p * (((u * v) p.1.1).toAdd : ℝ) * ((w p.1.2).toAdd : ℝ)) +
          (∑ p : {p : Fin n × Fin n // p.1 < p.2},
            a p * ((u p.1.1).toAdd : ℝ) * (((v * w) p.1.2).toAdd : ℝ)) -
          (∑ p : {p : Fin n × Fin n // p.1 < p.2},
            a p * ((u p.1.1).toAdd : ℝ) * ((v p.1.2).toAdd : ℝ)) = 0
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun p _ ↦ by
          simp only [Pi.mul_apply, toAdd_mul, Int.cast_add]; ring⟩
  map_add' a₁ a₂ := cocycles₂_ext fun _ _ ↦ by
    change (∑ p, (a₁ p + a₂ p) * _ * _) = (∑ p, a₁ p * _ * _) + (∑ p, a₂ p * _ * _)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r a := cocycles₂_ext fun _ _ ↦ by
    change (∑ p, (r * a p) * _ * _) = r * (∑ p, a p * _ * _)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional unfolding of `freeAbelianBilinearCocycle`. -/
theorem freeAbelianBilinearCocycle_def (n : ℕ)
    (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    (freeAbelianBilinearCocycle n a :
      (Fin n → Multiplicative ℤ) × (Fin n → Multiplicative ℤ) → ℝ) =
      fun uv ↦ ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        a p * ((uv.1 p.1.1).toAdd : ℝ) * ((uv.2 p.1.2).toAdd : ℝ) := rfl

/-- Pointwise evaluation of `freeAbelianBilinearCocycle n a` at `(u, v)`. -/
@[simp, grind =] theorem freeAbelianBilinearCocycle_apply (n : ℕ)
    (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (u v : Fin n → Multiplicative ℤ) :
    freeAbelianBilinearCocycle n a (u, v) = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      a p * ((u p.1.1).toAdd : ℝ) * ((v p.1.2).toAdd : ℝ) := rfl

private noncomputable def cocycles₂FreeAbelianAntisym (n : ℕ) :
    cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) →ₗ[ℝ]
      ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun c p := c (freeAbelianGen n p.1.1, freeAbelianGen n p.1.2) -
      c (freeAbelianGen n p.1.2, freeAbelianGen n p.1.1)
  map_add' c₁ c₂ := by
    ext p; change (c₁ _ + c₂ _) - (c₁ _ + c₂ _) = (c₁ _ - c₁ _) + (c₂ _ - c₂ _); ring
  map_smul' r c := by ext p; change (r * c _) - (r * c _) = r * (c _ - c _); ring

private lemma cocycles₂FreeAbelianAntisym_vanish_coboundaries (n : ℕ)
    (c : cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ))
    (hc : (c : (Fin n → Multiplicative ℤ) × (Fin n → Multiplicative ℤ) → ℝ) ∈
      coboundaries₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ)) :
    cocycles₂FreeAbelianAntisym n c = 0 := by
  rcases hc with ⟨f, hf⟩; ext ⟨⟨i, j⟩, _⟩
  have h1 : f (freeAbelianGen n j) - f (freeAbelianGen n i * freeAbelianGen n j) +
      f (freeAbelianGen n i) = c (freeAbelianGen n i, freeAbelianGen n j) :=
    congrFun hf (freeAbelianGen n i, freeAbelianGen n j)
  have h2 : f (freeAbelianGen n i) - f (freeAbelianGen n j * freeAbelianGen n i) +
      f (freeAbelianGen n j) = c (freeAbelianGen n j, freeAbelianGen n i) :=
    congrFun hf (freeAbelianGen n j, freeAbelianGen n i)
  dsimp only [cocycles₂FreeAbelianAntisym, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [← h1, ← h2, mul_comm (freeAbelianGen n i)]; ring

private lemma cocycles₂FreeAbelianAntisym_bilinear (n : ℕ)
    (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    cocycles₂FreeAbelianAntisym n (freeAbelianBilinearCocycle n a) = a := by
  ext ⟨⟨i, j⟩, hij⟩
  change freeAbelianBilinearCocycle n a (freeAbelianGen n i, freeAbelianGen n j) -
      freeAbelianBilinearCocycle n a (freeAbelianGen n j, freeAbelianGen n i) = a ⟨(i, j), hij⟩
  rw [freeAbelianBilinearCocycle_apply, freeAbelianBilinearCocycle_apply]
  have h1 : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      a p * ((freeAbelianGen n i p.1.1).toAdd : ℝ) * ((freeAbelianGen n j p.1.2).toAdd : ℝ)) =
      a ⟨(i, j), hij⟩ := by
    rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · simp
    · rintro ⟨⟨i', j'⟩, hij'⟩ _ hne
      by_cases hi : i' = i
      · simp [show j' ≠ j from fun hj ↦ hne (Subtype.ext (Prod.ext hi hj))]
      · simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      a p * ((freeAbelianGen n j p.1.1).toAdd : ℝ) * ((freeAbelianGen n i p.1.2).toAdd : ℝ)) = 0 :=
    Finset.sum_eq_zero fun ⟨⟨i', j'⟩, hij'⟩ _ ↦ by
      by_cases hi : i' = j
      · simp [show j' ≠ i from fun hj ↦ lt_asymm hij (hi ▸ hj ▸ hij')]
      · simp [hi]
  rw [h1, h2, sub_zero]

private structure CentralExt (n : ℕ) (c : cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ))
    where
  fst : Fin n → Multiplicative ℤ
  snd : ℝ

private lemma centralExt_ext {n : ℕ}
    {c : cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ)}
    {x y : CentralExt n c} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private noncomputable instance instGroupCentralExt (n : ℕ)
    (c : cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ)) : Group (CentralExt n c) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, x.snd + y.snd + (c (x.fst, y.fst) - c (1, 1))⟩
  inv x := ⟨x.fst⁻¹, -x.snd - (c (x.fst, x.fst⁻¹) - c (1, 1))⟩
  mul_assoc x y z := centralExt_ext (mul_assoc _ _ _) <| by
    have h := (mem_cocycles₂_def _).mp c.2 x.fst y.fst z.fst
    change c (y.fst, z.fst) - c (x.fst * y.fst, z.fst) + c (x.fst, y.fst * z.fst) -
      c (x.fst, y.fst) = 0 at h
    change (x.snd + y.snd + (c (x.fst, y.fst) - c (1, 1))) + z.snd +
        (c (x.fst * y.fst, z.fst) - c (1, 1)) =
      x.snd + (y.snd + z.snd + (c (y.fst, z.fst) - c (1, 1))) +
        (c (x.fst, y.fst * z.fst) - c (1, 1)); linarith
  one_mul x := centralExt_ext (one_mul _) <| by
    change 0 + x.snd + (c (1, x.fst) - c (1, 1)) = x.snd; rw [cocycles₂_map_one_fst c x.fst]; ring
  mul_one x := centralExt_ext (mul_one _) <| by
    change x.snd + 0 + (c (x.fst, 1) - c (1, 1)) = x.snd; rw [cocycles₂_map_one_snd c x.fst]
    have h1 : (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ).ρ x.fst (c (1, 1)) = c (1, 1) := rfl
    rw [h1]; ring
  inv_mul_cancel x := centralExt_ext (inv_mul_cancel _) <| by
    have h := (mem_cocycles₂_def _).mp c.2 x.fst⁻¹ x.fst x.fst⁻¹
    change c (x.fst, x.fst⁻¹) - c (x.fst⁻¹ * x.fst, x.fst⁻¹) + c (x.fst⁻¹, x.fst * x.fst⁻¹) -
      c (x.fst⁻¹, x.fst) = 0 at h
    rw [inv_mul_cancel, mul_inv_cancel, cocycles₂_map_one_fst c x.fst⁻¹,
      cocycles₂_map_one_snd c x.fst⁻¹] at h
    change (-x.snd - (c (x.fst, x.fst⁻¹) - c (1, 1))) + x.snd + (c (x.fst⁻¹, x.fst) - c (1, 1)) = 0
    have h1 : (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ).ρ x.fst⁻¹ (c (1, 1)) = c (1, 1) := rfl
    rw [h1] at h; linarith

private lemma mem_coboundaries₂_of_antisym_eq_zero (n : ℕ)
    (c : cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ))
    (hc : cocycles₂FreeAbelianAntisym n c = 0) :
    (c : (Fin n → Multiplicative ℤ) × (Fin n → Multiplicative ℤ) → ℝ) ∈
      coboundaries₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) := by
  let E := CentralExt n c
  let genE : Fin n → E := fun i ↦ ⟨freeAbelianGen n i, 0⟩
  have hcomm_gen : ∀ i j : Fin n, Commute (genE i) (genE j) := fun i j ↦
    centralExt_ext (mul_comm _ _) <| by
      change 0 + 0 + (c (freeAbelianGen n i, freeAbelianGen n j) - c (1, 1)) =
        0 + 0 + (c (freeAbelianGen n j, freeAbelianGen n i) - c (1, 1))
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h0 := congrFun hc ⟨(i, j), hij⟩
        dsimp only [cocycles₂FreeAbelianAntisym, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          at h0; linarith
      · rfl
      · have h0 := congrFun hc ⟨(j, i), hji⟩
        dsimp only [cocycles₂FreeAbelianAntisym, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          at h0; linarith
  let proj : E →* (Fin n → Multiplicative ℤ) :=
    { toFun := CentralExt.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let s : (Fin n → Multiplicative ℤ) → E := fun u ↦
    ((List.finRange n).map fun i ↦ genE i ^ (u i).toAdd).prod
  have hcomm_list : ∀ (l : List (Fin n)) (u : Fin n → Multiplicative ℤ) (j : Fin n) (b : ℤ),
      Commute (l.map fun i ↦ genE i ^ (u i).toAdd).prod (genE j ^ b) := by
    intro l u j b; induction l with
    | nil => exact Commute.one_left _
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ((hcomm_gen a j).zpow_zpow _ b).mul_left ih
  have hs_mul_list : ∀ (l : List (Fin n)) (u v : Fin n → Multiplicative ℤ),
      (l.map fun i ↦ genE i ^ ((u * v) i).toAdd).prod =
        (l.map fun i ↦ genE i ^ (u i).toAdd).prod * (l.map fun i ↦ genE i ^ (v i).toAdd).prod := by
    intro l u v; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih, show genE a ^ ((u * v) a).toAdd = genE a ^ (u a).toAdd * genE a ^ (v a).toAdd by
        rw [Pi.mul_apply, toAdd_mul, zpow_add]]
      have hc1 := (hcomm_list t u a (v a).toAdd).symm.eq
      calc
        genE a ^ (u a).toAdd * genE a ^ (v a).toAdd *
            ((t.map fun i ↦ genE i ^ (u i).toAdd).prod *
              (t.map fun i ↦ genE i ^ (v i).toAdd).prod) =
            genE a ^ (u a).toAdd *
              ((genE a ^ (v a).toAdd * (t.map fun i ↦ genE i ^ (u i).toAdd).prod) *
                (t.map fun i ↦ genE i ^ (v i).toAdd).prod) := by group
        _ = genE a ^ (u a).toAdd *
              (((t.map fun i ↦ genE i ^ (u i).toAdd).prod * genE a ^ (v a).toAdd) *
                (t.map fun i ↦ genE i ^ (v i).toAdd).prod) := by rw [hc1]
        _ = _ := by group
  have hpi_zpow : ∀ (f : Fin n → Multiplicative ℤ) (k : ℤ) (j : Fin n), (f ^ k) j = f j ^ k :=
    fun _ k _ ↦ by cases k <;> simp
  have hs_fst_list : ∀ (l : List (Fin n)) (hl : l.Nodup) (u : Fin n → Multiplicative ℤ) (j : Fin n),
      (l.map fun i ↦ freeAbelianGen n i ^ (u i).toAdd).prod j = if j ∈ l then u j else 1 := by
    intro l hl u j; induction l with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, hpi_zpow, ih ht, List.mem_cons]
      by_cases hja : j = a
      · subst hja; simp only [freeAbelianGen_apply_self, ha, ↓reduceIte, mul_one, true_or]
        change Multiplicative.ofAdd ((u j).toAdd • (1 : ℤ)) = u j; simp
      · simp [hja]
  have hs_fst : ∀ u : Fin n → Multiplicative ℤ, (s u).fst = u := fun u ↦ by
    have hproj : proj (s u) =
        ((List.finRange n).map fun i ↦ freeAbelianGen n i ^ (u i).toAdd).prod := by
      simp only [s, map_list_prod, List.map_map]
      congr 1; exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, map_zpow]; rfl
    change proj (s u) = u; rw [hproj]; funext j
    rw [hs_fst_list (List.finRange n) (List.nodup_finRange n) u j,
      ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_finRange j) h]
  refine ⟨fun u ↦ c (1, 1) - (s u).snd, funext fun ⟨u, v⟩ ↦ ?_⟩
  have h2 := congrArg CentralExt.snd (hs_mul_list (List.finRange n) u v)
  change (s (u * v)).snd = (s u).snd + (s v).snd + (c ((s u).fst, (s v).fst) - c (1, 1)) at h2
  rw [hs_fst u, hs_fst v] at h2
  change (c (1, 1) - (s v).snd) - (c (1, 1) - (s (u * v)).snd) + (c (1, 1) - (s u).snd) = c (u, v)
  linarith

/-- Explicit `ℝ`-linear isomorphism
`H²(Fin n → Multiplicative ℤ, ℝ) ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ)` sending a
`2`-cocycle class `[c]` to `(i < j) ↦ c(e_i, e_j) - c(e_j, e_i)`. -/
noncomputable def h2FreeAbelianLinearEquiv (n : ℕ) :
    groupCohomology (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) 2 ≃ₗ[ℝ]
      ({p : Fin n × Fin n // p.1 < p.2} → ℝ) :=
  (LinearEquiv.ofBijective
    ((H2π (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ)).hom.comp (freeAbelianBilinearCocycle n))
    ⟨by
      rw [injective_iff_map_eq_zero]; intro a ha; rw [LinearMap.comp_apply, H2π_eq_zero_iff] at ha
      have h0 := cocycles₂FreeAbelianAntisym_vanish_coboundaries n _ ha
      rwa [cocycles₂FreeAbelianAntisym_bilinear] at h0,
     fun x ↦ by
      induction x using H2_induction_on with | @h c => ?_
      refine ⟨cocycles₂FreeAbelianAntisym n c, ?_⟩; rw [LinearMap.comp_apply, H2π_eq_iff]
      apply mem_coboundaries₂_of_antisym_eq_zero n
        (freeAbelianBilinearCocycle n (cocycles₂FreeAbelianAntisym n c) - c)
      rw [map_sub, cocycles₂FreeAbelianAntisym_bilinear, sub_self]⟩).symm

/-- Definitional unfolding of `(h2FreeAbelianLinearEquiv n).symm`. -/
theorem h2FreeAbelianLinearEquiv_def (n : ℕ) :
    (h2FreeAbelianLinearEquiv n).symm.toLinearMap =
      (H2π (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ)).hom.comp
        (freeAbelianBilinearCocycle n) := rfl

/-- Evaluation of `(h2FreeAbelianLinearEquiv n).symm` on `a`: class of the bilinear cocycle. -/
@[simp, grind =] theorem h2FreeAbelianLinearEquiv_symm_apply (n : ℕ)
    (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    (h2FreeAbelianLinearEquiv n).symm a =
      H2π (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) (freeAbelianBilinearCocycle n a) := rfl

/-- Evaluation of `h2FreeAbelianLinearEquiv n` on `H2π c`: `c(e_i, e_j) - c(e_j, e_i)`. -/
@[simp, grind =] theorem h2FreeAbelianLinearEquiv_H2π (n : ℕ)
    (c : cocycles₂ (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    h2FreeAbelianLinearEquiv n (H2π (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) c) p =
      c (freeAbelianGen n p.1.1, freeAbelianGen n p.1.2) -
        c (freeAbelianGen n p.1.2, freeAbelianGen n p.1.1) := by
  have heq : H2π (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) c =
      (h2FreeAbelianLinearEquiv n).symm (cocycles₂FreeAbelianAntisym n c) := by
    rw [h2FreeAbelianLinearEquiv_symm_apply, H2π_eq_iff]
    apply mem_coboundaries₂_of_antisym_eq_zero n
      (c - freeAbelianBilinearCocycle n (cocycles₂FreeAbelianAntisym n c))
    rw [map_sub, cocycles₂FreeAbelianAntisym_bilinear, sub_self]
  rw [heq, LinearEquiv.apply_symm_apply]; rfl

/-- `H²(ℤⁿ, ℝ)` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteH2FreeAbelian (n : ℕ) :
    Module.Finite ℝ (groupCohomology (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) 2) :=
  Module.Finite.equiv (h2FreeAbelianLinearEquiv n).symm

/-- `H²(ℤⁿ, ℝ)` is a free `ℝ`-module. -/
instance instModuleFreeH2FreeAbelian (n : ℕ) :
    Module.Free ℝ (groupCohomology (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) 2) :=
  Module.Free.of_equiv (h2FreeAbelianLinearEquiv n).symm

/-- Exact dimension `dim_ℝ H²(ℤⁿ, ℝ) = n * (n - 1) / 2`. -/
theorem finrank_groupCohomology_two_freeAbelian (n : ℕ) :
    Module.finrank ℝ (groupCohomology (Rep.trivial ℝ (Fin n → Multiplicative ℤ) ℝ) 2) =
      n * (n - 1) / 2 := by
  rw [(h2FreeAbelianLinearEquiv n).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one]
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
    rw [Fintype.card_subtype]
    have h2 : #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) =
        #((Finset.univ : Finset (Fin n)).powersetCard 2) :=
      Finset.card_bij (fun p _ ↦ {p.1, p.2})
        (fun ⟨_, _⟩ hp ↦ by
          rw [Finset.mem_filter] at hp; rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩)
        (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq ↦ by
          rw [Finset.mem_filter] at h₁ h₂
          have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
          have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
          rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
          · exact absurd h₁.2 (lt_irrefl _)
          · rfl
          · exact absurd (lt_trans h₁.2 h₂.2) (lt_irrefl _)
          · exact absurd h₁.2 (lt_irrefl _))
        (fun s hs ↦ by
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩)
    rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Nat.choose_two_right]

/-- Concrete non-vacuity witness: `H²(ℤ², ℝ)` is nontrivial (`dim_ℝ H²(ℤ², ℝ) = 1`). -/
theorem nontrivial_groupCohomology_two_freeAbelian_two :
    Nontrivial (groupCohomology (Rep.trivial ℝ (Fin 2 → Multiplicative ℤ) ℝ) 2) := by
  apply (Module.finrank_pos_iff (R := ℝ)).mp
  rw [finrank_groupCohomology_two_freeAbelian]
  norm_num

end FreeAbelianH2

end groupCohomology
