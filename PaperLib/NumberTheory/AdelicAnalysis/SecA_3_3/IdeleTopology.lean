/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Topology, Polish structure, discreteness, and norm splittings of ideles

This module establishes the topological and Borel-measurability infrastructure required for
Haar measure theory on the idele group `IdeleGroup (𝓞 K) K`, the norm-one idele group
`normOneIdeleGroup K`, the idele class group `IdeleClassGroup (𝓞 K) K`, and the compact
norm-one idele class group `IdeleClassGroup.normOne K` of a number field `K`.

## Main definitions

* `NumberField.IdeleClassHaar.normOneIdeleGroup`: the kernel of the idelic norm on
  `IdeleGroup (𝓞 K) K`.
* `NumberField.IdeleClassHaar.principalNormOneSubgroup`: the diagonal copy of `Kˣ` inside
  `normOneIdeleGroup K`.
* `NumberField.IdeleClassHaar.normOneIdeleQuotientEquiv`: the topological group isomorphism
  `normOneIdeleGroup K ⧸ principalNormOneSubgroup K ≃ₜ* IdeleClassGroup.normOne K`.
* `NumberField.IdeleClassHaar.ideleNormHom` and `NumberField.IdeleClassHaar.ideleClassNormHom`:
  the idelic norm and idele class norm bundled as continuous homomorphisms.
* `NumberField.IdeleClassHaar.canonicalIdeleNormSection`: the symmetric continuous section
  `ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K` scaling every infinite place by `t ^ (1 / [K : ℚ])`.
* `NumberField.IdeleClassHaar.ideleSectionEquiv` and
  `NumberField.IdeleClassHaar.ideleClassSectionEquiv`: the topological group isomorphisms
  `ℝ≥0ˣ × 𝕀_K¹ ≃ₜ* 𝕀_K` and `ℝ≥0ˣ × C_K¹ ≃ₜ* C_K` attached to any continuous homomorphic section.

## Main results

* `NumberField.IdeleClassHaar.polishSpace_of_locallyCompact_commGroup`: every locally compact
  Hausdorff second-countable commutative topological group is Polish.
* `NumberField.IdeleClassHaar.instCountableHeightOneSpectrum`: a number field has countably many
  finite places.
* `NumberField.IdeleClassHaar.instSecondCountableTopologyIdeleGroup` and
  `NumberField.IdeleClassHaar.instPolishSpaceIdeleGroup`: the idele group is second-countable and
  Polish (and likewise for `normOneIdeleGroup K`, `IdeleClassGroup (𝓞 K) K`, and
  `IdeleClassGroup.normOne K`).
* `NumberField.IdeleClassHaar.instDiscreteTopologyPrincipalSubgroup` and
  `NumberField.IdeleClassHaar.instCountablePrincipalSubgroup`: the diagonal subgroup `Kˣ` of
  principal ideles is countable and discrete.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace Filter Topology TopologicalSpace
  TauCeti.GlobalNumberFields
open scoped NNReal RestrictedProduct Uniformity

namespace NumberField.IdeleClassHaar

/-! ### Polishness of locally compact second-countable commutative groups -/

/-- Every locally compact Hausdorff second-countable commutative topological group is Polish. -/
theorem polishSpace_of_locallyCompact_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    PolishSpace G := by
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have _ : IsUniformGroup G := isUniformGroup_of_commGroup
  have _ : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have _ : (𝓤 G).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one G]
    infer_instance
  have _ : IsCompletelyMetrizableSpace G :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact PolishSpace.mk

/-- An open continuous surjection from a second-countable space makes the codomain
second-countable. -/
private theorem secondCountableTopology_of_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) : SecondCountableTopology Y := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have hbasis : IsTopologicalBasis ((Set.image f) '' B) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact hf_open U (hB.isOpen hU)
    · intro y V hyV hV
      obtain ⟨x, rfl⟩ := hf_surj y
      obtain ⟨U, hUB, hxU, hUV⟩ := hB.mem_nhds_iff.mp ((hV.preimage hf_cont).mem_nhds hyV)
      exact ⟨f '' U, ⟨U, hUB, rfl⟩, Set.mem_image_of_mem f hxU, Set.image_subset_iff.mpr hUV⟩
  exact hbasis.secondCountableTopology (hBc.image _)

/-- A topological space covered by countably many open second-countable subspaces is
second-countable. -/
private theorem secondCountableTopology_of_iUnion_isOpen {X ι : Type*} [TopologicalSpace X]
    [Countable ι] {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_sc : ∀ i, SecondCountableTopology (U i)) (hU_cover : ⋃ i, U i = Set.univ) :
    SecondCountableTopology X := by
  have hex : ∀ i, ∃ B : Set (Set (U i)), B.Countable ∧ IsTopologicalBasis B := fun i ↦ by
    have _ : SecondCountableTopology (U i) := hU_sc i
    obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis (U i)
    exact ⟨B, hBc, hB⟩
  choose B hBc hB_gen using hex
  let B' : Set (Set X) := ⋃ i, (Set.image (Subtype.val : U i → X)) '' B i
  have hbasis : IsTopologicalBasis B' := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, V, hV, rfl⟩
      exact (hU_open i).isOpenMap_subtype_val V ((hB_gen i).isOpen hV)
    · intro x W hxW hW
      have hx_univ : x ∈ ⋃ i, U i := by
        rw [hU_cover]
        exact Set.mem_univ x
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
      have hW_pre : IsOpen ((Subtype.val : U i → X) ⁻¹' W) := hW.preimage continuous_subtype_val
      obtain ⟨V, hVB, hxV, hVW⟩ :=
        (hB_gen i).mem_nhds_iff.mp (hW_pre.mem_nhds (x := ⟨x, hxi⟩) hxW)
      refine ⟨Subtype.val '' V, Set.mem_iUnion.mpr ⟨i, V, hVB, rfl⟩, ⟨⟨x, hxi⟩, hxV, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hVW hy
  exact hbasis.secondCountableTopology (Set.countable_iUnion fun i ↦ (hBc i).image _)

/-- Continuous group isomorphism swapping the factors of a product. -/
private def prodCommEquiv (A B : Type*) [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] : A × B ≃ₜ* B × A where
  toMulEquiv := MulEquiv.prodComm
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

@[simp]
private theorem prodCommEquiv_apply {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] (p : A × B) : prodCommEquiv A B p = (p.2, p.1) :=
  rfl

@[simp]
private theorem prodCommEquiv_symm_apply {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] (p : B × A) : (prodCommEquiv A B).symm p = (p.2, p.1) :=
  rfl

/-! ### Countability, second-countability, and Polishness for ideles -/

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- A number field `K` is countable, being a finite-dimensional `ℚ`-vector space. -/
private theorem countable_numberField : Countable K := by
  let b := Module.finBasis ℚ K
  exact b.equivFun.toEquiv.countable_iff.mpr inferInstance

variable (K) in
/-- The ring of integers `𝓞 K` of a number field has countably many height-one primes. -/
instance instCountableHeightOneSpectrum :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  have hfib : ∀ n : ℕ, Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    fun n ↦ Ring.HasFiniteQuotients.finite_absNorm_eq n
  have hIdeal : Countable (Ideal (𝓞 K)) := by
    refine Function.Injective.countable (f := fun I : Ideal (𝓞 K) ↦
      (⟨Ideal.absNorm I, ⟨I, rfl⟩⟩ : Σ n : ℕ, {J : Ideal (𝓞 K) // Ideal.absNorm J = n})) ?_
    intro I₁ I₂ h
    have h' := congrArg (fun p : Σ n : ℕ, {J : Ideal (𝓞 K) // Ideal.absNorm J = n} ↦ p.2.1) h
    exact h'
  exact Function.Injective.countable (f := fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal)
    fun _ _ h ↦ HeightOneSpectrum.ext h

/-- Each archimedean completion `w.Completion` is second-countable. -/
private theorem secondCountableTopology_infiniteCompletion {L : Type*} [Field L]
    (w : InfinitePlace L) : SecondCountableTopology w.Completion := by
  by_cases hw : w.IsReal
  · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      hw).toHomeomorph.secondCountableTopology
  · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp hw)).toHomeomorph.secondCountableTopology

/-- Each nonarchimedean completion `v.adicCompletion K` is second-countable. -/
private theorem secondCountableTopology_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K) := by
  have _ : Countable K := countable_numberField K
  have _ : SeparableSpace (v.adicCompletion K) :=
    ⟨⟨Set.range (algebraMap K (v.adicCompletion K)), Set.countable_range _,
      v.denseRange_algebraMap (K := K)⟩⟩
  exact UniformSpace.secondCountable_of_separable (v.adicCompletion K)

/-- The units of a second-countable topological monoid form a second-countable space. -/
private theorem secondCountableTopology_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have _ : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

variable (K) in
/-- The idele group of a number field is second-countable. -/
instance instSecondCountableTopologyIdeleGroup :
    SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  let _ : ∀ w : InfinitePlace K, SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion
  let _ : ∀ w : InfinitePlace K, SecondCountableTopology w.Completionˣ :=
    fun _ ↦ secondCountableTopology_units
  let _ : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K) :=
    secondCountableTopology_adicCompletion
  let _ : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K)ˣ :=
    fun _ ↦ secondCountableTopology_units
  let G : HeightOneSpectrum (𝓞 K) → Type _ := fun v ↦ (v.adicCompletion K)ˣ
  let H : ∀ v : HeightOneSpectrum (𝓞 K), Set (G v) :=
    fun v ↦ ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (G v))
  have hH_open : ∀ v : HeightOneSpectrum (𝓞 K), IsOpen (H v) := fun v ↦ by
    have hv : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      Valued.isOpen_valuationSubring _
    have hset : H v = Units.val ⁻¹' (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ∩
        (fun u : (v.adicCompletion K)ˣ ↦ ((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)) ⁻¹'
          (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      ext u
      exact Iff.rfl
    rw [hset]
    exact (hv.preimage Units.continuous_val).inter (hv.preimage Units.continuous_coe_inv)
  have hRP : SecondCountableTopology (Πʳ v : HeightOneSpectrum (𝓞 K), [G v, H v]) := by
    let hS : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
        (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 K))) ≤ 𝓟 (S : Set _)ᶜ :=
      fun S ↦ Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr (by simp))
    let U : Finset (HeightOneSpectrum (𝓞 K)) →
        Set (Πʳ v : HeightOneSpectrum (𝓞 K), [G v, H v]) :=
      fun S ↦ Set.range (RestrictedProduct.inclusion G H (hS S))
    have hU_open : ∀ S, IsOpen (U S) := fun S ↦
      (RestrictedProduct.isOpenEmbedding_inclusion_principal hH_open (hS S)).isOpen_range
    have hU_sc : ∀ S, SecondCountableTopology (U S) := fun S ↦ by
      have hsrc : SecondCountableTopology
          (Πʳ v : HeightOneSpectrum (𝓞 K), [G v, H v]_[𝓟 (S : Set _)ᶜ]) :=
        (RestrictedProduct.isEmbedding_coe_of_principal (R := G) (A := H)
          (S := (S : Set _)ᶜ)).secondCountableTopology
      let emb := RestrictedProduct.isOpenEmbedding_inclusion_principal hH_open (hS S)
      exact emb.isEmbedding.toHomeomorph.symm.secondCountableTopology
    have hU_cover : ⋃ S : Finset (HeightOneSpectrum (𝓞 K)), U S = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have hfin : {v : HeightOneSpectrum (𝓞 K) | x v ∉ H v}.Finite :=
        Filter.eventually_cofinite.mp x.2
      refine Set.mem_iUnion.mpr ⟨hfin.toFinset, ?_⟩
      refine ⟨⟨x.1, Filter.eventually_principal.mpr fun v hv ↦ ?_⟩, rfl⟩
      by_contra hnot
      exact hv (hfin.mem_toFinset.mpr hnot)
    exact secondCountableTopology_of_iUnion_isOpen hU_open hU_sc hU_cover
  exact (IdeleGroup.localUnitsEquiv (𝓞 K) K).toHomeomorph.secondCountableTopology

variable (K) in
/-- The idele group of a number field is a Polish space. -/
instance instPolishSpaceIdeleGroup :
    PolishSpace (IdeleGroup (𝓞 K) K) :=
  polishSpace_of_locallyCompact_commGroup

variable (K) in
/-- The idele class group of a number field is second-countable. -/
instance instSecondCountableTopologyIdeleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
  secondCountableTopology_of_isOpenMap_surjective
    (f := (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K))
    QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective

variable (K) in
/-- The idele class group of a number field is a Polish space. -/
instance instPolishSpaceIdeleClassGroup :
    PolishSpace (IdeleClassGroup (𝓞 K) K) :=
  polishSpace_of_locallyCompact_commGroup

variable (K) in
/-- The diagonal subgroup of principal ideles is discrete in the idele group. -/
instance instDiscreteTopologyPrincipalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K) := by
  let f : IdeleGroup.principalSubgroup (𝓞 K) K → AdeleRing.principalSubgroup (𝓞 K) K :=
    fun x ↦ ⟨(x.1 : AdeleRing (𝓞 K) K), (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K x.1).mp x.2⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

variable (K) in
/-- The diagonal subgroup of principal ideles is countable. -/
instance instCountablePrincipalSubgroup :
    Countable (IdeleGroup.principalSubgroup (𝓞 K) K) := by
  have _ : Countable K := countable_numberField K
  have _ : Countable Kˣ := Function.Injective.countable Units.val_injective
  have hsurj : Function.Surjective (IdeleGroup.unitEmbedding (𝓞 K) K).rangeRestrict :=
    MonoidHom.rangeRestrict_surjective _
  exact Function.Surjective.countable hsurj

/-! ### The norm-one idele group and principal norm-one subgroup -/

variable (K) in
/-- The idelic norm bundled as a continuous homomorphism `𝕀_K →ₜ* ℝ≥0ˣ`. -/
@[expose] def ideleNormHom : IdeleGroup (𝓞 K) K →ₜ* ℝ≥0ˣ :=
  ⟨ideleNorm, continuous_ideleNorm⟩

/-- Evaluation of `ideleNormHom`. -/
@[simp]
theorem ideleNormHom_apply (x : IdeleGroup (𝓞 K) K) :
    ideleNormHom K x = ideleNorm x :=
  rfl

variable (K) in
/-- The idele class norm bundled as a continuous homomorphism `C_K →ₜ* ℝ≥0ˣ`. -/
@[expose] def ideleClassNormHom : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ :=
  ⟨ideleClassNorm, continuous_ideleClassNorm⟩

/-- Evaluation of `ideleClassNormHom`. -/
@[simp]
theorem ideleClassNormHom_apply (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormHom K c = ideleClassNorm c :=
  rfl

variable (K) in
/-- **The norm-one idele group** `𝕀_K¹` of a number field: the kernel of the idelic norm on
`IdeleGroup (𝓞 K) K`. -/
abbrev normOneIdeleGroup : Subgroup (IdeleGroup (𝓞 K) K) :=
  (ideleNormHom K).toMonoidHom.ker

variable (K) in
/-- Defining equation of `normOneIdeleGroup`. -/
theorem normOneIdeleGroup_def :
    normOneIdeleGroup K = (ideleNorm (K := K)).ker :=
  rfl

/-- An idele lies in `normOneIdeleGroup K` exactly when its idelic norm is `1`. -/
theorem mem_normOneIdeleGroup_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ normOneIdeleGroup K ↔ ideleNorm x = 1 :=
  MonoidHom.mem_ker

variable (K) in
/-- The norm-one idele group is closed in the idele group. -/
theorem isClosed_normOneIdeleGroup :
    IsClosed (normOneIdeleGroup K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage continuous_ideleNorm

variable (K) in
/-- The norm-one idele group is locally compact. -/
instance instLocallyCompactSpaceNormOneIdeleGroup :
    LocallyCompactSpace (normOneIdeleGroup K) :=
  (isClosed_normOneIdeleGroup K).isClosedEmbedding_subtypeVal.locallyCompactSpace

variable (K) in
/-- The norm-one idele group is second-countable. -/
instance instSecondCountableTopologyNormOneIdeleGroup :
    SecondCountableTopology (normOneIdeleGroup K) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable (K) in
/-- The norm-one idele group is Polish. -/
instance instPolishSpaceNormOneIdeleGroup :
    PolishSpace (normOneIdeleGroup K) :=
  (isClosed_normOneIdeleGroup K).polishSpace

variable (K) in
/-- The diagonal subgroup of principal ideles inside the norm-one idele group `𝕀_K¹`. -/
abbrev principalNormOneSubgroup : Subgroup (normOneIdeleGroup K) :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).subgroupOf (normOneIdeleGroup K)

variable (K) in
/-- Defining equation of `principalNormOneSubgroup`. -/
theorem principalNormOneSubgroup_def :
    principalNormOneSubgroup K =
      (IdeleGroup.principalSubgroup (𝓞 K) K).subgroupOf (normOneIdeleGroup K) :=
  rfl

/-- Membership in `principalNormOneSubgroup K` is membership of the underlying idele in
`IdeleGroup.principalSubgroup (𝓞 K) K`. -/
@[simp]
theorem mem_principalNormOneSubgroup_iff {x : normOneIdeleGroup K} :
    x ∈ principalNormOneSubgroup K ↔
      (x : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
  Iff.rfl

variable (K) in
/-- `principalNormOneSubgroup K` is closed in `normOneIdeleGroup K`. -/
theorem isClosed_principalNormOneSubgroup :
    IsClosed (principalNormOneSubgroup K : Set (normOneIdeleGroup K)) :=
  (IdeleGroup.isClosed_principalSubgroup K).preimage continuous_subtype_val

variable (K) in
/-- `principalNormOneSubgroup K` is discrete. -/
instance instDiscreteTopologyPrincipalNormOneSubgroup :
    DiscreteTopology (principalNormOneSubgroup K) := by
  let f : principalNormOneSubgroup K → IdeleGroup.principalSubgroup (𝓞 K) K :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : IdeleGroup.principalSubgroup (𝓞 K) K → _) h))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

variable (K) in
/-- `principalNormOneSubgroup K` is countable. -/
instance instCountablePrincipalNormOneSubgroup :
    Countable (principalNormOneSubgroup K) :=
  Function.Injective.countable (f := fun x : principalNormOneSubgroup K ↦
      (⟨x.1.1, x.2⟩ : IdeleGroup.principalSubgroup (𝓞 K) K))
    fun _ _ h ↦ Subtype.ext <| Subtype.ext <|
      congrArg (Subtype.val : IdeleGroup.principalSubgroup (𝓞 K) K → _) h

variable (K) in
/-- The norm-one idele class group is second-countable. -/
instance instSecondCountableTopologyNormOne :
    SecondCountableTopology (IdeleClassGroup.normOne K) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable (K) in
/-- The norm-one idele class group is a Polish space. -/
instance instPolishSpaceNormOne :
    PolishSpace (IdeleClassGroup.normOne K) :=
  (IdeleClassGroup.isClosed_normOne K).polishSpace

/-! ### Topological isomorphism `𝕀_K¹ / Kˣ ≃ₜ* C_K¹` -/

variable (K) in
/-- The quotient map restricted to norm-one ideles `𝕀_K¹ →ₜ* C_K¹`. -/
private def normOneQuotientHom :
    normOneIdeleGroup K →ₜ* IdeleClassGroup.normOne K where
  toMonoidHom :=
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (normOneIdeleGroup K).subtype).codRestrict (IdeleClassGroup.normOne K) fun x ↦
        IdeleClassGroup.mk_mem_normOne_iff.mpr (mem_normOneIdeleGroup_iff.mp x.2)
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

variable (K) in
private theorem normOneQuotientHom_surjective :
    Function.Surjective (normOneQuotientHom K) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨⟨x, mem_normOneIdeleGroup_iff.mpr (IdeleClassGroup.mk_mem_normOne_iff.mp hc)⟩, rfl⟩

variable (K) in
private theorem normOneQuotientHom_isOpenMap :
    IsOpenMap (normOneQuotientHom K) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_induced_iff]
  refine ⟨(QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) '' V,
    QuotientGroup.isOpenMap_coe V hV, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨y, hyV, hyx⟩
    have hy1 : ideleNorm y = 1 := by
      rw [← ideleClassNorm_mk, hyx]
      exact IdeleClassGroup.mem_normOne_iff.mp x.2
    refine ⟨⟨y, mem_normOneIdeleGroup_iff.mpr hy1⟩, ?_, Subtype.ext hyx⟩
    rw [← hVU]
    exact hyV
  · rintro ⟨⟨y, hy1⟩, hyU, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [← hVU] at hyU
    exact hyU

variable (K) in
private theorem ker_normOneQuotientHom :
    (normOneQuotientHom K).toMonoidHom.ker = principalNormOneSubgroup K := by
  ext x
  simp only [MonoidHom.mem_ker, mem_principalNormOneSubgroup_iff, Subtype.ext_iff,
    OneMemClass.coe_one]
  exact QuotientGroup.eq_one_iff (x : IdeleGroup (𝓞 K) K)

variable (K) in
/-- **The norm-one idele class group as a quotient of norm-one ideles**: the canonical isomorphism
of topological groups `𝕀_K¹ / Kˣ ≃ₜ* C_K¹`. -/
def normOneIdeleQuotientEquiv :
    normOneIdeleGroup K ⧸ principalNormOneSubgroup K ≃ₜ* IdeleClassGroup.normOne K :=
  ((ContinuousMulEquiv.refl _).quotientCongr (principalNormOneSubgroup K)
      (normOneQuotientHom K).toMonoidHom.ker
      (by
        ext x
        change (∃ y ∈ principalNormOneSubgroup K, y = x) ↔
          x ∈ (normOneQuotientHom K).toMonoidHom.ker
        rw [exists_eq_right, ker_normOneQuotientHom])).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (normOneQuotientHom K).toMonoidHom
      ((normOneQuotientHom_isOpenMap K).isStrictMap (normOneQuotientHom K).continuous)
      (normOneQuotientHom_surjective K)

/-- `normOneIdeleQuotientEquiv` sends the coset of a norm-one idele to its idele class. -/
@[simp]
theorem coe_normOneIdeleQuotientEquiv_mk (x : normOneIdeleGroup K) :
    ((normOneIdeleQuotientEquiv K (x : normOneIdeleGroup K ⧸ principalNormOneSubgroup K) :
        IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) =
      ((x : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) := by
  rw [normOneIdeleQuotientEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, ContinuousMulEquiv.refl_apply]
  rfl

/-! ### Canonical section and splittings -/

variable (K) in
/-- **The symmetric continuous section of the idelic norm**: sends `t ∈ ℝ≥0ˣ` to the idele whose
coordinate at every infinite place is the positive real number `t ^ (1 / [K : ℚ])` and whose
finite coordinates are `1`. -/
def canonicalIdeleNormSection : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K where
  toMonoidHom :=
    (IdeleGroup.ofInfiniteIdele (𝓞 K) K).comp <|
      (MulEquiv.piUnits.symm.toMonoidHom).comp <|
        MonoidHom.pi fun w : InfinitePlace K ↦
          Units.map <|
            ((Completion.ofReal w).toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
              (NNReal.rpowMonoidHom ((Module.finrank ℚ K : ℝ)⁻¹))
  continuous_toFun := by
    have hinf : Continuous (IdeleGroup.ofInfiniteIdele (𝓞 K) K) := by
      have hmap : ∀ a : (InfiniteAdeleRing K)ˣ,
          IdeleGroup.ofInfiniteIdele (𝓞 K) K a =
            Units.map (MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) a :=
        fun a ↦ Units.ext (IdeleGroup.coe_ofInfiniteIdele (𝓞 K) K a)
      have hfun : ⇑(IdeleGroup.ofInfiniteIdele (𝓞 K) K) =
          ⇑(Units.map (MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))) :=
        funext hmap
      rw [hfun]
      exact (Continuous.prodMk continuous_id continuous_const).units_map _
    refine hinf.comp ?_
    have hcomp : ∀ w : InfinitePlace K,
        Continuous (fun t : ℝ≥0ˣ ↦
          (Units.map (((Completion.ofReal w).toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
            (NNReal.rpowMonoidHom ((Module.finrank ℚ K : ℝ)⁻¹))) t : w.Completionˣ)) := fun w ↦
      Continuous.units_map _ <|
        (Completion.continuous_ofReal w).comp <| NNReal.continuous_coe.comp <|
          NNReal.continuous_rpow_const (by positivity)
    exact ContinuousMulEquiv.piUnits.symm.continuous.comp (continuous_pi hcomp)

/-- At every infinite place `w`, the coordinate of `canonicalIdeleNormSection K t` is
`Completion.ofReal w (t ^ (1 / [K : ℚ]))`. -/
theorem coe_ideleInfiniteCoord_canonicalIdeleNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    (w.ideleInfiniteCoord (canonicalIdeleNormSection K t) : w.Completion) =
      Completion.ofReal w ((t : ℝ≥0) ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) := by
  rw [InfinitePlace.coe_ideleInfiniteCoord, canonicalIdeleNormSection]
  simp [IdeleGroup.coe_ofInfiniteIdele]

/-- At every finite place `v`, the coordinate of `canonicalIdeleNormSection K t` is `1`. -/
@[simp]
theorem ideleFiniteCoord_canonicalIdeleNormSection (v : HeightOneSpectrum (𝓞 K)) (t : ℝ≥0ˣ) :
    v.ideleFiniteCoord (canonicalIdeleNormSection K t) = 1 := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, canonicalIdeleNormSection]
  simp [IdeleGroup.coe_ofInfiniteIdele]

/-- The finite idele component of `canonicalIdeleNormSection K t` is `1`. -/
@[simp]
theorem toFiniteIdele_canonicalIdeleNormSection (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (canonicalIdeleNormSection K t) = 1 := by
  rw [canonicalIdeleNormSection]
  exact IdeleGroup.toFiniteIdele_ofInfiniteIdele _ _ _

/-- **The symmetric section is right inverse to the idelic norm.** -/
@[simp]
theorem ideleNorm_canonicalIdeleNormSection (t : ℝ≥0ˣ) :
    ideleNorm (canonicalIdeleNormSection K t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_ideleNorm]
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord (canonicalIdeleNormSection K t) : v.adicCompletion K)‖) = 1 := by
    simp
  rw [hfin, mul_one]
  have hterm : ∀ w : InfinitePlace K,
      completionNormalizedAbsValue w (w.ideleInfiniteCoord (canonicalIdeleNormSection K t)) =
        (((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹ * (w.mult : ℝ))) := fun w ↦ by
    rw [coe_ideleInfiniteCoord_canonicalIdeleNormSection, completionNormalizedAbsValue_ofReal,
      NNReal.abs_eq, NNReal.coe_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (NNReal.coe_nonneg _)]
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt)]
  have hsum : ∑ w : InfinitePlace K, (Module.finrank ℚ K : ℝ)⁻¹ * (w.mult : ℝ) = 1 := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  rw [hsum, Real.rpow_one]

/-- **Splitting the idele group along any continuous homomorphic section**: given any continuous
homomorphic right inverse `s : ℝ≥0ˣ →ₜ* 𝕀_K` of the idelic norm, the map `(t, g₀) ↦ s t * g₀` is
an isomorphism of Hausdorff locally compact abelian groups `ℝ≥0ˣ × 𝕀_K¹ ≃ₜ* 𝕀_K`. -/
def ideleSectionEquiv (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) :
    ℝ≥0ˣ × normOneIdeleGroup K ≃ₜ* IdeleGroup (𝓞 K) K :=
  (prodCommEquiv ℝ≥0ˣ (normOneIdeleGroup K)).trans
    (ContinuousMulEquiv.kerProdOfRightInverse (ideleNormHom K) s
      (fun t ↦ by rw [ideleNormHom_apply, hs t])
      (fun _ ↦ by rw [ideleNormHom_apply, mem_normOneIdeleGroup_iff])).symm

/-- `ideleSectionEquiv` multiplies the section value by the norm-one idele. -/
@[simp]
theorem ideleSectionEquiv_apply (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) (p : ℝ≥0ˣ × normOneIdeleGroup K) :
    ideleSectionEquiv s hs p = s p.1 * p.2 := by
  rw [ideleSectionEquiv, ContinuousMulEquiv.trans_apply, prodCommEquiv_apply,
    ContinuousMulEquiv.kerProdOfRightInverse_symm_apply, mul_comm]

/-- The first component of `(ideleSectionEquiv s hs).symm` is the idelic norm. -/
@[simp]
theorem ideleSectionEquiv_symm_fst (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) (x : IdeleGroup (𝓞 K) K) :
    ((ideleSectionEquiv s hs).symm x).1 = ideleNorm x := by
  rw [ideleSectionEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    prodCommEquiv_symm_apply, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd,
    ideleNormHom_apply]

/-- The second component of `(ideleSectionEquiv s hs).symm` is `x * (s (ideleNorm x))⁻¹`. -/
@[simp]
theorem coe_ideleSectionEquiv_symm_snd (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) (x : IdeleGroup (𝓞 K) K) :
    (((ideleSectionEquiv s hs).symm x).2 : IdeleGroup (𝓞 K) K) = x * (s (ideleNorm x))⁻¹ := by
  rw [ideleSectionEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    prodCommEquiv_symm_apply, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst,
    ideleNormHom_apply]

/-- Push a continuous section `ℝ≥0ˣ →ₜ* 𝕀_K` down to the idele class group `C_K`. -/
def ideleClassSectionOfIdele (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp s.toMonoidHom
  continuous_toFun := QuotientGroup.continuous_mk.comp s.continuous

/-- Evaluation of `ideleClassSectionOfIdele`. -/
@[simp]
theorem ideleClassSectionOfIdele_apply (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    ideleClassSectionOfIdele s t = (s t : IdeleClassGroup (𝓞 K) K) := by
  rw [ideleClassSectionOfIdele]
  rfl

/-- Pushing a section of the idelic norm to the idele class group yields a section of the idele
class norm. -/
theorem ideleClassNorm_ideleClassSectionOfIdele {s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K}
    (hs : Function.RightInverse s ideleNorm) :
    Function.RightInverse (ideleClassSectionOfIdele s) ideleClassNorm := fun t ↦ by
  rw [ideleClassSectionOfIdele_apply, ideleClassNorm_mk, hs t]

/-- **Splitting the idele class group along any continuous homomorphic section**: given any
continuous homomorphic right inverse `sbar : ℝ≥0ˣ →ₜ* C_K` of the idele class norm, the map
`(t, c₀) ↦ sbar t * c₀` is an isomorphism of topological groups `ℝ≥0ˣ × C_K¹ ≃ₜ* C_K`. -/
def ideleClassSectionEquiv (sbar : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K)
    (hsbar : Function.RightInverse sbar ideleClassNorm) :
    ℝ≥0ˣ × IdeleClassGroup.normOne K ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  (prodCommEquiv ℝ≥0ˣ (IdeleClassGroup.normOne K)).trans
    (ContinuousMulEquiv.kerProdOfRightInverse (ideleClassNormHom K) sbar
      (fun t ↦ by rw [ideleClassNormHom_apply, hsbar t])
      (fun _ ↦ by rw [ideleClassNormHom_apply, IdeleClassGroup.mem_normOne_iff])).symm

/-- `ideleClassSectionEquiv` multiplies the section value by the norm-one idele class. -/
@[simp]
theorem ideleClassSectionEquiv_apply (sbar : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K)
    (hsbar : Function.RightInverse sbar ideleClassNorm) (p : ℝ≥0ˣ × IdeleClassGroup.normOne K) :
    ideleClassSectionEquiv sbar hsbar p = sbar p.1 * p.2 := by
  rw [ideleClassSectionEquiv, ContinuousMulEquiv.trans_apply, prodCommEquiv_apply,
    ContinuousMulEquiv.kerProdOfRightInverse_symm_apply, mul_comm]

/-- The first component of `(ideleClassSectionEquiv sbar hsbar).symm` is the idele class norm. -/
@[simp]
theorem ideleClassSectionEquiv_symm_fst (sbar : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K)
    (hsbar : Function.RightInverse sbar ideleClassNorm) (c : IdeleClassGroup (𝓞 K) K) :
    ((ideleClassSectionEquiv sbar hsbar).symm c).1 = ideleClassNorm c := by
  rw [ideleClassSectionEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    prodCommEquiv_symm_apply, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd,
    ideleClassNormHom_apply]

/-- The second component of `(ideleClassSectionEquiv sbar hsbar).symm` is
`c * (sbar (ideleClassNorm c))⁻¹`. -/
@[simp]
theorem coe_ideleClassSectionEquiv_symm_snd (sbar : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K)
    (hsbar : Function.RightInverse sbar ideleClassNorm) (c : IdeleClassGroup (𝓞 K) K) :
    (((ideleClassSectionEquiv sbar hsbar).symm c).2 : IdeleClassGroup (𝓞 K) K) =
      c * (sbar (ideleClassNorm c))⁻¹ := by
  rw [ideleClassSectionEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    prodCommEquiv_symm_apply, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst,
    ideleClassNormHom_apply]

end NumberField.IdeleClassHaar
