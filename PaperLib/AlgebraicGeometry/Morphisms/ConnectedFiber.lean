module

public import PaperLib.AlgebraicGeometry.Morphisms.FrobeniusCover
public import PaperLib.AlgebraicGeometry.Morphisms.Separable
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

import PaperLib.AlgebraicGeometry.Morphisms.RadicialFactorization
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Generic Finite Étaleness and Connected-Fiber Isomorphism Rigidity on Normal Schemes

Dense open finite étale loci of finite separable morphisms between integral schemes, birational and
radicial–separable isomorphism criteria onto normal integral schemes, connected-fiber isomorphism
rigidity over algebraically closed fields, Stein-type connected-fiber propagation, and nontrivial
examples and sharpness results:

1. **Generic finite étale locus**: `Scheme.Hom.exists_dense_open_etale_of_isSeparableMorphism`
   produces a nonempty dense affine open `U : Y.Opens` on which any finite dominant separable
   morphism `q : Z ⟶ Y` over locally Noetherian `Y` is finite, flat, surjective, and étale of
   constant rank `d ≥ 1`.
2. **Birational and radicial–separable isomorphism criteria**: an integral dominant `q : Z ⟶ Y` onto
   a normal integral scheme `Y` is an isomorphism iff `q.functionFieldMap` is, so integral dominant
   separable radicial morphisms onto normal integral schemes are isomorphisms.
3. **Connected-fiber rigidity and Stein propagation**: finite étale morphisms with preconnected
   fibers over separably closed residue fields have `finrank ≤ 1`, forcing finite dominant separable
   morphisms onto normal varieties over algebraically closed `k` with preconnected closed-point
   fibers on a dense open to be isomorphisms, and propagating fiber connectedness globally along
   Stein factorizations `p = pc ≫ pf` via `exists_isFrobCover_isSeparableMorphism_factorization`.
4. **Nontrivial examples**: `gmSquaringHom k` on `Spec (Localization.Away (X : k[X]))`,
   `affineLineShiftHom k` on `Spec k[X]`, and the characteristic-`2` Stein Frobenius example.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.surjective_of_universallyClosed_of_isDominant`,
  `AlgebraicGeometry.isDominant_iff_surjective_of_universallyClosed`,
  `AlgebraicGeometry.Scheme.Hom.exists_dense_open_etale_of_isSeparableMorphism`
* `AlgebraicGeometry.Scheme.Hom.isIso_of_isIntegralHom_of_isIso_functionFieldMap`,
  `AlgebraicGeometry.Scheme.Hom.isIso_iff_isIso_functionFieldMap_of_isIntegralHom`,
  `AlgebraicGeometry.Scheme.Hom.isIso_of_isSeparableMorphism_of_isPurelyInseparable`,
  `AlgebraicGeometry.Scheme.Hom.isIso_of_isSeparableMorphism_of_universallyInjective`
* `AlgebraicGeometry.Scheme.Hom.finrank_le_one_of_etale_of_subsingleton_preimage`,
  `AlgebraicGeometry.Scheme.Hom.finrank_le_one_of_etale_of_isPreconnected_preimage`,
  `AlgebraicGeometry.Scheme.Hom.finrank_eq_one_of_etale_of_isConnected_preimage`,
  `AlgebraicGeometry.Scheme.Hom.isIso_of_isSeparableMorphism_of_preconnected_fibers`
* `AlgebraicGeometry.Scheme.Hom.isIso_and_isConnected_preimage_of_radicial_separable`,
  `AlgebraicGeometry.Scheme.Hom.isFrobCover_and_isConnected_preimage_of_stein`,
  `AlgebraicGeometry.Scheme.Hom.isConnected_preimage_of_stein`,
  `AlgebraicGeometry.Scheme.Hom.isIso_and_isConnected_preimage_of_stein_of_charZero`,
  `AlgebraicGeometry.isIrreducible_preimage_singleton_of_trivialization_over_open`,
  `AlgebraicGeometry.Scheme.Hom.isConnected_preimage_of_trivialization_of_stein`
* `AlgebraicGeometry.gmSquaringRingHom`, `AlgebraicGeometry.gmSquaringHom`,
  `AlgebraicGeometry.exists_nontrivial_not_isIso_separable_of_disconnected_fibers`,
  `AlgebraicGeometry.affineLineShiftHom`,
  `AlgebraicGeometry.nontrivial_and_isIso_affineLineShiftHom`,
  `AlgebraicGeometry.exists_nontrivial_stein_frobCover_connected_fibers`
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry

section GenericFiniteEtaleLocus

/-- Every dominant universally closed morphism of schemes (in particular, every dominant integral
or finite morphism) has closed dense image and is therefore surjective. -/
theorem Scheme.Hom.surjective_of_universallyClosed_of_isDominant {X Y : Scheme.{u}}
    (f : X ⟶ Y) [UniversallyClosed f] [IsDominant f] : Surjective f :=
  surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range

/-- For any universally closed morphism of schemes `f : X ⟶ Y`, dominance is equivalent to
surjectivity. -/
theorem isDominant_iff_surjective_of_universallyClosed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] : IsDominant f ↔ Surjective f :=
  ⟨fun _ ↦ f.surjective_of_universallyClosed_of_isDominant, fun _ ↦ inferInstance⟩

private noncomputable def morphismRestrictIsoSpecMapApp {Z Y : Scheme.{u}}
    (q : Z ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U) (hpreU : IsAffineOpen (q ⁻¹ᵁ U)) :
    Arrow.mk (q ∣_ U) ≅ Arrow.mk (Spec.map (q.app U)) :=
  Arrow.isoMk hpreU.isoSpec hU.isoSpec (Scheme.Opens.toSpecΓ_naturality q U)

/-- **Dense open finite étale locus of a finite separable morphism**: let `q : Z ⟶ Y` be a finite
dominant separable morphism between integral schemes over a locally Noetherian target `Y`. Then
there exist a nonempty dense affine open `U : Y.Opens` and `d : ℕ` with `1 ≤ d` such that
`q ∣_ U : ↥(q ⁻¹ᵁ U) ⟶ U` is finite, flat, surjective, and étale of constant rank `d` at every
point of `U` (agreeing with `q.finrank u.1` whenever `q` is globally flat). -/
theorem Scheme.Hom.exists_dense_open_etale_of_isSeparableMorphism {Z Y : Scheme.{u}}
    [IsIntegral Z] [IsIntegral Y] [IsLocallyNoetherian Y]
    (q : Z ⟶ Y) [IsFinite q] [IsDominant q] (hq : q.IsSeparableMorphism) :
    ∃ (U : Y.Opens) (d : ℕ),
      IsAffineOpen U ∧ Nonempty U ∧ Dense (U : Set Y) ∧ 1 ≤ d ∧
      IsFinite (q ∣_ U) ∧ Flat (q ∣_ U) ∧ Surjective (q ∣_ U) ∧ Etale (q ∣_ U) ∧
      (∀ u : U, (q ∣_ U).finrank u = d) ∧
      (∀ [Flat q] (u : U), q.finrank u.1 = d) := by
  obtain ⟨_, ⟨W : Y.Opens, hW, rfl⟩, hηW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Y)) isOpen_univ
  have : Nonempty W := ⟨⟨genericPoint Y, hηW⟩⟩
  have hpreW : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
  let A := Γ(Y, W); let C := Γ(Z, q ⁻¹ᵁ W); let K := Y.functionField; let M := Z.functionField
  let _ : Algebra A C := (q.app W).hom.toAlgebra
  let _ : Algebra K M := q.functionFieldAlgebra
  let _ : Algebra A M := (Y.germToFunctionField W ≫ q.functionFieldMap).hom.toAlgebra
  have : IsScalarTower A K M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A C M := .of_algebraMap_eq fun s ↦
    congr($(q.germToFunctionField_functionFieldMap W) s)
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen Y W hW
  have : IsFractionRing C M := functionField_isFractionRing_of_isAffineOpen Z (q ⁻¹ᵁ W) hpreW
  have : Module.Finite A C := RingHom.finite_algebraMap.mp (q.finite_app W hW)
  have : Algebra.IsSeparable K M := (q.isSeparableMorphism_iff).mp hq
  obtain ⟨a, ha0, _, hflat_loc, hfin_loc, het_loc⟩ :=
    exists_away_etale_of_isSeparable_fractionRing A K C M
  let U : Y.Opens := Y.basicOpen a; have hU : IsAffineOpen U := hW.basicOpen a
  have hηU : genericPoint Y ∈ U := (Scheme.mem_basicOpen Y a (genericPoint Y) hηW).mpr <|
    isUnit_iff_ne_zero.mpr fun h0 ↦
      ha0 (Y.germToFunctionField_injective W (h0.trans (map_zero _).symm))
  have hUn : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
  have hU_dense : Dense (U : Set Y) := U.isOpen.dense ⟨genericPoint Y, hηU⟩
  have hpreU : IsAffineOpen (q ⁻¹ᵁ U) := hU.preimage q
  have : IsLocalization.Away a Γ(Y, U) := hW.isLocalization_basicOpen a
  let _ : Algebra C Γ(Z, q ⁻¹ᵁ U) :=
    (Z.presheaf.map (homOfLE (q.preimage_mono (Y.basicOpen_le a))).op).hom.toAlgebra
  have : IsLocalization.Away (algebraMap A C a) Γ(Z, q ⁻¹ᵁ U) :=
    hpreW.isLocalization_of_eq_basicOpen (q.app W a)
      (homOfLE (q.preimage_mono (Y.basicOpen_le a))) (q.preimage_basicOpen a)
  let _ : Algebra A Γ(Y, U) := (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op).hom.toAlgebra
  let eA : Localization.Away a ≃ₐ[A] Γ(Y, U) :=
    IsLocalization.algEquiv (.powers a) (Localization.Away a) Γ(Y, U)
  let eC : Localization.Away (algebraMap A C a) ≃ₐ[C] Γ(Z, q ⁻¹ᵁ U) :=
    IsLocalization.algEquiv (.powers (algebraMap A C a))
      (Localization.Away (algebraMap A C a)) Γ(Z, q ⁻¹ᵁ U)
  let iA : CommRingCat.of (Localization.Away a) ≅ Γ(Y, U) := eA.toRingEquiv.toCommRingCatIso
  let iC : CommRingCat.of (Localization.Away (algebraMap A C a)) ≅ Γ(Z, q ⁻¹ᵁ U) :=
    eC.toRingEquiv.toCommRingCatIso
  let φ_loc := CommRingCat.ofHom (Localization.awayMap (algebraMap A C) a)
  have hcomm_away : iA.hom ≫ q.app U = φ_loc ≫ iC.hom := by
    apply CommRingCat.hom_ext; apply IsLocalization.ringHom_ext (.powers a); ext r
    simp only [φ_loc, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    exact (congrArg (q.app U) (eA.commutes r)).trans
      ((ConcreteCategory.congr_hom (q.naturality (homOfLE (Y.basicOpen_le a)).op) r).trans
        (eC.commutes (q.app W r)).symm)
  let isoAway : Arrow.mk (Spec.map (q.app U)) ≅ Arrow.mk (Spec.map φ_loc) :=
    Arrow.isoMk (Scheme.Spec.mapIso iC.op) (Scheme.Spec.mapIso iA.op) (by
      change Spec.map iC.hom ≫ Spec.map φ_loc = Spec.map (q.app U) ≫ Spec.map iA.hom
      rw [← Spec.map_comp, ← Spec.map_comp, hcomm_away])
  let isoTot := morphismRestrictIsoSpecMapApp q hU hpreU ≪≫ isoAway
  let _ : Algebra (Localization.Away a) (Localization.Away (algebraMap A C a)) :=
    (Localization.awayMap (algebraMap A C) a).toAlgebra
  have hloc_alg : φ_loc.hom =
      algebraMap (Localization.Away a) (Localization.Away (algebraMap A C a)) := rfl
  have : IsFinite (Spec.map φ_loc) :=
    (IsFinite.SpecMap_iff _).mpr (hloc_alg ▸ RingHom.finite_algebraMap.mpr hfin_loc)
  have : Flat (Spec.map φ_loc) :=
    Flat.SpecMap_iff.mpr (hloc_alg ▸ RingHom.flat_algebraMap_iff.mpr hflat_loc)
  have : Etale (Spec.map φ_loc) :=
    HasRingHomProperty.Spec_iff.mpr (hloc_alg ▸ RingHom.etale_algebraMap.mpr het_loc)
  have : IsFinite (q ∣_ U) := (MorphismProperty.arrow_mk_iso_iff @IsFinite isoTot).mpr ‹_›
  have : Flat (q ∣_ U) := (MorphismProperty.arrow_mk_iso_iff @Flat isoTot).mpr ‹_›
  have : Etale (q ∣_ U) := (MorphismProperty.arrow_mk_iso_iff @Etale isoTot).mpr ‹_›
  have : Surjective q := q.surjective_of_universallyClosed_of_isDominant
  have : Surjective (q ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict q U).flip ‹_›
  let u₀ : U := ⟨genericPoint Y, hηU⟩; let d := (q ∣_ U).finrank u₀
  have hd_pos : 1 ≤ d := (q ∣_ U).one_le_finrank_iff_surjective.mpr ‹_› u₀
  have hd_const : ∀ u : U, (q ∣_ U).finrank u = d := fun u ↦
    (q ∣_ U).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace u u₀
  refine ⟨U, d, hU, hUn, hU_dense, hd_pos, ‹_›, ‹_›, ‹_›, ‹_›, hd_const, fun {_} u ↦ ?_⟩
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _
    (isPullback_morphismRestrict q U).flip u).symm.trans (hd_const u)

end GenericFiniteEtaleLocus

section BirationalNormalIsomorphism

/-- **Isomorphism criterion for integral birational morphisms onto normal schemes**: if `Y` is a
normal integral scheme and `q : Z ⟶ Y` is an integral dominant morphism from an integral scheme `Z`
whose induced function-field homomorphism `q.functionFieldMap` is an isomorphism, then `q` is an
isomorphism of schemes. -/
theorem Scheme.Hom.isIso_of_isIntegralHom_of_isIso_functionFieldMap {Z Y : Scheme.{u}}
    [IsIntegral Z] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (q : Z ⟶ Y) [IsIntegralHom q] [IsDominant q] [IsIso q.functionFieldMap] :
    IsIso q := by
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ (iSup_affineOpens_eq_top Y)]
  rintro ⟨V, hV⟩; rw [MorphismProperty.isomorphisms.iff]
  obtain hVe | hVne := (V : Set Y).eq_empty_or_nonempty
  · have : IsEmpty V := Set.isEmpty_coe_sort.mpr hVe; infer_instance
  have : Nonempty V := hVne.to_subtype
  rw [isIso_morphismRestrict_iff_isIso_app q hV, ConcreteCategory.isIso_iff_bijective]
  let A := Γ(Y, V); let C := Γ(Z, q ⁻¹ᵁ V); let K := Y.functionField; let M := Z.functionField
  let _ : Algebra A C := (q.app V).hom.toAlgebra
  let _ : Algebra K M := q.functionFieldAlgebra
  let _ : Algebra A M := (Y.germToFunctionField V ≫ q.functionFieldMap).hom.toAlgebra
  have : IsScalarTower A K M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A C M := .of_algebraMap_eq fun s ↦
    congr($(q.germToFunctionField_functionFieldMap V) s)
  have : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen Y V hV
  have hIC : IsIntegrallyClosed A :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hV
  have : IsIntegrallyClosedIn A K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp hIC
  have : Algebra.IsIntegral A C := algebraMap_isIntegral_iff.mp (q.isIntegral_app V hV)
  have : FaithfulSMul C M :=
    (faithfulSMul_iff_algebraMap_injective C M).mpr (Z.germToFunctionField_injective (q ⁻¹ᵁ V))
  exact bijective_algebraMap_of_isIntegrallyClosedIn_of_surjective_fraction A K C M
    (ConcreteCategory.bijective_of_isIso q.functionFieldMap).2

/-- An integral dominant morphism `q : Z ⟶ Y` from an integral scheme `Z` onto a normal integral
scheme `Y` is an isomorphism if and only if `q.functionFieldMap` is an isomorphism. -/
theorem Scheme.Hom.isIso_iff_isIso_functionFieldMap_of_isIntegralHom {Z Y : Scheme.{u}}
    [IsIntegral Z] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (q : Z ⟶ Y) [IsIntegralHom q] [IsDominant q] :
    IsIso q ↔ IsIso q.functionFieldMap :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ q.isIso_of_isIntegralHom_of_isIso_functionFieldMap⟩

/-- An integral dominant separable morphism `q : Z ⟶ Y` onto a normal integral scheme `Y` whose
induced function-field extension is purely inseparable is an isomorphism. -/
theorem Scheme.Hom.isIso_of_isSeparableMorphism_of_isPurelyInseparable
    {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (q : Z ⟶ Y) [IsIntegralHom q] [IsDominant q] (hq : q.IsSeparableMorphism)
    (hpi : @IsPurelyInseparable Y.functionField Z.functionField _ _ q.functionFieldAlgebra) :
    IsIso q := by
  let _ : Algebra Y.functionField Z.functionField := q.functionFieldAlgebra
  have : Algebra.IsSeparable Y.functionField Z.functionField := (q.isSeparableMorphism_iff).mp hq
  have : IsIso q.functionFieldMap := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨q.functionFieldMap.hom.injective,
      IsPurelyInseparable.surjective_algebraMap_of_isSeparable Y.functionField Z.functionField⟩
  exact q.isIso_of_isIntegralHom_of_isIso_functionFieldMap

/-- An integral dominant separable universally injective morphism `q : Z ⟶ Y` onto a normal
integral scheme `Y` is an isomorphism. -/
theorem Scheme.Hom.isIso_of_isSeparableMorphism_of_universallyInjective
    {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (q : Z ⟶ Y) [IsIntegralHom q] [IsDominant q] [UniversallyInjective q]
    (hq : q.IsSeparableMorphism) : IsIso q :=
  q.isIso_of_isSeparableMorphism_of_isPurelyInseparable hq
    q.isPurelyInseparable_functionField_of_universallyInjective

end BirationalNormalIsomorphism

section ConnectedFiberRigidity

private lemma subsingleton_of_isDiscrete_of_isPreconnected {α : Type*} [TopologicalSpace α]
    {s : Set α} (hd : IsDiscrete s) (hp : _root_.IsPreconnected s) : Subsingleton s := by
  have : DiscreteTopology s := isDiscrete_iff_discreteTopology.mp hd
  have hprec : PreconnectedSpace s := Subtype.preconnectedSpace hp
  refine ⟨fun a b ↦ ?_⟩; by_contra hab
  exact (hprec.isPreconnected_univ {a} {a}ᶜ (isOpen_discrete _) (isOpen_discrete _)
    (fun x _ ↦ Classical.em (x = a)) ⟨a, trivial, rfl⟩ ⟨b, trivial, Ne.symm hab⟩).elim
    fun _ ⟨_, hza, hzna⟩ ↦ hzna hza

private lemma exists_isClosed_mem_of_dense {Y : Scheme.{u}} [Nonempty Y] [JacobsonSpace Y]
    {U : Y.Opens} (hU : Dense (U : Set Y)) : ∃ y ∈ U, IsClosed ({y} : Set Y) := by
  have hcl : Dense ((U : Set Y) ∩ closedPoints Y) := by
    rw [dense_iff_closure_eq,
      JacobsonSpace.closure_inter_closedPoints_eq_closure U.isOpen.isLocallyClosed,
      ← dense_iff_closure_eq]; exact hU
  obtain ⟨y, hyU, hy_mem⟩ := hcl.nonempty
  exact ⟨y, hyU, mem_closedPoints_iff.mp hy_mem⟩

/-- At any point `y : Y` with separably closed residue field, if a finite étale morphism
`f : Z ⟶ Y` has subsingleton topological fiber `f ⁻¹' {y}`, then `f.finrank y ≤ 1`. -/
theorem Scheme.Hom.finrank_le_one_of_etale_of_subsingleton_preimage {Z Y : Scheme.{u}}
    (f : Z ⟶ Y) [IsFinite f] [Etale f] (y : Y) [IsSepClosed (Y.residueField y)]
    (hsub : Subsingleton (f ⁻¹' {y})) : f.finrank y ≤ 1 := by
  let K := Y.residueField y; let ι : Spec (.of K) ⟶ Y := Y.fromSpecResidueField y
  let fK : pullback f ι ⟶ Spec (.of K) := pullback.snd f ι
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  have hs : ι s = y := Y.fromSpecResidueField_apply y s
  rw [← hs, ← Scheme.Hom.finrank_pullback_snd f ι s, ← fK.natCard_eq_finrank_of_etale s]
  have hsubK : Subsingleton (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk fK) := ⟨fun σ₁ σ₂ ↦ by
    ext1
    have h₁ : σ₁.left ≫ fK = 𝟙 (Spec (.of K)) := Over.w σ₁
    have h₂ : σ₂.left ≫ fK = 𝟙 (Spec (.of K)) := Over.w σ₂
    have hmem : ∀ (g : Spec (.of K) ⟶ pullback f ι), g ≫ fK = 𝟙 (Spec (.of K)) →
        pullback.fst f ι (g s) ∈ f ⁻¹' {y} := fun g hg ↦ by
      change (pullback.fst f ι ≫ f) (g s) = y
      rw [pullback.condition]; change ι ((g ≫ fK) s) = y; rw [hg]; exact hs
    have hfst_eq : pullback.fst f ι (σ₁.left s) = pullback.fst f ι (σ₂.left s) :=
      congrArg Subtype.val (hsub.elim ⟨_, hmem σ₁.left h₁⟩ ⟨_, hmem σ₂.left h₂⟩)
    have hpt : σ₁.left s = σ₂.left s := (pullback.fst f ι).injective hfst_eq
    have := TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section h₁ s
    exact TauCeti.AlgebraicGeometry.hom_ext_of_isIso_residueFieldMap (f := fK)
      (h₁.trans h₂.symm) hpt⟩
  have : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk fK) := Finite.of_subsingleton
  cases nonempty_fintype (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk fK)
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsubK

/-- At any point `y : Y` with separably closed residue field, if a finite étale morphism
`f : Z ⟶ Y` has preconnected topological fiber `f ⁻¹' {y}`, then `f.finrank y ≤ 1`. -/
theorem Scheme.Hom.finrank_le_one_of_etale_of_isPreconnected_preimage {Z Y : Scheme.{u}}
    (f : Z ⟶ Y) [IsFinite f] [Etale f] (y : Y) [IsSepClosed (Y.residueField y)]
    (hp : _root_.IsPreconnected (f ⁻¹' {y})) : f.finrank y ≤ 1 :=
  f.finrank_le_one_of_etale_of_subsingleton_preimage y
    (subsingleton_of_isDiscrete_of_isPreconnected (f.isDiscrete_preimage_singleton y) hp)

/-- At any point `y : Y` with separably closed residue field, if a finite étale morphism
`f : Z ⟶ Y` has connected topological fiber `f ⁻¹' {y}`, then `f.finrank y = 1`. -/
theorem Scheme.Hom.finrank_eq_one_of_etale_of_isConnected_preimage {Z Y : Scheme.{u}}
    (f : Z ⟶ Y) [IsFinite f] [Etale f] (y : Y) [IsSepClosed (Y.residueField y)]
    (hc : _root_.IsConnected (f ⁻¹' {y})) : f.finrank y = 1 := by
  obtain ⟨z, hz⟩ := hc.nonempty
  have hge : 1 ≤ f.finrank y := (Set.mem_singleton_iff.mp hz) ▸ f.one_le_finrank_map z
  exact le_antisymm (f.finrank_le_one_of_etale_of_isPreconnected_preimage y hc.isPreconnected) hge

private lemma isAlgClosed_residueField_of_isClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] {x : X}
    (hx : IsClosed ({x} : Set X)) : IsAlgClosed (X.residueField x) :=
  IsAlgClosed.of_ringEquiv k (X.residueField x)
    ((RingEquiv.refl k).trans (residueFieldIsoBase π x hx).symm.commRingCatIsoToRingEquiv)

/-- **Connected-fiber isomorphism rigidity over normal varieties**: let `k` be an algebraically
closed field, let `Y` be a normal integral scheme locally of finite type over `Spec (.of k)`, and
let `q : Z ⟶ Y` be a finite dominant (equivalently finite surjective) separable morphism from an
integral scheme `Z`. If there exists a dense open `V : Y.Opens` such that `q ⁻¹' {y}` is
preconnected for every closed point `y ∈ V`, then `q` is an isomorphism of schemes. -/
theorem Scheme.Hom.isIso_of_isSeparableMorphism_of_preconnected_fibers
    {k : Type u} [Field k] [IsAlgClosed k] {Z Y : Scheme.{u}}
    [IsIntegral Z] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (q : Z ⟶ Y) [IsFinite q] [IsDominant q]
    (πY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType πY]
    (hq : q.IsSeparableMorphism)
    {V : Y.Opens} (hV_dense : Dense (V : Set Y))
    (hconn : ∀ y ∈ V, IsClosed ({y} : Set Y) → _root_.IsPreconnected (q ⁻¹' {y})) :
    IsIso q := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian πY
  obtain ⟨U, d, _, hUn, hU_dense, hd_pos, hfinU, hflatU, _, hetU, hd_const, -⟩ :=
    q.exists_dense_open_etale_of_isSeparableMorphism hq
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace πY
  obtain ⟨y₀, ⟨hy₀U, hy₀V⟩, hy₀_cl⟩ :=
    exists_isClosed_mem_of_dense (U := U ⊓ V) (hU_dense.inter_of_isOpen_left hV_dense U.isOpen)
  let u₀ : U.toScheme := ⟨y₀, hy₀U⟩
  have hu₀_cl : IsClosed ({u₀} : Set U.toScheme) := by
    convert hy₀_cl.preimage U.ι.continuous
    ext u; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have : IsAlgClosed (U.toScheme.residueField u₀) :=
    isAlgClosed_residueField_of_isClosed (U.ι ≫ πY) hu₀_cl
  have hsub_q : Subsingleton (q ⁻¹' {y₀}) :=
    subsingleton_of_isDiscrete_of_isPreconnected
      (q.isDiscrete_preimage_singleton y₀) (hconn y₀ hy₀V hy₀_cl)
  have hsub_U : Subsingleton ((q ∣_ U) ⁻¹' {u₀}) := ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ by
    have hmem : ∀ (z : ↥(q ⁻¹ᵁ U)), (q ∣_ U) z = u₀ → z.1 ∈ q ⁻¹' {y₀} := fun z hz ↦
      (morphismRestrict_base_coe q U z).symm.trans (congrArg Subtype.val hz)
    have hval : z₁.1 = z₂.1 :=
      congrArg (Subtype.val : q ⁻¹' {y₀} → Z) (hsub_q.elim ⟨z₁.1, hmem z₁ hz₁⟩ ⟨z₂.1, hmem z₂ hz₂⟩)
    exact Subtype.ext (Subtype.ext hval)⟩
  have hd_eq : d = 1 := le_antisymm
    (hd_const u₀ ▸ (q ∣_ U).finrank_le_one_of_etale_of_subsingleton_preimage u₀ hsub_U) hd_pos
  have : IsIso (q ∣_ U) := (q ∣_ U).isIso_iff_finrank_eq.mpr (by
    ext u; rw [Pi.one_apply, hd_const u, hd_eq])
  have : TauCeti.AlgebraicGeometry.IsModification q :=
    { exists_isIso_morphismRestrict :=
        ⟨U, hU_dense, (q ⁻¹ᵁ U).isOpen.dense ⟨_, (inv (q ∣_ U) u₀).2⟩, ‹_›⟩ }
  exact TauCeti.AlgebraicGeometry.IsModification.isIso_of_isFinite q

end ConnectedFiberRigidity

section SteinConnectedFiberPropagation

private lemma preimage_singleton_eq_of_comp_bijective {X Xhat Y : Scheme.{u}}
    (p : X ⟶ Y) (pc : X ⟶ Xhat) (pf : Xhat ⟶ Y) (hp : p = pc ≫ pf)
    (hbij : Function.Bijective pf) (y : Y) :
    ∃ xhat : Xhat, p ⁻¹' {y} = pc ⁻¹' {xhat} := by
  obtain ⟨xhat, hxhat, huniq⟩ := hbij.existsUnique y
  refine ⟨xhat, Set.ext fun x ↦ ⟨fun hxy ↦ huniq (pc x) ?_, fun hxx ↦ ?_⟩⟩
  · rwa [Set.mem_preimage, Set.mem_singleton_iff, hp, Scheme.Hom.comp_apply] at hxy
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at hxx ⊢
    rw [hp, Scheme.Hom.comp_apply, hxx, hxhat]

/-- **Stein-type connected-fiber propagation along any radicial–separable factorization**: let `k`
be an algebraically closed field and `Y` a normal integral scheme locally of finite type over
`Spec (.of k)`. Suppose `p = pc ≫ pf : X ⟶ Xhat ⟶ Y` satisfies `∀ xhat, IsConnected (pc ⁻¹' {xhat})`
and `pf` factors through an integral scheme `Y'` as `pf = p₁ ≫ q₁` where `p₁` is a universal
homeomorphism and `q₁` is finite, dominant, and separable. If `p ⁻¹' {y}` is preconnected for all
closed points `y` in a dense open `V : Y.Opens`, then `q₁` is an isomorphism, `pf` is bijective on
points, and `p ⁻¹' {y}` is connected for every point `y : Y`. -/
theorem Scheme.Hom.isIso_and_isConnected_preimage_of_radicial_separable
    {k : Type u} [Field k] [IsAlgClosed k] {X Xhat Y' Y : Scheme.{u}}
    [IsIntegral Y'] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (p : X ⟶ Y) (πY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType πY]
    (pc : X ⟶ Xhat) (pf : Xhat ⟶ Y) (hp : p = pc ≫ pf)
    (hpc : ∀ xhat : Xhat, _root_.IsConnected (pc ⁻¹' {xhat}))
    (p₁ : Xhat ⟶ Y') (q₁ : Y' ⟶ Y) (hpf : pf = p₁ ≫ q₁)
    [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism p₁]
    [IsFinite q₁] [IsDominant q₁] (hq₁ : q₁.IsSeparableMorphism)
    {V : Y.Opens} (hV_dense : Dense (V : Set Y))
    (hconn : ∀ y ∈ V, IsClosed ({y} : Set Y) → _root_.IsPreconnected (p ⁻¹' {y})) :
    IsIso q₁ ∧ Function.Bijective pf ∧ ∀ y : Y, _root_.IsConnected (p ⁻¹' {y}) := by
  have hp_fac : p = (pc ≫ p₁) ≫ q₁ := by rw [Category.assoc, ← hpf, hp]
  have hp₁_bij : Function.Bijective p₁ :=
    (TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isHomeomorph p₁).bijective
  have hq₁_preconn : ∀ y ∈ V, IsClosed ({y} : Set Y) → _root_.IsPreconnected (q₁ ⁻¹' {y}) := by
    intro y hyV hy_cl
    have himg : (pc ≫ p₁) '' (p ⁻¹' {y}) = q₁ ⁻¹' {y} := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz, ← Scheme.Hom.comp_apply, ← hp_fac, hx],
        fun hzy ↦ ?_⟩
      obtain ⟨xhat, hxhat⟩ := hp₁_bij.2 z; obtain ⟨x, hx⟩ := (hpc xhat).nonempty
      exact ⟨x, by rw [hp_fac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx, hxhat, hzy],
        by rw [Scheme.Hom.comp_apply, hx, hxhat]⟩
    exact himg ▸ (hconn y hyV hy_cl).image _ (pc ≫ p₁).continuous.continuousOn
  have : IsIso q₁ :=
    q₁.isIso_of_isSeparableMorphism_of_preconnected_fibers πY hq₁ hV_dense hq₁_preconn
  have hpf_bij : Function.Bijective pf := by
    have hcoe : (pf : Xhat → Y) = q₁ ∘ p₁ := funext fun _ ↦ by
      rw [hpf, Scheme.Hom.comp_apply]; rfl
    exact hcoe ▸ (Scheme.homeoOfIso (asIso q₁)).bijective.comp hp₁_bij
  refine ⟨‹_›, hpf_bij, fun y ↦ ?_⟩
  obtain ⟨xhat, hfib⟩ := preimage_singleton_eq_of_comp_bijective p pc pf hp hpf_bij y
  exact hfib ▸ hpc xhat

/-- **Global Stein connected-fiber and Frobenius-cover theorem**: let `k` be an algebraically closed
field and `Y` a normal integral scheme locally of finite type over `Spec (.of k)`. Suppose
`p = pc ≫ pf : X ⟶ Xhat ⟶ Y` factors through an integral scheme `Xhat` where `pc` has connected
fibers and `pf` is finite and dominant (equivalently finite and surjective). If `p ⁻¹' {y}` is
preconnected for all closed points `y` in a dense open `V : Y.Opens`, then `pf` is a Frobenius
cover (`IsFrobCover pf`), `pf` is bijective on points, and `p ⁻¹' {y}` is connected for every
`y : Y`. -/
theorem Scheme.Hom.isFrobCover_and_isConnected_preimage_of_stein
    {k : Type u} [Field k] [IsAlgClosed k] {X Xhat Y : Scheme.{u}}
    [IsIntegral Xhat] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (p : X ⟶ Y) (πY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType πY]
    (pc : X ⟶ Xhat) (pf : Xhat ⟶ Y) [IsFinite pf] [IsDominant pf]
    (hp : p = pc ≫ pf)
    (hpc : ∀ xhat : Xhat, _root_.IsConnected (pc ⁻¹' {xhat}))
    {V : Y.Opens} (hV_dense : Dense (V : Set Y))
    (hconn : ∀ y ∈ V, IsClosed ({y} : Set Y) → _root_.IsPreconnected (p ⁻¹' {y})) :
    IsFrobCover pf ∧ Function.Bijective pf ∧ ∀ y : Y, _root_.IsConnected (p ⁻¹' {y}) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian πY
  obtain ⟨Y', _, p₁, q₁, _, hfac, hfrob₁, _, _, hsep₁⟩ :=
    pf.exists_isFrobCover_isSeparableMorphism_factorization
  have : TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism p₁ := hfrob₁.isUniversalHomeomorphism
  obtain ⟨_, hbij, hconn_all⟩ :=
    p.isIso_and_isConnected_preimage_of_radicial_separable πY pc pf hp hpc p₁ q₁ hfac.symm hsep₁
      hV_dense hconn
  exact ⟨hfac ▸ IsFrobCover.comp p₁ q₁, hbij, hconn_all⟩

/-- **Connected-fiber permanence along a Stein factorization**: under the hypotheses of
`Scheme.Hom.isFrobCover_and_isConnected_preimage_of_stein`, the topological fiber `p ⁻¹' {y}` is
connected for every point `y : Y`. -/
theorem Scheme.Hom.isConnected_preimage_of_stein
    {k : Type u} [Field k] [IsAlgClosed k] {X Xhat Y : Scheme.{u}}
    [IsIntegral Xhat] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (p : X ⟶ Y) (πY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType πY]
    (pc : X ⟶ Xhat) (pf : Xhat ⟶ Y) [IsFinite pf] [IsDominant pf]
    (hp : p = pc ≫ pf) (hpc : ∀ xhat : Xhat, _root_.IsConnected (pc ⁻¹' {xhat}))
    {V : Y.Opens} (hV_dense : Dense (V : Set Y))
    (hconn : ∀ y ∈ V, IsClosed ({y} : Set Y) → _root_.IsPreconnected (p ⁻¹' {y})) :
    ∀ y : Y, _root_.IsConnected (p ⁻¹' {y}) :=
  (p.isFrobCover_and_isConnected_preimage_of_stein πY pc pf hp hpc hV_dense hconn).2.2

/-- **Characteristic-zero Stein isomorphism and connected-fiber theorem**: over an algebraically
closed field `k` of characteristic zero, under the hypotheses of
`Scheme.Hom.isFrobCover_and_isConnected_preimage_of_stein`, the finite factor `pf : Xhat ⟶ Y` is an
isomorphism of schemes and `p ⁻¹' {y}` is connected for every `y : Y`. -/
theorem Scheme.Hom.isIso_and_isConnected_preimage_of_stein_of_charZero
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Xhat Y : Scheme.{u}}
    [IsIntegral Xhat] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (p : X ⟶ Y) (πY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType πY]
    (pc : X ⟶ Xhat) (pf : Xhat ⟶ Y) [IsFinite pf] [IsDominant pf]
    (hp : p = pc ≫ pf) (hpc : ∀ xhat : Xhat, _root_.IsConnected (pc ⁻¹' {xhat}))
    {V : Y.Opens} (hV_dense : Dense (V : Set Y))
    (hconn : ∀ y ∈ V, IsClosed ({y} : Set Y) → _root_.IsPreconnected (p ⁻¹' {y})) :
    IsIso pf ∧ ∀ y : Y, _root_.IsConnected (p ⁻¹' {y}) := by
  obtain ⟨hfrob, -, hfib⟩ :=
    p.isFrobCover_and_isConnected_preimage_of_stein πY pc pf hp hpc hV_dense hconn
  have : UniversallyInjective pf := hfrob.toUniversallyInjective
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let φk : k →+* Y.functionField :=
    ((πY.appTop ≫ Y.germToFunctionField ⊤).hom).comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have : CharZero Y.functionField := charZero_of_injective_ringHom φk.injective
  let _ : Algebra Y.functionField Xhat.functionField := pf.functionFieldAlgebra
  have : IsPurelyInseparable Y.functionField Xhat.functionField :=
    pf.isPurelyInseparable_functionField_of_universallyInjective
  have hsurj : Function.Surjective pf.functionFieldMap.hom := fun z ↦ by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Y.functionField 1 z
    rw [one_pow, pow_one, pf.algebraMap_functionFieldAlgebra_apply] at hy
    exact ⟨y, hy⟩
  have : IsIso pf.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨pf.functionFieldMap.hom.injective, hsurj⟩
  exact ⟨pf.isIso_of_isIntegralHom_of_isIso_functionFieldMap, hfib⟩

/-- **Irreducibility of fibers under open topological trivialization**: if `X` is an irreducible
topological space, `p : X → Y` is continuous and surjective, `V ⊆ Y` is open, and `p ⁻¹' V` is
homeomorphic to `V × F` over `V`, then `p ⁻¹' {y}` is irreducible for every `y ∈ V`. -/
theorem isIrreducible_preimage_singleton_of_trivialization_over_open
    {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    [IrreducibleSpace X] {p : X → Y} (hp : Continuous p) (hsurj : Function.Surjective p)
    {V : Set Y} (hVo : IsOpen V) (e : p ⁻¹' V ≃ₜ V × F)
    (he : ∀ x : p ⁻¹' V, (e x).1.1 = p x.1) {y : Y} (hy : y ∈ V) :
    IsIrreducible (p ⁻¹' {y}) := by
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hx₀V : x₀ ∈ p ⁻¹' V := by simpa only [Set.mem_preimage, hx₀] using hy
  have hpre_irr : IsIrreducible (p ⁻¹' V) :=
    ⟨⟨x₀, hx₀V⟩, (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset
      (hVo.preimage hp) (Set.subset_univ _)⟩
  have : IrreducibleSpace (p ⁻¹' V) := Subtype.irreducibleSpace hpre_irr
  have hVF_irr : IsIrreducible (Set.univ : Set (V × F)) := by
    rw [← e.range_coe, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (p ⁻¹' V)).image e e.continuous.continuousOn
  have hF_irr : IsIrreducible (Set.univ : Set F) := by
    have hsurj_snd : Prod.snd '' (Set.univ : Set (V × F)) = Set.univ :=
      Set.eq_univ_of_forall fun w ↦ ⟨(⟨y, hy⟩, w), trivial, rfl⟩
    exact hsurj_snd ▸ hVF_irr.image Prod.snd continuous_snd.continuousOn
  let g : F → X := fun w ↦ (e.symm (⟨y, hy⟩, w)).1
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hg_range : g '' Set.univ = p ⁻¹' {y} := by
    rw [Set.image_univ]; ext x
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, g]
    refine ⟨fun ⟨w, hw⟩ ↦ by rw [← hw, ← he (e.symm (⟨y, hy⟩, w)), e.apply_symm_apply],
      fun hxy ↦ ?_⟩
    have hxV : x ∈ p ⁻¹' V := by simpa only [Set.mem_preimage, hxy] using hy
    refine ⟨(e ⟨x, hxV⟩).2, ?_⟩
    have hpair : (⟨y, hy⟩, (e ⟨x, hxV⟩).2) = e ⟨x, hxV⟩ :=
      Prod.ext (Subtype.ext ((he ⟨x, hxV⟩).trans hxy)).symm rfl
    rw [hpair, e.symm_apply_apply]
  exact hg_range ▸ hF_irr.image g hg_cont.continuousOn

/-- **Connected-fiber corollary under open topological trivialization**: if `X` is irreducible,
`p = pc ≫ pf : X ⟶ Xhat ⟶ Y` is surjective onto a normal integral locally-of-finite-type `k`-scheme
`Y` over algebraically closed `k` with `pc` having connected fibers and `pf` finite and dominant,
and `p ⁻¹' V` is homeomorphic over a dense open `V : Y.Opens` to `V × F`, then `p ⁻¹' {y}` is
connected for every `y : Y`. -/
theorem Scheme.Hom.isConnected_preimage_of_trivialization_of_stein
    {k : Type u} [Field k] [IsAlgClosed k] {X Xhat Y : Scheme.{u}} {F : Type*}
    [TopologicalSpace F] [IrreducibleSpace X] [IsIntegral Xhat] [IsIntegral Y]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Y]
    (p : X ⟶ Y) [Surjective p] (πY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType πY]
    (pc : X ⟶ Xhat) (pf : Xhat ⟶ Y) [IsFinite pf] [IsDominant pf]
    (hp : p = pc ≫ pf) (hpc : ∀ xhat : Xhat, _root_.IsConnected (pc ⁻¹' {xhat}))
    {V : Y.Opens} (hV_dense : Dense (V : Set Y)) (e : p ⁻¹' (V : Set Y) ≃ₜ V × F)
    (he : ∀ x : p ⁻¹' (V : Set Y), (e x).1.1 = p x.1) :
    ∀ y : Y, _root_.IsConnected (p ⁻¹' {y}) :=
  p.isConnected_preimage_of_stein πY pc pf hp hpc hV_dense fun _ hyV _ ↦
    (isIrreducible_preimage_singleton_of_trivialization_over_open
      p.continuous p.surjective V.isOpen e he hyV).isPreirreducible.isPreconnected

end SteinConnectedFiberPropagation

section NontrivialWitnesses

open scoped Polynomial

/-- For any nontrivial commutative ring `R`, `Spec (.of R[X])` is a nontrivial scheme. -/
scoped instance instNontrivialSpecPolynomialOfNontrivial {R : Type u} [CommRing R] [Nontrivial R] :
    Nontrivial (Spec (.of R[X])) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have : m.IsPrime := hm.isPrime
  let q : PrimeSpectrum R := ⟨m, inferInstance⟩
  let p₀ : PrimeSpectrum R[X] := PrimeSpectrum.comap (Polynomial.evalRingHom 0) q
  let p₁ : PrimeSpectrum R[X] := PrimeSpectrum.comap (Polynomial.evalRingHom 1) q
  refine ⟨⟨p₀, p₁, fun h ↦ hm.ne_top ?_⟩⟩
  have hX₀ : (Polynomial.X : R[X]) ∈ p₀.asIdeal := by simp [p₀]
  have hX₁ : (Polynomial.X - 1 : R[X]) ∈ p₁.asIdeal := by simp [p₁]
  have h1 : (1 : R) ∈ m := by
    have hmem : (Polynomial.X : R[X]) - (Polynomial.X - 1) ∈ p₁.asIdeal := sub_mem (h ▸ hX₀) hX₁
    simpa [p₁] using hmem
  exact Ideal.eq_top_of_isUnit_mem m h1 isUnit_one

/-- Over any field `k`, `Localization.Away (X : k[X])` is an integral domain. -/
scoped instance instIsDomainAwayPolynomialX (k : Type u) [Field k] :
    IsDomain (Localization.Away (Polynomial.X : k[X])) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (Polynomial.X_ne_zero : (Polynomial.X : k[X]) ≠ 0)))

/-- Over any field `k`, `Spec (.of (Localization.Away (X : k[X])))` (`𝔾_{m, k}`) is nontrivial. -/
scoped instance instNontrivialSpecAwayPolynomialX (k : Type u) [Field k] :
    Nontrivial (Spec (.of (Localization.Away (Polynomial.X : k[X])))) := by
  let Gm := Localization.Away (Polynomial.X : k[X])
  let ev1 : Gm →+* k := IsLocalization.Away.lift Polynomial.X (g := Polynomial.evalRingHom 1)
    (by simp)
  let p₀ : PrimeSpectrum Gm := ⊥; let p₁ : PrimeSpectrum Gm := PrimeSpectrum.comap ev1 ⊥
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  let s : Gm := algebraMap k[X] Gm (Polynomial.X - 1)
  have hs₁ : s ∈ p₁.asIdeal := by simp [p₁, s, ev1]
  have hs₀ : s ∈ p₀.asIdeal := by rw [h]; exact hs₁
  have hX1 : (Polynomial.X - 1 : k[X]) = 0 :=
    (IsLocalization.injective Gm (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (Polynomial.X_ne_zero : (Polynomial.X : k[X]) ≠ 0))))
      ((Ideal.mem_bot.mp hs₀).trans (map_zero _).symm)
  simpa using congrArg (fun p : k[X] ↦ p.coeff 0) hX1

section GmSquaring

variable (k : Type u) [Field k]

private abbrev GmRing : Type u := Localization.Away (Polynomial.X : k[X])

private noncomputable abbrev gmQuadPoly : (GmRing k)[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] (GmRing k) Polynomial.X)

/-- The squaring ring endomorphism `X ↦ X ^ 2` on `Localization.Away (X : k[X])`. -/
@[expose] noncomputable def gmSquaringRingHom :
    Localization.Away (Polynomial.X : k[X]) →+* Localization.Away (Polynomial.X : k[X]) :=
  IsLocalization.Away.lift Polynomial.X
    (g := ((IsScalarTower.toAlgHom k k[X] (Localization.Away (Polynomial.X : k[X]))).comp
      (Polynomial.aeval (Polynomial.X ^ 2 : k[X]))).toRingHom)
    (by simp [(IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Polynomial.X : k[X])) Polynomial.X).pow 2])

/-- Definitional equation for `gmSquaringRingHom k`. -/
theorem gmSquaringRingHom_def :
    gmSquaringRingHom k = IsLocalization.Away.lift Polynomial.X
      (g := ((IsScalarTower.toAlgHom k k[X] (Localization.Away (Polynomial.X : k[X]))).comp
        (Polynomial.aeval (Polynomial.X ^ 2 : k[X]))).toRingHom)
      (by simp [(IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (Polynomial.X : k[X])) Polynomial.X).pow 2]) := rfl

/-- `gmSquaringRingHom k` maps the image of `Polynomial.X` in `Localization.Away (X : k[X])` to its
square. -/
@[simp, grind =] theorem gmSquaringRingHom_algebraMap_X :
    gmSquaringRingHom k (algebraMap k[X] (Localization.Away (Polynomial.X : k[X])) Polynomial.X) =
      (algebraMap k[X] (Localization.Away (Polynomial.X : k[X])) Polynomial.X) ^ 2 := by
  simp [gmSquaringRingHom]

/-- `gmSquaringRingHom k` fixes the image of every constant polynomial `Polynomial.C c` (`c : k`) in
`Localization.Away (X : k[X])`. -/
@[simp, grind =] theorem gmSquaringRingHom_algebraMap_C (c : k) :
    gmSquaringRingHom k
        (algebraMap k[X] (Localization.Away (Polynomial.X : k[X])) (Polynomial.C c)) =
      algebraMap k[X] (Localization.Away (Polynomial.X : k[X])) (Polynomial.C c) := by
  simp [gmSquaringRingHom]

/-- The squaring morphism `𝔾_{m, k} ⟶ 𝔾_{m, k}` on `Spec (.of (Localization.Away (X : k[X])))`. -/
@[expose] noncomputable def gmSquaringHom :
    Spec (.of (Localization.Away (Polynomial.X : k[X]))) ⟶
      Spec (.of (Localization.Away (Polynomial.X : k[X]))) :=
  Spec.map (CommRingCat.ofHom (gmSquaringRingHom k))

/-- Definitional equation for `gmSquaringHom k`. -/
theorem gmSquaringHom_def :
    gmSquaringHom k = Spec.map (CommRingCat.ofHom (gmSquaringRingHom k)) := rfl

/-- On underlying prime ideals, `gmSquaringHom k` acts by comapping along `gmSquaringRingHom k`. -/
@[simp, grind =] theorem gmSquaringHom_apply
    (p : Spec (.of (Localization.Away (Polynomial.X : k[X])))) :
    gmSquaringHom k p = PrimeSpectrum.comap (gmSquaringRingHom k) p := rfl

private lemma monic_gmQuadPoly : (gmQuadPoly k).Monic :=
  Polynomial.monic_X_pow_sub_C _ two_ne_zero

private instance : Module.Free (GmRing k) (AdjoinRoot (gmQuadPoly k)) :=
  (monic_gmQuadPoly k).free_adjoinRoot

private instance : Module.Finite (GmRing k) (AdjoinRoot (gmQuadPoly k)) :=
  (monic_gmQuadPoly k).finite_adjoinRoot

private instance : IsFinite (Spec.map (CommRingCat.ofHom
    (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

private instance : Flat (Spec.map (CommRingCat.ofHom
    (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

private lemma locallyOfFiniteType_gmToBase :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (GmRing k)))) := by
  have hft_poly : Algebra.FiniteType k k[X] := inferInstance
  have hft_loc : Algebra.FiniteType k[X] (GmRing k) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (Polynomial.X : k[X])) (GmRing k)
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.trans hft_poly hft_loc))

private lemma root_gmQuadPoly_sq :
    (AdjoinRoot.root (gmQuadPoly k)) ^ 2 =
      algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))
        (algebraMap k[X] (GmRing k) Polynomial.X) :=
  sub_eq_zero.mp (by simpa [gmQuadPoly] using AdjoinRoot.eval₂_root (gmQuadPoly k))

private lemma isUnit_root_gmQuadPoly : IsUnit (AdjoinRoot.root (gmQuadPoly k)) := by
  have ht : IsUnit (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))
      (algebraMap k[X] (GmRing k) Polynomial.X)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := GmRing k) Polynomial.X).map _
  rw [← root_gmQuadPoly_sq k, sq] at ht; exact isUnit_of_mul_isUnit_left ht

private noncomputable def gmSquaringFwd : AdjoinRoot (gmQuadPoly k) →+* GmRing k :=
  AdjoinRoot.lift (gmSquaringRingHom k) (algebraMap k[X] (GmRing k) Polynomial.X)
    (by simp [gmQuadPoly])

private noncomputable def gmSquaringBwd : GmRing k →+* AdjoinRoot (gmQuadPoly k) :=
  IsLocalization.Away.lift Polynomial.X
    (g := Polynomial.eval₂RingHom ((algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))).comp
      ((algebraMap k[X] (GmRing k)).comp Polynomial.C)) (AdjoinRoot.root (gmQuadPoly k)))
    (by simpa using isUnit_root_gmQuadPoly k)

private noncomputable def gmSquaringAdjoinRootEquiv :
    AdjoinRoot (gmQuadPoly k) ≃+* GmRing k :=
  RingEquiv.ofRingHom (gmSquaringFwd k) (gmSquaringBwd k)
    (IsLocalization.ringHom_ext (.powers (Polynomial.X : k[X])) <|
      Polynomial.ringHom_ext' (by ext c; simp [gmSquaringFwd, gmSquaringBwd])
        (by simp [gmSquaringFwd, gmSquaringBwd]))
    (AdjoinRoot.ringHom_ext
      (IsLocalization.ringHom_ext (.powers (Polynomial.X : k[X])) <|
        Polynomial.ringHom_ext'
          (by ext c; simp [gmSquaringFwd, gmSquaringBwd, AdjoinRoot.algebraMap_eq])
          (by simp [gmSquaringFwd, gmSquaringBwd, root_gmQuadPoly_sq, AdjoinRoot.algebraMap_eq]))
      (by simp [gmSquaringFwd, gmSquaringBwd]))

private lemma gmSquaringHom_eq_iso_comp_specMap :
    gmSquaringHom k =
      Spec.map (CommRingCat.ofHom (gmSquaringAdjoinRootEquiv k).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k)))) := by
  rw [gmSquaringHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1; ext x
  change gmSquaringRingHom k x = gmSquaringFwd k (AdjoinRoot.of (gmQuadPoly k) x)
  simp [gmSquaringFwd]

private instance isIso_specMap_gmSquaringAdjoinRootEquiv :
    IsIso (Spec.map (CommRingCat.ofHom (gmSquaringAdjoinRootEquiv k).toRingHom)) := by
  change IsIso (Scheme.Spec.map (gmSquaringAdjoinRootEquiv k).toCommRingCatIso.hom.op)
  infer_instance

/-- The squaring morphism `gmSquaringHom k` on `𝔾_{m, k}` is a finite morphism. -/
scoped instance isFinite_gmSquaringHom : IsFinite (gmSquaringHom k) := by
  rw [gmSquaringHom_eq_iso_comp_specMap k]; infer_instance

/-- The squaring morphism `gmSquaringHom k` on `𝔾_{m, k}` is flat. -/
scoped instance flat_gmSquaringHom : Flat (gmSquaringHom k) := by
  rw [gmSquaringHom_eq_iso_comp_specMap k]; infer_instance

/-- Over any field `k`, `gmSquaringHom k` has constant rank `2` at every point of `𝔾_{m, k}`. -/
theorem finrank_gmSquaringHom_eq_two
    (y : Spec (.of (Localization.Away (Polynomial.X : k[X])))) :
    (gmSquaringHom k).finrank y = 2 := by
  let y' : PrimeSpectrum (GmRing k) := y
  have h1 := congrFun (Scheme.Hom.finrank_comp_left_of_isIso
    (Spec.map (CommRingCat.ofHom (gmSquaringAdjoinRootEquiv k).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k)))))) y
  rw [← gmSquaringHom_eq_iso_comp_specMap k] at h1
  refine h1.trans ((Scheme.Hom.finrank_SpecMap_algebraMap
    (GmRing k) (AdjoinRoot (gmQuadPoly k)) y').trans ?_)
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    (AdjoinRoot.powerBasis' (monic_gmQuadPoly k)).finrank, AdjoinRoot.powerBasis'_dim,
    Polynomial.natDegree_X_pow_sub_C, Nat.cast_ofNat]

/-- The squaring morphism `gmSquaringHom k` on `𝔾_{m, k}` is surjective. -/
scoped instance surjective_gmSquaringHom : Surjective (gmSquaringHom k) :=
  (gmSquaringHom k).one_le_finrank_iff_surjective.mp fun y ↦ by
    change 1 ≤ (gmSquaringHom k).finrank y; rw [finrank_gmSquaringHom_eq_two k y]; omega

/-- The squaring morphism `gmSquaringHom k` on `𝔾_{m, k}` is never an isomorphism. -/
theorem not_isIso_gmSquaringHom : ¬ IsIso (gmSquaringHom k) := fun hiso ↦ by
  let y₀ : Spec (.of (GmRing k)) := Classical.arbitrary _
  have h1 := congrFun ((gmSquaringHom k).isIso_iff_finrank_eq.mp hiso) y₀
  rw [Pi.one_apply, finrank_gmSquaringHom_eq_two k y₀] at h1; omega

/-- Over any field `k` in which `2` is invertible, `gmSquaringHom k` is étale. -/
scoped instance etale_gmSquaringHom [Invertible (2 : k)] : Etale (gmSquaringHom k) := by
  have h2_unit : IsUnit (2 : AdjoinRoot (gmQuadPoly k)) := by
    let φk : k →+* AdjoinRoot (gmQuadPoly k) :=
      (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))).comp
        ((algebraMap k[X] (GmRing k)).comp Polynomial.C)
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : k)).map φk
  have hsep : (gmQuadPoly k).Separable := by
    rw [Polynomial.separable_iff_isUnit_mk_derivative]
    have hder : Polynomial.derivative (gmQuadPoly k) = 2 * Polynomial.X := by
      simp [gmQuadPoly]; ring
    rw [hder, map_mul, map_ofNat, AdjoinRoot.mk_X]
    exact h2_unit.mul (isUnit_root_gmQuadPoly k)
  have : Algebra.Etale (GmRing k) (AdjoinRoot (gmQuadPoly k)) :=
    (monic_gmQuadPoly k).etale_adjoinRoot_iff.mpr hsep
  have : Etale (Spec.map (CommRingCat.ofHom
      (algebraMap (GmRing k) (AdjoinRoot (gmQuadPoly k))))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr ‹_›)
  rw [gmSquaringHom_eq_iso_comp_specMap k]; infer_instance

/-- Over any field `k` in which `2` is invertible, `gmSquaringHom k` is a separable morphism. -/
theorem isSeparableMorphism_gmSquaringHom [Invertible (2 : k)] :
    (gmSquaringHom k).IsSeparableMorphism :=
  Scheme.Hom.IsSeparableMorphism.of_etale (gmSquaringHom k)

/-- Over an algebraically closed field `k` with `2` invertible, the fiber of `gmSquaringHom k`
over every closed point of `𝔾_{m, k}` is disconnected (not preconnected). -/
theorem not_isPreconnected_preimage_gmSquaringHom_of_isClosed
    [IsAlgClosed k] [Invertible (2 : k)]
    {y : Spec (.of (Localization.Away (Polynomial.X : k[X])))}
    (hy_cl : IsClosed ({y} : Set (Spec (.of (Localization.Away (Polynomial.X : k[X])))))) :
    ¬ _root_.IsPreconnected (gmSquaringHom k ⁻¹' {y}) := by
  have := locallyOfFiniteType_gmToBase k
  have : IsAlgClosed ((Spec (.of (GmRing k))).residueField y) :=
    isAlgClosed_residueField_of_isClosed
      (Spec.map (CommRingCat.ofHom (algebraMap k (GmRing k)))) hy_cl
  intro hprec
  have hle := (gmSquaringHom k).finrank_le_one_of_etale_of_isPreconnected_preimage y hprec
  rw [finrank_gmSquaringHom_eq_two k y] at hle; omega

end GmSquaring

/-- **Sharpness of the preconnected-fiber hypothesis**: over `AlgebraicClosure ℚ`, there exist a
nontrivial normal integral locally-of-finite-type scheme `Y` and a finite, surjective, dominant,
étale, separable endomorphism `q : Y ⟶ Y` (satisfying all hypotheses of
`Scheme.Hom.isIso_of_isSeparableMorphism_of_preconnected_fibers` except preconnected closed-point
fibers) such that `q.finrank y = 2` for all `y : Y`, `¬ IsIso q`, and every dense open
`V : Y.Opens` contains a closed point with disconnected fiber. -/
theorem exists_nontrivial_not_isIso_separable_of_disconnected_fibers :
    ∃ (Y : Scheme.{0}) (_ : Nontrivial Y) (_ : IsIntegral Y)
      (_ : TauCeti.AlgebraicGeometry.IsNormalScheme Y)
      (πY : Y ⟶ Spec (.of (AlgebraicClosure ℚ))) (_ : LocallyOfFiniteType πY)
      (q : Y ⟶ Y) (_ : IsFinite q) (_ : Surjective q) (_ : Etale q),
      q.IsSeparableMorphism ∧ (∀ y : Y, q.finrank y = 2) ∧ ¬ IsIso q ∧
      ∀ (V : Y.Opens), Dense (V : Set Y) →
        ∃ y ∈ V, IsClosed ({y} : Set Y) ∧ ¬ _root_.IsPreconnected (q ⁻¹' {y}) := by
  let k := AlgebraicClosure ℚ; let R := Localization.Away (Polynomial.X : k[X])
  let Y : Scheme.{0} := Spec (.of R)
  have : Invertible (2 : k) := invertibleOfNonzero (two_ne_zero : (2 : k) ≠ 0)
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization _ _
    (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (Polynomial.X_ne_zero : (Polynomial.X : k[X]) ≠ 0)))
  let πY : Y ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : LocallyOfFiniteType πY := locallyOfFiniteType_gmToBase k
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace πY
  refine ⟨Y, inferInstance, inferInstance, inferInstance, πY, ‹_›, gmSquaringHom k, inferInstance,
    inferInstance, inferInstance, isSeparableMorphism_gmSquaringHom k,
    finrank_gmSquaringHom_eq_two k, not_isIso_gmSquaringHom k, fun V hV_dense ↦ ?_⟩
  obtain ⟨y, hyV, hy_cl⟩ := exists_isClosed_mem_of_dense hV_dense
  exact ⟨y, hyV, hy_cl, not_isPreconnected_preimage_gmSquaringHom_of_isClosed k hy_cl⟩

/-- The affine-line translation morphism `X ↦ X + 1` on `Spec (.of k[X])`. -/
@[expose] noncomputable def affineLineShiftHom (k : Type u) [Field k] :
    Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X + 1 : k[X])).toRingHom)

/-- Definitional equation for `affineLineShiftHom k`. -/
theorem affineLineShiftHom_def (k : Type u) [Field k] :
    affineLineShiftHom k =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X + 1 : k[X])).toRingHom) := rfl

/-- On underlying prime ideals, `affineLineShiftHom k` acts by comapping along evaluation at
`Polynomial.X + 1`. -/
@[simp, grind =] theorem affineLineShiftHom_apply (k : Type u) [Field k] (p : Spec (.of k[X])) :
    affineLineShiftHom k p =
      PrimeSpectrum.comap (Polynomial.aeval (Polynomial.X + 1 : k[X])).toRingHom p := rfl

/-- The affine-line translation morphism `affineLineShiftHom k` is an isomorphism. -/
scoped instance isIso_affineLineShiftHom (k : Type u) [Field k] :
    IsIso (affineLineShiftHom k) := by
  let φ : k[X] →+* k[X] := (Polynomial.aeval (Polynomial.X + 1 : k[X])).toRingHom
  let ψ : k[X] →+* k[X] := (Polynomial.aeval (Polynomial.X - 1 : k[X])).toRingHom
  let e : k[X] ≃+* k[X] := RingEquiv.ofRingHom φ ψ
    (Polynomial.ringHom_ext' (by ext c; simp [φ, ψ]) (by simp [φ, ψ]))
    (Polynomial.ringHom_ext' (by ext c; simp [φ, ψ]) (by simp [φ, ψ]))
  change IsIso (Scheme.Spec.map e.toCommRingCatIso.hom.op); infer_instance

/-- Over any algebraically closed field `k`, `affineLineShiftHom k` on the nontrivial normal
integral affine line `Spec (.of k[X])` is non-identity (`≠ 𝟙 _`) and satisfies all hypotheses of
`Scheme.Hom.isIso_of_isSeparableMorphism_of_preconnected_fibers`. -/
theorem nontrivial_and_isIso_affineLineShiftHom (k : Type u) [Field k] [IsAlgClosed k] :
    let Y : Scheme.{u} := Spec (.of k[X])
    let πY : Y ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom Polynomial.C)
    Nontrivial Y ∧ affineLineShiftHom k ≠ 𝟙 Y ∧
      LocallyOfFiniteType πY ∧ IsFinite (affineLineShiftHom k) ∧
      Surjective (affineLineShiftHom k) ∧ (affineLineShiftHom k).IsSeparableMorphism ∧
      (∀ y : Y, _root_.IsPreconnected (affineLineShiftHom k ⁻¹' {y})) ∧
      IsIso (affineLineShiftHom k) := by
  intro Y πY
  have hne_id : affineLineShiftHom k ≠ 𝟙 Y := fun hid ↦ by
    have hhom := congrArg CommRingCat.Hom.hom
      (Spec.map_injective (hid.trans (Spec.map_id (.of k[X])).symm))
    have hX : (Polynomial.aeval (Polynomial.X + 1 : k[X])) Polynomial.X = Polynomial.X :=
      congr($hhom Polynomial.X)
    simp at hX
  have : LocallyOfFiniteType πY :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hsep : (affineLineShiftHom k).IsSeparableMorphism :=
    Scheme.Hom.IsSeparableMorphism.of_isIso (affineLineShiftHom k)
  have hprec : ∀ y : Y, _root_.IsPreconnected (affineLineShiftHom k ⁻¹' {y}) := fun y ↦ by
    obtain ⟨z, hz, huniq⟩ :=
      (Scheme.homeoOfIso (asIso (affineLineShiftHom k))).bijective.existsUnique y
    have hsing : affineLineShiftHom k ⁻¹' {y} = {z} := Set.ext fun w ↦
      ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hz⟩
    exact hsing ▸ isPreconnected_singleton
  have hiso_thm : IsIso (affineLineShiftHom k) :=
    (affineLineShiftHom k).isIso_of_isSeparableMorphism_of_preconnected_fibers πY hsep
      (V := ⊤) dense_univ (fun y _ _ ↦ hprec y)
  exact ⟨inferInstance, hne_id, ‹_›, inferInstance, inferInstance, hsep, hprec, hiso_thm⟩

/-- **Nontrivial non-isomorphism Stein factorization example**: over
`k = AlgebraicClosure (ZMod 2)`, the composite `p = pc ≫ pf : 𝔸²_k ⟶ 𝔸¹_k ⟶ 𝔸¹_k` of the
polynomial projection `pc` (`¬ Function.Injective pc`, nontrivial irreducible fibers) with the
Frobenius endomorphism `pf` (`IsFinite pf`, `Surjective pf`, `¬ IsIso pf`) satisfies all hypotheses
of `Scheme.Hom.isFrobCover_and_isConnected_preimage_of_stein`, yielding `IsFrobCover pf` and
connectedness of `p ⁻¹' {y}` for every `y : 𝔸¹_k`. -/
theorem exists_nontrivial_stein_frobCover_connected_fibers :
    ∃ (X Xhat : Scheme.{0}) (_ : Nontrivial X) (_ : Nontrivial Xhat)
      (_ : IsIntegral X) (_ : IsIntegral Xhat)
      (_ : TauCeti.AlgebraicGeometry.IsNormalScheme Xhat)
      (π : Xhat ⟶ Spec (.of (AlgebraicClosure (ZMod 2)))) (_ : LocallyOfFiniteType π)
      (pc : X ⟶ Xhat) (pf : Xhat ⟶ Xhat) (_ : IsFinite pf) (_ : Surjective pf),
      ¬ Function.Injective pc ∧ ¬ IsIso pf ∧
      IsFrobCover pf ∧ ∀ y : Xhat, _root_.IsConnected ((pc ≫ pf) ⁻¹' {y}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k := AlgebraicClosure (ZMod 2)
  have : CharP k 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) k).injective 2
  have : ExpChar k 2 := .prime Nat.prime_two
  let A := k[X]; let B := A[X]
  let Xhat : Scheme.{0} := Spec (.of A); let X : Scheme.{0} := Spec (.of B)
  let π : Xhat ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom Polynomial.C)
  have : LocallyOfFiniteType π :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let pc : X ⟶ Xhat := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let pf : Xhat ⟶ Xhat := Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius A 2 1))
  have hfrob_pf : IsFrobCover pf := inferInstance
  have hnot_inj_pc : ¬ Function.Injective pc := fun hinj ↦ by
    let s₀ : Xhat ⟶ X := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
    let s₁ : Xhat ⟶ X := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))
    have hs₀ : s₀ ≫ pc = 𝟙 Xhat := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hid : (Polynomial.evalRingHom (0 : A)).comp (algebraMap A B) = RingHom.id A :=
        RingHom.ext fun _ ↦ Polynomial.eval_C
      rw [hid]; exact Spec.map_id (.of A)
    have hs₁ : s₁ ≫ pc = 𝟙 Xhat := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hid : (Polynomial.evalRingHom (1 : A)).comp (algebraMap A B) = RingHom.id A :=
        RingHom.ext fun _ ↦ Polynomial.eval_C
      rw [hid]; exact Spec.map_id (.of A)
    let q₀ : PrimeSpectrum A := ⊥
    have hpt_eq : PrimeSpectrum.comap (Polynomial.evalRingHom (0 : A)) q₀ =
        PrimeSpectrum.comap (Polynomial.evalRingHom (1 : A)) q₀ := hinj <| by
      change (s₀ ≫ pc) q₀ = (s₁ ≫ pc) q₀; rw [hs₀, hs₁]
    have hX_mem : (Polynomial.X : B) ∈
        (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : A)) q₀).asIdeal := by simp [q₀]
    rw [hpt_eq, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hX_mem
    have h1_mem : (1 : A) ∈ q₀.asIdeal := by simpa using hX_mem
    exact one_ne_zero (Ideal.mem_bot.mp h1_mem)
  have hnot_iso_pf : ¬ IsIso pf := fun hiso ↦ by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (inv pf)
    have hcomp_id : ψ ≫ CommRingCat.ofHom (_root_.iterateFrobenius A 2 1) =
        𝟙 (CommRingCat.of A) :=
      Spec.map_injective (by rw [Spec.map_comp, hψ, Spec.map_id]; exact IsIso.hom_inv_id pf)
    let q : A := ψ Polynomial.X
    have hq : q ^ 2 = Polynomial.X := by
      simpa [q, _root_.iterateFrobenius_def, _root_.frobenius_def] using
        ConcreteCategory.congr_hom hcomp_id Polynomial.X
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg; omega
  have hpc_conn : ∀ xhat : Xhat, _root_.IsConnected (pc ⁻¹' {xhat}) := fun xhat ↦ by
    let p_xhat : PrimeSpectrum A := xhat
    let K := p_xhat.asIdeal.ResidueField; let F := p_xhat.asIdeal.Fiber B
    let eAlg : K[X] ≃ₐ[K] F := polyEquivTensor' A K
    have : IsDomain F := eAlg.symm.toRingEquiv.toMulEquiv.isDomain K[X]
    let eHomeo : PrimeSpectrum F ≃ₜ pc.fiber xhat :=
      ((Spec.fiberToSpecResidueFieldIso A B p_xhat).hom.left).homeomorph.symm
    have : ConnectedSpace (pc.fiber xhat) := eHomeo.connectedSpace_iff.mp inferInstance
    exact isConnected_iff_connectedSpace.mpr ((pc.fiberHomeo xhat).connectedSpace_iff.mp ‹_›)
  have hp_conn : ∀ y : Xhat, _root_.IsPreconnected ((pc ≫ pf) ⁻¹' {y}) := fun y ↦ by
    obtain ⟨xhat, hfib⟩ :=
      preimage_singleton_eq_of_comp_bijective (pc ≫ pf) pc pf rfl hfrob_pf.isHomeomorph.bijective y
    exact hfib ▸ (hpc_conn xhat).isPreconnected
  obtain ⟨hfrob_thm, -, hconn_thm⟩ :=
    (pc ≫ pf).isFrobCover_and_isConnected_preimage_of_stein π pc pf rfl hpc_conn
      (V := ⊤) dense_univ (fun y _ _ ↦ hp_conn y)
  exact ⟨X, Xhat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    π, ‹_›, pc, pf, inferInstance, inferInstance, hnot_inj_pc, hnot_iso_pf, hfrob_thm, hconn_thm⟩

end NontrivialWitnesses

end AlgebraicGeometry
