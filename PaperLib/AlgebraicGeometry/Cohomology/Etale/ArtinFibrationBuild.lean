/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinBertiniSlice
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinFibrationBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinPencilProjection
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinShiftedFiber

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjectiveModel
import PaperLib.AlgebraicGeometry.Compactification.Boundary
import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Existence of Artin Elementary Fibration Neighborhoods (SGA 4, Exposé XI, Prop. 3.3)

This module proves the characteristic-free existence theorem for Artin elementary fibrations
(M. Artin, SGA 4, Exposé XI, Proposition 3.3) and re-exports the complete API from its four
companion modules (`ArtinBertiniSlice`, `ArtinPencilProjection`, `ArtinShiftedFiber`,
`ArtinFibrationBase`):

1. `exists_integral_basicOpen_mem`: shrinking a regular affine scheme around a point to an integral
   basic affine open neighborhood `U.basicOpen f ∋ x`.
2. `exists_normal_projective_compactification`: projective closure and normalization of a smooth
   integral affine `Ω`-scheme of dimension `d ≥ 1`, producing a normal integral projective model
   whose reduced boundary `Z = X \ U₀` has pure codimension `1` at every closed point.
3. `exists_artinElementaryFibration_nbhd`: every closed point `x` of a smooth affine `Ω`-scheme `U`
   of pure dimension `d ≥ 1` (`[IsAlgClosed Ω]`, arbitrary characteristic) admits an affine Zariski
   open neighborhood `U' ∋ x` equipped with an `ArtinElementaryFibration U' S` over a smooth affine
   `Ω`-scheme `S` of pure dimension `d - 1`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped nonZeroDivisors

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### 1. Projective Pencil Pullback and Point-Identification Helpers -/

section BuildHelpers

private lemma isProjective_pullback_pencilMap {K : Type u} [Field K] {d : ℕ} (hd1 : 1 ≤ d)
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProjective (X ↘ Spec (.of K))]
    (ψ : X ⟶ projSpace K d) [ψ.IsOver (Spec (.of K))] :
    IsProjective (pullback.snd ψ (pencilMap K d hd1) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))) := by
  let R_a := pencilBaseRing K d; let pMap := pencilMap K d hd1
  let pP1 := projectiveLine R_a ↘ Spec (.of R_a)
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let XRa : Scheme.{u} := pullback (X ↘ Spec (.of K)) baseToK
  let _ : XRa.Over (Spec (.of R_a)) := ⟨pullback.snd (X ↘ Spec (.of K)) baseToK⟩
  have : IsProjective (XRa ↘ Spec (.of R_a)) :=
    IsProjective.pullback_snd_spec_algebraMap (X ↘ Spec (.of K))
  have : XRa.IsProjectiveOver R_a := IsProjective.isProjectiveOver R_a XRa
  have : (projectiveLine R_a).IsProjectiveOver R_a :=
    ⟨⟨Fin 2 → R_a, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, ⟨by
      rw [Category.id_comp, TauCeti.SymmetricAlgebra.over_eq_projToSpec]⟩⟩⟩
  let ProdRa := pullback (XRa ↘ Spec (.of R_a)) pP1
  let _ : ProdRa.Over (Spec (.of R_a)) := ⟨pullback.snd (XRa ↘ Spec (.of R_a)) pP1 ≫ pP1⟩
  have : ProdRa.IsProjectiveOver R_a := Scheme.instIsProjectiveOverPullback R_a
  have hProd_proj : IsProjective (pullback.snd (XRa ↘ Spec (.of R_a)) pP1 ≫ pP1) :=
    (Scheme.isProjectiveOver_iff_isProjective R_a ProdRa).mp inferInstance
  have hpb_prod := (IsPullback.of_hasPullback (XRa ↘ Spec (.of R_a)) pP1).paste_horiz
    (IsPullback.of_hasPullback (X ↘ Spec (.of K)) baseToK)
  have hψ_comp : ψ ≫ (projSpace K d ↘ Spec (.of K)) = X ↘ Spec (.of K) := comp_over ψ _
  have hp_comp : pMap ≫ (projSpace K d ↘ Spec (.of K)) = pP1 ≫ baseToK := pencilMap_over K d hd1
  let ι₀ : pullback ψ pMap ⟶ pullback (X ↘ Spec (.of K)) (pP1 ≫ baseToK) :=
    pullback.lift (pullback.fst ψ pMap) (pullback.snd ψ pMap)
      (by rw [← hψ_comp, ← hp_comp, ← Category.assoc, pullback.condition, Category.assoc])
  have : IsClosedImmersion ι₀ := isClosedImmersion_pullback_to_pullback_over ψ pMap
    (projSpace K d ↘ Spec (.of K)) hψ_comp hp_comp
  let ι : pullback ψ pMap ⟶ ProdRa := ι₀ ≫ hpb_prod.isoPullback.inv
  have hι_over : ι ≫ (pullback.snd (XRa ↘ Spec (.of R_a)) pP1 ≫ pP1) =
      pullback.snd ψ pMap ≫ pP1 := by
    rw [Category.assoc, ← Category.assoc hpb_prod.isoPullback.inv, hpb_prod.isoPullback_inv_snd,
      ← Category.assoc, pullback.lift_snd]
  rw [← hι_over]; exact IsProjective.comp_closedImmersion ι _

end BuildHelpers

/-! ### 2. Normal Projective Compactification with Pure Codimension-1 Boundary -/

section NormalCompactification

/-- Projective closure + normalization of an integral smooth affine `Ω`-scheme `U₀` of pure
dimension `d ≥ 1` with a closed point `x₀`: yields a normal integral projective `Ω`-scheme `X` of
dimension `d` containing `U₀` as a dense open subscheme whose reduced complement `Z = X \ U₀` has
pure codimension `1` (`ringKrullDim (Z.presheaf.stalk z) = d - 1` at every closed point `z ∈ Z`). -/
private lemma exists_normal_projective_compactification {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) {U₀ : Scheme.{u}} [U₀.Over (Spec (.of Ω))]
    [IsAffine U₀] [IsIntegral U₀] [SmoothOfRelativeDimension d (U₀ ↘ Spec (.of Ω))]
    (x₀ : U₀) (hx₀_cl : IsClosed ({x₀} : Set U₀)) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of Ω))) (_ : X.IsProjectiveOver Ω)
      (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : AlgebraicGeometry.IsNoetherian X)
      (_ : LocallyOfFiniteType (X ↘ Spec (.of Ω)))
      (j : U₀ ⟶ X) (_ : IsOpenImmersion j) (_ : j.IsOver (Spec (.of Ω)))
      (x₀_X : Spec (.of Ω) ⟶ X)
      (Z : Scheme.{u}) (_ : Z.Over (Spec (.of Ω))) (_ : IsReduced Z)
      (_ : AlgebraicGeometry.IsNoetherian Z) (_ : LocallyOfFiniteType (Z ↘ Spec (.of Ω)))
      (i_Z : Z ⟶ X) (_ : IsClosedImmersion i_Z) (_ : i_Z.IsOver (Spec (.of Ω))),
      IsCompl (Set.range j) (Set.range i_Z) ∧
      x₀_X ≫ (X ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) ∧
      x₀_X (IsLocalRing.closedPoint Ω) = j x₀ ∧
      x₀_X (IsLocalRing.closedPoint Ω) ∈ X.regularLocus ∧
      topologicalKrullDim X = (d : WithBot ℕ∞) ∧
      topologicalKrullDim Z ≤ ((d - 1 : ℕ) : WithBot ℕ∞) ∧
      (∀ z : Z, IsClosed ({z} : Set Z) →
        ringKrullDim (Z.presheaf.stalk z) = ((d - 1 : ℕ) : WithBot ℕ∞)) := by
  have : Smooth (U₀ ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth d _
  have : LocallyOfFiniteType (U₀ ↘ Spec (.of Ω)) := inferInstance
  have hdim_U₀ : topologicalKrullDim U₀ = (d : WithBot ℕ∞) := by
    rw [← TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
      (U₀ ↘ Spec (.of Ω)) hx₀_cl]
    exact ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (U₀ ↘ Spec (.of Ω)) d).mp inferInstance).2 x₀ hx₀_cl
  obtain ⟨x₀_pt, hx₀_over, hx₀_eq⟩ :=
    hx₀_cl.isLocallyClosed.exists_rationalPoint_mem (U₀ ↘ Spec (.of Ω)) ⟨x₀, rfl⟩
  rw [Set.mem_singleton_iff] at hx₀_eq
  let rΩ : CommRingCat.of Ω ⟶ Γ(U₀, ⊤) := (Scheme.ΓSpecIso (.of Ω)).inv ≫ (U₀ ↘ Spec (.of Ω)).appTop
  have hrΩ_ft : rΩ.hom.FiniteType :=
    ((HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.surjective)
  let _ : Algebra Ω Γ(U₀, ⊤) := rΩ.hom.toAlgebra
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (RingHom.finiteType_algebraMap.mp hrΩ_ft)
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let J := RingHom.ker π
  let C := TauCeti.DenseCompactification.projectiveClosure J
  let X₁ : Scheme.{u} := Proj (J.homogenization 0).quotientGrading
  let j₁ : U₀ ⟶ X₁ := U₀.isoSpec.hom ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j
  have hj₁_over : j₁ ≫ (X₁ ↘ Spec (.of Ω)) = U₀ ↘ Spec (.of Ω) := by
    have hC : C.obj.j ≫ (X₁ ↘ Spec (.of Ω)) =
        Spec.map (CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin n) Ω ⧸ J))) :=
      C.obj.obj.ι_π
    have he_alg : CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin n) Ω ⧸ J)) ≫
        e.toRingEquiv.toCommRingCatIso.hom = rΩ := by ext1; exact e.toAlgHom.comp_algebraMap
    dsimp only [j₁]; rw [Category.assoc, Category.assoc, hC, ← Spec.map_comp, he_alg]
    dsimp only [rΩ]
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hj₁_dom : IsSchemeTheoreticallyDominant j₁ :=
    have : IsSchemeTheoreticallyDominant C.obj.j :=
      (TauCeti.denseCompactificationProperty_iff _ _).mp C.property
    inferInstance
  have hX₁_red : IsReduced X₁ :=
    have (k : X₁.affineCover.I₀) : IsReduced (X₁.affineCover.X k) := by
      let V : X₁.Opens := (X₁.affineCover.f k).opensRange
      have hV_aff : IsAffineOpen V := isAffineOpen_opensRange (X₁.affineCover.f k)
      have hinj : Function.Injective (j₁.app V).hom := by
        rw [RingHom.injective_iff_ker_eq_bot]
        have h1 : j₁.ker.ideal ⟨V, hV_aff⟩ = ⊥ := by rw [hj₁_dom.ker_eq_bot]; rfl
        rwa [Scheme.Hom.ker_apply] at h1
      have : _root_.IsReduced Γ(X₁, V) := isReduced_of_injective (j₁.app V).hom hinj
      have : _root_.IsReduced Γ((V : Scheme.{u}), ⊤) :=
        isReduced_of_injective V.topIso.hom.hom V.topIso.commRingCatIsoToRingEquiv.injective
      have : IsAffine (V : Scheme.{u}) := hV_aff
      have : IsReduced (V : Scheme.{u}) := isReduced_of_isAffine_isReduced _
      exact isReduced_of_isOpenImmersion (X₁.affineCover.f k).isoOpensRange.hom
    IsReduced.of_openCover X₁ X₁.affineCover
  have hX₁_irr : IrreducibleSpace X₁ :=
    { isPreirreducible_univ := by
        rw [← (inferInstance : IsDominant j₁).denseRange.closure_eq, ← Set.image_univ]
        exact ((IrreducibleSpace.isIrreducible_univ (X := U₀)).image _
          j₁.continuous.continuousOn).closure.isPreirreducible,
      toNonempty := ⟨j₁ x₀⟩ }
  have hX₁_int : IsIntegral X₁ := isIntegral_of_irreducibleSpace_of_isReduced X₁
  let X : Scheme.{u} := X₁.normalization
  let _ : X.Over (Spec (.of Ω)) := ⟨X₁.fromNormalization ≫ (X₁ ↘ Spec (.of Ω))⟩
  have hX_proj : X.IsProjectiveOver Ω := isProjectiveOver_normalization X₁
  have : IsNagataScheme X₁ := IsNagataScheme.of_locallyOfFiniteType_field (X₁ ↘ Spec (.of Ω))
  have : IsFinite X₁.fromNormalization := IsNagataScheme.isFinite_fromNormalization
  have : LocallyOfFiniteType (X ↘ Spec (.of Ω)) := by
    change LocallyOfFiniteType (X₁.fromNormalization ≫ (X₁ ↘ Spec (.of Ω))); infer_instance
  have : CompactSpace X := compactSpace_of_universallyClosed (X ↘ Spec (.of Ω))
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : IsRegular U₀ := IsRegular.of_smooth (U₀ ↘ Spec (.of Ω))
  have : IsNormalScheme (j₁.opensRange : Scheme.{u}) :=
    IsNormalScheme.of_isOpenImmersion j₁.isoOpensRange.inv
  have hnorm_iso : IsIso (X₁.fromNormalization ∣_ j₁.opensRange) :=
    (X₁.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme j₁.opensRange).mpr inferInstance
  let j : U₀ ⟶ X := j₁.isoOpensRange.hom ≫ inv (X₁.fromNormalization ∣_ j₁.opensRange) ≫
    (X₁.fromNormalization ⁻¹ᵁ j₁.opensRange).ι
  have hj_ν : j ≫ X₁.fromNormalization = j₁ := by
    dsimp only [j]; rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]
  have hj_over : j.IsOver (Spec (.of Ω)) := ⟨by
    change j ≫ X₁.fromNormalization ≫ (X₁ ↘ Spec (.of Ω)) = U₀ ↘ Spec (.of Ω)
    rw [← Category.assoc, hj_ν, hj₁_over]⟩
  let e_j : U₀ ≅ (X₁.fromNormalization ⁻¹ᵁ j₁.opensRange : Scheme.{u}) :=
    j₁.isoOpensRange ≪≫ (asIso (X₁.fromNormalization ∣_ j₁.opensRange)).symm
  have hj_range : Set.range j = X₁.fromNormalization ⁻¹' Set.range j₁ := by
    have hj_eq : j = e_j.hom ≫ (X₁.fromNormalization ⁻¹ᵁ j₁.opensRange).ι := by
      dsimp only [j, e_j]; simp [Category.assoc]
    rw [hj_eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range e_j.hom = Set.univ from (Scheme.homeoOfIso e_j).surjective.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]; rfl
  have hdim_X : topologicalKrullDim X = (d : WithBot ℕ∞) :=
    hdim_U₀ ▸ (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (X ↘ Spec (.of Ω)) j.isOpenEmbedding).symm
  let x₀_X : Spec (.of Ω) ⟶ X := x₀_pt ≫ j
  have hx₀X_over : x₀_X ≫ (X ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
    rw [Category.assoc, hj_over.comp_over, hx₀_over]
  have hx₀X_reg : x₀_X (IsLocalRing.closedPoint Ω) ∈ X.regularLocus := by
    have : IsRegular (j.opensRange : Scheme.{u}) := IsRegular.of_isOpenImmersion j.isoOpensRange.inv
    exact ((Scheme.isRegular_opens_iff_subset_regularLocus j.opensRange).mp inferInstance)
      ⟨x₀_pt (IsLocalRing.closedPoint Ω), rfl⟩
  let C_X : TauCeti.Compactification (U₀ ↘ Spec (.of Ω)) :=
    TauCeti.Compactification.ofHom j (X ↘ Spec (.of Ω)) hj_over.comp_over
  let I_Z := C_X.boundaryIdealSheaf
  let Z : Scheme.{u} := I_Z.subscheme; let i_Z : Z ⟶ X := I_Z.subschemeι
  have : IsReduced Z := by
    change IsReduced C_X.boundaryIdealSheaf.subscheme; rw [← C_X.boundary_def]; infer_instance
  let _ : Z.Over (Spec (.of Ω)) := ⟨i_Z ≫ (X ↘ Spec (.of Ω))⟩
  have : LocallyOfFiniteType (Z ↘ Spec (.of Ω)) := by
    change LocallyOfFiniteType (i_Z ≫ (X ↘ Spec (.of Ω))); infer_instance
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_finiteType i_Z
  have hcompl : IsCompl (Set.range j) (Set.range i_Z) := by
    have hri : Set.range i_Z = (Set.range j)ᶜ := by
      ext y; change y ∈ Set.range I_Z.subschemeι ↔ y ∉ Set.range j
      rw [Scheme.IdealSheafData.range_subschemeι, C_X.support_boundaryIdealSheaf]
      exact C_X.mem_boundaryCloseds_iff
    rw [hri]; exact isCompl_compl
  have hdim_Z_le : topologicalKrullDim Z ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
    have hlt : topologicalKrullDim Z < topologicalKrullDim U₀ := by
      have : IsDominant C_X.j := ⟨dense_iff_inter_open.mpr fun O hO ⟨y, hy⟩ ↦
        let ⟨u, _, hu1, hu2⟩ := (IrreducibleSpace.isIrreducible_univ (X := X)).isPreirreducible
          O _ hO C_X.j.isOpenEmbedding.isOpen_range ⟨y, trivial, hy⟩ ⟨j x₀, trivial, x₀, rfl⟩
        ⟨u, hu1, hu2⟩⟩
      change topologicalKrullDim C_X.boundaryIdealSheaf.subscheme < _
      rw [← C_X.boundary_def]
      exact C_X.topologicalKrullDim_boundary_lt (K := Ω)
    rw [hdim_U₀] at hlt
    rcases hZ : topologicalKrullDim Z with _ | (_ | m)
    · exact bot_le
    · rw [hZ] at hlt; exact absurd (WithBot.coe_lt_coe.mp hlt) (not_lt.mpr le_top)
    · rw [hZ] at hlt
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by
        have : m < d := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlt); omega))
  have hZ_stalk (z : Z) (hz_cl : IsClosed ({z} : Set Z)) :
      ringKrullDim (Z.presheaf.stalk z) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (show X₁.fromNormalization (i_Z z) ∈
      ⨆ l : Fin (n + 1), Proj.basicOpen (J.homogenization 0).quotientGrading
        (Ideal.Quotient.mk (J.homogenization 0).toIdeal (MvPolynomial.X l)) by
        rw [HomogeneousIdeal.iSup_basicOpen_eq_top]; trivial)
    let W_l := Proj.basicOpen (J.homogenization 0).quotientGrading
      (Ideal.Quotient.mk (J.homogenization 0).toIdeal (MvPolynomial.X l))
    have hWl_aff : IsAffineOpen W_l :=
      Proj.isAffineOpen_basicOpen _ _ ((J.homogenization 0).mk_X_mem_quotientGrading l) one_pos
    let V_l : X.Opens := X₁.fromNormalization ⁻¹ᵁ W_l
    have hVl_aff : IsAffineOpen V_l := hWl_aff.preimage X₁.fromNormalization
    let R := Γ(X, V_l); have : Nonempty V_l := ⟨⟨i_Z z, hl⟩⟩
    have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨V_l, hVl_aff⟩
    have : IsDomain R := inferInstance
    let s_l : Γ(X₁, W_l) := Proj.awayToSection (J.homogenization 0).quotientGrading _
      (HomogeneousLocalization.Away.mk _ ((J.homogenization 0).mk_X_mem_quotientGrading l) 1
        (Ideal.Quotient.mk (J.homogenization 0).toIdeal (MvPolynomial.X 0))
        (by simpa using (J.homogenization 0).mk_X_mem_quotientGrading 0))
    have h1 := Scheme.preimage_basicOpen X₁.fromNormalization s_l
    generalize hr_l : (X₁.fromNormalization.app W_l).hom s_l = r_l at h1
    have hbas_eq : X.basicOpen r_l = V_l ⊓ j.opensRange := by
      have hrange_j1 : j₁.opensRange = Proj.basicOpen (J.homogenization 0).quotientGrading
          (Ideal.Quotient.mk (J.homogenization 0).toIdeal (MvPolynomial.X 0)) := by
        let e₁ := U₀.isoSpec ≪≫
          Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
          Scheme.Spec.mapIso (J.homogenizationAwayEquiv 0).toRingEquiv.toCommRingCatIso.op
        have hj₁_eq : j₁ = e₁.hom ≫ Proj.awayι (J.homogenization 0).quotientGrading _
            ((J.homogenization 0).mk_X_mem_quotientGrading 0) one_pos := by
          dsimp only [j₁, e₁, C]; rw [TauCeti.DenseCompactification.projectiveClosure_j]
          simp only [Iso.trans_hom, Scheme.Spec.mapIso_hom, Iso.op_hom, Category.assoc]; rfl
        have he₁ : Set.range e₁.hom = Set.univ := (Scheme.homeoOfIso e₁).surjective.range_eq
        ext y; change y ∈ Set.range j₁ ↔ _
        rw [hj₁_eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, he₁, Set.image_univ]
        exact SetLike.ext_iff.mp (Proj.opensRange_awayι (J.homogenization 0).quotientGrading _
          ((J.homogenization 0).mk_X_mem_quotientGrading 0) one_pos) y
      have h2 : X₁.basicOpen s_l = W_l ⊓ j₁.opensRange := by
        rw [hrange_j1]
        exact (Proj.basicOpen_awayToSection_mk _ _ _ _).trans (Proj.basicOpen_mul ..)
      have h3 : X.basicOpen r_l = V_l ⊓ (X₁.fromNormalization ⁻¹ᵁ j₁.opensRange) :=
        h1.symm.trans <|
          (congrArg (X₁.fromNormalization ⁻¹ᵁ ·) h2).trans (Scheme.Hom.preimage_inf ..)
      have hj_pre : X₁.fromNormalization ⁻¹ᵁ j₁.opensRange = j.opensRange :=
        Opens.ext hj_range.symm
      exact h3.trans (congrArg (V_l ⊓ ·) hj_pre)
    have hr_ne : r_l ≠ 0 := by
      intro h0
      obtain ⟨u, _, hu1, hu2⟩ := (IrreducibleSpace.isIrreducible_univ (X := X)).isPreirreducible
        V_l j.opensRange V_l.isOpen j.opensRange.isOpen ⟨i_Z z, trivial, hl⟩
        ⟨j x₀, trivial, x₀, rfl⟩
      have hne : ((X.basicOpen r_l : X.Opens) : Set X).Nonempty := hbas_eq ▸ ⟨u, hu1, hu2⟩
      rw [h0, Scheme.basicOpen_zero] at hne; exact hne.ne_empty rfl
    have hker_eq : C_X.boundaryIdealSheaf.ideal ⟨V_l, hVl_aff⟩ = (Ideal.span {r_l}).radical := by
      rw [C_X.boundaryIdealSheaf_def, Scheme.IdealSheafData.vanishingIdeal_ideal]
      have hpre : hVl_aff.fromSpec ⁻¹' (C_X.boundaryCloseds : Set X) =
          PrimeSpectrum.zeroLocus (Ideal.span {r_l} : Set R) := by
        ext (p : PrimeSpectrum R)
        change hVl_aff.fromSpec p ∈ C_X.boundaryCloseds ↔
          p ∈ PrimeSpectrum.zeroLocus ((Ideal.span {r_l} : Ideal R) : Set R)
        rw [C_X.mem_boundaryCloseds_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
          Ideal.span_singleton_le_iff_mem]
        have hmem_bas : hVl_aff.fromSpec p ∈ X.basicOpen r_l ↔ r_l ∉ p.asIdeal :=
          SetLike.ext_iff.mp (hVl_aff.fromSpec_preimage_basicOpen r_l) p
        have hp_in : hVl_aff.fromSpec p ∈ V_l := hVl_aff.range_fromSpec.subset ⟨p, rfl⟩
        constructor
        · intro hnot; by_contra hr_not
          have hmem : hVl_aff.fromSpec p ∈ X.basicOpen r_l := hmem_bas.mpr hr_not
          rw [hbas_eq] at hmem; exact hnot hmem.2
        · intro hr_in hmem_j
          have hmem : hVl_aff.fromSpec p ∈ X.basicOpen r_l := by
            rw [hbas_eq]; exact ⟨hp_in, hmem_j⟩
          exact (hmem_bas.mp hmem) hr_in
      exact (congrArg PrimeSpectrum.vanishingIdeal hpre).trans
        (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _)
    have hr_nzd : r_l ∈ R⁰ := mem_nonZeroDivisors_of_ne_zero hr_ne
    let qX : PrimeSpectrum R := hVl_aff.primeIdealOf ⟨i_Z z, hl⟩
    have hqX_ht : qX.asIdeal.height = (d : ℕ∞) := by
      have hzX_cl : IsClosed ({i_Z z} : Set X) := by
        rw [← Set.image_singleton]
        exact (inferInstance : IsClosedImmersion i_Z).isClosedEmbedding.isClosedMap _ hz_cl
      have hdimX_st : ringKrullDim (X.presheaf.stalk (i_Z z)) = (d : WithBot ℕ∞) := by
        rw [TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
          (X ↘ Spec (.of Ω)) hzX_cl, hdim_X]
      have hst_iso : Localization.AtPrime qX.asIdeal ≃+* X.presheaf.stalk (i_Z z) :=
        ((@asIso _ _ _ _ (V_l.ι.stalkMap ⟨i_Z z, hl⟩)
            (((IsOpenImmersion.iff_isIso_stalkMap (f := V_l.ι)).mp inferInstance).2 _)) ≪≫
          (@asIso _ _ _ _ (hVl_aff.isoSpec.hom.stalkMap ⟨i_Z z, hl⟩)
            (((IsOpenImmersion.iff_isIso_stalkMap (f := hVl_aff.isoSpec.hom)).mp
              inferInstance).2 _)).symm ≪≫
          (Spec.stalkIso (.of R) qX)).symm.commRingCatIsoToRingEquiv
      have := IsLocalization.AtPrime.ringKrullDim_eq_height qX.asIdeal
        (Localization.AtPrime qX.asIdeal)
      rw [ringKrullDim_eq_of_ringEquiv hst_iso, hdimX_st] at this
      exact WithBot.coe_injective this.symm
    have hr_mem_q : r_l ∈ qX.asIdeal := by
      by_contra hnot
      have hbas : i_Z z ∈ X.basicOpen r_l :=
        (hVl_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨i_Z z, hl⟩ r_l).mpr hnot
      rw [hbas_eq] at hbas; exact Set.disjoint_left.mp hcompl.disjoint hbas.2 ⟨z, rfl⟩
    have hht_drop := Ideal.height_map_quotientMk_span_singleton_add_one hr_nzd qX.asIdeal hr_mem_q
    have hht_rad : (qX.asIdeal.map (Ideal.Quotient.mk (Ideal.span {r_l}).radical)).height =
        (qX.asIdeal.map (Ideal.Quotient.mk (Ideal.span {r_l}))).height := by
      let I0 := Ideal.span {r_l}
      have hnil : nilradical (R ⧸ I0) = I0.radical.map (Ideal.Quotient.mk I0) := by
        ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [mem_nilradical, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        exact ⟨fun ⟨m, hm⟩ ↦
            ⟨a, ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp (map_pow (Ideal.Quotient.mk I0) a m ▸ hm)⟩,
              rfl⟩,
          fun ⟨_, ⟨m, hm⟩, hab⟩ ↦
            ⟨m, by rw [← hab, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hm⟩⟩
      let e_red : ((R ⧸ I0) ⧸ nilradical (R ⧸ I0)) ≃+* (R ⧸ I0.radical) :=
        (Ideal.quotEquivOfEq hnil).trans ((DoubleQuot.quotQuotEquivQuotSup I0 I0.radical).trans
          (Ideal.quotEquivOfEq (sup_eq_right.mpr Ideal.le_radical)))
      have hmap_e : ((qX.asIdeal.map (Ideal.Quotient.mk I0)).map
          (Ideal.Quotient.mk (nilradical (R ⧸ I0)))).map e_red =
          qX.asIdeal.map (Ideal.Quotient.mk I0.radical) := by
        change Ideal.map e_red.toRingHom _ = _
        rw [Ideal.map_map, Ideal.map_map]; congr 1
      rw [← hmap_e, e_red.height_map, Ideal.height_map_quotientMk_nilradical]
    let fZ := I_Z.subschemeCover.f ⟨V_l, hVl_aff⟩
    have : IsOpenImmersion fZ := I_Z.subschemeCover.map_prop ⟨V_l, hVl_aff⟩
    obtain ⟨qZ0, hqZ⟩ : z ∈ fZ.opensRange := by
      rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]; exact hl
    let qZ : PrimeSpectrum (R ⧸ I_Z.ideal ⟨V_l, hVl_aff⟩) := qZ0
    have hqZ_com :
        qZ.asIdeal.comap (Ideal.Quotient.mk (I_Z.ideal ⟨V_l, hVl_aff⟩)) = qX.asIdeal := by
      have hfZ_comp := I_Z.subschemeCover_map_subschemeι ⟨V_l, hVl_aff⟩
      rw [Scheme.IdealSheafData.glueDataObjι_ι] at hfZ_comp
      have h1 : hVl_aff.fromSpec (PrimeSpectrum.comap
          (Ideal.Quotient.mk (I_Z.ideal ⟨V_l, hVl_aff⟩)) qZ) = hVl_aff.fromSpec qX := by
        change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ hVl_aff.fromSpec) qZ = _
        rw [← hfZ_comp]; change i_Z (fZ qZ0) = _; rw [hqZ, IsAffineOpen.fromSpec_primeIdealOf]
      exact congrArg PrimeSpectrum.asIdeal (hVl_aff.fromSpec.isOpenEmbedding.injective h1)
    have hqZ_eq : qZ.asIdeal = qX.asIdeal.map (Ideal.Quotient.mk (I_Z.ideal ⟨V_l, hVl_aff⟩)) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective qZ.asIdeal).symm.trans
        (congrArg _ hqZ_com)
    have hZst_iso : Localization.AtPrime qZ.asIdeal ≃+* Z.presheaf.stalk z := by
      have : IsIso (fZ.stalkMap qZ0) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := fZ)).mp inferInstance).2 qZ0
      exact ((Spec.stalkIso (.of (R ⧸ I_Z.ideal ⟨V_l, hVl_aff⟩)) qZ).symm ≪≫
        (asIso (fZ.stalkMap qZ0)).symm ≪≫
        Z.presheaf.stalkCongr (Inseparable.of_eq hqZ)).commRingCatIsoToRingEquiv
    rw [← ringKrullDim_eq_of_ringEquiv hZst_iso,
      IsLocalization.AtPrime.ringKrullDim_eq_height qZ.asIdeal (Localization.AtPrime qZ.asIdeal),
      hqZ_eq]
    have hht_eq : (qX.asIdeal.map (Ideal.Quotient.mk (I_Z.ideal ⟨V_l, hVl_aff⟩))).height =
        ((d - 1 : ℕ) : ℕ∞) := by
      let eI := Ideal.quotEquivOfEq hker_eq
      have heq_r : (qX.asIdeal.map (Ideal.Quotient.mk (I_Z.ideal ⟨V_l, hVl_aff⟩))).height =
          (qX.asIdeal.map (Ideal.Quotient.mk (Ideal.span {r_l}).radical)).height := by
        rw [← eI.height_map]; change (Ideal.map eI.toRingHom _).height = _
        rw [Ideal.map_map]; congr 1
      rw [heq_r, hht_rad]
      have hadd : (qX.asIdeal.map (Ideal.Quotient.mk (Ideal.span {r_l}))).height + 1 = (d : ℕ∞) :=
        hht_drop.trans hqX_ht
      cases h : (qX.asIdeal.map (Ideal.Quotient.mk (Ideal.span {r_l}))).height with
      | top => simp [h] at hadd
      | coe k => rw [h] at hadd; norm_cast at hadd ⊢; omega
    rw [hht_eq]; rfl
  exact ⟨X, inferInstance, hX_proj, inferInstance, inferInstance, inferInstance, inferInstance,
    j, inferInstance, hj_over, x₀_X, Z, inferInstance, inferInstance, inferInstance, inferInstance,
    i_Z, inferInstance, ⟨rfl⟩, hcompl, hx₀X_over, by change j (x₀_pt _) = j x₀; rw [hx₀_eq],
    hx₀X_reg, hdim_X, hdim_Z_le, hZ_stalk⟩

/-- Pure-dimensionality of irreducible components of a reduced locally finite-type `Ω`-scheme whose
closed-point stalks all have Krull dimension `m`. -/
private lemma pure_dim_irreducibleComponents_of_stalk_dim {Ω : Type u} [Field Ω] {Z : Scheme.{u}}
    [Z.Over (Spec (.of Ω))] [AlgebraicGeometry.IsNoetherian Z]
    [LocallyOfFiniteType (Z ↘ Spec (.of Ω))] {m : ℕ}
    (hZ_stalk : ∀ z : Z, IsClosed ({z} : Set Z) → ringKrullDim (Z.presheaf.stalk z) = m)
    {C : Set Z} (hC : C ∈ irreducibleComponents Z) :
    topologicalKrullDim (C : Type u) = (m : WithBot ℕ∞) := by
  have hC_cl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  let others : Set (Set Z) := (irreducibleComponents Z) \ {C}
  have hfin : others.Finite := NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  let U_C : Z.Opens := ⟨(⋃ C' ∈ others, C')ᶜ,
    (hfin.isClosed_biUnion fun C' hC' ↦
      isClosed_of_mem_irreducibleComponents C' hC'.1).isOpen_compl⟩
  have hUC_sub : (U_C : Set Z) ⊆ C := fun z hz ↦ by
    obtain ⟨C', hC'_comp, hzC'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z}
      isIrreducible_singleton
    by_contra hnot
    exact hz (Set.mem_biUnion ⟨hC'_comp, fun heq ↦ hnot (heq ▸ hzC' rfl)⟩ (hzC' rfl))
  have hUC_ne : (U_C : Set Z).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : C ⊆ ⋃ C' ∈ hfin.toFinset, C' := fun z _ ↦ by
      obtain ⟨C', hC', hz'⟩ := Set.mem_iUnion₂.mp (show z ∈ ⋃ C' ∈ others, C' by
        by_contra hnot; exact (hemp ▸ hnot : z ∈ (∅ : Set Z)))
      exact Set.mem_iUnion₂.mpr ⟨C', hfin.mem_toFinset.mpr hC', hz'⟩
    have hsub_fin : ∀ S : Finset (Set Z), (∀ C' ∈ S, IsClosed C') → C ⊆ ⋃ C' ∈ S, C' →
        ∃ C' ∈ S, C ⊆ C' := by
      intro S; classical induction S using Finset.induction with
      | empty => intro _ hsub; obtain ⟨z, hz⟩ := hC.1.nonempty; simpa using hsub hz
      | insert A S _ ih =>
        intro hcl hsub
        have hclS := S.finite_toSet.isClosed_biUnion fun B hB ↦ hcl B (Finset.mem_insert_of_mem hB)
        have hsub' : C ⊆ A ∪ ⋃ B ∈ S, B := by
          simpa only [Finset.set_biUnion_insert] using hsub
        rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hC.1.2) A _
            (hcl A (Finset.mem_insert_self _ _)) hclS hsub' with hCA | hCS
        · exact ⟨A, Finset.mem_insert_self _ _, hCA⟩
        · obtain ⟨B, hBS, hCB⟩ := ih (fun B hB ↦ hcl B (Finset.mem_insert_of_mem hB)) hCS
          exact ⟨B, Finset.mem_insert_of_mem hBS, hCB⟩
    obtain ⟨C', hC'_in, hCC'⟩ := hsub_fin hfin.toFinset
      (fun B hB ↦ isClosed_of_mem_irreducibleComponents B (hfin.mem_toFinset.mp hB).1) hcov
    have hC'_oth := hfin.mem_toFinset.mp hC'_in
    exact hC'_oth.2 (le_antisymm (hC.2 hC'_oth.1.1 hCC') hCC')
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (Z ↘ Spec (.of Ω))
  obtain ⟨z, hzUC, hz_cl⟩ := nonempty_inter_closedPoints hUC_ne U_C.isOpen.isLocallyClosed
  have hCUC : C ∩ (U_C : Set Z) = (U_C : Set Z) := Set.inter_eq_right.mpr hUC_sub
  have hirrUC : IsIrreducible (U_C : Set Z) :=
    ⟨⟨z, hzUC⟩, fun U V hU hV ⟨u, huW, huU⟩ ⟨v, hvW, hvV⟩ ↦
      let ⟨w, _, hw1, hw2⟩ := hC.1.2 (U ∩ U_C) (V ∩ U_C) (hU.inter U_C.isOpen) (hV.inter U_C.isOpen)
        ⟨u, hUC_sub huW, huU, huW⟩ ⟨v, hUC_sub hvW, hvV, hvW⟩
      ⟨w, hw1.2, hw1.1, hw2.1⟩⟩
  have _ : IrreducibleSpace (U_C : Scheme.{u}) := Subtype.irreducibleSpace hirrUC
  have hdim_eq : topologicalKrullDim (U_C : Scheme.{u}) = topologicalKrullDim (C : Type u) := by
    have h1 := TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
      (Z ↘ Spec (.of Ω)) hC.1 hC_cl U_C.isOpen ⟨z, hUC_sub hzUC, hzUC⟩
    rwa [hCUC] at h1
  have hzUC_cl : IsClosed ({(⟨z, hzUC⟩ : (U_C : Scheme.{u}))} : Set (U_C : Scheme.{u})) := by
    have heq : ({(⟨z, hzUC⟩ : (U_C : Scheme.{u}))} : Set (U_C : Scheme.{u})) = U_C.ι ⁻¹' {z} := by
      ext ⟨u, hu⟩; exact ⟨fun h ↦ by cases h; rfl, fun h ↦ Subtype.ext h⟩
    rw [heq]; exact hz_cl.preimage U_C.ι.continuous
  have : IsIso (U_C.ι.stalkMap ⟨z, hzUC⟩) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := U_C.ι)).mp inferInstance).2 ⟨z, hzUC⟩
  rw [← hdim_eq, ← TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (U_C.ι ≫ (Z ↘ Spec (.of Ω))) hzUC_cl,
    ← ringKrullDim_eq_of_ringEquiv (asIso (U_C.ι.stalkMap ⟨z, hzUC⟩)).commRingCatIsoToRingEquiv]
  exact hZ_stalk z hz_cl

end NormalCompactification

/-! ### 3. Main Existence Theorem (SGA 4, Exposé XI, Proposition 3.3) -/

section ExistenceTheorem

/-- **Artin's elementary fibration theorem (SGA 4, Exposé XI, Proposition 3.3)**:
every closed point `x` of a smooth affine scheme `U` of pure dimension `d ≥ 1` over an
algebraically closed field `Ω` admits an affine Zariski open neighborhood `U' ⊆ U` containing `x`
and an `ArtinElementaryFibration U' S` over a smooth affine `Ω`-scheme `S` of pure dimension
`d - 1`, compatible with the structure morphisms over `Spec Ω`. -/
theorem exists_artinElementaryFibration_nbhd {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) {U : Scheme.{u}} [U.Over (Spec (.of Ω))]
    [IsAffine U] [SmoothOfRelativeDimension d (U ↘ Spec (.of Ω))]
    (x : U) (hx : IsClosed ({x} : Set U)) :
    ∃ (U' : U.Opens) (S : Scheme.{u}) (_ : S.Over (Spec (.of Ω)))
      (_ : IsAffine (U' : Scheme.{u})) (_ : IsAffine S)
      (_ : SmoothOfRelativeDimension (d - 1) (S ↘ Spec (.of Ω)))
      (f : ArtinElementaryFibration (U' : Scheme.{u}) S),
      x ∈ U' ∧ f.hom ≫ (S ↘ Spec (.of Ω)) = U'.ι ≫ (U ↘ Spec (.of Ω)) := by
  have : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth d _
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of Ω))
  have : IsRegular U := IsRegular.of_smooth (U ↘ Spec (.of Ω))
  obtain ⟨f₀, hx_U₀, hU₀_int⟩ := exists_integral_basicOpen_mem x
  let U₀ : U.Opens := U.basicOpen f₀
  have hU₀_aff : IsAffine (U₀ : Scheme.{u}) := (isAffineOpen_top U).basicOpen f₀
  let _ : (U₀ : Scheme.{u}).Over (Spec (.of Ω)) := ⟨U₀.ι ≫ (U ↘ Spec (.of Ω))⟩
  have hU₀_sm : SmoothOfRelativeDimension d ((U₀ : Scheme.{u}) ↘ Spec (.of Ω)) :=
    have : SmoothOfRelativeDimension 0 U₀.ι := inferInstance
    zero_add d ▸ (inferInstance : SmoothOfRelativeDimension (0 + d) (U₀.ι ≫ (U ↘ Spec (.of Ω))))
  have hx₀_cl : IsClosed ({(⟨x, hx_U₀⟩ : U₀)} : Set U₀) := by
    rw [show ({(⟨x, hx_U₀⟩ : U₀)} : Set U₀) = U₀.ι ⁻¹' {x} from
      Set.ext fun _ ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ U₀.ι.isOpenEmbedding.injective h⟩]
    exact hx.preimage U₀.ι.continuous
  obtain ⟨X, _, hX_proj, hX_int, hX_norm, hX_noeth, hX_lft, j, hj_open, hj_over, x₀_X,
      Z, _, hZ_red, hZ_noeth, hZ_lft, i_Z, hiZ_cl, hiZ_over,
      hcompl, hx₀X_over, hx₀X_eq, hx₀X_reg, hdim_X, hdim_Z_le, hZ_stalk⟩ :=
    exists_normal_projective_compactification (Ω := Ω) hd (U₀ := U₀) ⟨x, hx_U₀⟩ hx₀_cl
  have hX_proj' : IsProjective (X ↘ Spec (.of Ω)) :=
    (Scheme.isProjectiveOver_iff_isProjective Ω X).mp hX_proj
  by_cases hd1 : d = 1
  · subst hd1
    have hX_reg : ∀ y : X, y ∈ X.regularLocus := fun y ↦
      Scheme.mem_regularLocus_of_coheight_le_one <| Order.coheight_le_iff.mpr fun p _ ↦ by
        let q : LTSeries (IrreducibleCloseds X) :=
          { length := p.length
            toFun := fun i ↦ ⟨closure {p i}, isIrreducible_singleton.closure, isClosed_closure⟩
            step := fun i ↦ by
              have hlt : p i.castSucc < p i.succ := p.step i
              have hle : closure {p i.castSucc} ⊆ closure {p i.succ} :=
                isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr
                  (specializes_iff_mem_closure.mp (Scheme.le_iff_specializes.mp hlt.le)))
              refine lt_of_le_of_ne hle fun heq ↦ hlt.not_ge
                (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr ?_))
              rw [heq]; exact subset_closure (Set.mem_singleton _) }
        have hle : (p.length : WithBot ℕ∞) ≤ topologicalKrullDim X := le_sSup ⟨q, rfl⟩
        rw [hdim_X] at hle; exact WithBot.coe_le_coe.mp hle
    have hX_sm : Smooth (X ↘ Spec (.of Ω)) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]; intro y _
      exact (Set.ext_iff.mp (X ↘ Spec (.of Ω)).smoothLocus_eq_regularLocus_of_perfectField y).mpr
        (hX_reg y)
    have hX_sm1 : SmoothOfRelativeDimension 1 (X ↘ Spec (.of Ω)) :=
      (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 1).mpr
        ⟨hX_sm, fun y hy_cl ↦ by
          rw [TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
            (X ↘ Spec (.of Ω)) hy_cl, hdim_X]⟩
    have hX_gi : GeometricallyIrreducible (X ↘ Spec (.of Ω)) := by
      have hU₀_irr : IrreducibleSpace (PrimeSpectrum Γ((U₀ : Scheme.{u}), ⊤)) :=
        (Scheme.homeoOfIso (U₀ : Scheme.{u}).isoSpec).irreducibleSpace_iff.mp inferInstance
      have : IsDominant ((U₀ : Scheme.{u}).isoSpec.inv ≫ j) := ⟨dense_iff_inter_open.mpr
        fun O hO ⟨y, hy⟩ ↦ by
          obtain ⟨u, _, hu1, v, rfl⟩ :=
            (IrreducibleSpace.isIrreducible_univ (X := X)).isPreirreducible O _ hO
              j.isOpenEmbedding.isOpen_range ⟨y, trivial, hy⟩
              ⟨j ⟨x, hx_U₀⟩, trivial, ⟨x, hx_U₀⟩, rfl⟩
          exact ⟨j v, hu1, (U₀ : Scheme.{u}).isoSpec.hom v, by
            change ((U₀ : Scheme.{u}).isoSpec.hom ≫ (U₀ : Scheme.{u}).isoSpec.inv ≫ j) v = j v
            rw [Iso.hom_inv_id_assoc]⟩⟩
      have : GeometricallyIrreducible (((U₀ : Scheme.{u}).isoSpec.inv ≫ j) ≫ (X ↘ Spec (.of Ω))) :=
        @TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
          Ω _ _ _ _ hU₀_irr _
      exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant
        ((U₀ : Scheme.{u}).isoSpec.inv ≫ j) (X ↘ Spec (.of Ω))
    have hZ_ne : Nonempty Z := by
      by_contra hE; rw [not_nonempty_iff] at hE
      have hr : Set.range j = Set.univ := by
        have := hcompl.codisjoint.eq_top
        rw [Set.range_eq_empty i_Z, Set.union_empty] at this; exact this
      have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j (Opens.ext hr)
      have : IsAffine X := isAffine_of_isAffineHom (inv j)
      have hdim_pos : (0 : WithBot ℕ∞) < topologicalKrullDim X := by rw [hdim_X]; decide
      exact Scheme.not_isAffine_of_isProper_of_topologicalKrullDim_pos (K := Ω) hdim_pos
        inferInstance ‹IsAffine X›
    have hZ_cl (z : Z) : IsClosed ({z} : Set Z) := by
      rw [← closure_eq_iff_isClosed]
      refine Set.Subset.antisymm (fun w hw ↦ Set.mem_singleton_iff.mpr ?_) subset_closure
      have hle : closure ({w} : Set Z) ⊆ closure {z} :=
        isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hw)
      have heq : closure ({w} : Set Z) = closure {z} := by
        by_contra hne
        let q : LTSeries (IrreducibleCloseds Z) :=
          { length := 1
            toFun := fun i ↦ if i = 0
              then ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
              else ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
            step := fun i ↦ by fin_cases i; exact lt_of_le_of_ne hle hne }
        exact absurd ((le_sSup ⟨q, rfl⟩ : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z).trans hdim_Z_le)
          (by decide)
      exact ((specializes_iff_mem_closure.mpr hw).antisymm
        (specializes_iff_mem_closure.mpr (heq ▸ subset_closure (Set.mem_singleton z)))).eq.symm
    have hZ_sm : Smooth (Z ↘ Spec (.of Ω)) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]; intro z _
      refine (Set.ext_iff.mp (Z ↘ Spec (.of Ω)).smoothLocus_eq_regularLocus_of_perfectField z).mpr
        (Scheme.mem_regularLocus.mpr ?_)
      have : Ring.KrullDimLE 0 (Z.presheaf.stalk z) :=
        Ring.krullDimLE_iff.mpr (by simpa using (hZ_stalk z (hZ_cl z)).le)
      have hf : IsField (Z.presheaf.stalk z) := Ring.KrullDimLE.isField_of_isReduced
      have := hf.isPrincipalIdealRing; have := hf.isDomain; infer_instance
    have hZ_fin : IsFinite (Z ↘ Spec (.of Ω)) := by
      have : SmoothOfRelativeDimension 0 (Z ↘ Spec (.of Ω)) :=
        (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 0).mpr
          ⟨hZ_sm, fun z hz_cl ↦ by simpa using hZ_stalk z hz_cl⟩
      have : Etale (Z ↘ Spec (.of Ω)) := (Etale.iff_smoothOfRelativeDimension_zero _).mpr this
      have : IsProper (Z ↘ Spec (.of Ω)) := by rw [← hiZ_over.comp_over]; infer_instance
      exact IsFinite.of_isProper_of_locallyQuasiFinite _
    have hZ_etale : Etale (Z ↘ Spec (.of Ω)) := etale_of_isFinite_of_smooth (Z ↘ Spec (.of Ω))
    have hZ_surj : Surjective (Z ↘ Spec (.of Ω)) := ⟨fun t ↦
      let ⟨z⟩ := hZ_ne; ⟨z, Subsingleton.elim _ t⟩⟩
    let f : ArtinElementaryFibration (U₀ : Scheme.{u}) (Spec (.of Ω)) :=
      { compactification := X, openImm := j, compactHom := X ↘ Spec (.of Ω),
        boundary := Z, boundaryImm := i_Z,
        isOpenImmersion_openImm := inferInstance, isProjective_compactHom := hX_proj',
        smoothOfRelativeDimension_compactHom := hX_sm1,
        geometricallyIrreducible_compactHom := hX_gi,
        isClosedImmersion_boundaryImm := inferInstance, isCompl_range := hcompl,
        isFinite_boundaryHom := by rw [hiZ_over.comp_over]; exact hZ_fin,
        etale_boundaryHom := by rw [hiZ_over.comp_over]; exact hZ_etale,
        surjective_boundaryHom := by rw [hiZ_over.comp_over]; exact hZ_surj,
        isAffineHom_hom := by rw [hj_over.comp_over]; exact inferInstance }
    exact ⟨U₀, Spec (.of Ω), ⟨𝟙 _⟩, hU₀_aff, inferInstance,
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (.of Ω)))), f, hx_U₀,
      by change f.hom ≫ 𝟙 (Spec (.of Ω)) = _; rw [Category.comp_id]; exact hj_over.comp_over⟩
  · -- Case `d ≥ 2`: two-pencil characteristic-free Bertini + Grauert construction.
    have hd2 : 2 ≤ d := by omega
    let pt := IsLocalRing.closedPoint Ω; let R_a := pencilBaseRing Ω d
    let baseToK : Spec (.of R_a) ⟶ Spec (.of Ω) := Spec.map (CommRingCat.ofHom (algebraMap Ω R_a))
    let pMap := pencilMap Ω d hd; let pP1 := projectiveLine R_a ↘ Spec (.of R_a)
    let a0 : Spec (.of Ω) ⟶ Spec (.of R_a) :=
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : Ω))))
    let pt_a0 : Spec (.of R_a) := a0 pt
    have ha0_base : a0 ≫ baseToK = 𝟙 (Spec (.of Ω)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show (MvPolynomial.eval (fun _ : Fin (d - 1) ↦ (0 : Ω))).comp (algebraMap Ω R_a) =
          RingHom.id Ω from RingHom.ext fun c ↦ MvPolynomial.eval_C c,
        CommRingCat.ofHom_id, Spec.map_id]
    obtain ⟨N, i_X, hiX_cl, hiX_over, hx₀_emb⟩ :=
      exists_centered_projSpace_embedding x₀_X hx₀X_over
    have hx₀_notZ : x₀_X pt ∉ Set.range i_Z := fun h ↦
      Set.disjoint_left.mp hcompl.disjoint ⟨⟨x, hx_U₀⟩, hx₀X_eq.symm⟩ h
    -- Step 1: Joint `(X, Z)` quadric Bertini sequence centered at `x₀_X`.
    obtain ⟨J⟩ := exists_joint_quadric_bertini_sequence hd2 i_X i_Z x₀_X hx₀X_over hx₀_emb
      hx₀X_reg hx₀_notZ hdim_X
      (fun _ hC ↦ pure_dim_irreducibleComponents_of_stalk_dim (Ω := Ω) hZ_stalk hC)
    let _ := J.overYc; have _ := J.hj_curve_cl; have _ := J.hj_curve_over; have _ := J.hYc_sm1
    let _ := J.overYp; have _ := J.hj_pt_cl; have _ := J.hj_pt_over; have _ := J.hYp_sm0
    have _ := J.hYp_fin; have _ : Nonempty J.ptScheme := ⟨J.ptPoint pt⟩
    let _ := J.overZc; have _ := J.hj_Zc_cl; have _ := J.hj_Zc_over; have _ := J.hZc_sm0
    -- Step 2: Pencil 1 + Grauert geometrically-integral locus `B_conn₁`.
    have hker_pt1 (l : Fin (N + 1)) (V : X.affineOpens)
        (hV : V.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (MvPolynomial.X l)) :
        J.ptImm.ker.ideal V = Ideal.span (Set.range fun i : Fin d ↦
          let _ : Algebra Ω Γ(X, V.1) :=
            ((X.baseRingToStructurePresheaf Ω).app (op V.1)).hom.toAlgebra
          chartCoordAlgHom i_X l V.1 hV
            (TauCeti.dehomogenize l (snocQuadricTuple J.Q J.lastQuadric i))) := by
      rw [J.hker_pt l V hV]; congr 1; ext a; simp only [Set.mem_range]; constructor
      · rintro ⟨i, rfl⟩
        refine ⟨Fin.cast (by omega) i, ?_⟩
        refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
        · rw [Fin.snoc_last, snocQuadricTuple_last _ _ _ (by simp)]
        · rw [Fin.snoc_castSucc, snocQuadricTuple_lt _ _ _ (by simp)]; rfl
      · rintro ⟨i, rfl⟩
        refine ⟨Fin.cast (by omega) i, ?_⟩
        by_cases hlt : i.1 < d - 1
        · have hcast : Fin.cast (by omega) i = (⟨i.1, hlt⟩ : Fin (d - 1)).castSucc := by ext; simp
          rw [hcast, Fin.snoc_castSucc, snocQuadricTuple_lt _ _ _ hlt]
        · have hcast : Fin.cast (by omega) i = Fin.last (d - 1) := by ext; simp; omega
          rw [hcast, Fin.snoc_last, snocQuadricTuple_last _ _ _ hlt]
    obtain ⟨P₁⟩ := exists_quadricPencilFamily hd2 i_X i_Z hdim_X hZ_stalk
      J.Q (fun i ↦ (J.hQ i).1) J.lastQuadric J.hQ_last.1 J.curveImm
      (fun y ↦ (Set.ext_iff.mp (X ↘ Spec (.of Ω)).smoothLocus_eq_regularLocus_of_perfectField _).mp
        (J.hYc_in_Xsm y))
      J.hker_curve J.ptImm hker_pt1 (fun y ⟨z, hz⟩ ↦ J.hZ_disj_pt z ⟨y, hz.symm⟩)
      (fun z h1 h2 ↦ (J.hrange_pt z).mpr ⟨h1, h2⟩) J.boundarySliceImm J.boundarySliceToCurve
      J.hpb_Zc (fun w ↦ Scheme.mem_regularLocus.mpr (J.hZc_reg w).1)
    let f₁ := pullback.fst P₁.ψ pMap; let π₁ := pullback.snd P₁.ψ pMap; let p₁ := π₁ ≫ pP1
    let f_Z1 := pullback.fst i_Z f₁; let j_Z1 := pullback.snd i_Z f₁
    let σ₁_0 : Spec (.of R_a) ⟶ pullback P₁.ψ pMap :=
      pullback.lift (baseToK ≫ P₁.basePoint) (projectiveLine.infinitySection R_a)
        (by rw [Category.assoc, P₁.hy₀_ψ, infinitySection_comp_pencilMap])
    have hσ₁_p : σ₁_0 ≫ p₁ = 𝟙 (Spec (.of R_a)) := by
      dsimp only [p₁, pP1, σ₁_0]; rw [← Category.assoc, pullback.lift_snd,
        projectiveLine.infinitySection_over]
    let _ : (P₁.goodBase : Scheme.{u}).Over (Spec (.of Ω)) := ⟨P₁.goodBase.ι ≫ baseToK⟩
    have : IsFinite P₁.ψ := P₁.hψ_fin; have : P₁.ψ.IsOver (Spec (.of Ω)) := P₁.hψ_over
    have : SmoothOfRelativeDimension 1 (p₁ ∣_ P₁.goodBase) := P₁.h𝒞_sm1
    have : Smooth (p₁ ∣_ P₁.goodBase) := SmoothOfRelativeDimension.smooth 1 _
    have : IsProjective p₁ := isProjective_pullback_pencilMap hd P₁.ψ
    have hp₁_prop : IsProper p₁ := inferInstance
    have : IsProper (p₁ ∣_ P₁.goodBase) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict p₁ P₁.goodBase).flip hp₁_prop
    have : Surjective (p₁ ∣_ P₁.goodBase) := ⟨fun b ↦ ⟨⟨σ₁_0 b.1, by
      change p₁ (σ₁_0 b.1) ∈ P₁.goodBase; rw [← Scheme.Hom.comp_apply, hσ₁_p]; exact b.2⟩,
      P₁.goodBase.ι.isOpenEmbedding.injective (by
        change (p₁ ∣_ P₁.goodBase ≫ P₁.goodBase.ι) _ = b.1
        rw [morphismRestrict_ι]; change (σ₁_0 ≫ p₁) b.1 = b.1; rw [hσ₁_p]; rfl)⟩⟩
    obtain ⟨π_B1, hπB1_fin, hπB1_snd⟩ :=
      exists_finite_to_projectiveLine_prod_of_pencil hd P₁.ψ P₁.goodBase
    have : IsLocallyNoetherian (Spec (.of R_a)) := inferInstance
    have : IsLocallyNoetherian (P₁.goodBase : Scheme.{u}) := inferInstance
    obtain ⟨B_conn₁, hBconn1_gi, hBconn1_gen, -⟩ :=
      exists_geometricallyIntegral_open_of_finite_to_prod (p₁ ∣_ P₁.goodBase) π_B1 hπB1_snd
    have : IsIntegral (p₁ ⁻¹ᵁ P₁.goodBase : Scheme.{u}) := P₁.h𝒞_int
    have : Nonempty (P₁.goodBase : Scheme.{u}) := ⟨⟨pt_a0, P₁.hpta0_B⟩⟩
    have : IsIntegral (P₁.goodBase : Scheme.{u}) := isIntegral_of_isOpenImmersion P₁.goodBase.ι
    let σ₁ : (P₁.goodBase : Scheme.{u}) ⟶ (p₁ ⁻¹ᵁ P₁.goodBase : Scheme.{u}) :=
      IsOpenImmersion.lift (p₁ ⁻¹ᵁ P₁.goodBase).ι (P₁.goodBase.ι ≫ σ₁_0) (by
        rintro _ ⟨b, rfl⟩; rw [Scheme.Opens.range_ι]
        change p₁ (σ₁_0 b.1) ∈ P₁.goodBase; rw [← Scheme.Hom.comp_apply, hσ₁_p]; exact b.2)
    have hσ₁_fac : σ₁ ≫ (p₁ ⁻¹ᵁ P₁.goodBase).ι = P₁.goodBase.ι ≫ σ₁_0 := IsOpenImmersion.lift_fac ..
    have hσ₁_sec : σ₁ ≫ (p₁ ∣_ P₁.goodBase) = 𝟙 (P₁.goodBase : Scheme.{u}) := by
      rw [← cancel_mono P₁.goodBase.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hσ₁_fac, Category.assoc, hσ₁_p, Category.comp_id, Category.id_comp]
    have hgen1_mem : genericPoint (P₁.goodBase : Scheme.{u}) ∈ B_conn₁ := hBconn1_gen σ₁ hσ₁_sec
    -- Step 3: Pick `b` in the nonempty open `B_conn₁ ∩ B_Xreg ∩ B_Zreg` inside `P₁.goodBase`.
    have : IsFinite (j_Z1 ≫ p₁) := P₁.hZ0_fin
    have : IsProper (j_Z1 ≫ p₁) := inferInstance
    let B_Xreg : (Spec (.of R_a)).Opens :=
      ⟨(p₁ '' (f₁ ⁻¹' X.regularLocusᶜ))ᶜ,
        (p₁.isClosedMap _ ((X ↘ Spec (.of Ω)).isOpen_regularLocus_of_perfectField
          |>.isClosed_compl.preimage f₁.continuous)).isOpen_compl⟩
    let B_Zreg : (Spec (.of R_a)).Opens :=
      ⟨((j_Z1 ≫ p₁) '' (f_Z1 ⁻¹' Z.regularLocusᶜ))ᶜ,
        ((j_Z1 ≫ p₁).isClosedMap _ ((Z ↘ Spec (.of Ω)).isOpen_regularLocus_of_perfectField
          |>.isClosed_compl.preimage f_Z1.continuous)).isOpen_compl⟩
    have hmem_jc (z : (pullback P₁.ψ pMap : Scheme.{u})) (hpz : p₁ z = pt_a0) :
        z ∈ Set.range P₁.centralFiberImm := by
      have he : Set.range P₁.hpb_jc.isoPullback.hom = Set.univ :=
        (Scheme.homeoOfIso P₁.hpb_jc.isoPullback).surjective.range_eq
      rw [← P₁.hpb_jc.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        he, Set.image_univ, Scheme.Pullback.range_fst]
      exact ⟨pt, hpz.symm⟩
    have hpta0_Xreg : pt_a0 ∈ B_Xreg := by
      rintro ⟨z, hz_not, hpz⟩; obtain ⟨y, rfl⟩ := hmem_jc z hpz
      apply hz_not; rw [← Scheme.Hom.comp_apply, P₁.hjc_f]
      exact (Set.ext_iff.mp (X ↘ Spec (.of Ω)).smoothLocus_eq_regularLocus_of_perfectField _).mp
        (J.hYc_in_Xsm y)
    have hpta0_Zreg : pt_a0 ∈ B_Zreg := by
      rintro ⟨w, hw_not, hpw⟩; obtain ⟨y, hy⟩ := hmem_jc (j_Z1 w) hpw
      have heq_X : i_Z (f_Z1 w) = J.curveImm y := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ← hy,
          ← Scheme.Hom.comp_apply, P₁.hjc_f]
      obtain ⟨u0, hu0, _⟩ := Scheme.Pullback.exists_preimage_pullback (f_Z1 w) y heq_X
      apply hw_not
      rw [show f_Z1 w = J.boundarySliceImm (J.hpb_Zc.isoPullback.inv u0) by
        change f_Z1 w = (J.hpb_Zc.isoPullback.inv ≫ J.boundarySliceImm) u0
        rw [J.hpb_Zc.isoPullback_inv_fst]; exact hu0.symm]
      exact Scheme.mem_regularLocus.mpr (J.hZc_reg _).1
    let O_b : (P₁.goodBase : Scheme.{u}).Opens := B_conn₁ ⊓ (P₁.goodBase.ι ⁻¹ᵁ (B_Xreg ⊓ B_Zreg))
    have hOb_ne : (O_b : Set (P₁.goodBase : Scheme.{u})).Nonempty := by
      obtain ⟨u, -, hu1, hu2⟩ := (IrreducibleSpace.isIrreducible_univ
        (X := (P₁.goodBase : Scheme.{u}))).isPreirreducible B_conn₁
        (P₁.goodBase.ι ⁻¹ᵁ (B_Xreg ⊓ B_Zreg)) B_conn₁.isOpen (Opens.isOpen _)
        ⟨genericPoint _, trivial, hgen1_mem⟩ ⟨⟨pt_a0, P₁.hpta0_B⟩, trivial, hpta0_Xreg, hpta0_Zreg⟩
      exact ⟨u, hu1, hu2⟩
    have : LocallyOfFiniteType baseToK := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    have : LocallyOfFiniteType ((P₁.goodBase : Scheme.{u}) ↘ Spec (.of Ω)) := by
      change LocallyOfFiniteType (P₁.goodBase.ι ≫ baseToK); infer_instance
    obtain ⟨b_pt, hb_over, hb_mem⟩ :=
      O_b.isOpen.isLocallyClosed.exists_rationalPoint_mem
        ((P₁.goodBase : Scheme.{u}) ↘ Spec (.of Ω)) hOb_ne
    let φ_b : R_a →+* Ω := (Scheme.Spec.preimage (b_pt ≫ P₁.goodBase.ι)).unop.hom
    let b : Fin (d - 1) → Ω := fun i ↦ φ_b (MvPolynomial.X i)
    let ev_b : Spec (.of Ω) ⟶ Spec (.of R_a) := Spec.map (CommRingCat.ofHom (MvPolynomial.eval b))
    have hev_b_eq : Spec.map (CommRingCat.ofHom (MvPolynomial.eval b)) = b_pt ≫ P₁.goodBase.ι := by
      have hspec : Spec.map (CommRingCat.ofHom φ_b) = b_pt ≫ P₁.goodBase.ι :=
        Scheme.Spec.map_preimage _
      have hφ_alg : φ_b.comp (algebraMap Ω R_a) = RingHom.id Ω := by
        have h1 : Spec.map (CommRingCat.ofHom (φ_b.comp (algebraMap Ω R_a))) =
            Spec.map (CommRingCat.ofHom (RingHom.id Ω)) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, hspec, Category.assoc,
            show P₁.goodBase.ι ≫ baseToK = (P₁.goodBase : Scheme.{u}) ↘ Spec (.of Ω) from rfl,
            hb_over, CommRingCat.ofHom_id, Spec.map_id]
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
      rw [← hspec]; congr 1; apply CommRingCat.hom_ext
      exact MvPolynomial.ringHom_ext (fun c ↦ by
        rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, MvPolynomial.eval_C,
          show MvPolynomial.C c = algebraMap Ω R_a c from rfl]
        exact (DFunLike.congr_fun hφ_alg c).symm)
        (fun i ↦ MvPolynomial.eval_X i)
    have hb_good : ev_b pt ∈ P₁.goodBase := by dsimp only [ev_b]; rw [hev_b_eq]; exact (b_pt pt).2
    -- Step 4: Extract smooth proper geometrically integral shifted curve `C_b ∋ x₀_b` & `Z_b`.
    obtain ⟨S_b⟩ := exists_shiftedFiberCurve hd2 i_X i_Z J.Q (fun i ↦ (J.hQ i).1)
      J.lastQuadric J.hQ_last.1 J.curveImm P₁ b hb_good
    let _ := S_b.overCb; have _ := S_b.hjCb_cl; have _ := S_b.hjCb_over; have _ := S_b.hCb_sm1
    have _ := S_b.hCb_prop; have _ := S_b.hjZb_cl; have _ := S_b.hjZb_over
    have _ : IsNoetherian S_b.curve := isNoetherian_of_finiteType S_b.curveImm
    let _ := S_b.overZb; have _ := S_b.hZb_sm0; have _ := S_b.hZb_fin
    have hCb_int : IsIntegral S_b.curve := by
      let b_conn : Spec (.of Ω) ⟶ (B_conn₁ : Scheme.{u}) :=
        IsOpenImmersion.lift B_conn₁.ι b_pt (by
          rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim t pt]; exact hb_mem.1)
      let j_Cb_B1 : S_b.curve ⟶ (p₁ ⁻¹ᵁ P₁.goodBase : Scheme.{u}) :=
        IsOpenImmersion.lift (p₁ ⁻¹ᵁ P₁.goodBase).ι S_b.curveToTotal (by
          rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]
          change p₁ (S_b.curveToTotal w) ∈ P₁.goodBase
          rw [← Scheme.Hom.comp_apply, S_b.hpb_Cb.w, Scheme.Hom.comp_apply,
            Subsingleton.elim ((S_b.curve ↘ Spec (.of Ω)) w) pt]; exact hb_good)
      have hjB1_fac : j_Cb_B1 ≫ (p₁ ⁻¹ᵁ P₁.goodBase).ι = S_b.curveToTotal :=
        IsOpenImmersion.lift_fac ..
      let j_Cb_conn : S_b.curve ⟶ ((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁ : Scheme.{u}) :=
        IsOpenImmersion.lift ((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁).ι j_Cb_B1 (by
          rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]
          change (p₁ ∣_ P₁.goodBase) (j_Cb_B1 w) ∈ B_conn₁
          have heq : P₁.goodBase.ι ((p₁ ∣_ P₁.goodBase) (j_Cb_B1 w)) = P₁.goodBase.ι (b_pt pt) := by
            change ((j_Cb_B1 ≫ (p₁ ∣_ P₁.goodBase)) ≫ P₁.goodBase.ι) w = (b_pt ≫ P₁.goodBase.ι) pt
            rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hjB1_fac,
              S_b.hpb_Cb.w, Scheme.Hom.comp_apply,
              Subsingleton.elim ((S_b.curve ↘ Spec (.of Ω)) w) pt, hev_b_eq]
          rw [P₁.goodBase.ι.isOpenEmbedding.injective heq]; exact hb_mem.1)
      have hjconn_fac : j_Cb_conn ≫ ((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁).ι = j_Cb_B1 :=
        IsOpenImmersion.lift_fac ..
      have hbconn_fac : b_conn ≫ B_conn₁.ι = b_pt := IsOpenImmersion.lift_fac ..
      have hpb_conn : IsPullback j_Cb_conn (S_b.curve ↘ Spec (.of Ω))
          ((p₁ ∣_ P₁.goodBase) ∣_ B_conn₁) b_conn := by
        have hcomp_j : j_Cb_conn ≫ ((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁).ι ≫ (p₁ ⁻¹ᵁ P₁.goodBase).ι =
            S_b.curveToTotal := by rw [← Category.assoc, hjconn_fac, hjB1_fac]
        have hcomp_b : b_conn ≫ B_conn₁.ι ≫ P₁.goodBase.ι = ev_b := by
          dsimp only [ev_b]; rw [← Category.assoc, hbconn_fac, ← hev_b_eq]
        have hpb_open : IsPullback (((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁).ι ≫ (p₁ ⁻¹ᵁ P₁.goodBase).ι)
            ((p₁ ∣_ P₁.goodBase) ∣_ B_conn₁) p₁ (B_conn₁.ι ≫ P₁.goodBase.ι) :=
          ((isPullback_morphismRestrict (p₁ ∣_ P₁.goodBase) B_conn₁).paste_vert
            (isPullback_morphismRestrict p₁ P₁.goodBase)).flip
        have houter : IsPullback (S_b.curve ↘ Spec (.of Ω))
            (j_Cb_conn ≫ (((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁).ι ≫ (p₁ ⁻¹ᵁ P₁.goodBase).ι))
            (b_conn ≫ (B_conn₁.ι ≫ P₁.goodBase.ι)) p₁ := by
          rw [hcomp_j, hcomp_b]; exact S_b.hpb_Cb.flip
        exact (houter.of_bot (by
          rw [← cancel_mono (B_conn₁.ι ≫ P₁.goodBase.ι), Category.assoc, Category.assoc,
            ← Category.assoc ((p₁ ∣_ P₁.goodBase) ∣_ B_conn₁), morphismRestrict_ι, Category.assoc,
            morphismRestrict_ι, ← Category.assoc ((p₁ ∣_ P₁.goodBase) ⁻¹ᵁ B_conn₁).ι,
            ← Category.assoc j_Cb_conn, hcomp_j, hcomp_b]; exact S_b.hpb_Cb.w.symm)
          hpb_open.flip).flip
      have : GeometricallyIntegral (S_b.curve ↘ Spec (.of Ω)) :=
        MorphismProperty.of_isPullback hpb_conn hBconn1_gi
      exact GeometricallyIntegral.isIntegral_of_subsingleton (S_b.curve ↘ Spec (.of Ω))
    obtain ⟨y₀_b, hy₀_b⟩ : x₀_X pt ∈ Set.range S_b.curveImm :=
      (S_b.hrange_Cb (x₀_X pt)).mpr fun i ↦ by
        have hmem := (J.hrange_pt (x₀_X pt)).mp
          ⟨J.ptPoint pt, by change (J.ptPoint ≫ J.ptImm) pt = _; rw [J.hx_pt]⟩
        exact (i_X (x₀_X pt)).asHomogeneousIdeal.toIdeal.sub_mem (hmem.1 i)
          ((i_X (x₀_X pt)).asHomogeneousIdeal.toIdeal.mul_mem_left _ hmem.2)
    have hy₀_cl : IsClosed ({y₀_b} : Set S_b.curve) := by
      have hx₀X_cl : IsClosed ({x₀_X pt} : Set X) := by
        have : IsClosedImmersion x₀_X :=
          isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of Ω)) x₀_X hx₀X_over
        have hr : ({x₀_X pt} : Set X) = Set.range x₀_X := Set.ext fun _ ↦
          ⟨fun h ↦ ⟨pt, h.symm⟩, fun ⟨t, ht⟩ ↦ (Subsingleton.elim t pt ▸ ht).symm⟩
        exact hr ▸ this.isClosedEmbedding.isClosed_range
      have hpre : ({y₀_b} : Set S_b.curve) = S_b.curveImm ⁻¹' {x₀_X pt} := Set.ext fun _ ↦
        ⟨fun h ↦ h ▸ hy₀_b, fun h ↦ S_b.hjCb_cl.isClosedEmbedding.injective (h.trans hy₀_b.symm)⟩
      exact hpre ▸ hx₀X_cl.preimage S_b.curveImm.continuous
    obtain ⟨x₀_b, hx₀b_over, hx₀b_eq⟩ :=
      hy₀_cl.isLocallyClosed.exists_rationalPoint_mem (S_b.curve ↘ Spec (.of Ω)) ⟨y₀_b, rfl⟩
    have hx₀b_jCb_pt : S_b.curveImm (x₀_b pt) = x₀_X pt := by
      rw [Set.mem_singleton_iff.mp hx₀b_eq, hy₀_b]
    have hCb_reg : ∀ y : S_b.curve, S_b.curveImm y ∈ X.regularLocus := fun y ↦ by
      by_contra hnot
      exact hb_mem.2.1 ⟨S_b.curveToTotal y, by
        change f₁ (S_b.curveToTotal y) ∉ X.regularLocus
        rwa [← Scheme.Hom.comp_apply, S_b.hjCb_fac],
        by rw [← Scheme.Hom.comp_apply, S_b.hpb_Cb.w, Scheme.Hom.comp_apply,
          Subsingleton.elim ((S_b.curve ↘ Spec (.of Ω)) y) pt, hev_b_eq]; rfl⟩
    have hZb_reg : ∀ w : S_b.boundarySlice, S_b.boundarySliceImm w ∈ Z.regularLocus := fun w ↦ by
      by_contra hnot
      exact hb_mem.2.2 ⟨S_b.boundarySliceToTotal w, by
        change f_Z1 (S_b.boundarySliceToTotal w) ∉ Z.regularLocus
        rwa [← Scheme.Hom.comp_apply, S_b.hjZb_𝒵_fst],
        by rw [← Scheme.Hom.comp_apply, S_b.hpb_Zb_𝒵.w, Scheme.Hom.comp_apply,
          Subsingleton.elim ((S_b.boundarySlice ↘ Spec (.of Ω)) w) pt, hev_b_eq]; rfl⟩
    -- Step 5: Pick transverse top quadric `Q_last₂` on `C_b` avoiding `{x₀_b} ∪ Z_b`, run Pencil 2.
    classical
    let _ : Fintype S_b.boundarySlice := Fintype.ofFinite S_b.boundarySlice
    let F_av : Finset S_b.curve := insert (x₀_b pt) (Finset.univ.image S_b.boundarySliceToCurve)
    obtain ⟨Q_last2, hQ_last2, hQ2_av, hYp2_ne, hYp2_fin, hYp2_sm0⟩ :=
      exists_top_quadric_transverse (S_b.curveImm ≫ i_X) F_av
    let Y_pt2 := hypersurfaceSlice (S_b.curveImm ≫ i_X) Q_last2 hQ_last2
    let j_s2 := sliceProj (S_b.curveImm ≫ i_X) Q_last2 hQ_last2
    let _ : Y_pt2.Over (Spec (.of Ω)) := ⟨j_s2 ≫ (S_b.curve ↘ Spec (.of Ω))⟩
    let j_pt2 : Y_pt2 ⟶ X := j_s2 ≫ S_b.curveImm
    have hjpt2_over : j_pt2.IsOver (Spec (.of Ω)) := ⟨by
      change (j_s2 ≫ S_b.curveImm) ≫ (X ↘ Spec (.of Ω)) = j_s2 ≫ (S_b.curve ↘ Spec (.of Ω))
      rw [Category.assoc, comp_over S_b.curveImm (Spec (.of Ω))]⟩
    let Q' := shiftedQuadricTuple J.Q J.lastQuadric b
    have hQ' (i : Fin (d - 1)) : Q' i ∈ projSpaceGraded Ω N 2 :=
      Submodule.sub_mem _ (J.hQ i).1 (by
        simpa only [zero_add] using SetLike.mul_mem_graded
          ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _)) J.hQ_last.1)
    have hker_pt2 (l : Fin (N + 1)) (V : X.affineOpens)
        (hV : V.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (MvPolynomial.X l)) :
        j_pt2.ker.ideal V = Ideal.span (Set.range fun i : Fin d ↦
          let _ : Algebra Ω Γ(X, V.1) :=
            ((X.baseRingToStructurePresheaf Ω).app (op V.1)).hom.toAlgebra
          chartCoordAlgHom i_X l V.1 hV
            (TauCeti.dehomogenize l (snocQuadricTuple Q' Q_last2 i))) := by
      dsimp only [j_pt2]
      rw [ker_ideal_sliceProj_comp i_X S_b.curveImm hQ_last2 l V hV, S_b.hker_Cb l V hV,
        ← Ideal.span_union]
      congr 1; ext a; simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro (⟨i, rfl⟩ | rfl)
        · exact ⟨⟨i.1, by omega⟩, by rw [snocQuadricTuple_lt _ _ _ (by simp)]⟩
        · exact ⟨⟨d - 1, by omega⟩, by rw [snocQuadricTuple_last _ _ _ (by simp)]⟩
      · rintro ⟨i, rfl⟩
        by_cases hlt : i.1 < d - 1
        · exact Or.inl ⟨⟨i.1, hlt⟩, by rw [snocQuadricTuple_lt _ _ _ hlt]⟩
        · exact Or.inr (by rw [snocQuadricTuple_last _ _ _ hlt])
    have hYp2_avoid_Z (y : Y_pt2) : j_pt2 y ∉ Set.range i_Z := by
      rintro ⟨z, hz⟩
      obtain ⟨w0, -, hw0C⟩ := Scheme.Pullback.exists_preimage_pullback z (j_s2 y) hz
      let w : S_b.boundarySlice := S_b.hpb_Zb.isoPullback.inv w0
      have hwC : S_b.boundarySliceToCurve w = j_s2 y := by
        change (S_b.hpb_Zb.isoPullback.inv ≫ S_b.boundarySliceToCurve) w0 = j_s2 y
        rw [S_b.hpb_Zb.isoPullback_inv_snd]; exact hw0C
      exact hQ2_av (S_b.boundarySliceToCurve w)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
        (hwC ▸ (mem_range_sliceProj_iff (S_b.curveImm ≫ i_X) Q_last2 hQ_last2 (j_s2 y)).mp
          (Set.mem_range_self y))
    have hQ2_bp (z : X) (h1 : ∀ i : Fin (d - 1), Q' i ∈ (i_X z).asHomogeneousIdeal)
        (h2 : Q_last2 ∈ (i_X z).asHomogeneousIdeal) : z ∈ Set.range j_pt2 := by
      obtain ⟨y, rfl⟩ := (S_b.hrange_Cb z).mpr h1
      obtain ⟨w, rfl⟩ := (mem_range_sliceProj_iff (S_b.curveImm ≫ i_X) Q_last2 hQ_last2 y).mpr h2
      exact ⟨w, rfl⟩
    obtain ⟨P₂⟩ := exists_quadricPencilFamily hd2 i_X i_Z hdim_X hZ_stalk Q' hQ' Q_last2 hQ_last2
      S_b.curveImm hCb_reg S_b.hker_Cb j_pt2 hker_pt2 hYp2_avoid_Z hQ2_bp
      S_b.boundarySliceImm S_b.boundarySliceToCurve S_b.hpb_Zb hZb_reg
    -- Step 6: Grauert on Pencil 2 gives `B_conn₂ ∋ pt_a0`; shrink to basic affine open `S ∋ pt_a0`.
    let f₂ := pullback.fst P₂.ψ pMap; let π₂ := pullback.snd P₂.ψ pMap; let p₂ := π₂ ≫ pP1
    let f_Z2 := pullback.fst i_Z f₂; let j_Z2 := pullback.snd i_Z f₂
    let i_E2 := pullback.fst π₂ (projectiveLine.infinitySection R_a)
    let U_𝒞₂ := f₂ ⁻¹ᵁ (P₂.ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω d) (MvPolynomial.X (Fin.last d)))
    have : IsFinite P₂.ψ := P₂.hψ_fin; have : P₂.ψ.IsOver (Spec (.of Ω)) := P₂.hψ_over
    have hp₂_proj : IsProjective p₂ := isProjective_pullback_pencilMap hd P₂.ψ
    have hp₂_prop : IsProper p₂ := inferInstance
    let _ : (P₂.goodBase : Scheme.{u}).Over (Spec (.of Ω)) := ⟨P₂.goodBase.ι ≫ baseToK⟩
    have : SmoothOfRelativeDimension 1 (p₂ ∣_ P₂.goodBase) := P₂.h𝒞_sm1
    have : Smooth (p₂ ∣_ P₂.goodBase) := SmoothOfRelativeDimension.smooth 1 _
    have : IsProper (p₂ ∣_ P₂.goodBase) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict p₂ P₂.goodBase).flip hp₂_prop
    have : Surjective (i_E2 ≫ p₂) := P₂.hE_surj
    have : Surjective (p₂ ∣_ P₂.goodBase) := ⟨fun s ↦ by
      obtain ⟨e, he⟩ := Surjective.surj (f := i_E2 ≫ p₂) s.1
      refine ⟨⟨i_E2 e, by
          change p₂ (i_E2 e) ∈ P₂.goodBase; rw [← Scheme.Hom.comp_apply, he]; exact s.2⟩,
        P₂.goodBase.ι.isOpenEmbedding.injective (by
          change (p₂ ∣_ P₂.goodBase ≫ P₂.goodBase.ι) ⟨i_E2 e, _⟩ = s.1
          rw [morphismRestrict_ι]; exact he)⟩⟩
    obtain ⟨π_B2, hπB2_fin, hπB2_snd⟩ :=
      exists_finite_to_projectiveLine_prod_of_pencil hd P₂.ψ P₂.goodBase
    have : IsLocallyNoetherian (P₂.goodBase : Scheme.{u}) := inferInstance
    obtain ⟨B_conn₂, hBconn2_gi, -, hBconn2_rat⟩ :=
      exists_geometricallyIntegral_open_of_finite_to_prod (p₂ ∣_ P₂.goodBase) π_B2 hπB2_snd
    let a0_B2 : Spec (.of Ω) ⟶ (P₂.goodBase : Scheme.{u}) :=
      IsOpenImmersion.lift P₂.goodBase.ι a0 (by
        rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim t pt]; exact P₂.hpta0_B)
    have ha0_B2_fac : a0_B2 ≫ P₂.goodBase.ι = a0 := IsOpenImmersion.lift_fac ..
    let j_cB2 : S_b.curve ⟶ (p₂ ⁻¹ᵁ P₂.goodBase : Scheme.{u}) :=
      IsOpenImmersion.lift (p₂ ⁻¹ᵁ P₂.goodBase).ι P₂.centralFiberImm (by
        rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change p₂ (P₂.centralFiberImm w) ∈ P₂.goodBase
        rw [← Scheme.Hom.comp_apply, P₂.hpb_jc.w, Scheme.Hom.comp_apply,
          Subsingleton.elim ((S_b.curve ↘ Spec (.of Ω)) w) pt]; exact P₂.hpta0_B)
    have hjcB2_fac : j_cB2 ≫ (p₂ ⁻¹ᵁ P₂.goodBase).ι = P₂.centralFiberImm :=
      IsOpenImmersion.lift_fac ..
    have hpb_jcB2 : IsPullback j_cB2 (S_b.curve ↘ Spec (.of Ω)) (p₂ ∣_ P₂.goodBase) a0_B2 := by
      have houter : IsPullback (S_b.curve ↘ Spec (.of Ω)) (j_cB2 ≫ (p₂ ⁻¹ᵁ P₂.goodBase).ι)
          (a0_B2 ≫ P₂.goodBase.ι) p₂ := by rw [hjcB2_fac, ha0_B2_fac]; exact P₂.hpb_jc.flip
      exact (houter.of_bot (by
        rw [← cancel_mono P₂.goodBase.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
          ← Category.assoc j_cB2, hjcB2_fac, ha0_B2_fac]
        exact P₂.hpb_jc.w.symm) (isPullback_morphismRestrict p₂ P₂.goodBase)).flip
    have hpta0_Bconn2 : a0_B2 pt ∈ B_conn₂ :=
      hBconn2_rat a0_B2 (by
        change a0_B2 ≫ P₂.goodBase.ι ≫ baseToK = 𝟙 _
        rw [← Category.assoc, ha0_B2_fac]; exact ha0_base)
        S_b.curve j_cB2 hpb_jcB2 ⟨x₀_b, hx₀b_over⟩
    have hpta0_img : pt_a0 ∈ P₂.goodBase.ι ''ᵁ B_conn₂ :=
      ⟨a0_B2 pt, hpta0_Bconn2, by change (a0_B2 ≫ P₂.goodBase.ι) pt = pt_a0; rw [ha0_B2_fac]⟩
    obtain ⟨h_S, hS_le, hpta0_S⟩ :=
      (isAffineOpen_top (Spec (.of R_a))).exists_basicOpen_le (V := P₂.goodBase.ι ''ᵁ B_conn₂)
        ⟨pt_a0, hpta0_img⟩ trivial
    let S_open : (Spec (.of R_a)).Opens := (Spec (.of R_a)).basicOpen h_S
    let S : Scheme.{u} := (S_open : Scheme.{u})
    let _ : S.Over (Spec (.of Ω)) := ⟨S_open.ι ≫ baseToK⟩
    have hS_aff : IsAffine S := (isAffineOpen_top (Spec (.of R_a))).basicOpen h_S
    have hS_sm : SmoothOfRelativeDimension (d - 1) (S ↘ Spec (.of Ω)) := by
      change SmoothOfRelativeDimension (d - 1) (S_open.ι ≫ baseToK)
      have : SmoothOfRelativeDimension (d - 1) baseToK :=
        Spec.smoothOfRelativeDimension_mvPolynomial Ω (d - 1)
      have : SmoothOfRelativeDimension 0 S_open.ι := inferInstance
      simpa only [zero_add] using
        (inferInstance : SmoothOfRelativeDimension (0 + (d - 1)) (S_open.ι ≫ baseToK))
    have hS_le_Bgood : S_open ≤ P₂.goodBase := fun s hs ↦ by
      obtain ⟨b', -, rfl⟩ := hS_le hs; exact b'.2
    let S_to_Bconn : S ⟶ (B_conn₂ : Scheme.{u}) :=
      IsOpenImmersion.lift (B_conn₂.ι ≫ P₂.goodBase.ι) S_open.ι (by
        rintro _ ⟨s, rfl⟩
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
        exact hS_le s.2)
    have hS_to_Bconn_fac : S_to_Bconn ≫ B_conn₂.ι ≫ P₂.goodBase.ι = S_open.ι :=
      IsOpenImmersion.lift_fac ..
    -- Step 7: Assemble the `ArtinElementaryFibration` over `S` and verify affineness + `x ∈ U'`.
    let XbarS : Scheme.{u} := (p₂ ⁻¹ᵁ S_open : Scheme.{u})
    let pibar : XbarS ⟶ S := p₂ ∣_ S_open
    have hpibar_proj : IsProjective pibar := by
      let hpb := (isPullback_morphismRestrict p₂ S_open).flip
      have : IsProjective (pullback.snd p₂ S_open.ι) := isProjective_pullback_snd p₂ S_open.ι
      dsimp only [pibar]; rw [← hpb.isoPullback_hom_snd]
      exact IsProjective.comp_closedImmersion hpb.isoPullback.hom _
    let j_XbarS_Bconn : XbarS ⟶ ((p₂ ∣_ P₂.goodBase) ⁻¹ᵁ B_conn₂ : Scheme.{u}) :=
      IsOpenImmersion.lift (((p₂ ∣_ P₂.goodBase) ⁻¹ᵁ B_conn₂).ι ≫ (p₂ ⁻¹ᵁ P₂.goodBase).ι)
        (p₂ ⁻¹ᵁ S_open).ι (by
          rintro _ ⟨w, rfl⟩; obtain ⟨b', hb', hbe⟩ := hS_le w.2
          refine ⟨⟨⟨w.1, hS_le_Bgood w.2⟩, ?_⟩, rfl⟩
          have : (p₂ ∣_ P₂.goodBase) ⟨w.1, hS_le_Bgood w.2⟩ = b' :=
            P₂.goodBase.ι.isOpenEmbedding.injective (by
              change (p₂ ∣_ P₂.goodBase ≫ P₂.goodBase.ι) ⟨w.1, _⟩ = b'.1
              rw [morphismRestrict_ι]; exact hbe.symm)
          change (p₂ ∣_ P₂.goodBase) ⟨w.1, _⟩ ∈ B_conn₂; rwa [this])
    have hjXbarS_fac : j_XbarS_Bconn ≫ ((p₂ ∣_ P₂.goodBase) ⁻¹ᵁ B_conn₂).ι ≫
        (p₂ ⁻¹ᵁ P₂.goodBase).ι = (p₂ ⁻¹ᵁ S_open).ι := IsOpenImmersion.lift_fac ..
    have hpb_XbarS_Bconn : IsPullback j_XbarS_Bconn pibar
        ((p₂ ∣_ P₂.goodBase) ∣_ B_conn₂) S_to_Bconn := by
      have hpb_open : IsPullback (((p₂ ∣_ P₂.goodBase) ⁻¹ᵁ B_conn₂).ι ≫ (p₂ ⁻¹ᵁ P₂.goodBase).ι)
          ((p₂ ∣_ P₂.goodBase) ∣_ B_conn₂) p₂ (B_conn₂.ι ≫ P₂.goodBase.ι) :=
        ((isPullback_morphismRestrict (p₂ ∣_ P₂.goodBase) B_conn₂).paste_vert
          (isPullback_morphismRestrict p₂ P₂.goodBase)).flip
      have houter : IsPullback pibar
          (j_XbarS_Bconn ≫ (((p₂ ∣_ P₂.goodBase) ⁻¹ᵁ B_conn₂).ι ≫ (p₂ ⁻¹ᵁ P₂.goodBase).ι))
          (S_to_Bconn ≫ (B_conn₂.ι ≫ P₂.goodBase.ι)) p₂ := by
        rw [hjXbarS_fac, hS_to_Bconn_fac]; exact isPullback_morphismRestrict p₂ S_open
      exact (houter.of_bot (by
        rw [← cancel_mono (B_conn₂.ι ≫ P₂.goodBase.ι), Category.assoc, Category.assoc,
          ← Category.assoc ((p₂ ∣_ P₂.goodBase) ∣_ B_conn₂), morphismRestrict_ι, Category.assoc,
          morphismRestrict_ι, ← Category.assoc ((p₂ ∣_ P₂.goodBase) ⁻¹ᵁ B_conn₂).ι,
          ← Category.assoc j_XbarS_Bconn, hjXbarS_fac, hS_to_Bconn_fac]
        exact morphismRestrict_ι p₂ S_open) hpb_open.flip).flip
    have hpibar_sm1 : SmoothOfRelativeDimension 1 pibar := by
      have : SmoothOfRelativeDimension 1 ((p₂ ∣_ P₂.goodBase) ∣_ B_conn₂) :=
        MorphismProperty.of_isPullback
          (isPullback_morphismRestrict (p₂ ∣_ P₂.goodBase) B_conn₂).flip P₂.h𝒞_sm1
      exact MorphismProperty.of_isPullback hpb_XbarS_Bconn this
    have hpibar_gi : GeometricallyIrreducible pibar := by
      have : GeometricallyIntegral pibar :=
        MorphismProperty.of_isPullback hpb_XbarS_Bconn hBconn2_gi
      infer_instance
    -- Restrict boundary divisors `E_inf₂` and `𝒵₂` to `XbarS` and take their disjoint union.
    let D_inf : Scheme.{u} := ((i_E2 ≫ p₂) ⁻¹ᵁ S_open : Scheme.{u})
    let i_Dinf : D_inf ⟶ XbarS := IsOpenImmersion.lift (p₂ ⁻¹ᵁ S_open).ι
      (((i_E2 ≫ p₂) ⁻¹ᵁ S_open).ι ≫ i_E2) (by
        rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2)
    have hi_Dinf_fac : i_Dinf ≫ (p₂ ⁻¹ᵁ S_open).ι = ((i_E2 ≫ p₂) ⁻¹ᵁ S_open).ι ≫ i_E2 :=
      IsOpenImmersion.lift_fac ..
    have hDinf_hom : i_Dinf ≫ pibar = (i_E2 ≫ p₂) ∣_ S_open := by
      rw [← cancel_mono S_open.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hi_Dinf_fac, Category.assoc, morphismRestrict_ι]
    have hpb_Dinf_r := (isPullback_morphismRestrict (i_E2 ≫ p₂) S_open).flip
    have hpb_Dinf : IsPullback (((i_E2 ≫ p₂) ⁻¹ᵁ S_open).ι) i_Dinf i_E2 (p₂ ⁻¹ᵁ S_open).ι :=
      (hDinf_hom ▸ hpb_Dinf_r).of_bot hi_Dinf_fac.symm (isPullback_morphismRestrict p₂ S_open).flip
    have : IsClosedImmersion i_Dinf := MorphismProperty.of_isPullback hpb_Dinf inferInstance
    have : IsFinite (i_Dinf ≫ pibar) :=
      hDinf_hom ▸ MorphismProperty.of_isPullback hpb_Dinf_r P₂.hE_fin
    have : Etale (i_Dinf ≫ pibar) :=
      hDinf_hom ▸ MorphismProperty.of_isPullback hpb_Dinf_r P₂.hE_etale
    have : Surjective (i_Dinf ≫ pibar) :=
      hDinf_hom ▸ MorphismProperty.of_isPullback hpb_Dinf_r P₂.hE_surj
    let D_Z : Scheme.{u} := ((j_Z2 ≫ p₂) ⁻¹ᵁ S_open : Scheme.{u})
    let i_DZ : D_Z ⟶ XbarS := IsOpenImmersion.lift (p₂ ⁻¹ᵁ S_open).ι
      (((j_Z2 ≫ p₂) ⁻¹ᵁ S_open).ι ≫ j_Z2) (by
        rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact w.2)
    have hi_DZ_fac : i_DZ ≫ (p₂ ⁻¹ᵁ S_open).ι = ((j_Z2 ≫ p₂) ⁻¹ᵁ S_open).ι ≫ j_Z2 :=
      IsOpenImmersion.lift_fac ..
    have hDZ_hom : i_DZ ≫ pibar = (j_Z2 ≫ p₂) ∣_ S_open := by
      rw [← cancel_mono S_open.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hi_DZ_fac, Category.assoc, morphismRestrict_ι]
    have hpb_DZ_r := (isPullback_morphismRestrict (j_Z2 ≫ p₂) S_open).flip
    have hpb_DZ : IsPullback (((j_Z2 ≫ p₂) ⁻¹ᵁ S_open).ι) i_DZ j_Z2 (p₂ ⁻¹ᵁ S_open).ι :=
      (hDZ_hom ▸ hpb_DZ_r).of_bot hi_DZ_fac.symm (isPullback_morphismRestrict p₂ S_open).flip
    have : IsClosedImmersion i_DZ := MorphismProperty.of_isPullback hpb_DZ inferInstance
    have : IsFinite (i_DZ ≫ pibar) := hDZ_hom ▸ MorphismProperty.of_isPullback hpb_DZ_r P₂.hZ0_fin
    have : Etale (i_DZ ≫ pibar) := by
      rw [hDZ_hom]
      let j_ZB_lift : D_Z ⟶ ((j_Z2 ≫ p₂) ⁻¹ᵁ P₂.goodBase : Scheme.{u}) :=
        IsOpenImmersion.lift ((j_Z2 ≫ p₂) ⁻¹ᵁ P₂.goodBase).ι ((j_Z2 ≫ p₂) ⁻¹ᵁ S_open).ι (by
          rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact hS_le_Bgood w.2)
      have hjZB_fac : j_ZB_lift ≫ ((j_Z2 ≫ p₂) ⁻¹ᵁ P₂.goodBase).ι = ((j_Z2 ≫ p₂) ⁻¹ᵁ S_open).ι :=
        IsOpenImmersion.lift_fac ..
      have hpb_ZB : IsPullback j_ZB_lift ((j_Z2 ≫ p₂) ∣_ S_open) ((j_Z2 ≫ p₂) ∣_ P₂.goodBase)
          (S_to_Bconn ≫ B_conn₂.ι) := by
        have houter : IsPullback ((j_Z2 ≫ p₂) ∣_ S_open)
            (j_ZB_lift ≫ ((j_Z2 ≫ p₂) ⁻¹ᵁ P₂.goodBase).ι)
            ((S_to_Bconn ≫ B_conn₂.ι) ≫ P₂.goodBase.ι) (j_Z2 ≫ p₂) := by
          rw [hjZB_fac, Category.assoc, hS_to_Bconn_fac]
          exact isPullback_morphismRestrict (j_Z2 ≫ p₂) S_open
        exact (houter.of_bot (by
          rw [← cancel_mono P₂.goodBase.ι, Category.assoc, Category.assoc, Category.assoc,
            morphismRestrict_ι, ← Category.assoc j_ZB_lift, hjZB_fac, hS_to_Bconn_fac]
          exact morphismRestrict_ι (j_Z2 ≫ p₂) S_open)
          (isPullback_morphismRestrict (j_Z2 ≫ p₂) P₂.goodBase)).flip
      exact MorphismProperty.of_isPullback hpb_ZB P₂.hZ0_etale
    have hdisj_D : Disjoint (Set.range i_Dinf) (Set.range i_DZ) :=
      Set.disjoint_left.mpr fun z ⟨d1, hd1⟩ ⟨d2, hd2⟩ ↦ by
        have h1 : (p₂ ⁻¹ᵁ S_open).ι z ∈ Set.range i_E2 :=
          ⟨d1.1, by rw [← hd1, ← Scheme.Hom.comp_apply, hi_Dinf_fac]; rfl⟩
        have h2 : (p₂ ⁻¹ᵁ S_open).ι z ∈ Set.range j_Z2 :=
          ⟨d2.1, by rw [← hd2, ← Scheme.Hom.comp_apply, hi_DZ_fac]; rfl⟩
        rw [P₂.hE_range] at h1; exact h1 (P₂.hZ0_sub_U h2)
    have : IsProper pibar := inferInstance
    have hD_bd := coprod_desc_closed_finite_etale pibar i_Dinf i_DZ hdisj_D
    let D : Scheme.{u} := D_inf ⨿ D_Z; let i_D : D ⟶ XbarS := coprod.desc i_Dinf i_DZ
    have hiD_cl : IsClosedImmersion i_D := hD_bd.1
    let U_S : XbarS.Opens :=
      ⟨(Set.range i_D)ᶜ, hiD_cl.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    -- Identify `U_S` with an affine open `U' ⊆ U` containing `x`.
    have hUS_in_U𝒞2 : ∀ u : U_S, (p₂ ⁻¹ᵁ S_open).ι u.1 ∈ U_𝒞₂ := fun u ↦ by
      by_contra hnot; obtain ⟨e, he⟩ : (p₂ ⁻¹ᵁ S_open).ι u.1 ∈ Set.range i_E2 :=
        P₂.hE_range.symm ▸ hnot
      refine u.2 (hD_bd.2.2.2.2 ▸ Or.inl ⟨⟨e, by change p₂ (i_E2 e) ∈ S_open; rw [he]; exact u.1.2⟩,
        (p₂ ⁻¹ᵁ S_open).ι.isOpenEmbedding.injective ?_⟩)
      change (i_Dinf ≫ (p₂ ⁻¹ᵁ S_open).ι) _ = u.1.1; rw [hi_Dinf_fac]; exact he
    let toU𝒞2 : (U_S : Scheme.{u}) ⟶ (U_𝒞₂ : Scheme.{u}) :=
      IsOpenImmersion.lift U_𝒞₂.ι (U_S.ι ≫ (p₂ ⁻¹ᵁ S_open).ι) (by
        rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact hUS_in_U𝒞2 u)
    have htoU𝒞2_fac : toU𝒞2 ≫ U_𝒞₂.ι = U_S.ι ≫ (p₂ ⁻¹ᵁ S_open).ι := IsOpenImmersion.lift_fac ..
    let g_X : (U_S : Scheme.{u}) ⟶ X := U_S.ι ≫ (p₂ ⁻¹ᵁ S_open).ι ≫ f₂
    have hgX_open : IsOpenImmersion g_X := by
      have hfac : g_X = toU𝒞2 ≫ (U_𝒞₂.ι ≫ f₂) := by
        dsimp only [g_X]; rw [← Category.assoc U_S.ι, ← htoU𝒞2_fac, Category.assoc]
      have : IsOpenImmersion (toU𝒞2 ≫ U_𝒞₂.ι) := by rw [htoU𝒞2_fac]; infer_instance
      have : IsOpenImmersion toU𝒞2 := IsOpenImmersion.of_comp toU𝒞2 U_𝒞₂.ι
      have := P₂.hU_openImm; rw [hfac]; infer_instance
    have hgX_sub_j : Set.range g_X ⊆ Set.range j := by
      rintro _ ⟨u, rfl⟩; by_contra hnot
      obtain ⟨z, hz⟩ : g_X u ∈ Set.range i_Z :=
        (hcompl.codisjoint.eq_top ▸ Set.mem_univ _ : g_X u ∈ Set.range j ∪ Set.range i_Z)
          |>.resolve_left hnot
      obtain ⟨w, -, hw2⟩ := Scheme.Pullback.exists_preimage_pullback z ((p₂ ⁻¹ᵁ S_open).ι u.1) hz
      refine u.2 (hD_bd.2.2.2.2 ▸ Or.inr
        ⟨⟨w, by change p₂ (j_Z2 w) ∈ S_open; rw [hw2]; exact u.1.2⟩,
          (p₂ ⁻¹ᵁ S_open).ι.isOpenEmbedding.injective ?_⟩)
      change (i_DZ ≫ (p₂ ⁻¹ᵁ S_open).ι) _ = u.1.1; rw [hi_DZ_fac]; exact hw2
    let g_U₀ : (U_S : Scheme.{u}) ⟶ (U₀ : Scheme.{u}) := IsOpenImmersion.lift j g_X hgX_sub_j
    have hgU₀_fac : g_U₀ ≫ j = g_X := IsOpenImmersion.lift_fac ..
    have : IsOpenImmersion (g_U₀ ≫ j) := by rw [hgU₀_fac]; exact hgX_open
    have : IsOpenImmersion g_U₀ := IsOpenImmersion.of_comp g_U₀ j
    let g_U : (U_S : Scheme.{u}) ⟶ U := g_U₀ ≫ U₀.ι; let U' : U.Opens := g_U.opensRange
    have hnotD (z : (pullback P₂.ψ pMap : Scheme.{u})) (hzS : p₂ z ∈ S_open) (hzU : z ∈ U_𝒞₂)
        (hz_notZ : f₂ z ∉ Set.range i_Z) : (⟨z, hzS⟩ : XbarS) ∉ Set.range i_D := by
      rw [hD_bd.2.2.2.2]; rintro (⟨d1, hd1⟩ | ⟨d2, hd2⟩)
      · have hval : (p₂ ⁻¹ᵁ S_open).ι (i_Dinf d1) = z := congrArg Subtype.val hd1
        have h1 : z ∈ Set.range i_E2 :=
          ⟨d1.1, by rw [← hval, ← Scheme.Hom.comp_apply, hi_Dinf_fac]; rfl⟩
        rw [P₂.hE_range] at h1; exact h1 hzU
      · have hval : (p₂ ⁻¹ᵁ S_open).ι (i_DZ d2) = z := congrArg Subtype.val hd2
        have h2 : z ∈ Set.range j_Z2 :=
          ⟨d2.1, by rw [← hval, ← Scheme.Hom.comp_apply, hi_DZ_fac]; rfl⟩
        obtain ⟨w, hw⟩ := h2
        exact hz_notZ ⟨f_Z2 w, by
          rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hw]⟩
    have hU'_aff : IsAffine (U' : Scheme.{u}) := by
      let W_𝒞 : (U_𝒞₂ : Scheme.{u}).Opens := (U_𝒞₂.ι ≫ p₂) ⁻¹ᵁ S_open
      have hW𝒞_aff : IsAffineOpen W_𝒞 := by
        have : IsAffine (U_𝒞₂ : Scheme.{u}) := P₂.hU_aff
        rw [show W_𝒞 = (U_𝒞₂ : Scheme.{u}).basicOpen ((U_𝒞₂.ι ≫ p₂).appTop.hom h_S) from
          Scheme.preimage_basicOpen (U_𝒞₂.ι ≫ p₂) h_S]
        exact (isAffineOpen_top (U_𝒞₂ : Scheme.{u})).basicOpen _
      have : IsOpenImmersion (U_𝒞₂.ι ≫ f₂) := P₂.hU_openImm
      let W_X : X.Opens := (U_𝒞₂.ι ≫ f₂) ''ᵁ W_𝒞
      have hWX_aff : IsAffineOpen W_X := hW𝒞_aff.image_of_isOpenImmersion (U_𝒞₂.ι ≫ f₂)
      have hj_aff : IsAffineOpen j.opensRange := by
        rw [show j.opensRange = j ''ᵁ ⊤ by ext; simp]
        exact (isAffineOpen_top (U₀ : Scheme.{u})).image_of_isOpenImmersion j
      have hgX_eq : g_X.opensRange = W_X ⊓ j.opensRange := by
        ext y; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸
          ⟨⟨⟨(p₂ ⁻¹ᵁ S_open).ι u.1, hUS_in_U𝒞2 u⟩, u.1.2, rfl⟩, hgX_sub_j ⟨u, rfl⟩⟩,
          fun ⟨⟨⟨z, hzU⟩, hzS, hz⟩, hyj⟩ ↦ hz ▸
            ⟨⟨⟨z, hzS⟩, hnotD z hzS hzU (Set.disjoint_left.mp hcompl.disjoint (hz ▸ hyj))⟩, rfl⟩⟩
      have hUS_aff : IsAffine (U_S : Scheme.{u}) := by
        have : IsAffine (g_X.opensRange : Scheme.{u}) :=
          hgX_eq ▸ isAffineOpen_inf (K := Ω) hWX_aff hj_aff
        exact isAffine_of_isAffineHom g_X.isoOpensRange.hom
      exact isAffine_of_isAffineHom g_U.isoOpensRange.inv
    let f_US : ArtinElementaryFibration (U_S : Scheme.{u}) S :=
      { compactification := XbarS, openImm := U_S.ι, compactHom := pibar,
        boundary := D, boundaryImm := i_D,
        isOpenImmersion_openImm := inferInstance, isProjective_compactHom := hpibar_proj,
        smoothOfRelativeDimension_compactHom := hpibar_sm1,
        geometricallyIrreducible_compactHom := hpibar_gi,
        isClosedImmersion_boundaryImm := hiD_cl,
        isCompl_range := by rw [Scheme.Opens.range_ι]; exact isCompl_compl.symm,
        isFinite_boundaryHom := hD_bd.2.1, etale_boundaryHom := hD_bd.2.2.1,
        surjective_boundaryHom := hD_bd.2.2.2.1,
        isAffineHom_hom := by
          have : IsAffine (U_S : Scheme.{u}) := isAffine_of_isAffineHom g_U.isoOpensRange.hom
          exact inferInstance }
    let f_U' : ArtinElementaryFibration (U' : Scheme.{u}) S :=
      f_US.precompIso g_U.isoOpensRange.symm
    have hx_in_U' : x ∈ U' := by
      let z₀ := P₂.centralFiberImm (x₀_b pt)
      have hz₀_S : p₂ z₀ ∈ S_open := by
        change (P₂.centralFiberImm ≫ p₂) (x₀_b pt) ∈ S_open
        rw [P₂.hpb_jc.w, Scheme.Hom.comp_apply,
          Subsingleton.elim ((S_b.curve ↘ Spec (.of Ω)) (x₀_b pt)) pt]; exact hpta0_S
      have hz₀_f : f₂ z₀ = x₀_X pt := by
        change (P₂.centralFiberImm ≫ f₂) (x₀_b pt) = x₀_X pt; rw [P₂.hjc_f, hx₀b_jCb_pt]
      have hz₀_U𝒞2 : z₀ ∈ U_𝒞₂ := by
        change f₂ z₀ ∈ P₂.ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω d) (MvPolynomial.X (Fin.last d))
        rw [P₂.hψ_pre (Fin.last d), hz₀_f]
        have hlast_eq : pencilQuadricTuple P₂.L Q' Q_last2 (Fin.last d) = Q_last2 := by
          rw [show (Fin.last d : Fin (d + 1)) = (⟨d - 1, by omega⟩ : Fin d).succ by
            ext; simp; omega, pencilQuadricTuple_succ, snocQuadricTuple_last _ _ _ (by simp)]
        change pencilQuadricTuple P₂.L Q' Q_last2 (Fin.last d) ∉ (i_X (x₀_X pt)).asHomogeneousIdeal
        rw [hlast_eq, ← hx₀b_jCb_pt]; exact hQ2_av (x₀_b pt) (Finset.mem_insert_self _ _)
      have hz₀_notD : (⟨z₀, hz₀_S⟩ : XbarS) ∉ Set.range i_D :=
        hnotD z₀ hz₀_S hz₀_U𝒞2 (hz₀_f.symm ▸ hx₀_notZ)
      refine ⟨⟨⟨z₀, hz₀_S⟩, hz₀_notD⟩, ?_⟩
      change U₀.ι (g_U₀ ⟨⟨z₀, hz₀_S⟩, hz₀_notD⟩) = x
      have hj_eq : j (g_U₀ ⟨⟨z₀, hz₀_S⟩, hz₀_notD⟩) = j ⟨x, hx_U₀⟩ := by
        change (g_U₀ ≫ j) _ = _; rw [hgU₀_fac]; exact hz₀_f.trans hx₀X_eq
      exact congrArg Subtype.val (j.isOpenEmbedding.injective hj_eq)
    have hcomp_over : f_U'.hom ≫ (S ↘ Spec (.of Ω)) = U'.ι ≫ (U ↘ Spec (.of Ω)) := by
      rw [← cancel_epi g_U.isoOpensRange.hom]
      change (g_U.isoOpensRange.hom ≫ g_U.isoOpensRange.inv ≫ U_S.ι ≫ pibar) ≫ S_open.ι ≫ baseToK =
        (g_U.isoOpensRange.hom ≫ U'.ι) ≫ (U ↘ Spec (.of Ω))
      rw [Iso.hom_inv_id_assoc, Scheme.Hom.isoOpensRange_hom_ι, Category.assoc, Category.assoc,
        ← Category.assoc pibar, morphismRestrict_ι, Category.assoc,
        show p₂ ≫ baseToK = f₂ ≫ (X ↘ Spec (.of Ω)) by
          dsimp only [p₂, pP1]
          rw [Category.assoc, ← pencilMap_over Ω d hd, ← Category.assoc, ← pullback.condition,
            Category.assoc, P₂.hψ_over.comp_over],
        ← Category.assoc (p₂ ⁻¹ᵁ S_open).ι, ← Category.assoc U_S.ι]
      rw [show U₀.ι ≫ (U ↘ Spec (.of Ω)) = (U₀ : Scheme.{u}) ↘ Spec (.of Ω) from rfl,
        ← hj_over.comp_over, ← Category.assoc g_U₀, hgU₀_fac]
    exact ⟨U', S, inferInstance, hU'_aff, hS_aff, hS_sm, f_U', hx_in_U', hcomp_over⟩

end ExistenceTheorem

end PaperLib.AlgebraicGeometry.Cohomology.Etale
