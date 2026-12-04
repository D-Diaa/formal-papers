/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Scheme
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.LinearlyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Unipotent

import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Linear Representations, Unipotent Embeddings, and Reductivity Dichotomy for Affine Group Schemes

This module develops the intrinsic representation-theoretic, unipotent, and linear-reductivity
interfaces on `TauCeti.AffineGroupSchemeCat` and `TauCeti.FiniteTypeAffineGroupSchemeCat` across
the affine group-scheme anti-equivalence:

1. **Intrinsic point-representation and comodule categories and `GL_n` basis correspondence**:
   defines `TauCeti.AffineGroupSchemeCat.PointRepresentationCat`,
   `TauCeti.AffineGroupSchemeCat.ComoduleCat`,
   `TauCeti.AffineGroupSchemeCat.FGPointRepresentationCat`, and
   `TauCeti.AffineGroupSchemeCat.FGComoduleCat` directly on an affine group scheme `G`, establishes
   `TauCeti.AffineGroupSchemeCat.pointRepresentationEquivComodule` and
   `TauCeti.AffineGroupSchemeCat.fgPointRepresentationEquivFGComodule`, builds the basis
   correspondence `TauCeti.AffineGroupSchemeCat.comoduleEquivGeneralLinearHom` with its
   closed-immersion faithfulness criterion
   `TauCeti.AffineGroupSchemeCat.isFaithful_comoduleEquivGeneralLinearHom_symm_iff`, and records
   `TauCeti.FiniteTypeAffineGroupSchemeCat.exists_isClosedImmersion_generalLinear`.
2. **Upper-unitriangular embedding characterization, closed-subgroup closure, and
   characteristic-zero connectedness of smooth unipotent affine group schemes**:
   proves the upper-unitriangular embedding criterion over algebraically closed fields, closure of
   geometric unipotence and smooth unipotence along closed immersions over arbitrary fields, and
   geometric connectedness
   `TauCeti.geometricallyConnected_of_smoothUnipotentAffineGroupSchemeProperty` (with its
   `TauCeti.SmoothUnipotentAffineGroupSchemeCat` instance) in characteristic zero.
3. **Linear reductivity versus smooth unipotence dichotomy over arbitrary fields and `[Nontrivial]`
   witnesses**:
   descends triviality of the augmentation ideal from the algebraic closure along faithful flatness
   to show over any field `k` that a finite-type affine group scheme satisfying both
   `TauCeti.linearlyReductiveAffineGroupSchemeProperty` and
   `TauCeti.smoothUnipotentAffineGroupSchemeProperty` has coordinate counit a `BialgEquiv` onto `k`,
   is a zero object in `Grp (Over (Spec k))` isomorphic to `Grp.trivial`, and has subsingleton
   `A`-points for every commutative `k`-algebra `A`; exhibits `𝔾_{a, ℚ}` and `𝔾_{m, ℚ}` as
   `[Nontrivial]` separating witnesses in `TauCeti.FiniteTypeAffineGroupSchemeCat`.

## Main declarations

* `TauCeti.AffineGroupSchemeCat.PointRepresentationCat`,
  `TauCeti.AffineGroupSchemeCat.ComoduleCat`,
  `TauCeti.AffineGroupSchemeCat.FGPointRepresentationCat`,
  `TauCeti.AffineGroupSchemeCat.FGComoduleCat`
* `TauCeti.AffineGroupSchemeCat.pointRepresentationEquivComodule`,
  `TauCeti.AffineGroupSchemeCat.fgPointRepresentationEquivFGComodule`
* `TauCeti.AffineGroupSchemeCat.comoduleEquivGeneralLinearHom`,
  `TauCeti.AffineGroupSchemeCat.comoduleEquivGeneralLinearHom_apply`,
  `TauCeti.AffineGroupSchemeCat.comoduleEquivGeneralLinearHom_symm_apply`,
  `TauCeti.AffineGroupSchemeCat.isFaithful_comoduleEquivGeneralLinearHom_symm_iff`
* `TauCeti.FiniteTypeAffineGroupSchemeCat.exists_isClosedImmersion_generalLinear`
* `TauCeti.geometricallyUnipotent_coordinate_of_isClosedImmersion`,
  `TauCeti.smoothUnipotentAffineGroupSchemeProperty_of_isClosedImmersion`,
  `TauCeti.smoothUnipotentAffineGroupSchemeProperty_iff_exists_upperUnitriangular`,
  `TauCeti.geometricallyConnected_of_smoothUnipotentAffineGroupSchemeProperty`,
  `TauCeti.instGeometricallyConnectedSmoothUnipotentAffineGroupSchemeCat`
* `TauCeti.counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent`,
  `TauCeti.isZero_of_linearlyReductive_of_smoothUnipotent`,
  `TauCeti.isoTrivialOfLinearlyReductiveOfSmoothUnipotent`,
  `TauCeti.subsingleton_points_of_linearlyReductive_of_smoothUnipotent`
* `TauCeti.additiveFiniteTypeGroupScheme`,
  `TauCeti.multiplicativeFiniteTypeGroupScheme`
-/

public section

open CategoryTheory AlgebraicGeometry Opposite WithConv MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

universe u w

namespace TauCeti.AffineGroupSchemeCat

section Representations

/-- The category of natural point representations of an affine group scheme `G` over `Spec R`,
modeled on its intrinsic coordinate Hopf algebra. -/
abbrev PointRepresentationCat (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Type (max (u + 1) (w + 1)) :=
  TauCeti.PointRepresentationCat.{u, u, w} R
    (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)

/-- The category of right comodules over the intrinsic coordinate Hopf algebra of an affine group
scheme `G` over `Spec R`. -/
abbrev ComoduleCat (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Type (max u (w + 1)) :=
  TauCeti.ComoduleCat.{u, u, w} R
    (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)

/-- The category of finitely generated natural point representations of an affine group scheme `G`
over `Spec R`. -/
abbrev FGPointRepresentationCat (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Type (max (u + 1) (w + 1)) :=
  TauCeti.FGPointRepresentationCat.{u, u, w} R
    (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)

/-- The category of finitely generated right comodules over the intrinsic coordinate Hopf algebra of
an affine group scheme `G` over `Spec R`. -/
abbrev FGComoduleCat (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Type (max u (w + 1)) :=
  TauCeti.FGComoduleCat.{u, u, w} R
    (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)

/-- Natural point representations of an affine group scheme `G` over `Spec R` form a category
equivalent to right comodules over the coordinate Hopf algebra of `G`. -/
noncomputable def pointRepresentationEquivComodule (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    PointRepresentationCat.{u, w} R G ≌ ComoduleCat.{u, w} R G :=
  TauCeti.pointRepresentationCategoryEquivalence.{u, u, w} R
    (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)

/-- `pointRepresentationEquivComodule` is the underlying coordinate-Hopf-algebra equivalence. -/
theorem pointRepresentationEquivComodule_def (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    pointRepresentationEquivComodule.{u, w} R G =
      TauCeti.pointRepresentationCategoryEquivalence.{u, u, w} R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) := by
  rw [pointRepresentationEquivComodule]

@[simp, grind =]
theorem pointRepresentationEquivComodule_functor (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    (pointRepresentationEquivComodule.{u, w} R G).functor =
      TauCeti.PointRepresentationCat.toComodule.{u, u, w} R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) := by
  rw [pointRepresentationEquivComodule_def, TauCeti.pointRepresentationCategoryEquivalence_functor]

/-- Finitely generated natural point representations of an affine group scheme `G` over `Spec R`
form a category equivalent to finitely generated right comodules over its coordinate Hopf
algebra. -/
noncomputable def fgPointRepresentationEquivFGComodule (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    FGPointRepresentationCat.{u, w} R G ≌ FGComoduleCat.{u, w} R G :=
  TauCeti.fgPointRepresentationCategoryEquivalence.{u, u, w} R
    (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)

/-- `fgPointRepresentationEquivFGComodule` is the finite-generation restriction of the underlying
coordinate-Hopf-algebra equivalence. -/
theorem fgPointRepresentationEquivFGComodule_def (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    fgPointRepresentationEquivFGComodule.{u, w} R G =
      TauCeti.fgPointRepresentationCategoryEquivalence.{u, u, w} R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) := by
  rw [fgPointRepresentationEquivFGComodule]

@[simp, grind =]
theorem fgPointRepresentationEquivFGComodule_functor (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    (fgPointRepresentationEquivFGComodule.{u, w} R G).functor =
      TauCeti.FGPointRepresentationCat.toComodule.{u, u, w} R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) := by
  rw [fgPointRepresentationEquivFGComodule_def]

end Representations

section GeneralLinearBasis

variable {R M : Type u} {n : ℕ} [CommRing R] [AddCommMonoid M] [Module R M]

/-- Given a finite `R`-basis `b` of `M`, right comodule structures on `M` over the coordinate Hopf
algebra of an affine group scheme `G` correspond bijectively to group-scheme homomorphisms
`G.obj ⟶ GL_n` via `(hopfSpecCoordinateHopfAlgebraIso R G).inv`. -/
noncomputable def comoduleEquivGeneralLinearHom
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (b : Module.Basis (Fin n) R M) :
    Comodule R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) M ≃
      (G.obj ⟶ GeneralLinear.groupScheme R n) :=
  (b.comoduleEquivGroupSchemeHom
      (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj
        G).unop)).trans
    (Iso.homCongr (hopfSpecCoordinateHopfAlgebraIso R G) (Iso.refl _))

/-- `comoduleEquivGeneralLinearHom` composes `b.comoduleEquivGroupSchemeHom` with precomposition by
`(hopfSpecCoordinateHopfAlgebraIso R G).inv`. -/
theorem comoduleEquivGeneralLinearHom_def
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (b : Module.Basis (Fin n) R M) :
    comoduleEquivGeneralLinearHom G b =
      (b.comoduleEquivGroupSchemeHom
          (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj
            G).unop)).trans
        (Iso.homCongr (hopfSpecCoordinateHopfAlgebraIso R G) (Iso.refl _)) := by
  rw [comoduleEquivGeneralLinearHom]

@[simp, grind =]
theorem comoduleEquivGeneralLinearHom_apply
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (b : Module.Basis (Fin n) R M)
    (rho : Comodule R
      (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) M) :
    comoduleEquivGeneralLinearHom G b rho =
      (hopfSpecCoordinateHopfAlgebraIso R G).inv ≫
        b.comoduleEquivGroupSchemeHom
          (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj
            G).unop) rho := by
  simp only [comoduleEquivGeneralLinearHom, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id]

@[simp, grind =]
theorem comoduleEquivGeneralLinearHom_symm_apply
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (b : Module.Basis (Fin n) R M)
    (f : G.obj ⟶ GeneralLinear.groupScheme R n) :
    (comoduleEquivGeneralLinearHom G b).symm f =
      (b.comoduleEquivGroupSchemeHom
          (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj
            G).unop)).symm
        ((hopfSpecCoordinateHopfAlgebraIso R G).hom ≫ f) := by
  simp only [comoduleEquivGeneralLinearHom, Equiv.symm_trans_apply, Iso.homCongr_symm,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_symm, Iso.refl_hom, Category.comp_id]

/-- A group-scheme homomorphism `f : G.obj ⟶ GL_n` induces a faithful comodule structure on `M`
via `(comoduleEquivGeneralLinearHom G b).symm` if and only if the underlying scheme morphism of `f`
is a closed immersion. -/
theorem isFaithful_comoduleEquivGeneralLinearHom_symm_iff
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (b : Module.Basis (Fin n) R M)
    (f : G.obj ⟶ GeneralLinear.groupScheme R n) :
    @Comodule.IsFaithful R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop)
        M _ _ _ _ _ ((comoduleEquivGeneralLinearHom G b).symm f) ↔
      IsClosedImmersion f.hom.hom.left := by
  rw [comoduleEquivGeneralLinearHom_symm_apply]
  refine (b.isFaithful_comoduleEquivGroupSchemeHom_symm_iff
    ((hopfSpecCoordinateHopfAlgebraIso R G).hom ≫ f)).trans ?_
  have : IsIso (hopfSpecCoordinateHopfAlgebraIso R G).hom.hom.hom.left :=
    inferInstanceAs
      (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso (hopfSpecCoordinateHopfAlgebraIso R G)).hom))
  simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
  exact MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) _ _

end GeneralLinearBasis

end TauCeti.AffineGroupSchemeCat

namespace TauCeti

section FiniteTypeEmbedding

/-- Every bundled finite-type affine group scheme over a field embeds via a closed immersion of
group schemes into some general linear group `GL_n`. -/
theorem FiniteTypeAffineGroupSchemeCat.exists_isClosedImmersion_generalLinear
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    ∃ (n : ℕ) (f : G.obj.obj ⟶ GeneralLinear.groupScheme k n),
      IsClosedImmersion f.hom.hom.left :=
  AffineGroupSchemeCat.exists_isClosedImmersion_generalLinear G.obj

end FiniteTypeEmbedding

section UnipotentGroupSchemes

private noncomputable def hopfSpecFiniteTypeCoordIso (R : Type u) [CommRing R]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of R)) :
    (hopfSpec (CommRingCat.of R)).obj
        (op ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat R).inverse.obj
          G).unop.obj) ≅ G.obj.obj :=
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat R
  ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorCompιIso R).app
      (E.inverse.obj G)).symm ≪≫
    ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
      (affineGroupSchemeProperty (CommRingCat.of R)).ι).mapIso (E.counitIso.app G)

/-- Geometric-point unipotence of the coordinate Hopf algebra of a finite-type affine group scheme
over any field `k` is inherited along a closed immersion `f : H.obj.obj ⟶ G.obj.obj`. -/
theorem geometricallyUnipotent_coordinate_of_isClosedImmersion
    {k : Type u} [Field k] {H G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (f : H.obj.obj ⟶ G.obj.obj) (hf : IsClosedImmersion f.hom.hom.left)
    (hG : geometricallyUnipotentPointsCommHopfAlgProperty k
      ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj
        G).unop.obj) :
    geometricallyUnipotentPointsCommHopfAlgProperty k
      ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj
        H).unop.obj := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let eH := hopfSpecFiniteTypeCoordIso k H
  let eG := hopfSpecFiniteTypeCoordIso k G
  let f1 : (hopfSpec (CommRingCat.of k)).obj (op (E.inverse.obj H).unop.obj) ⟶
      (hopfSpec (CommRingCat.of k)).obj (op (E.inverse.obj G).unop.obj) :=
    eH.hom ≫ f ≫ eG.inv
  have hf1 : IsClosedImmersion f1.hom.hom.left := by
    dsimp only [f1]
    have : IsIso eH.hom.hom.hom.left :=
      inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso eH).hom))
    have : IsIso eG.inv.hom.hom.left :=
      inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso eG.symm).hom))
    simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
    rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
      MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)]
    exact hf
  let φ : (E.inverse.obj G).unop.obj ⟶ (E.inverse.obj H).unop.obj :=
    ((hopfSpec.fullyFaithful (R := CommRingCat.of k)).preimage f1).unop
  have hmap : (hopfSpec (CommRingCat.of k)).map φ.op = f1 := by
    simpa only [φ, Quiver.Hom.op_unop] using
      (hopfSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage f1
  have hsurj : Function.Surjective φ.hom := by
    apply (CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff (S := CommRingCat.of k) φ).mp
    rwa [hmap]
  exact geometricallyUnipotentPointsCommHopfAlgProperty_of_surjective k φ hsurj hG

/-- Over any field `k`, a smooth finite-type affine group scheme `H` admitting a closed immersion of
group schemes `f : H.obj.obj ⟶ G.obj.obj` into a smooth unipotent affine group scheme `G` is itself
smooth unipotent. -/
theorem smoothUnipotentAffineGroupSchemeProperty_of_isClosedImmersion
    {k : Type u} [Field k] {H G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (f : H.obj.obj ⟶ G.obj.obj) (hf : IsClosedImmersion f.hom.hom.left)
    (hH_sm : Smooth H.obj.obj.X.hom)
    (hG : smoothUnipotentAffineGroupSchemeProperty k G) :
    smoothUnipotentAffineGroupSchemeProperty k H := by
  have hG_geom : geometricallyUnipotentPointsCommHopfAlgProperty k
      ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj
        G).unop.obj :=
    (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mpr
      ((smoothUnipotentAffineGroupSchemeProperty_iff k G).mp hG).2
  have hH_geom := geometricallyUnipotent_coordinate_of_isClosedImmersion f hf hG_geom
  rw [smoothUnipotentAffineGroupSchemeProperty_iff]
  exact ⟨(smooth_iff_algebraSmooth_coordinate k H).mp hH_sm,
    (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mp hH_geom⟩

open geometricallyUnipotentPointsCommHopfAlgProperty in
/-- Over an algebraically closed field `k`, a finite-type affine group scheme `G` satisfies
`smoothUnipotentAffineGroupSchemeProperty` if and only if its structural morphism is smooth and `G`
admits a closed immersion of group schemes into some upper-unitriangular group `U_n`. -/
theorem smoothUnipotentAffineGroupSchemeProperty_iff_exists_upperUnitriangular
    {k : Type u} [Field k] [IsAlgClosed k]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    smoothUnipotentAffineGroupSchemeProperty k G ↔
      Smooth G.obj.obj.X.hom ∧
        ∃ (n : ℕ) (f : G.obj.obj ⟶ UpperUnitriangular.groupScheme k (Fin n)),
          IsClosedImmersion f.hom.hom.left := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let A := (E.inverse.obj G).unop
  let eG := hopfSpecFiniteTypeCoordIso k G
  rw [smoothUnipotentAffineGroupSchemeProperty_iff, smooth_iff_algebraSmooth_coordinate]
  refine and_congr_right fun hsm ↦ ?_
  let _ : Algebra.Smooth k A := hsm
  let _ : IsReduced A := isReduced_of_smooth k A
  have hgeom : (∀ g : WithConv (A →ₐ[k] AlgebraicClosure k), HopfAlgebra.IsUnipotentPoint g) ↔
      geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A) :=
    (geometricallyUnipotentPointsCommHopfAlgProperty_iff k (CommHopfAlgCat.of k A)).symm
  rw [hgeom, iff_exists_isClosedImmersion_upperUnitriangularGroupScheme]
  constructor
  · rintro ⟨n, f, hf⟩
    refine ⟨n, eG.inv ≫ f, ?_⟩
    have : IsIso eG.inv.hom.hom.left :=
      inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso eG.symm).hom))
    simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
    rwa [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
  · rintro ⟨n, f, hf⟩
    refine ⟨n, eG.hom ≫ f, ?_⟩
    have : IsIso eG.hom.hom.hom.left :=
      inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso eG).hom))
    simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
    rwa [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]

/-- Over any field of characteristic zero, every smooth unipotent affine group scheme of finite type
has geometrically connected structural morphism. -/
theorem geometricallyConnected_of_smoothUnipotentAffineGroupSchemeProperty
    {k : Type u} [Field k] [CharZero k]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hG : smoothUnipotentAffineGroupSchemeProperty k G) :
    GeometricallyConnected G.obj.obj.X.hom := by
  have hcoord : smoothUnipotentCommHopfAlgProperty k
      ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj G).unop :=
    (smoothUnipotentCommHopfAlgProperty_iff k _).mpr
      ((smoothUnipotentAffineGroupSchemeProperty_iff k G).mp hG)
  exact (geometricallyConnected_iff_geometricallyConnected_coordinate k G).mpr
    hcoord.geometricallyConnected

/-- Over a characteristic-zero field, every bundled smooth unipotent affine group scheme is
geometrically connected. -/
instance instGeometricallyConnectedSmoothUnipotentAffineGroupSchemeCat
    {k : Type u} [Field k] [CharZero k] (G : SmoothUnipotentAffineGroupSchemeCat k) :
    GeometricallyConnected G.obj.obj.obj.X.hom :=
  geometricallyConnected_of_smoothUnipotentAffineGroupSchemeProperty G.obj G.property

end UnipotentGroupSchemes

section ReductiveUnipotentDichotomy

private theorem isZero_hopfSpec_base (R : Type u) [CommRing R] :
    Limits.IsZero ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R R))) := by
  let S := (hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R R))
  let T := Grp.trivial (Over (Spec (CommRingCat.of R)))
  let u : T ⟶ S := 0
  let v : S ⟶ T := 0
  have huv : u ≫ v = 𝟙 T := (Grp.isZero_trivial _).eq_of_src _ _
  have hvu : v ≫ u = 𝟙 S := by
    let hF := hopfSpec.fullyFaithful (R := CommRingCat.of R)
    have hpre : (hF.preimage (v ≫ u)).unop = (hF.preimage (𝟙 S)).unop := by
      apply CommHopfAlgCat.hom_ext
      apply BialgHom.coe_toAlgHom_injective
      ext
    exact CommHopfAlgCat.hom_ext_of_preimage_unop_eq (v ≫ u) (𝟙 S) hpre
  exact (Grp.isZero_trivial _).of_iso { hom := v, inv := u, hom_inv_id := hvu, inv_hom_id := huv }

private theorem augmentation_eq_bot_of_linearlyReductive_of_smoothUnipotent
    {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hlr : linearlyReductiveCommHopfAlgProperty k H.obj)
    (hu : smoothUnipotentCommHopfAlgProperty k H) :
    HopfIdeal.augmentation k H = ⊥ := by
  let K := AlgebraicClosure k
  let HK := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  have huK : smoothUnipotentCommHopfAlgProperty K HK := hu.baseChange H
  have hlrK : linearlyReductiveCommHopfAlgProperty K HK.obj := hlr.baseChange K
  obtain ⟨hsmK, hptsK⟩ := (smoothUnipotentCommHopfAlgProperty_iff K HK).mp huK
  have hgeomK : geometricallyUnipotentPointsCommHopfAlgProperty K HK.obj :=
    (geometricallyUnipotentPointsCommHopfAlgProperty_iff K HK.obj).mpr hptsK
  let eK : HK ≃ₐc[K] K :=
    geometricallyUnipotentPointsCommHopfAlgProperty.counitBialgEquivOfLinearlyReductive
      hgeomK hsmK hlrK
  refine HopfIdeal.ext fun x ↦ ?_
  rw [HopfIdeal.mem_augmentation, HopfIdeal.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  rw [map_zero]
  apply eK.injective
  rw [map_zero]
  change geometricallyUnipotentPointsCommHopfAlgProperty.counitBialgEquivOfLinearlyReductive
      hgeomK hsmK hlrK ((1 : K) ⊗ₜ[k] (x : H.obj)) = 0
  rw [geometricallyUnipotentPointsCommHopfAlgProperty.counitBialgEquivOfLinearlyReductive_apply]
  simp [hx]

/-- Over an arbitrary field `k` (without assuming `k` algebraically closed), if a finite-type
affine group scheme `G` is both linearly reductive and smooth unipotent, then the counit of its
coordinate Hopf algebra is a `k`-bialgebra equivalence onto `k`. -/
noncomputable def counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hlr : linearlyReductiveAffineGroupSchemeProperty k G.obj)
    (hu : smoothUnipotentAffineGroupSchemeProperty k G) :
    ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj G).unop ≃ₐc[k]
      k :=
  HopfIdeal.counitBialgEquivOfAugmentationEqBot
    (augmentation_eq_bot_of_linearlyReductive_of_smoothUnipotent _
      ((finiteType_objectProperty_iff_coordinate k _ _
        (linearlyReductiveAffineGroupSchemeProperty_inverseImage k) G).mp hlr)
      ((smoothUnipotentCommHopfAlgProperty_iff k _).mpr
        ((smoothUnipotentAffineGroupSchemeProperty_iff k G).mp hu)))

@[simp, grind =]
theorem counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent_apply
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hlr : linearlyReductiveAffineGroupSchemeProperty k G.obj)
    (hu : smoothUnipotentAffineGroupSchemeProperty k G)
    (x : ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj G).unop) :
    counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent G hlr hu x =
      Bialgebra.counitBialgHom k _ x := by
  rw [counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent]
  exact HopfIdeal.counitBialgEquivOfAugmentationEqBot_apply _ x

@[simp, grind =]
theorem counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent_symm_apply
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hlr : linearlyReductiveAffineGroupSchemeProperty k G.obj)
    (hu : smoothUnipotentAffineGroupSchemeProperty k G) (r : k) :
    (counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent G hlr hu).symm r =
      algebraMap k _ r := by
  rw [counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent]
  exact HopfIdeal.counitBialgEquivOfAugmentationEqBot_symm_apply _ r

/-- Over an arbitrary field `k`, a finite-type affine group scheme that is both linearly reductive
and smooth unipotent is a zero object in `Grp (Over (Spec k))`. -/
theorem isZero_of_linearlyReductive_of_smoothUnipotent
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hlr : linearlyReductiveAffineGroupSchemeProperty k G.obj)
    (hu : smoothUnipotentAffineGroupSchemeProperty k G) :
    Limits.IsZero G.obj.obj := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let eHopf : (E.inverse.obj G).unop.obj ≅ CommHopfAlgCat.of k k :=
    CommHopfAlgCat.isoMk (counitBialgEquivOfLinearlyReductiveOfSmoothUnipotent G hlr hu)
  let eSpec :
      (hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k k)) ≅
        (hopfSpec (CommRingCat.of k)).obj (op (E.inverse.obj G).unop.obj) :=
    (hopfSpec (CommRingCat.of k)).mapIso eHopf.op
  exact (isZero_hopfSpec_base k).of_iso (eSpec ≪≫ hopfSpecFiniteTypeCoordIso k G).symm

/-- Canonical group-scheme isomorphism `G.obj.obj ≅ Grp.trivial (Over (Spec k))` for any finite-type
affine group scheme over an arbitrary field `k` that is both linearly reductive and smooth
unipotent. -/
noncomputable def isoTrivialOfLinearlyReductiveOfSmoothUnipotent
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hlr : linearlyReductiveAffineGroupSchemeProperty k G.obj)
    (hu : smoothUnipotentAffineGroupSchemeProperty k G) :
    G.obj.obj ≅ Grp.trivial (Over (Spec (CommRingCat.of k))) :=
  (isZero_of_linearlyReductive_of_smoothUnipotent G hlr hu).iso (Grp.isZero_trivial _)

/-- Over an arbitrary field `k`, if a finite-type affine group scheme `G` is both linearly
reductive and smooth unipotent, then its `A`-valued scheme points form a subsingleton for every
commutative `k`-algebra `A`. -/
theorem subsingleton_points_of_linearlyReductive_of_smoothUnipotent
    {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hlr : linearlyReductiveAffineGroupSchemeProperty k G.obj)
    (hu : smoothUnipotentAffineGroupSchemeProperty k G)
    (A : Type u) [CommRing A] [Algebra k A] :
    Subsingleton ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶ G.obj.obj.X) := by
  let e : G.obj.obj.X ≅ (Grp.trivial (Over (Spec (CommRingCat.of k)))).X :=
    (Grp.forget (Over (Spec (CommRingCat.of k)))).mapIso
      (isoTrivialOfLinearlyReductiveOfSmoothUnipotent G hlr hu)
  have hT : Subsingleton
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
        (Grp.trivial (Over (Spec (CommRingCat.of k)))).X) :=
    ⟨fun p q ↦ CartesianMonoidalCategory.toUnit_unique p q⟩
  exact Equiv.subsingleton (Iso.homCongr (Iso.refl _) e)

end ReductiveUnipotentDichotomy

section NontrivialWitnesses

/-- The additive group scheme `𝔾_{a, R}` bundled in `FiniteTypeAffineGroupSchemeCat`. -/
noncomputable def additiveFiniteTypeGroupScheme (R : Type u) [CommRing R] :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of R) :=
  ⟨⟨AdditiveGroup.groupScheme R, (affineGroupSchemeProperty_iff _).2 inferInstance⟩,
    (finiteTypeAffineGroupSchemeProperty_iff _ _).2 inferInstance⟩

/-- `additiveFiniteTypeGroupScheme R` wraps `AdditiveGroup.groupScheme R`. -/
theorem additiveFiniteTypeGroupScheme_def (R : Type u) [CommRing R] :
    additiveFiniteTypeGroupScheme R =
      ⟨⟨AdditiveGroup.groupScheme R, (affineGroupSchemeProperty_iff _).2 inferInstance⟩,
        (finiteTypeAffineGroupSchemeProperty_iff _ _).2 inferInstance⟩ := by
  rw [additiveFiniteTypeGroupScheme]

@[simp, grind =]
theorem additiveFiniteTypeGroupScheme_obj_obj (R : Type u) [CommRing R] :
    (additiveFiniteTypeGroupScheme R).obj.obj = AdditiveGroup.groupScheme R := by
  rw [additiveFiniteTypeGroupScheme]

private noncomputable def additiveFiniteTypeGroupSchemeIso (R : Type u) [CommRing R] :
    (finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat R).functor.obj
        (op (FiniteTypeCommHopfAlgCat.of R (SymmetricAlgebra R R))) ≅
      additiveFiniteTypeGroupScheme R :=
  finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso R
      (op (FiniteTypeCommHopfAlgCat.of R (SymmetricAlgebra R R))) ≪≫
    (finiteTypeAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso ((AdditiveGroup.groupScheme_def R).symm.trans
          (additiveFiniteTypeGroupScheme_obj_obj R).symm)))

/-- Over any nontrivial commutative ring `R`, the `R`-points of `𝔾_{a, R}` are nontrivial. -/
instance instNontrivialPointsAdditiveFiniteTypeGroupScheme (R : Type u) [CommRing R]
    [Nontrivial R] :
    Nontrivial
      ((Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of R)) ⟶
        (additiveFiniteTypeGroupScheme R).obj.obj.X) := by
  rw [additiveFiniteTypeGroupScheme_obj_obj]
  exact (AdditiveGroup.schemePointsMulEquiv (R := R) R).toEquiv.nontrivial

/-- The `ℚ`-points of the bundled additive group scheme `𝔾_{a, ℚ}` are nontrivial. -/
theorem nontrivial_ratPoints_additiveFiniteTypeGroupScheme :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (additiveFiniteTypeGroupScheme ℚ).obj.obj.X) :=
  inferInstance

/-- Over any field `k`, the bundled additive group scheme `𝔾_{a, k}` is smooth unipotent. -/
theorem smoothUnipotent_additiveFiniteTypeGroupScheme (k : Type u) [Field k] :
    smoothUnipotentAffineGroupSchemeProperty k (additiveFiniteTypeGroupScheme k) := by
  have hcoord : (smoothUnipotentAffineGroupSchemeProperty k).inverseImage
      (finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).functor
        (op (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k))) := by
    rw [smoothUnipotentAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff]
    exact AdditiveGroup.smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra k
  exact (smoothUnipotentAffineGroupSchemeProperty k).prop_of_iso
    (additiveFiniteTypeGroupSchemeIso k) hcoord

/-- Over any field `k`, the bundled additive group scheme `𝔾_{a, k}` is not linearly reductive. -/
theorem not_linearlyReductive_additiveFiniteTypeGroupScheme (k : Type u) [Field k] :
    ¬ linearlyReductiveAffineGroupSchemeProperty k (additiveFiniteTypeGroupScheme k).obj := by
  intro hlr
  let S : AffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨(hopfSpec (CommRingCat.of k)).obj (op (AdditiveGroup.coordinateHopfAlgebra k)), by
      rw [affineGroupSchemeProperty_iff, hopfSpec_obj_X_left]
      infer_instance⟩
  let e : (additiveFiniteTypeGroupScheme k).obj ≅ S :=
    (affineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso
      (eqToIso ((additiveFiniteTypeGroupScheme_obj_obj k).trans (AdditiveGroup.groupScheme_def k)))
  have hS : linearlyReductiveAffineGroupSchemeProperty k S :=
    (linearlyReductiveAffineGroupSchemeProperty k).prop_of_iso e hlr
  exact AdditiveGroup.not_isLinearlyReductive k
    ((linearlyReductiveAffineGroupSchemeProperty_hopfSpec_iff k _).mp hS)

/-- In particular, `𝔾_{a, ℚ}` is smooth unipotent. -/
theorem smoothUnipotent_additiveFiniteTypeGroupScheme_rat :
    smoothUnipotentAffineGroupSchemeProperty ℚ (additiveFiniteTypeGroupScheme ℚ) :=
  smoothUnipotent_additiveFiniteTypeGroupScheme ℚ

/-- In particular, `𝔾_{a, ℚ}` is not linearly reductive. -/
theorem not_linearlyReductive_additiveFiniteTypeGroupScheme_rat :
    ¬ linearlyReductiveAffineGroupSchemeProperty ℚ (additiveFiniteTypeGroupScheme ℚ).obj :=
  not_linearlyReductive_additiveFiniteTypeGroupScheme ℚ

/-- The multiplicative group scheme `𝔾_{m, R}` (`DiagonalizableGroup.multiplicativeGroupScheme R`)
bundled in `FiniteTypeAffineGroupSchemeCat`. -/
noncomputable def multiplicativeFiniteTypeGroupScheme (R : Type u) [CommRing R] :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of R) :=
  DiagonalizableGroup.finiteTypeGroupScheme R DiagonalizableGroup.multiplicativeCharacterGroup

/-- `multiplicativeFiniteTypeGroupScheme R` is `DiagonalizableGroup.finiteTypeGroupScheme` at the
lifted character group `ℤ`. -/
theorem multiplicativeFiniteTypeGroupScheme_def (R : Type u) [CommRing R] :
    multiplicativeFiniteTypeGroupScheme R =
      DiagonalizableGroup.finiteTypeGroupScheme R
        DiagonalizableGroup.multiplicativeCharacterGroup := by
  rw [multiplicativeFiniteTypeGroupScheme]

@[simp, grind =]
theorem multiplicativeFiniteTypeGroupScheme_obj_obj (R : Type u) [CommRing R] :
    (multiplicativeFiniteTypeGroupScheme R).obj.obj =
      DiagonalizableGroup.multiplicativeGroupScheme R := by
  rw [multiplicativeFiniteTypeGroupScheme_def, DiagonalizableGroup.finiteTypeGroupScheme_obj_obj]

/-- The `ℚ`-points of the bundled multiplicative group scheme `𝔾_{m, ℚ}` are nontrivial. -/
instance instNontrivialRatPointsMultiplicativeFiniteTypeGroupScheme :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (multiplicativeFiniteTypeGroupScheme ℚ).obj.obj.X) := by
  rw [multiplicativeFiniteTypeGroupScheme_obj_obj]
  have _ : Nontrivial ℚˣ := ⟨⟨1, -1, by decide⟩⟩
  exact (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
    (R := ℚ) (A := ℚ)).toEquiv.nontrivial

/-- Explicit theorem form of `[Nontrivial]` on the `ℚ`-points of `𝔾_{m, ℚ}`. -/
theorem nontrivial_ratPoints_multiplicativeFiniteTypeGroupScheme :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (multiplicativeFiniteTypeGroupScheme ℚ).obj.obj.X) :=
  inferInstance

/-- Over any field `k`, the bundled multiplicative group scheme `𝔾_{m, k}` is linearly
reductive. -/
theorem linearlyReductive_multiplicativeFiniteTypeGroupScheme (k : Type u) [Field k] :
    linearlyReductiveAffineGroupSchemeProperty k
      (multiplicativeFiniteTypeGroupScheme k).obj := by
  let D : AffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨DiagonalizableGroup.groupScheme k DiagonalizableGroup.multiplicativeCharacterGroup,
      (affineGroupSchemeProperty_iff _).2 inferInstance⟩
  let e : D ≅ (multiplicativeFiniteTypeGroupScheme k).obj :=
    (affineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso
      (eqToIso (multiplicativeFiniteTypeGroupScheme_obj_obj k).symm)
  exact (linearlyReductiveAffineGroupSchemeProperty k).prop_of_iso e
    (DiagonalizableGroup.linearlyReductiveAffineGroupSchemeProperty_groupScheme k
      DiagonalizableGroup.multiplicativeCharacterGroup)

/-- In particular, `𝔾_{m, ℚ}` is linearly reductive. -/
theorem linearlyReductive_multiplicativeFiniteTypeGroupScheme_rat :
    linearlyReductiveAffineGroupSchemeProperty ℚ
      (multiplicativeFiniteTypeGroupScheme ℚ).obj :=
  linearlyReductive_multiplicativeFiniteTypeGroupScheme ℚ

/-- The bundled multiplicative group scheme `𝔾_{m, ℚ}` is not smooth unipotent. -/
theorem not_smoothUnipotent_multiplicativeFiniteTypeGroupScheme_rat :
    ¬ smoothUnipotentAffineGroupSchemeProperty ℚ (multiplicativeFiniteTypeGroupScheme ℚ) := by
  intro hu
  have _ : Subsingleton
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (multiplicativeFiniteTypeGroupScheme ℚ).obj.obj.X) :=
    subsingleton_points_of_linearlyReductive_of_smoothUnipotent
      (multiplicativeFiniteTypeGroupScheme ℚ)
      (linearlyReductive_multiplicativeFiniteTypeGroupScheme ℚ) hu ℚ
  exact false_of_nontrivial_of_subsingleton
    ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (multiplicativeFiniteTypeGroupScheme ℚ).obj.obj.X)

end NontrivialWitnesses

end TauCeti
