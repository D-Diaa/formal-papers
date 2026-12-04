/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.MultiplicativeType
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Semisimple.Basic

import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
import TauCeti.Algebra.AlgebraicGroup.Semisimple.CommutativeImage
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Scheme
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# Character and Cocharacter Pairings and Semisimple Character Vanishing for Affine Group Schemes

1. **Intrinsic characters, group-like classification, and cocharacters**: `Character R G` bundles
   morphisms `G ⟶ multiplicativeGroupObj R` with a commutative group law agreeing pointwise on
   `Spec A`-points (`Character.evalPoints_mul`), contravariant functoriality `characterMap`, and
   `characterMulEquivGroupLike : Character R G ≃* GroupLike R O(G)` via `fundamentalGroupLike R`.
   Over connected `Spec R`, `characterMultiplicativeGroupMulEquiv` identifies
   `Character R (multiplicativeGroupObj R)` with `Multiplicative ℤ` via `powEndGroupSchemeMap`, and
   `Cocharacter R G` forms an abelian group when `[IsCommMonObj G.obj.X]`.
2. **Geometric character--cocharacter duality**: over any field `k`,
   `MultiplicativeTypeAffineGroupSchemeCat` carries finitely generated geometric character and
   cocharacter lattices, `cocharacterLatticeLinearEquivDual`, contragredient absolute-Galois
   action, and bilinear Galois-invariant `characterCocharacterPairing` (witnessed on `𝔾_{m, ℚ}`).
3. **Semisimple character vanishing in characteristic zero**: every morphism from a semisimple
   affine group scheme to a commutative affine group scheme is trivial (`f.hom = 1`), forcing
   `Subsingleton (Character k G.obj.obj)` and `χ = 1` (witnessed non-vacuously on `SL_{2, ℚ}`).

## Main declarations

* `TauCeti.AffineGroupSchemeCat`: `multiplicativeGroupObj`, `Character`, `Character.evalPoints`,
  `characterMulEquivGroupLike`, `characterMap`, `fundamentalGroupLike`,
  `characterMultiplicativeGroupMulEquiv`, `Cocharacter`, `instCommGroupCocharacter`,
  `cocharacterCompCharacter`
* `TauCeti.MultiplicativeTypeAffineGroupSchemeCat`: `coordinateHopfAlg`, `geometricCharacterGroup`,
  `additiveCharacterGroup`, `geometricFiberGroupScheme`, `cocharacterLattice`,
  `geometricCharacterGroupSchemeMap`, `cocharacterLatticeLinearEquivDual`,
  `cocharacterGaloisRepresentation`, `characterCocharacterPairing`, `multiplicativeGroupObj`
* `TauCeti`: `subsingleton_hom_of_semisimple_of_isCommMonObj`,
  `hom_eq_one_of_semisimple_of_isCommMonObj`,
  `grpHom_eq_one_of_semisimple_of_isAffine_of_isCommMonObj`,
  `instSubsingletonCharacterSemisimple`, `character_eq_one_of_semisimple`
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite WithConv MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace TauCeti.AffineGroupSchemeCat

/-! ### 1. Intrinsic scheme-side characters, `GroupLike` pairing, and cocharacters -/

/-- The multiplicative group scheme `𝔾ₘ` over `Spec R`, bundled in `AffineGroupSchemeCat`. -/
noncomputable abbrev multiplicativeGroupObj (R : Type u) [CommRing R] :
    AffineGroupSchemeCat (CommRingCat.of R) :=
  ⟨DiagonalizableGroup.multiplicativeGroupScheme R,
    (affineGroupSchemeProperty_iff _).2 inferInstance⟩

/-- Definitional formula for `multiplicativeGroupObj R` in `AffineGroupSchemeCat`. -/
theorem multiplicativeGroupObj_def (R : Type u) [CommRing R] : multiplicativeGroupObj R =
    ⟨DiagonalizableGroup.multiplicativeGroupScheme R,
      (affineGroupSchemeProperty_iff _).2 inferInstance⟩ := rfl

/-- The underlying relative group scheme of `multiplicativeGroupObj R` is
`DiagonalizableGroup.multiplicativeGroupScheme R`. -/
theorem multiplicativeGroupObj_obj (R : Type u) [CommRing R] :
    (multiplicativeGroupObj R).obj = DiagonalizableGroup.multiplicativeGroupScheme R := rfl

/-- The bundled multiplicative group scheme `multiplicativeGroupObj R` is commutative. -/
instance instIsCommMonObjMultiplicativeGroupObj (R : Type u) [CommRing R] :
    IsCommMonObj (multiplicativeGroupObj R).obj.X :=
  inferInstanceAs (IsCommMonObj (DiagonalizableGroup.multiplicativeGroupScheme R).X)

/-- An intrinsic character of an affine group scheme `G` over `Spec R`: a morphism of affine group
schemes `G ⟶ multiplicativeGroupObj R`. -/
@[ext]
structure Character (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Type u where
  /-- The underlying morphism `G ⟶ multiplicativeGroupObj R` in `AffineGroupSchemeCat`. -/
  toHom : G ⟶ multiplicativeGroupObj R

/-- Characters of `G` identify with morphisms `G.obj ⟶ multiplicativeGroupScheme R` in
`Grp (Over (Spec R))`. -/
noncomputable def Character.toGrpHomEquiv (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    Character R G ≃ (G.obj ⟶ DiagonalizableGroup.multiplicativeGroupScheme R) :=
  ⟨fun χ ↦ χ.toHom.hom, fun f ↦ ⟨ObjectProperty.homMk f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `Character.toGrpHomEquiv R G`. -/
theorem Character.toGrpHomEquiv_def (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Character.toGrpHomEquiv R G =
      ⟨fun χ ↦ χ.toHom.hom, fun f ↦ ⟨ObjectProperty.homMk f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- The commutative group structure on `Character R G` induced by `multiplicativeGroupObj R`. -/
noncomputable instance instCommGroupCharacter (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : CommGroup (Character R G) :=
  (Character.toGrpHomEquiv R G).commGroup

@[simp, grind =]
theorem Character.toHom_hom_one (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : (1 : Character R G).toHom.hom = 1 := rfl

@[simp, grind =]
theorem Character.toHom_hom_mul (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (χ₁ χ₂ : Character R G) :
    (χ₁ * χ₂).toHom.hom = χ₁.toHom.hom * χ₂.toHom.hom := rfl

@[simp, grind =]
theorem Character.toHom_hom_inv (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (χ : Character R G) :
    (χ⁻¹).toHom.hom = (χ.toHom.hom)⁻¹ := rfl

/-- `Character.toGrpHomEquiv` upgraded to a multiplicative equivalence. -/
noncomputable def Character.toGrpHomMulEquiv (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    Character R G ≃* (G.obj ⟶ DiagonalizableGroup.multiplicativeGroupScheme R) :=
  (Character.toGrpHomEquiv R G).mulEquiv

/-- Definitional formula for `Character.toGrpHomMulEquiv R G`. -/
theorem Character.toGrpHomMulEquiv_def (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    Character.toGrpHomMulEquiv R G = (Character.toGrpHomEquiv R G).mulEquiv := rfl

section CharacterBasic

variable {R : Type u} [CommRing R] {G : AffineGroupSchemeCat (CommRingCat.of R)}

@[simp, grind =]
theorem Character.toGrpHomEquiv_apply (χ : Character R G) :
    Character.toGrpHomEquiv R G χ = χ.toHom.hom := rfl

@[simp, grind =]
theorem Character.toGrpHomEquiv_symm_apply
    (f : G.obj ⟶ DiagonalizableGroup.multiplicativeGroupScheme R) :
    (Character.toGrpHomEquiv R G).symm f = ⟨ObjectProperty.homMk f⟩ := rfl

@[simp, grind =]
theorem Character.toGrpHomMulEquiv_apply (χ : Character R G) :
    Character.toGrpHomMulEquiv R G χ = χ.toHom.hom := rfl

@[simp, grind =]
theorem Character.toGrpHomMulEquiv_symm_apply
    (f : G.obj ⟶ DiagonalizableGroup.multiplicativeGroupScheme R) :
    (Character.toGrpHomMulEquiv R G).symm f = ⟨ObjectProperty.homMk f⟩ := rfl

/-- Evaluation of `χ : Character R G` on `Spec A`-points of `G`, producing `G(Spec A) →* Aˣ`. -/
noncomputable def Character.evalPoints (χ : Character R G) (A : Type u) [CommRing A] [Algebra R A] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) →* Aˣ :=
  (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)).toMonoidHom.comp
    (IsMonHom.monoidHom χ.toHom.hom.hom.hom
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R))))

/-- Definitional formula for `Character.evalPoints χ A`. -/
theorem Character.evalPoints_def (χ : Character R G) (A : Type u) [CommRing A] [Algebra R A] :
    χ.evalPoints A = (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (R := R) (A := A)).toMonoidHom.comp
        (IsMonHom.monoidHom χ.toHom.hom.hom.hom ((Spec (.of A)).asOver (Spec (.of R)))) := rfl

@[simp, grind =]
theorem Character.evalPoints_apply (χ : Character R G) {A : Type u} [CommRing A] [Algebra R A]
    (p : (Spec (.of A)).asOver (Spec (.of R)) ⟶ G.obj.X) :
    χ.evalPoints A p = DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)
      (p ≫ χ.toHom.hom.hom.hom) := rfl

@[simp, grind =]
theorem Character.evalPoints_one (G : AffineGroupSchemeCat (CommRingCat.of R))
    (A : Type u) [CommRing A] [Algebra R A] : (1 : Character R G).evalPoints A = 1 := by
  ext p; simp only [evalPoints_apply, MonoidHom.one_apply]
  rw [show (1 : Character R G).toHom.hom.hom.hom =
    (1 : G.obj.X ⟶ (DiagonalizableGroup.multiplicativeGroupScheme R).X) by rw [toHom_hom_one]; rfl,
    MonObj.comp_one, map_one]

/-- Group multiplication on `Character R G` agrees with pointwise multiplication on points. -/
@[simp, grind =]
theorem Character.evalPoints_mul (χ₁ χ₂ : Character R G) (A : Type u) [CommRing A] [Algebra R A] :
    (χ₁ * χ₂).evalPoints A = χ₁.evalPoints A * χ₂.evalPoints A := by
  ext p; simp only [evalPoints_apply, MonoidHom.mul_apply]
  rw [show (χ₁ * χ₂).toHom.hom.hom.hom =
    (χ₁.toHom.hom.hom.hom * χ₂.toHom.hom.hom.hom :
      G.obj.X ⟶ (DiagonalizableGroup.multiplicativeGroupScheme R).X) by rw [toHom_hom_mul]; rfl,
    MonObj.comp_mul, map_mul]

@[simp, grind =]
theorem Character.evalPoints_inv (χ : Character R G) (A : Type u) [CommRing A] [Algebra R A] :
    (χ⁻¹).evalPoints A = (χ.evalPoints A)⁻¹ := by
  apply MonoidHom.ext; intro p; rw [MonoidHom.inv_apply]
  exact eq_inv_of_mul_eq_one_left (by
    rw [← MonoidHom.mul_apply, ← evalPoints_mul, inv_mul_cancel, evalPoints_one,
      MonoidHom.one_apply])

end CharacterBasic

private noncomputable def gmGeneratorGroupLike (R : Type u) [CommRing R] :
    GroupLike R (MonoidAlgebra R DiagonalizableGroup.multiplicativeCharacterGroup.{u}) :=
  ⟨_root_.MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1,
    _root_.MonoidAlgebra.isGroupLikeElem_single_one _⟩

private noncomputable def coordinateHopfHomEquivGroupLike (R : Type u) [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) :
    ((DiagonalizableGroup.coordinateRing R
        DiagonalizableGroup.multiplicativeCharacterGroup).obj ⟶ H) ≃ GroupLike R H where
  toFun φ := φ.hom.mapGroupLike (gmGeneratorGroupLike R)
  invFun g := _root_.CommHopfAlgCat.ofHom <|
    (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H)).comp
      (_root_.MonoidAlgebra.mapDomainBialgHom R
        (DiagonalizableGroup.uliftZPowersMulEquiv (GroupLike R H) g))
  left_inv φ := by
    apply _root_.CommHopfAlgCat.hom_ext
    apply _root_.MonoidAlgebra.bialgHom_ext
    · rintro ⟨n⟩
      have hgen : (ULift.up n : ULift.{u} (Multiplicative ℤ)) =
          ULift.up (Multiplicative.ofAdd 1) ^ n.toAdd := by
        apply ULift.ext
        change n = (Multiplicative.ofAdd (1 : ℤ) ^ n.toAdd : Multiplicative ℤ)
        rw [← ofAdd_zsmul, zsmul_one]; exact (ofAdd_toAdd n).symm
      change ((MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H)).comp
        (_root_.MonoidAlgebra.mapDomainBialgHom R
          (DiagonalizableGroup.uliftZPowersMulEquiv (GroupLike R H)
            (φ.hom.mapGroupLike (gmGeneratorGroupLike R)))))
              (_root_.MonoidAlgebra.single (ULift.up n) 1) = _
      rw [BialgHom.comp_apply, _root_.MonoidAlgebra.mapDomainBialgHom_single,
        DiagonalizableGroup.uliftZPowersMulEquiv_apply,
        MonoidAlgebra.liftGroupLikeBialgHom_single, one_smul, ← map_zpow φ.hom.mapGroupLike,
        BialgHom.val_mapGroupLike]
      let singleGL : ULift.{u} (Multiplicative ℤ) →*
          GroupLike R (MonoidAlgebra R (ULift.{u} (Multiplicative ℤ))) :=
        ⟨⟨fun x ↦ ⟨_root_.MonoidAlgebra.single x 1,
            _root_.MonoidAlgebra.isGroupLikeElem_single_one x⟩,
          GroupLike.val_injective (by simp [_root_.MonoidAlgebra.one_def])⟩,
          fun _ _ ↦ GroupLike.val_injective (by simp)⟩
      rw [show (gmGeneratorGroupLike R ^ n.toAdd).val =
        _root_.MonoidAlgebra.single (ULift.up n) (1 : R) by
          change (singleGL (ULift.up (Multiplicative.ofAdd 1)) ^ n.toAdd).val = _
          rw [← map_zpow singleGL, ← hgen]; rfl]
    · ext
  right_inv g := GroupLike.val_injective <| by
    dsimp only; rw [BialgHom.val_mapGroupLike]
    change ((MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H)).comp
      (_root_.MonoidAlgebra.mapDomainBialgHom R
        (DiagonalizableGroup.uliftZPowersMulEquiv (GroupLike R H) g)))
          (_root_.MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1) = g.val
    rw [BialgHom.comp_apply, _root_.MonoidAlgebra.mapDomainBialgHom_single,
      DiagonalizableGroup.uliftZPowersMulEquiv_apply,
      MonoidAlgebra.liftGroupLikeBialgHom_single, one_smul, toAdd_ofAdd, zpow_one]

private noncomputable def hopfSpecGrpHomMulEquivGroupLike (R : Type u) [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) :
    ((hopfSpec (CommRingCat.of R)).obj (op H) ⟶
        DiagonalizableGroup.multiplicativeGroupScheme R) ≃* GroupLike R H := by
  let Hgm := (DiagonalizableGroup.coordinateRing R
    DiagonalizableGroup.multiplicativeCharacterGroup).obj
  let hdef := DiagonalizableGroup.groupScheme_def R
    DiagonalizableGroup.multiplicativeCharacterGroup
  let e1 : ((hopfSpec (CommRingCat.of R)).obj (op H) ⟶
      DiagonalizableGroup.multiplicativeGroupScheme R) ≃*
      ((hopfSpec (CommRingCat.of R)).obj (op H) ⟶ (hopfSpec (CommRingCat.of R)).obj (op Hgm)) :=
    { toEquiv := (Iso.refl _).homCongr (eqToIso hdef)
      map_mul' f₁ f₂ := by
        change 𝟙 _ ≫ (f₁ * f₂) ≫ eqToHom hdef =
          (𝟙 _ ≫ f₁ ≫ eqToHom hdef) * (𝟙 _ ≫ f₂ ≫ eqToHom hdef)
        simp only [Category.id_comp]; apply Grp.hom_ext
        exact MonObj.mul_comp f₁.hom.hom f₂.hom.hom (eqToHom hdef).hom.hom }
  let FF := hopfSpec.fullyFaithful (R := CommRingCat.of R)
  let equiv2 := (FF.homEquiv.symm.trans Quiver.Hom.opEquiv.symm).trans
    (coordinateHopfHomEquivGroupLike R H)
  let e2 : ((hopfSpec (CommRingCat.of R)).obj (op H) ⟶
      (hopfSpec (CommRingCat.of R)).obj (op Hgm)) ≃* GroupLike R H :=
    { toEquiv := equiv2
      map_mul' ψ₁ ψ₂ := by
        let pre (ψ : (hopfSpec (CommRingCat.of R)).obj (op H) ⟶
            (hopfSpec (CommRingCat.of R)).obj (op Hgm)) := (FF.preimage ψ).unop
        have hmap (ψ) : ψ = (hopfSpec (CommRingCat.of R)).map (pre ψ).op :=
          (FF.map_preimage ψ).symm.trans
            (congrArg (hopfSpec (CommRingCat.of R)).map (Quiver.Hom.op_unop _).symm)
        have hspec : (Spec.mapMulEquiv (WithConv.toConv (pre (ψ₁ * ψ₂)).hom.toAlgHom) :
            (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶
              (Spec (CommRingCat.of Hgm)).asOver (Spec (CommRingCat.of R))) =
            Spec.mapMulEquiv (WithConv.toConv (pre ψ₁).hom.toAlgHom *
              WithConv.toConv (pre ψ₂).hom.toAlgHom) := by
          rw [map_mul]
          change ((hopfSpec (CommRingCat.of R)).map (pre (ψ₁ * ψ₂)).op).hom.hom =
            ((hopfSpec (CommRingCat.of R)).map (pre ψ₁).op *
              (hopfSpec (CommRingCat.of R)).map (pre ψ₂).op).hom.hom
          rw [← hmap (ψ₁ * ψ₂), ← hmap ψ₁, ← hmap ψ₂]
        have heval := congrArg
          (fun p ↦ p.ofConv (gmGeneratorGroupLike R).val) (Spec.mapMulEquiv.injective hspec)
        have hcomul : Coalgebra.comul (R := R) (gmGeneratorGroupLike R).val =
            (gmGeneratorGroupLike R).val ⊗ₜ[R] (gmGeneratorGroupLike R).val :=
          (_root_.MonoidAlgebra.isGroupLikeElem_single_one
            (R := R) (ULift.up (Multiplicative.ofAdd (1 : ℤ)))).2
        have hval (ψ) : (equiv2 ψ).val = (pre ψ).hom (gmGeneratorGroupLike R).val :=
          BialgHom.val_mapGroupLike (pre ψ).hom (gmGeneratorGroupLike R)
        apply GroupLike.val_injective
        change (equiv2 (ψ₁ * ψ₂)).val = (equiv2 ψ₁ * equiv2 ψ₂).val
        rw [GroupLike.val_mul, hval, hval, hval]
        simpa [pre, AlgHom.convMul_apply, hcomul] using heval }
  exact e1.trans e2

private noncomputable def hopfSpecCoordinateHopfAlgebraNatIso (R : Type u) [CommRing R] :
    (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse ⋙
      hopfSpec (CommRingCat.of R) ≅ (affineGroupSchemeProperty (CommRingCat.of R)).ι :=
  Functor.isoWhiskerLeft _ (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (commHopfAlgCatOpEquivAffineGroupSchemeCat _).counitIso _

private noncomputable def hopfSpecCoordinateObjIso (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    (hopfSpec (CommRingCat.of R)).obj
      (op (((commHopfAlgCatOpEquivAffineGroupSchemeCat (.of R)).inverse.obj G).unop)) ≅ G.obj :=
  eqToIso (congrArg (hopfSpec (.of R)).obj (op_unop _)) ≪≫
    (hopfSpecCoordinateHopfAlgebraNatIso R).app G

private noncomputable def grpPrecompMulEquivOfIso {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    {G₁ G₂ H : Grp C} [IsCommMonObj H.X] (e : G₁ ≅ G₂) : (G₂ ⟶ H) ≃* (G₁ ⟶ H) where
  toEquiv := e.symm.homCongr (Iso.refl H)
  map_mul' ψ₁ ψ₂ := by
    change e.hom ≫ (ψ₁ * ψ₂) ≫ 𝟙 H = (e.hom ≫ ψ₁ ≫ 𝟙 H) * (e.hom ≫ ψ₂ ≫ 𝟙 H)
    rw [Category.comp_id, Category.comp_id, Category.comp_id]
    apply Grp.hom_ext; exact MonObj.comp_mul e.hom.hom.hom ψ₁.hom.hom ψ₂.hom.hom

/-- **Intrinsic character--group-like equivalence**: for any commutative ring `R` and any affine
group scheme `G` over `Spec R`, `Character R G` is canonically multiplicatively equivalent to the
group of group-like elements `GroupLike R O(G)` of its coordinate Hopf algebra. -/
@[no_expose]
noncomputable def characterMulEquivGroupLike (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    Character R G ≃*
      GroupLike R (((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.obj G).unop) :=
  ((Character.toGrpHomMulEquiv R G).trans
    (grpPrecompMulEquivOfIso (hopfSpecCoordinateObjIso R G))).trans
      (hopfSpecGrpHomMulEquivGroupLike R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop))

/-- Contravariant functoriality of `Character R`: precomposing with `f : G₁ ⟶ G₂`. -/
noncomputable def characterMap {R : Type u} [CommRing R]
    {G₁ G₂ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂) :
    Character R G₂ →* Character R G₁ where
  toFun χ := ⟨f ≫ χ.toHom⟩
  map_one' := by
    ext1; apply ObjectProperty.hom_ext
    change f.hom ≫ (1 : G₂.obj ⟶ DiagonalizableGroup.multiplicativeGroupScheme R) = 1
    apply Grp.hom_ext; exact MonObj.comp_one f.hom.hom.hom
  map_mul' χ₁ χ₂ := by
    ext1; apply ObjectProperty.hom_ext
    change f.hom ≫ (χ₁.toHom.hom * χ₂.toHom.hom) =
      (f.hom ≫ χ₁.toHom.hom) * (f.hom ≫ χ₂.toHom.hom)
    apply Grp.hom_ext
    exact MonObj.comp_mul f.hom.hom.hom χ₁.toHom.hom.hom.hom χ₂.toHom.hom.hom.hom

@[simp, grind =]
theorem characterMap_apply_toHom {R : Type u} [CommRing R]
    {G₁ G₂ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂) (χ : Character R G₂) :
    (characterMap f χ).toHom = f ≫ χ.toHom := rfl

@[simp, grind =]
theorem characterMap_id {R : Type u} [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    characterMap (𝟙 G) = MonoidHom.id (Character R G) := by
  ext χ : 2; rw [characterMap_apply_toHom, MonoidHom.id_apply, Category.id_comp]

@[simp, grind =]
theorem characterMap_comp {R : Type u} [CommRing R]
    {G₁ G₂ G₃ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) :
    characterMap (f ≫ g) = (characterMap f).comp (characterMap g) := by
  ext χ : 2; simp only [characterMap_apply_toHom, MonoidHom.comp_apply, Category.assoc]

/-- Under `characterMulEquivGroupLike`, contravariant precomposition `characterMap f` corresponds to
`BialgHom.mapGroupLike` along the induced coordinate Hopf-algebra morphism `O(G₂) ⟶ O(G₁)`. -/
theorem characterMulEquivGroupLike_characterMap {R : Type u} [CommRing R]
    {G₁ G₂ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂) (χ : Character R G₂) :
    characterMulEquivGroupLike R G₁ (characterMap f χ) =
      ((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.map f).unop.hom.mapGroupLike
          (characterMulEquivGroupLike R G₂ χ) := by
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)
  have hdef := DiagonalizableGroup.groupScheme_def R
    DiagonalizableGroup.multiplicativeCharacterGroup
  let e₁ := hopfSpecCoordinateObjIso R G₁
  let e₂ := hopfSpecCoordinateObjIso R G₂
  have hnat : e₁.hom ≫ f.hom =
      (hopfSpec (CommRingCat.of R)).map (E.inverse.map f).unop.op ≫ e₂.hom := by
    have hnat0 : (hopfSpec (CommRingCat.of R)).map (E.inverse.map f) ≫
        ((hopfSpecCoordinateHopfAlgebraNatIso R).app G₂).hom =
        ((hopfSpecCoordinateHopfAlgebraNatIso R).app G₁).hom ≫ f.hom :=
      (hopfSpecCoordinateHopfAlgebraNatIso R).hom.naturality f
    have hmap_conj :
        eqToHom (congrArg (hopfSpec (CommRingCat.of R)).obj (op_unop (E.inverse.obj G₁))) ≫
            (hopfSpec (CommRingCat.of R)).map (E.inverse.map f) =
          (hopfSpec (CommRingCat.of R)).map (E.inverse.map f).unop.op ≫
            eqToHom (congrArg (hopfSpec (CommRingCat.of R)).obj (op_unop (E.inverse.obj G₂))) := by
      generalize E.inverse.obj G₁ = X₁, E.inverse.obj G₂ = X₂, E.inverse.map f = m
      cases X₁; cases X₂
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Quiver.Hom.op_unop]
    dsimp only [e₁, e₂, hopfSpecCoordinateObjIso, Iso.trans_hom, eqToIso.hom]
    rw [Category.assoc, ← hnat0, ← Category.assoc, hmap_conj, Category.assoc]
  let FF := hopfSpec.fullyFaithful (R := CommRingCat.of R)
  let ψ₂ := e₂.hom ≫ χ.toHom.hom ≫ eqToHom hdef
  let ψ₁ := e₁.hom ≫ (characterMap f χ).toHom.hom ≫ eqToHom hdef
  have hψ : ψ₁ = (hopfSpec (CommRingCat.of R)).map (E.inverse.map f).unop.op ≫ ψ₂ := by
    dsimp only [ψ₁, ψ₂]
    rw [show (characterMap f χ).toHom.hom = f.hom ≫ χ.toHom.hom from rfl,
      Category.assoc f.hom, ← Category.assoc e₁.hom f.hom, hnat, Category.assoc]
  let φ₂ := FF.preimage ψ₂
  let φ₁ := FF.preimage ψ₁
  have hφ : φ₁.unop = φ₂.unop ≫ (E.inverse.map f).unop :=
    Quiver.Hom.op_inj <| FF.map_injective <| by
      have hop1 : φ₁.unop.op = φ₁ := Quiver.Hom.op_unop φ₁
      have hop2 : φ₂.unop.op = φ₂ := Quiver.Hom.op_unop φ₂
      rw [op_comp, Functor.map_comp, hop1, hop2, FF.map_preimage, FF.map_preimage, hψ]
  unfold characterMulEquivGroupLike hopfSpecGrpHomMulEquivGroupLike
  simp only [MulEquiv.trans_apply, Character.toGrpHomMulEquiv_apply]
  change φ₁.unop.hom.mapGroupLike (gmGeneratorGroupLike R) =
    (E.inverse.map f).unop.hom.mapGroupLike (φ₂.unop.hom.mapGroupLike (gmGeneratorGroupLike R))
  rw [hφ, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapGroupLike_comp, MonoidHom.comp_apply]

/-- The fundamental group-like coordinate `T ∈ GroupLike R O(𝔾_{m, R})` corresponding to the
identity character `𝟙 (multiplicativeGroupObj R)`. -/
noncomputable def fundamentalGroupLike (R : Type u) [CommRing R] :
    GroupLike R (((commHopfAlgCatOpEquivAffineGroupSchemeCat
      (CommRingCat.of R)).inverse.obj (multiplicativeGroupObj R)).unop) :=
  characterMulEquivGroupLike R (multiplicativeGroupObj R) ⟨𝟙 (multiplicativeGroupObj R)⟩

/-- Definitional formula for `fundamentalGroupLike R` as the image of the identity character. -/
theorem fundamentalGroupLike_def (R : Type u) [CommRing R] :
    fundamentalGroupLike R =
      characterMulEquivGroupLike R (multiplicativeGroupObj R) ⟨𝟙 (multiplicativeGroupObj R)⟩ := rfl

/-- `characterMulEquivGroupLike R G` evaluates a character `χ : Character R G` by transporting
`fundamentalGroupLike R` along the induced coordinate bialgebra map `O(𝔾_{m, R}) ⟶ O(G)`. -/
theorem characterMulEquivGroupLike_apply {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)} (χ : Character R G) :
    characterMulEquivGroupLike R G χ =
      ((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.map χ.toHom).unop.hom.mapGroupLike
          (fundamentalGroupLike R) := by
  conv_lhs => rw [show χ = characterMap χ.toHom ⟨𝟙 (multiplicativeGroupObj R)⟩ from
    Character.ext (Category.comp_id _).symm]
  exact characterMulEquivGroupLike_characterMap χ.toHom ⟨𝟙 (multiplicativeGroupObj R)⟩

/-- Over a base ring with connected prime spectrum, the character group of `𝔾ₘ` is canonically
isomorphic to `Multiplicative ℤ`. -/
@[no_expose]
noncomputable def characterMultiplicativeGroupMulEquiv (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] :
    Character R (multiplicativeGroupObj R) ≃* Multiplicative ℤ :=
  ((Character.toGrpHomMulEquiv R (multiplicativeGroupObj R)).trans
    ((grpPrecompMulEquivOfIso (eqToIso (DiagonalizableGroup.groupScheme_def R
      DiagonalizableGroup.multiplicativeCharacterGroup).symm)).trans
      (hopfSpecGrpHomMulEquivGroupLike R
        (DiagonalizableGroup.coordinateRing R
          DiagonalizableGroup.multiplicativeCharacterGroup).obj))).trans
    ((TauCeti.MonoidAlgebra.groupLikeEquiv (R := R)
      (H := DiagonalizableGroup.multiplicativeCharacterGroup)).trans MulEquiv.ulift)

@[simp, grind =]
theorem characterMultiplicativeGroupMulEquiv_powEndGroupSchemeMap (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (n : ℤ) :
    characterMultiplicativeGroupMulEquiv R
        ⟨ObjectProperty.homMk (DiagonalizableGroup.powEndGroupSchemeMap (R := R) n)⟩ =
      Multiplicative.ofAdd n := by
  have hdef := DiagonalizableGroup.groupScheme_def R
    DiagonalizableGroup.multiplicativeCharacterGroup
  let FF := hopfSpec.fullyFaithful (R := CommRingCat.of R)
  let mMap := FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv
    DiagonalizableGroup.multiplicativeCharacterGroup (ULift.up (Multiplicative.ofAdd n)))
  let ψ := eqToHom hdef.symm ≫ DiagonalizableGroup.powEndGroupSchemeMap (R := R) n ≫ eqToHom hdef
  have hψ : ψ = (hopfSpec (CommRingCat.of R)).map
      (DiagonalizableGroup.coordinateMap R mMap).hom.op := by
    dsimp only [ψ]
    rw [DiagonalizableGroup.powEndGroupSchemeMap_def,
      DiagonalizableGroup.characterGroupSchemeMap_def, DiagonalizableGroup.groupSchemeMap_def]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hφ : (FF.preimage ψ).unop = (DiagonalizableGroup.coordinateMap R mMap).hom :=
    Quiver.Hom.op_inj <| FF.map_injective <| by rw [Quiver.Hom.op_unop, FF.map_preimage, hψ]
  apply MulEquiv.ulift.symm.injective
  unfold characterMultiplicativeGroupMulEquiv hopfSpecGrpHomMulEquivGroupLike
  simp only [MulEquiv.trans_apply]; rw [MulEquiv.symm_apply_apply]
  change TauCeti.MonoidAlgebra.groupLikeEquiv (R := R)
    (H := DiagonalizableGroup.multiplicativeCharacterGroup)
    ((FF.preimage ψ).unop.hom.mapGroupLike (gmGeneratorGroupLike R)) =
      ULift.up (Multiplicative.ofAdd n)
  rw [TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff, BialgHom.val_mapGroupLike, hφ]
  change (DiagonalizableGroup.coordinateMap R mMap).hom.hom
    (_root_.MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1) =
    _root_.MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd n)) 1
  rw [DiagonalizableGroup.coordinateMap_single]; congr 1
  change DiagonalizableGroup.uliftZPowersMulEquiv
    DiagonalizableGroup.multiplicativeCharacterGroup (ULift.up (Multiplicative.ofAdd n))
    (ULift.up (Multiplicative.ofAdd 1)) = ULift.up (Multiplicative.ofAdd n)
  rw [DiagonalizableGroup.uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]

@[simp, grind =]
theorem characterMultiplicativeGroupMulEquiv_symm_toHom_hom (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (x : Multiplicative ℤ) :
    ((characterMultiplicativeGroupMulEquiv R).symm x).toHom.hom =
      DiagonalizableGroup.powEndGroupSchemeMap (R := R) x.toAdd := by
  have hx : ((characterMultiplicativeGroupMulEquiv R).symm x) =
      ⟨ObjectProperty.homMk (DiagonalizableGroup.powEndGroupSchemeMap (R := R) x.toAdd)⟩ := by
    apply (characterMultiplicativeGroupMulEquiv R).injective
    rw [MulEquiv.apply_symm_apply, characterMultiplicativeGroupMulEquiv_powEndGroupSchemeMap,
      ofAdd_toAdd]
  exact congrArg (fun χ : Character R (multiplicativeGroupObj R) ↦ χ.toHom.hom) hx

/-- Over connected `Spec R`, `Character R (multiplicativeGroupObj R)` is infinite. -/
instance instInfiniteCharacterMultiplicativeGroup (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] : Infinite (Character R (multiplicativeGroupObj R)) :=
  Infinite.of_injective (characterMultiplicativeGroupMulEquiv R).symm
    (characterMultiplicativeGroupMulEquiv R).symm.injective

/-- Over connected `Spec R`, `Character R (multiplicativeGroupObj R)` is nontrivial. -/
instance instNontrivialCharacterMultiplicativeGroup (R : Type u) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] : Nontrivial (Character R (multiplicativeGroupObj R)) :=
  inferInstance

/-- An intrinsic cocharacter of an affine group scheme `G` over `Spec R`: a morphism
`multiplicativeGroupObj R ⟶ G` in `AffineGroupSchemeCat (CommRingCat.of R)`. -/
abbrev Cocharacter (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : Type u := multiplicativeGroupObj R ⟶ G

/-- When `G` is commutative (`[IsCommMonObj G.obj.X]`), `Cocharacter R G` is an abelian group. -/
noncomputable instance instCommGroupCocharacter (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) [IsCommMonObj G.obj.X] :
    CommGroup (Cocharacter R G) :=
  (Equiv.mk (fun lam : Cocharacter R G ↦ lam.hom) (fun f ↦ ObjectProperty.homMk f)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).commGroup

@[simp, grind =]
theorem cocharacter_hom_one (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) [IsCommMonObj G.obj.X] :
    (1 : Cocharacter R G).hom = 1 := rfl

@[simp, grind =]
theorem cocharacter_hom_mul (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) [IsCommMonObj G.obj.X]
    (lam₁ lam₂ : Cocharacter R G) : (lam₁ * lam₂).hom = lam₁.hom * lam₂.hom := rfl

@[simp, grind =]
theorem cocharacter_hom_inv (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) [IsCommMonObj G.obj.X]
    (lam : Cocharacter R G) : (lam⁻¹).hom = (lam.hom)⁻¹ := rfl

/-- Composing a cocharacter `lam` with a character `χ` produces an endomorphism of `𝔾_{m, R}`. -/
noncomputable def cocharacterCompCharacter {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)}
    (lam : Cocharacter R G) (χ : Character R G) : End (multiplicativeGroupObj R) :=
  .of (lam ≫ χ.toHom)

/-- Definitional formula for `cocharacterCompCharacter lam χ`. -/
theorem cocharacterCompCharacter_def {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)}
    (lam : Cocharacter R G) (χ : Character R G) :
    cocharacterCompCharacter lam χ = .of (lam ≫ χ.toHom) := rfl

@[simp, grind =]
theorem cocharacterCompCharacter_asHom {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)}
    (lam : Cocharacter R G) (χ : Character R G) :
    (cocharacterCompCharacter lam χ).asHom = lam ≫ χ.toHom := rfl

/-- As a character of `𝔾_{m, R}`, `cocharacterCompCharacter lam χ` agrees with `characterMap`. -/
theorem characterMap_cocharacter {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)}
    (lam : Cocharacter R G) (χ : Character R G) :
    (characterMap lam χ).toHom = (cocharacterCompCharacter lam χ).asHom := rfl

/-- When `G.obj` is a zero object in `Grp (Over (Spec R))`, `Character R G` is a subsingleton. -/
theorem subsingleton_character_of_isZero {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)} (hG : Limits.IsZero G.obj) :
    Subsingleton (Character R G) :=
  ⟨fun χ₁ χ₂ ↦ Character.ext <| ObjectProperty.hom_ext _ (hG.eq_of_src χ₁.toHom.hom χ₂.toHom.hom)⟩

/-- Positive `[Nontrivial]` witness over `ℚ`: the character group of `𝔾_{m, ℚ}` is nontrivial. -/
theorem nontrivial_character_multiplicativeGroupObj_rat :
    Nontrivial (Character ℚ (multiplicativeGroupObj ℚ)) := inferInstance

/-- Negative witness over `ℚ`: the trivial affine group scheme over `Spec ℚ` has subsingleton
character group. -/
theorem subsingleton_character_trivial_rat :
    Subsingleton (Character ℚ ⟨Grp.trivial (Over (Spec (CommRingCat.of ℚ))),
      (affineGroupSchemeProperty_iff _).2
        (inferInstanceAs (IsAffine (Spec (CommRingCat.of ℚ))))⟩) :=
  subsingleton_character_of_isZero (Grp.isZero_trivial (Over (Spec (CommRingCat.of ℚ))))

end TauCeti.AffineGroupSchemeCat

namespace TauCeti.MultiplicativeTypeAffineGroupSchemeCat

/-! ### 2. Geometric character--cocharacter duality for multiplicative-type group schemes -/

section Field

variable {k : Type u} [Field k] (T : MultiplicativeTypeAffineGroupSchemeCat k)

/-- The coordinate Hopf algebra in `MultiplicativeTypeCommHopfAlgCat k` associated to `T`. -/
noncomputable def coordinateHopfAlg : MultiplicativeTypeCommHopfAlgCat k :=
  ((multiplicativeTypeCommHopfAlgCatOpEquivMultiplicativeTypeAffineGroupSchemeCat
    k).inverse.obj T).unop

/-- Definitional formula for `coordinateHopfAlg T`. -/
theorem coordinateHopfAlg_def : coordinateHopfAlg T =
    ((multiplicativeTypeCommHopfAlgCatOpEquivMultiplicativeTypeAffineGroupSchemeCat
      k).inverse.obj T).unop := rfl

/-- The geometric character group `X*(T_{k̄})` of `T : MultiplicativeTypeAffineGroupSchemeCat k`. -/
noncomputable abbrev geometricCharacterGroup :=
  CommHopfAlgCat.geometricCharacterGroup (coordinateHopfAlg T).obj.obj

/-- The geometric character group of `T` is finitely generated. -/
instance instFGGeometricCharacterGroup : Group.FG (geometricCharacterGroup T) :=
  CommHopfAlgCat.geometricCharacterGroup_fg_of_multiplicativeType
    (coordinateHopfAlg T).obj (coordinateHopfAlg T).property

/-- The additive geometric character group of `T : MultiplicativeTypeAffineGroupSchemeCat k`. -/
noncomputable abbrev additiveCharacterGroup :=
  CommHopfAlgCat.additiveCharacterGroup (coordinateHopfAlg T).obj.obj

/-- The additive geometric character group of `T` is finitely generated. -/
instance instFGAdditiveCharacterGroup : AddGroup.FG (additiveCharacterGroup T) :=
  CommHopfAlgCat.additiveCharacterGroup_fg_of_multiplicativeType
    (coordinateHopfAlg T).obj (coordinateHopfAlg T).property

/-- The geometric fibre `T_{k̄}` as a group scheme over `Spec (AlgebraicClosure k)`. -/
noncomputable abbrev geometricFiberGroupScheme :=
  MultiplicativeTypeCommHopfAlgCat.geometricFiberGroupScheme (coordinateHopfAlg T)

/-- The geometric cocharacter lattice `X_*(T_{k̄}) = Hom(𝔾_{m, k̄}, T_{k̄})` of `T`. -/
noncomputable abbrev cocharacterLattice :=
  MultiplicativeTypeCommHopfAlgCat.cocharacterLattice (coordinateHopfAlg T)

/-- The geometric group-scheme map `T_{k̄} ⟶ 𝔾_{m, k̄}` attached to an additive character `x`. -/
noncomputable def geometricCharacterGroupSchemeMap (x : additiveCharacterGroup T) :
    geometricFiberGroupScheme T ⟶
      DiagonalizableGroup.multiplicativeGroupScheme (AlgebraicClosure k) :=
  MultiplicativeTypeCommHopfAlgCat.geometricCharacterGroupSchemeMap (coordinateHopfAlg T) x

/-- Definitional formula for `geometricCharacterGroupSchemeMap T x`. -/
theorem geometricCharacterGroupSchemeMap_def (x : additiveCharacterGroup T) :
    geometricCharacterGroupSchemeMap T x =
      MultiplicativeTypeCommHopfAlgCat.geometricCharacterGroupSchemeMap
        (coordinateHopfAlg T) x := rfl

/-- Canonical `ℤ`-linear equivalence identifying the geometric cocharacter lattice `X_*(T_{k̄})`
with `Module.Dual ℤ (additiveCharacterGroup T)`. -/
noncomputable def cocharacterLatticeLinearEquivDual :
    cocharacterLattice T ≃ₗ[ℤ] Module.Dual ℤ (additiveCharacterGroup T) :=
  MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual (coordinateHopfAlg T)

/-- Definitional formula for `cocharacterLatticeLinearEquivDual T`. -/
theorem cocharacterLatticeLinearEquivDual_def : cocharacterLatticeLinearEquivDual T =
    MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual (coordinateHopfAlg T) := rfl

/-- Extensionality for geometric cocharacters of `T` via dual evaluation on characters. -/
theorem cocharacterLattice_ext {T : MultiplicativeTypeAffineGroupSchemeCat k}
    {f g : cocharacterLattice T}
    (h : ∀ x, cocharacterLatticeLinearEquivDual T f x = cocharacterLatticeLinearEquivDual T g x) :
    f = g :=
  MultiplicativeTypeCommHopfAlgCat.cocharacterLattice_ext h

/-- The contragredient `Field.absoluteGaloisGroup k`-representation on `cocharacterLattice T`. -/
noncomputable def cocharacterGaloisRepresentation :
    Representation ℤ (Field.absoluteGaloisGroup k) (cocharacterLattice T) :=
  MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation (coordinateHopfAlg T)

/-- Definitional formula for `cocharacterGaloisRepresentation T`. -/
theorem cocharacterGaloisRepresentation_def : cocharacterGaloisRepresentation T =
    MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation (coordinateHopfAlg T) := rfl

@[simp, grind =]
theorem cocharacterGaloisRepresentation_apply_apply (σ : Field.absoluteGaloisGroup k)
    (f : cocharacterLattice T) (x : additiveCharacterGroup T) :
    cocharacterLatticeLinearEquivDual T (cocharacterGaloisRepresentation T σ f) x =
      cocharacterLatticeLinearEquivDual T f (σ⁻¹ • x) :=
  MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation_apply_apply
    (coordinateHopfAlg T) σ f x

/-- The bilinear character--cocharacter pairing `X*(T_{k̄}) →ₗ[ℤ] X_*(T_{k̄}) →ₗ[ℤ] ℤ`. -/
noncomputable def characterCocharacterPairing :
    additiveCharacterGroup T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ :=
  MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing (coordinateHopfAlg T)

/-- Definitional formula for `characterCocharacterPairing T`. -/
theorem characterCocharacterPairing_def : characterCocharacterPairing T =
    MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing (coordinateHopfAlg T) := rfl

@[simp, grind =]
theorem characterCocharacterPairing_apply
    (x : additiveCharacterGroup T) (f : cocharacterLattice T) :
    characterCocharacterPairing T x f = cocharacterLatticeLinearEquivDual T f x :=
  MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_apply (coordinateHopfAlg T) x f

@[simp, grind =]
theorem cocharacter_comp_geometricCharacterGroupSchemeMap
    (x : additiveCharacterGroup T) (f : cocharacterLattice T) :
    f ≫ geometricCharacterGroupSchemeMap T x =
      DiagonalizableGroup.powEndGroupSchemeMap (R := AlgebraicClosure k)
        (characterCocharacterPairing T x f) :=
  MultiplicativeTypeCommHopfAlgCat.cocharacter_comp_geometricCharacterGroupSchemeMap
    (coordinateHopfAlg T) x f

/-- Characterization of `characterCocharacterPairing T x f = n` as the group-scheme composition
identity `f ≫ geometricCharacterGroupSchemeMap T x = powEndGroupSchemeMap n`. -/
theorem characterCocharacterPairing_eq_iff_comp_eq_powEndGroupSchemeMap
    (x : additiveCharacterGroup T) (f : cocharacterLattice T) (n : ℤ) :
    characterCocharacterPairing T x f = n ↔
      f ≫ geometricCharacterGroupSchemeMap T x =
        DiagonalizableGroup.powEndGroupSchemeMap (R := AlgebraicClosure k) n :=
  MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_eq_iff_comp_eq_powEndGroupSchemeMap
    (coordinateHopfAlg T) x f n

/-- Diagonal `Field.absoluteGaloisGroup k`-invariance of `characterCocharacterPairing T`. -/
theorem characterCocharacterPairing_galois_invariant (σ : Field.absoluteGaloisGroup k)
    (x : additiveCharacterGroup T) (f : cocharacterLattice T) :
    characterCocharacterPairing T (σ • x) (cocharacterGaloisRepresentation T σ f) =
      characterCocharacterPairing T x f :=
  MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_galois_invariant
    (coordinateHopfAlg T) σ x f

end Field

/-- The multiplicative group scheme `𝔾_{m, k}` in `MultiplicativeTypeAffineGroupSchemeCat`. -/
noncomputable def multiplicativeGroupObj (k : Type u) [Field k] :
    MultiplicativeTypeAffineGroupSchemeCat k :=
  ⟨DiagonalizableGroup.finiteTypeGroupScheme k DiagonalizableGroup.multiplicativeCharacterGroup,
    DiagonalizableGroup.multiplicativeTypeAffineGroupSchemeProperty_groupScheme k
      DiagonalizableGroup.multiplicativeCharacterGroup⟩

/-- Definitional formula for `multiplicativeGroupObj k` in
`MultiplicativeTypeAffineGroupSchemeCat`. -/
theorem multiplicativeGroupObj_def (k : Type u) [Field k] : multiplicativeGroupObj k =
    ⟨DiagonalizableGroup.finiteTypeGroupScheme k DiagonalizableGroup.multiplicativeCharacterGroup,
      DiagonalizableGroup.multiplicativeTypeAffineGroupSchemeProperty_groupScheme k
        DiagonalizableGroup.multiplicativeCharacterGroup⟩ := rfl

@[simp, grind =]
theorem multiplicativeGroupObj_obj (k : Type u) [Field k] : (multiplicativeGroupObj k).obj =
    DiagonalizableGroup.finiteTypeGroupScheme k
      DiagonalizableGroup.multiplicativeCharacterGroup := rfl

private noncomputable def additiveCharacterGroupGmLinearEquiv (k : Type u) [Field k] :
    additiveCharacterGroup (multiplicativeGroupObj k) ≃ₗ[ℤ] ℤ := by
  let EM := multiplicativeTypeCommHopfAlgCatOpEquivMultiplicativeTypeAffineGroupSchemeCat k
  let Hmt : MultiplicativeTypeCommHopfAlgCat k :=
    ⟨DiagonalizableGroup.coordinateRing k DiagonalizableGroup.multiplicativeCharacterGroup,
      DiagonalizableGroup.multiplicativeType_coordinateRing k
        DiagonalizableGroup.multiplicativeCharacterGroup⟩
  let α :=
    multiplicativeTypeCommHopfAlgCatOpEquivMultiplicativeTypeAffineGroupSchemeCat.functorCompιIso k
  have heqGrp : ((forget₂ (MultiplicativeTypeCommHopfAlgCat k) (FiniteTypeCommHopfAlgCat k)).op ⋙
      (forget₂ (FiniteTypeCommHopfAlgCat k) (CommHopfAlgCat k)).op ⋙
      hopfSpec (CommRingCat.of k)).obj (op Hmt) = (multiplicativeGroupObj k).obj.obj.obj := by
    rw [multiplicativeGroupObj_obj, DiagonalizableGroup.finiteTypeGroupScheme_obj_obj]
    exact (DiagonalizableGroup.groupScheme_def k
      DiagonalizableGroup.multiplicativeCharacterGroup).symm
  let eGm : EM.functor.obj (op Hmt) ≅ multiplicativeGroupObj k :=
    (multiplicativeTypeAffineGroupSchemeProperty k).ι.preimageIso
      ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso
        ((affineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso (α.app (op Hmt) ≪≫
          eqToIso heqGrp)))
  let eH : Hmt.obj ≅ (coordinateHopfAlg (multiplicativeGroupObj k)).obj :=
    (multiplicativeTypeCommHopfAlgProperty k).ι.mapIso
      (Iso.unop (EM.unitIso.app (op Hmt) ≪≫ EM.inverse.mapIso eGm)).symm
  let eBC : DiagonalizableGroup.coordinateRing (AlgebraicClosure k)
      DiagonalizableGroup.multiplicativeCharacterGroup ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        (coordinateHopfAlg (multiplicativeGroupObj k)).obj :=
    (DiagonalizableGroup.baseChangeCoordinateRingIso k (AlgebraicClosure k)
      DiagonalizableGroup.multiplicativeCharacterGroup).symm ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k)).mapIso eH
  exact ((CommHopfAlgCat.geometricCharacterGroupEquivOfIso k
    (coordinateHopfAlg (multiplicativeGroupObj k)).obj
    DiagonalizableGroup.multiplicativeCharacterGroup eBC).trans
      MulEquiv.ulift).toAdditive.toIntLinearEquiv

private def intDualLinearEquiv : Module.Dual ℤ ℤ ≃ₗ[ℤ] ℤ where
  toFun φ := φ 1
  map_add' _ _ := rfl
  map_smul' n φ := by simp
  invFun m := LinearMap.id.smulRight m
  left_inv φ := LinearMap.ext fun x ↦ by
    have hx := map_zsmul φ x 1; rw [zsmul_one, zsmul_eq_mul] at hx; exact hx.symm
  right_inv := one_mul

private noncomputable def cocharacterLatticeGmLinearEquiv (k : Type u) [Field k] :
    cocharacterLattice (multiplicativeGroupObj k) ≃ₗ[ℤ] ℤ :=
  (cocharacterLatticeLinearEquivDual (multiplicativeGroupObj k)).trans
    ((additiveCharacterGroupGmLinearEquiv k).dualMap.symm.trans intDualLinearEquiv)

/-- Over any field `k`, `additiveCharacterGroup (multiplicativeGroupObj k)` is nontrivial. -/
instance instNontrivialAdditiveCharacterGroupMultiplicativeGroup (k : Type u) [Field k] :
    Nontrivial (additiveCharacterGroup (multiplicativeGroupObj k)) :=
  Function.Injective.nontrivial (f := (additiveCharacterGroupGmLinearEquiv k).symm)
    (additiveCharacterGroupGmLinearEquiv k).symm.injective

/-- Over any field `k`, `cocharacterLattice (multiplicativeGroupObj k)` is nontrivial. -/
instance instNontrivialCocharacterLatticeMultiplicativeGroup (k : Type u) [Field k] :
    Nontrivial (cocharacterLattice (multiplicativeGroupObj k)) :=
  Function.Injective.nontrivial (f := (cocharacterLatticeGmLinearEquiv k).symm)
    (cocharacterLatticeGmLinearEquiv k).symm.injective

/-- Concrete `[Nontrivial]` pairing witness over `ℚ`: `𝔾_{m, ℚ}` admits a geometric character and
cocharacter with bilinear exponent pairing `1`. -/
theorem exists_characterCocharacterPairing_eq_one_rat :
    ∃ (x : additiveCharacterGroup (multiplicativeGroupObj ℚ))
      (f : cocharacterLattice (multiplicativeGroupObj ℚ)),
      characterCocharacterPairing (multiplicativeGroupObj ℚ) x f = 1 := by
  refine ⟨(additiveCharacterGroupGmLinearEquiv ℚ).symm 1,
    (cocharacterLatticeGmLinearEquiv ℚ).symm 1, ?_⟩
  rw [characterCocharacterPairing_apply]
  have h := (cocharacterLatticeGmLinearEquiv ℚ).apply_symm_apply 1
  conv at h => lhs; unfold cocharacterLatticeGmLinearEquiv
  simp only [LinearEquiv.trans_apply, intDualLinearEquiv] at h
  exact h

end TauCeti.MultiplicativeTypeAffineGroupSchemeCat

namespace TauCeti

/-! ### 3. Semisimple commutative-image and character vanishing in characteristic zero -/

private theorem isCocomm_coordinate_of_isCommMonObj (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) [IsCommMonObj G.obj.X] :
    Coalgebra.IsCocomm R
      (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) := by
  let eGrp := AffineGroupSchemeCat.hopfSpecCoordinateObjIso R G
  let f := eGrp.hom.hom.hom
  have : IsIso f := inferInstanceAs (IsIso ((Grp.forget _).map eGrp.hom))
  refine (isCocomm_iff_isCommMonObj_hopfSpec R _).mpr ⟨?_⟩
  have hmul := (IsMonHom.mul_hom eGrp.hom.hom.hom).symm
  rw [← cancel_mono f, Category.assoc, ← hmul,
    ← BraidedCategory.braiding_naturality_assoc f f, IsCommMonObj.mul_comm, hmul]

/-- **Commutative-image vanishing in characteristic zero**: every morphism in
`AffineGroupSchemeCat (CommRingCat.of k)` from a semisimple affine group scheme `G` over a
characteristic-zero field `k` to a commutative affine group scheme `C` (`[IsCommMonObj C.obj.X]`)
is equal to any other such morphism. -/
theorem subsingleton_hom_of_semisimple_of_isCommMonObj
    (k : Type u) [Field k] [CharZero k] (G : SemisimpleAffineGroupSchemeCat k)
    (C : AffineGroupSchemeCat (CommRingCat.of k)) [IsCommMonObj C.obj.X] :
    Subsingleton (G.obj.obj ⟶ C) := by
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)
  let EF := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let H := (EF.inverse.obj G.obj).unop
  have hSS : semisimpleCommHopfAlgProperty k H :=
    (semisimpleAffineGroupSchemeProperty_iff k G.obj).mp G.property
  let HC := (E.inverse.obj C).unop
  let _ : Coalgebra.IsCocomm k HC := isCocomm_coordinate_of_isCommMonObj k C
  let H₀ : (CommHopfAlgCat.{u} k)ᵒᵖ :=
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k) (CommHopfAlgCat.{u} k)).op.obj (op H)
  let eG : E.functor.obj H₀ ≅ G.obj.obj :=
    (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorObjIso k H₀) ≪≫
      ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso
        (finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso k
          (op H))).symm ≪≫
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso (EF.counitIso.app G.obj)
  let eC : E.functor.obj (op HC) ≅ C :=
    E.functor.mapIso (eqToIso (op_unop (E.inverse.obj C))) ≪≫ E.counitIso.app C
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  have heq : eG.hom ≫ f₁ ≫ eC.inv = eG.hom ≫ f₂ ≫ eC.inv := by
    let g₁ := E.functor.preimage (eG.hom ≫ f₁ ≫ eC.inv)
    let g₂ := E.functor.preimage (eG.hom ≫ f₂ ≫ eC.inv)
    have hg : g₁ = g₂ := Quiver.Hom.unop_inj <|
      (hSS.hom_eq_unit_comp_counit g₁.unop).trans (hSS.hom_eq_unit_comp_counit g₂.unop).symm
    exact (E.functor.map_preimage _).symm.trans
      ((congrArg E.functor.map hg).trans (E.functor.map_preimage _))
  simpa only [Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] using heq

/-- In characteristic zero, every morphism `f : G.obj.obj ⟶ C` from a semisimple affine group
scheme `G` to a commutative affine group scheme `C` satisfies `f.hom = 1`. -/
theorem hom_eq_one_of_semisimple_of_isCommMonObj {k : Type u} [Field k] [CharZero k]
    {G : SemisimpleAffineGroupSchemeCat k}
    {C : AffineGroupSchemeCat (CommRingCat.of k)} [IsCommMonObj C.obj.X]
    (f : G.obj.obj ⟶ C) : f.hom = 1 := by
  have := subsingleton_hom_of_semisimple_of_isCommMonObj k G C
  exact congrArg InducedCategory.Hom.hom (Subsingleton.elim f (ObjectProperty.homMk 1))

/-- In characteristic zero, every morphism `f : G.obj.obj.obj ⟶ C` in `Grp (Over (Spec (.of k)))`
from a semisimple affine group scheme `G` to a commutative affine group scheme `C` is `1`. -/
theorem grpHom_eq_one_of_semisimple_of_isAffine_of_isCommMonObj {k : Type u} [Field k] [CharZero k]
    {G : SemisimpleAffineGroupSchemeCat k}
    {C : Grp (Over (Spec (CommRingCat.of k)))} [IsAffine C.X.left] [IsCommMonObj C.X]
    (f : G.obj.obj.obj ⟶ C) : f = 1 := by
  let Cobj : AffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨C, (affineGroupSchemeProperty_iff C).2 inferInstance⟩
  have : IsCommMonObj Cobj.obj.X := ‹IsCommMonObj C.X›
  exact hom_eq_one_of_semisimple_of_isCommMonObj (G := G) (C := Cobj) (ObjectProperty.homMk f)

/-- **Character vanishing for semisimple affine group schemes in characteristic zero**: the
intrinsic character group `Character k G.obj.obj` of any `G : SemisimpleAffineGroupSchemeCat k` is
a subsingleton. -/
instance instSubsingletonCharacterSemisimple
    (k : Type u) [Field k] [CharZero k] (G : SemisimpleAffineGroupSchemeCat k) :
    Subsingleton (AffineGroupSchemeCat.Character k G.obj.obj) := by
  have := subsingleton_hom_of_semisimple_of_isCommMonObj k G
    (AffineGroupSchemeCat.multiplicativeGroupObj k)
  exact ⟨fun χ₁ χ₂ ↦ AffineGroupSchemeCat.Character.ext (Subsingleton.elim χ₁.toHom χ₂.toHom)⟩

/-- Every character of a semisimple affine group scheme in characteristic zero is equal to `1`. -/
theorem character_eq_one_of_semisimple {k : Type u} [Field k] [CharZero k]
    {G : SemisimpleAffineGroupSchemeCat k}
    (χ : AffineGroupSchemeCat.Character k G.obj.obj) : χ = 1 := Subsingleton.elim χ 1

/-- Active `[Nontrivial]` witness over `ℚ`: there exists a semisimple affine group scheme over `ℚ`
(namely `SL_{2, ℚ}`) with nontrivial `ℚ`-points and subsingleton character group. -/
theorem exists_nontrivial_semisimple_subsingleton_character_rat :
    ∃ G : SemisimpleAffineGroupSchemeCat ℚ,
      Nontrivial ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶ G.obj.obj.obj.X) ∧
        Subsingleton (AffineGroupSchemeCat.Character ℚ G.obj.obj) := by
  let slFT : FiniteTypeAffineGroupSchemeCat (CommRingCat.of ℚ) :=
    ⟨⟨SpecialLinear.groupScheme ℚ 2, by
        rw [affineGroupSchemeProperty_iff, SpecialLinear.groupScheme_X_left]; infer_instance⟩,
      by rw [finiteTypeAffineGroupSchemeProperty_iff]; infer_instance⟩
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat ℚ
  let H := SpecialLinear.finiteTypeCoordinateHopfAlgebra ℚ 2
  have hE : semisimpleAffineGroupSchemeProperty ℚ (E.functor.obj (op H)) := by
    rw [← ObjectProperty.prop_inverseImage_iff
        (semisimpleAffineGroupSchemeProperty ℚ) E.functor (op H),
      semisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff]
    exact SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ 2
  have heqGrp : (hopfSpec (CommRingCat.of ℚ)).obj
      (op ((forget₂ (FiniteTypeCommHopfAlgCat ℚ) (CommHopfAlgCat ℚ)).obj H)) = slFT.obj.obj :=
    (congrArg (fun X ↦ (hopfSpec (CommRingCat.of ℚ)).obj (op X))
      (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2)).trans
        (SpecialLinear.groupScheme_def ℚ 2).symm
  let eIso : E.functor.obj (op H) ≅ slFT :=
    finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso ℚ (op H) ≪≫
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of ℚ)).ι.preimageIso
        ((affineGroupSchemeProperty (CommRingCat.of ℚ)).ι.preimageIso (eqToIso heqGrp))
  let slSemisimple : SemisimpleAffineGroupSchemeCat ℚ :=
    ⟨slFT, (semisimpleAffineGroupSchemeProperty ℚ).prop_of_iso eIso hE⟩
  refine ⟨slSemisimple, ?_, instSubsingletonCharacterSemisimple ℚ slSemisimple⟩
  let ζ : rootsOfUnity 2 ℚ := ⟨-1, by simp⟩
  let m : Matrix.SpecialLinearGroup (Fin 2) ℚ := SpecialLinear.rootsOfUnityScalarSL 2 ζ
  have hm_ne : m ≠ 1 := fun hm ↦ by
    have h00 : (m : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by rw [hm]; rfl
    have hneg : (m : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = -1 := by simp [m, ζ, Matrix.scalar_apply]
    linarith
  exact ⟨(SpecialLinear.schemePointsMulEquiv 2 ℚ).symm m, 1, fun h ↦
    hm_ne ((SpecialLinear.schemePointsMulEquiv 2 ℚ).symm.injective (h.trans (map_one _).symm))⟩

end TauCeti
