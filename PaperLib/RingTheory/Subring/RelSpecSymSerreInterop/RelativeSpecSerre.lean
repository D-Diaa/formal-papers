module

public import PaperLib.AlgebraicGeometry.Scheme.SerreCondition
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.AffineSpace
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.RelativeSpec.MorphismProperties
import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Tilde
import TauCeti.AlgebraicGeometry.Scheme.Depth
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.SerreCondition.Basic

/-!
# Relative Spec of Symmetric Algebras and Serre's Conditions `(R_k)` and `(S_k)`

This module establishes an interoperability bridge unifying the base-change functoriality and
universal properties of the relative spectrum `Spec_X (Sym F)` of the symmetric algebra of a
quasicoherent sheaf `F` on a scheme `X` with Serre's regularity-in-codimension condition `(R_k)`
and depth condition `(S_k)` on schemes and sheaves of `𝒪_X`-modules. All results are proved under
standard Lean axioms.

## Main results

All public declarations live in namespace `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop`.

### 1. Base-change coherence and adjunction compatibility for `Spec_X (Sym F)`
* `pullbackSymmetricAlgebraIso_inv_comp_pullbackId` and
  `pullbackSymmetricAlgebraIso_inv_comp_pullbackComp`: compatibility of
  `pullbackSymmetricAlgebraIso` with identity and composite base morphisms on `Sym F`.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.relativeSpecSymAlg_isPullback_pullbackFst`:
  the base-change square for `Spec_Y (Sym (f^* F)) ⟶ Spec_X (Sym F)` is cartesian.
* `relativeSpecSymAlg_baseChange_pullbackFst_comp` and
  `relativeSpecSymAlg_baseChange_functorial`: compatibility of the base-change projection and
  natural isomorphism `relativeSpecSymmetricAlgebraBaseChangeIso` with composition `g ≫ f`.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.relativeSpecSymAlg_baseChange_idIso`:
  identity coherence for `relativeSpecSymmetricAlgebraBaseChangeIso (𝟙 X)`.
* `relativeSpecSymAlg_pullbackHomEquiv_baseChange_compat` and
  `relativeSpecSymAlg_homIso_baseChange_compat`: compatibility of the module-map,
  linear-functional, and functor-of-points equivalences with base change and vector-bundle section
  adjunctions.

### 2. Serre's conditions `(R_k)` and `(S_k)` on schemes and module sheaves
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.serreCondition_modules_of_isOpenImmersion`
  and `serreCondition_modules_iff_openCover`: Zariski descent and open-cover locality of
  `Scheme.Modules.SatisfiesSerreS` along arbitrary open immersions with no Noetherian assumptions.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.serreCondition_mono_index_and_openRestrict`
  gives unified index monotonicity and open-subscheme heredity for `(R_k)`, `(S_k)`, and
  module `(S_k)`.
* `serreCondition_openCover_and_affineOpens_iff`: combined open-cover and affine-open criteria for
  `(R_k)` and `(S_k)`.
* `serreCondition_depth_stalk_localization_compat`: compatibility of stalk depth and
  quasicoherent stalk support dimension with prime localization on affine opens.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.serreCondition_of_etale_and_openRestrict`
  and `serreCondition_of_flat_surjective_descend`: étale ascent, open-restriction heredity, and
  flat surjective descent for `(R_k)` and `(S_k)`.

### 3. Regularity and Serre conditions for affine spaces and free symmetric algebras
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.serreCondition_affineSpace_of_isRegular`
  and `serreCondition_relSpecSymAlg_free_of_isRegular`: over a regular base `X`, both
  `𝔸(I; X)` and `Spec_X (Sym 𝒪_X^I)` for finite `I` are regular and satisfy `(R_k)` and `(S_k)`
  for all `k`.

### 4. Concrete arithmetic example
* Unnamed `example` over `Spec ℤ` and base change to `Spec ℚ`: explicit non-vacuity check for
  the rank-2 free sheaf on `Spec ℤ`, its isomorphism with `𝔸(Fin 2; Spec ℤ)` and
  `Spec ℤ[X_0, X_1]`, nontriviality, regularity, `(R_k)` and `(S_k)` for all `k`, and base
  change to `Spec ℚ`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite IsLocalRing
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop

noncomputable section

/-! ### 1. Base-change coherence and adjunction compatibility for `Spec_X (Sym F)` -/

/-- Canonical composition isomorphism for `baseChangeAffineSchemeOver`:
`Z ×_X V ≅ Z ×_Y (Y ×_X V)` as affine schemes over `Z`. -/
@[expose]
def baseChangeAffineSchemeOverCompIso {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (V : AffineSchemeOver X) :
    (baseChangeAffineSchemeOver (g ≫ f)).obj V ≅
      (baseChangeAffineSchemeOver g).obj ((baseChangeAffineSchemeOver f).obj V) :=
  MorphismProperty.Over.isoMk (pullbackLeftPullbackSndIso V.hom f g).symm
    (pullbackLeftPullbackSndIso_inv_snd_snd V.hom f g)

/-- Unfolding of the underlying forward morphism of `baseChangeAffineSchemeOverCompIso`. -/
@[simp]
theorem baseChangeAffineSchemeOverCompIso_hom_left {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (V : AffineSchemeOver X) :
    (baseChangeAffineSchemeOverCompIso g f V).hom.left =
      (pullbackLeftPullbackSndIso V.hom f g).inv :=
  rfl

/-- Unfolding of the underlying inverse morphism of `baseChangeAffineSchemeOverCompIso`. -/
@[simp]
theorem baseChangeAffineSchemeOverCompIso_inv_left {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (V : AffineSchemeOver X) :
    (baseChangeAffineSchemeOverCompIso g f V).inv.left =
      (pullbackLeftPullbackSndIso V.hom f g).hom :=
  rfl

/-- Compatibility of `pullbackSymmetricAlgebraIso` with the identity morphism `𝟙 X`:
`(pullbackSymmetricAlgebraIso (𝟙 X) F).inv` followed by `(QuasicoherentAlgebra.pullbackId X).hom`
equals `Sym ((QuasicoherentSheaf.pullbackId X).hom.app F)`. -/
theorem pullbackSymmetricAlgebraIso_inv_comp_pullbackId {X : Scheme.{u}}
    (F : QuasicoherentSheaf X) :
    (pullbackSymmetricAlgebraIso (𝟙 X) F).inv ≫
        (QuasicoherentAlgebra.pullbackId X).hom.app ((symmetricAlgebra X).obj F) =
      (symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).hom.app F) := by
  refine ObjectProperty.hom_ext _ (symmetricAlgebra_hom_ext ?_)
  have hL1 : symmetricAlgebraι ((QuasicoherentSheaf.pullback (𝟙 X)).obj F) ≫
        ((pullbackSymmetricAlgebraIso (𝟙 X) F).inv ≫
          (QuasicoherentAlgebra.pullbackId X).hom.app ((symmetricAlgebra X).obj F)).hom.hom.hom =
      (symmetricAlgebraι ((QuasicoherentSheaf.pullback (𝟙 X)).obj F) ≫
          (pullbackSymmetricAlgebraIso (𝟙 X) F).inv.hom.hom.hom) ≫
        ((QuasicoherentAlgebra.pullbackId X).hom.app ((symmetricAlgebra X).obj F)).hom.hom.hom :=
    (Category.assoc _ _ _).symm
  have hinv := symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv (𝟙 X) F
  have hid := QuasicoherentAlgebra.pullbackId_hom_app_hom_hom_hom ((symmetricAlgebra X).obj F)
  have hnat : (Scheme.Modules.pullback (𝟙 X)).map (symmetricAlgebraι F) ≫
        (Scheme.Modules.pullbackId X).hom.app ((symmetricAlgebra X).obj F).obj.X =
      (Scheme.Modules.pullbackId X).hom.app F.obj ≫ symmetricAlgebraι F :=
    (Scheme.Modules.pullbackId X).hom.naturality (symmetricAlgebraι F)
  have hsym := symmetricAlgebraι_naturality ((QuasicoherentSheaf.pullbackId X).hom.app F)
  have hmid :
      eqToHom (QuasicoherentAlgebra.pullback_obj_X (𝟙 X) ((symmetricAlgebra X).obj F)).symm ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X (𝟙 X) ((symmetricAlgebra X).obj F)) =
      𝟙 ((Scheme.Modules.pullback (𝟙 X)).obj ((symmetricAlgebra X).obj F).obj.X) :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hcancel :
      (eqToHom (QuasicoherentSheaf.pullback_obj_obj (𝟙 X) F) ≫
          (Scheme.Modules.pullback (𝟙 X)).map (symmetricAlgebraι F) ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (𝟙 X)
              ((symmetricAlgebra X).obj F)).symm) ≫
        (eqToHom (QuasicoherentAlgebra.pullback_obj_X (𝟙 X) ((symmetricAlgebra X).obj F)) ≫
          (Scheme.Modules.pullbackId X).hom.app ((symmetricAlgebra X).obj F).obj.X) =
      (eqToHom (QuasicoherentSheaf.pullback_obj_obj (𝟙 X) F) ≫
          (Scheme.Modules.pullbackId X).hom.app F.obj) ≫ symmetricAlgebraι F :=
    (Category.assoc _ _ _).trans <|
      (congrArg (eqToHom (QuasicoherentSheaf.pullback_obj_obj (𝟙 X) F) ≫ ·) <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hmid).trans (Category.id_comp _)).trans hnat).trans <|
      (Category.assoc _ _ _).symm
  have hcancel' :
      (eqToHom (QuasicoherentSheaf.pullback_obj_obj (𝟙 X) F) ≫
          (Scheme.Modules.pullbackId X).hom.app F.obj) ≫ symmetricAlgebraι F =
      ((QuasicoherentSheaf.pullbackId X).hom.app F).hom ≫ symmetricAlgebraι F :=
    congrArg (· ≫ symmetricAlgebraι F) (QuasicoherentSheaf.pullbackId_hom_app_hom X F).symm
  exact hL1.trans <| (congrArg₂ (· ≫ ·) hinv hid).trans <| hcancel.trans <| hcancel'.trans hsym

private theorem pullbackSymAlgComp_lhs_step1 {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    let A := (symmetricAlgebra X).obj F
    let Ff := (QuasicoherentSheaf.pullback f).obj F
    let Fgf := (QuasicoherentSheaf.pullback g).obj Ff
    symmetricAlgebraι Fgf ≫
        ((pullbackSymmetricAlgebraIso g Ff).inv ≫
          (QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).inv ≫
            (QuasicoherentAlgebra.pullbackComp g f).hom.app A).hom.hom.hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g Ff) ≫
        ((Scheme.Modules.pullback g).map (symmetricAlgebraι Ff) ≫
          (Scheme.Modules.pullback g).map (pullbackSymmetricAlgebraIso f F).inv.hom.hom.hom) ≫
        ((Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A)) ≫
          (Scheme.Modules.pullbackComp g f).hom.app A.obj.X ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) := by
  intro A Ff Fgf
  let hA_eq :=
    (QuasicoherentAlgebra.pullback_obj_X g ((QuasicoherentAlgebra.pullback f).obj A)).trans
      (congrArg (Scheme.Modules.pullback g).obj (QuasicoherentAlgebra.pullback_obj_X f A))
  have h1 : symmetricAlgebraι Fgf ≫
        ((pullbackSymmetricAlgebraIso g Ff).inv ≫
          (QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).inv ≫
            (QuasicoherentAlgebra.pullbackComp g f).hom.app A).hom.hom.hom =
      (symmetricAlgebraι Fgf ≫ (pullbackSymmetricAlgebraIso g Ff).inv.hom.hom.hom) ≫
        ((QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).inv).hom.hom.hom ≫
        ((QuasicoherentAlgebra.pullbackComp g f).hom.app A).hom.hom.hom :=
    (Category.assoc _ _ _).symm
  have hmid1 :
      eqToHom (QuasicoherentAlgebra.pullback_obj_X g ((symmetricAlgebra Y).obj Ff)).symm ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X g ((symmetricAlgebra Y).obj Ff)) =
      𝟙 ((Scheme.Modules.pullback g).obj ((symmetricAlgebra Y).obj Ff).obj.X) :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hmid2 :
      eqToHom (QuasicoherentAlgebra.pullback_obj_X g
          ((QuasicoherentAlgebra.pullback f).obj A)).symm ≫
        eqToHom hA_eq =
      (Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A)) := by
    rw [eqToHom_map]
    exact eqToHom_trans _ _
  refine h1.trans <| (congrArg₂ (· ≫ ·)
    (symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv g Ff)
    (congrArg₂ (· ≫ ·)
      (QuasicoherentAlgebra.pullback_map_hom_hom_hom g (pullbackSymmetricAlgebraIso f F).inv)
      (QuasicoherentAlgebra.pullbackComp_hom_app_hom_hom_hom g f A))).trans ?_
  have htail :
      eqToHom (QuasicoherentAlgebra.pullback_obj_X g ((symmetricAlgebra Y).obj Ff)).symm ≫
        (eqToHom (QuasicoherentAlgebra.pullback_obj_X g ((symmetricAlgebra Y).obj Ff)) ≫
          (Scheme.Modules.pullback g).map (pullbackSymmetricAlgebraIso f F).inv.hom.hom.hom ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X g
              ((QuasicoherentAlgebra.pullback f).obj A)).symm) ≫
        (eqToHom hA_eq ≫ (Scheme.Modules.pullbackComp g f).hom.app A.obj.X ≫
          eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) =
      (Scheme.Modules.pullback g).map (pullbackSymmetricAlgebraIso f F).inv.hom.hom.hom ≫
        ((Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A)) ≫
          (Scheme.Modules.pullbackComp g f).hom.app A.obj.X ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) hmid1).trans (Category.id_comp _)).trans <|
      (Category.assoc _ _ _).trans <|
        congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmid2)
  refine (Category.assoc _ _ _).trans <| congrArg (eqToHom _ ≫ ·) ?_
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) htail).trans (Category.assoc _ _ _).symm

private theorem pullbackSymAlgComp_lhs_step2 {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    let A := (symmetricAlgebra X).obj F
    let Ff := (QuasicoherentSheaf.pullback f).obj F
    eqToHom (QuasicoherentSheaf.pullback_obj_obj g Ff) ≫
        ((Scheme.Modules.pullback g).map (symmetricAlgebraι Ff) ≫
          (Scheme.Modules.pullback g).map (pullbackSymmetricAlgebraIso f F).inv.hom.hom.hom) ≫
        ((Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A)) ≫
          (Scheme.Modules.pullbackComp g f).hom.app A.obj.X ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) =
      eqToHom (QuasicoherentSheaf.pullbackComp_obj_obj g f F) ≫
        ((Scheme.Modules.pullbackComp g f).hom.app F.obj ≫
          (Scheme.Modules.pullback (g ≫ f)).map (symmetricAlgebraι F)) ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm := by
  intro A Ff
  let e1 : ((QuasicoherentSheaf.pullback g).obj Ff).obj ⟶
      (Scheme.Modules.pullback g).obj Ff.obj :=
    eqToHom (QuasicoherentSheaf.pullback_obj_obj g Ff)
  let e2 : (Scheme.Modules.pullback g).obj Ff.obj ⟶
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj F.obj) :=
    (Scheme.Modules.pullback g).map (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F))
  have hinner :
      (Scheme.Modules.pullback g).map (symmetricAlgebraι Ff) ≫
        (Scheme.Modules.pullback g).map (pullbackSymmetricAlgebraIso f F).inv.hom.hom.hom =
      e2 ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (symmetricAlgebraι F)) ≫
        (Scheme.Modules.pullback g).map
          (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A).symm) :=
    ((Scheme.Modules.pullback g).map_comp _ _).symm.trans <|
      (congrArg (Scheme.Modules.pullback g).map
        (symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv f F)).trans <|
      ((Scheme.Modules.pullback g).map_comp _ _).trans <|
        congrArg (e2 ≫ ·) ((Scheme.Modules.pullback g).map_comp _ _)
  have hmid3 :
      (Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A).symm) ≫
        (Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A)) =
      𝟙 ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj A.obj.X)) :=
    ((Scheme.Modules.pullback g).map_comp _ _).symm.trans <|
      (congrArg (Scheme.Modules.pullback g).map
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
        ((Scheme.Modules.pullback g).map_id _)
  have he12 : e1 ≫ e2 = eqToHom (QuasicoherentSheaf.pullbackComp_obj_obj g f F) :=
    (congrArg (e1 ≫ ·) (eqToHom_map (Scheme.Modules.pullback g)
      (QuasicoherentSheaf.pullback_obj_obj f F))).trans (eqToHom_trans _ _)
  have hnat :
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (symmetricAlgebraι F)) ≫
        (Scheme.Modules.pullbackComp g f).hom.app A.obj.X =
      (Scheme.Modules.pullbackComp g f).hom.app F.obj ≫
        (Scheme.Modules.pullback (g ≫ f)).map (symmetricAlgebraι F) :=
    (Scheme.Modules.pullbackComp g f).hom.naturality (symmetricAlgebraι F)
  have hStep :
      e1 ≫ (e2 ≫ (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback f).map (symmetricAlgebraι F)) ≫
            (Scheme.Modules.pullback g).map
              (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A).symm)) ≫
        ((Scheme.Modules.pullback g).map (eqToHom (QuasicoherentAlgebra.pullback_obj_X f A)) ≫
          (Scheme.Modules.pullbackComp g f).hom.app A.obj.X ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) =
      (e1 ≫ e2) ≫
        ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (symmetricAlgebraι F)) ≫
          (Scheme.Modules.pullbackComp g f).hom.app A.obj.X) ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm :=
    (congrArg (e1 ≫ ·) <|
      (Category.assoc _ _ _).trans <|
        congrArg (e2 ≫ ·) <|
          (Category.assoc _ _ _).trans <|
            congrArg (_ ≫ ·) <|
              (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ _) hmid3).trans (Category.id_comp _)).trans <|
      (Category.assoc _ _ _).symm.trans <| congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  exact (congrArg (fun k ↦ e1 ≫ k ≫ _) hinner).trans <|
    hStep.trans <| congrArg₂ (· ≫ ·) he12 (congrArg (· ≫ _) hnat)

private theorem pullbackSymAlgComp_rhs {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    let A := (symmetricAlgebra X).obj F
    let Fgf := (QuasicoherentSheaf.pullback g).obj ((QuasicoherentSheaf.pullback f).obj F)
    symmetricAlgebraι Fgf ≫
        ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F) ≫
          (pullbackSymmetricAlgebraIso (g ≫ f) F).inv).hom.hom.hom =
      eqToHom (QuasicoherentSheaf.pullbackComp_obj_obj g f F) ≫
        ((Scheme.Modules.pullbackComp g f).hom.app F.obj ≫
          (Scheme.Modules.pullback (g ≫ f)).map (symmetricAlgebraι F)) ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm := by
  intro A Fgf
  have hRHS1 :
      symmetricAlgebraι Fgf ≫
        ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F) ≫
          (pullbackSymmetricAlgebraIso (g ≫ f) F).inv).hom.hom.hom =
      (symmetricAlgebraι Fgf ≫
        ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).hom.hom.hom) ≫
        (pullbackSymmetricAlgebraIso (g ≫ f) F).inv.hom.hom.hom :=
    (Category.assoc _ _ _).symm
  have hsym := symmetricAlgebraι_naturality ((QuasicoherentSheaf.pullbackComp g f).hom.app F)
  have hgf := symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv (g ≫ f) F
  have hmid :
      eqToHom (QuasicoherentSheaf.pullback_obj_obj (g ≫ f) F).symm ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj (g ≫ f) F) =
      𝟙 ((Scheme.Modules.pullback (g ≫ f)).obj F.obj) :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hRHS2 :
      (((QuasicoherentSheaf.pullbackComp g f).hom.app F).hom ≫
          symmetricAlgebraι ((QuasicoherentSheaf.pullback (g ≫ f)).obj F)) ≫
        (pullbackSymmetricAlgebraIso (g ≫ f) F).inv.hom.hom.hom =
      (eqToHom (QuasicoherentSheaf.pullbackComp_obj_obj g f F) ≫
          (Scheme.Modules.pullbackComp g f).hom.app F.obj ≫
            eqToHom (QuasicoherentSheaf.pullback_obj_obj (g ≫ f) F).symm) ≫
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj (g ≫ f) F) ≫
          (Scheme.Modules.pullback (g ≫ f)).map (symmetricAlgebraι F) ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) :=
    (Category.assoc _ _ _).trans <|
      congrArg₂ (· ≫ ·) (QuasicoherentSheaf.pullbackComp_hom_app_hom g f F) hgf
  have hRHS3 :
      (eqToHom (QuasicoherentSheaf.pullbackComp_obj_obj g f F) ≫
          (Scheme.Modules.pullbackComp g f).hom.app F.obj ≫
            eqToHom (QuasicoherentSheaf.pullback_obj_obj (g ≫ f) F).symm) ≫
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj (g ≫ f) F) ≫
          (Scheme.Modules.pullback (g ≫ f)).map (symmetricAlgebraι F) ≫
            eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm) =
      eqToHom (QuasicoherentSheaf.pullbackComp_obj_obj g f F) ≫
        ((Scheme.Modules.pullbackComp g f).hom.app F.obj ≫
          (Scheme.Modules.pullback (g ≫ f)).map (symmetricAlgebraι F)) ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X (g ≫ f) A).symm :=
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) hmid).trans (Category.id_comp _)).trans
          (Category.assoc _ _ _).symm
  exact hRHS1.trans <| (congrArg (· ≫ _) hsym.symm).trans <| hRHS2.trans hRHS3

/-- Compatibility of `pullbackSymmetricAlgebraIso` with composition `g ≫ f`: pulling back
`Sym F` along `f` then `g` agrees with pulling back along `g ≫ f` through
`QuasicoherentSheaf.pullbackComp` and `QuasicoherentAlgebra.pullbackComp`. -/
theorem pullbackSymmetricAlgebraIso_inv_comp_pullbackComp {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).inv ≫
        (QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).inv ≫
          (QuasicoherentAlgebra.pullbackComp g f).hom.app ((symmetricAlgebra X).obj F) =
      (symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F) ≫
        (pullbackSymmetricAlgebraIso (g ≫ f) F).inv :=
  ObjectProperty.hom_ext _ <| symmetricAlgebra_hom_ext <|
    (pullbackSymAlgComp_lhs_step1 g f F).trans <|
      (pullbackSymAlgComp_lhs_step2 g f F).trans (pullbackSymAlgComp_rhs g f F).symm

/-- Forward form of composition coherence for `pullbackSymmetricAlgebraIso`. -/
theorem pullbackSymmetricAlgebraIso_hom_comp_pullbackComp {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    (QuasicoherentAlgebra.pullbackComp g f).hom.app ((symmetricAlgebra X).obj F) ≫
        (pullbackSymmetricAlgebraIso (g ≫ f) F).hom =
      (QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).hom ≫
        (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).hom ≫
          (symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F) := by
  have h := pullbackSymmetricAlgebraIso_inv_comp_pullbackComp g f F
  let u₁ := (QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).hom
  let u₂ := (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).hom
  let v₁ := (QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).inv
  let v₂ := (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).inv
  let c := (QuasicoherentAlgebra.pullbackComp g f).hom.app ((symmetricAlgebra X).obj F)
  let w := (pullbackSymmetricAlgebraIso (g ≫ f) F).hom
  have h1 := congrArg (fun k ↦ u₁ ≫ u₂ ≫ k ≫ w) h
  have hu2v2 : u₂ ≫ v₂ = 𝟙 _ := (pullbackSymmetricAlgebraIso g _).hom_inv_id
  have hu1v1 : u₁ ≫ v₁ = 𝟙 _ :=
    ((QuasicoherentAlgebra.pullback g).map_comp _ _).symm.trans <|
      (congrArg (QuasicoherentAlgebra.pullback g).map
        (pullbackSymmetricAlgebraIso f F).hom_inv_id).trans
        ((QuasicoherentAlgebra.pullback g).map_id _)
  have hL : u₁ ≫ u₂ ≫ (v₂ ≫ v₁ ≫ c) ≫ w = c ≫ w :=
    (congrArg (u₁ ≫ ·) <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) hu2v2).trans (Category.id_comp _))).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) hu1v1).trans (Category.id_comp _))
  have hR : u₁ ≫ u₂ ≫ ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F) ≫
      (pullbackSymmetricAlgebraIso (g ≫ f) F).inv) ≫ w =
      u₁ ≫ u₂ ≫ (symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F) :=
    congrArg (fun k ↦ u₁ ≫ u₂ ≫ k) <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullbackSymmetricAlgebraIso (g ≫ f) F).inv_hom_id).trans
          (Category.comp_id _)
  exact hL.symm.trans (h1.trans hR)

/-- Forward form of identity coherence for `pullbackSymmetricAlgebraIso`. -/
theorem pullbackSymmetricAlgebraIso_hom_comp_pullbackId {X : Scheme.{u}}
    (F : QuasicoherentSheaf X) :
    (QuasicoherentAlgebra.pullbackId X).inv.app ((symmetricAlgebra X).obj F) ≫
        (pullbackSymmetricAlgebraIso (𝟙 X) F).hom =
      (symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).inv.app F) := by
  have h := pullbackSymmetricAlgebraIso_inv_comp_pullbackId F
  let u₁ := (QuasicoherentAlgebra.pullbackId X).inv.app ((symmetricAlgebra X).obj F)
  let u₂ := (pullbackSymmetricAlgebraIso (𝟙 X) F).hom
  let v₁ := (QuasicoherentAlgebra.pullbackId X).hom.app ((symmetricAlgebra X).obj F)
  let v₂ := (pullbackSymmetricAlgebraIso (𝟙 X) F).inv
  let w := (symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).inv.app F)
  have h1 := congrArg (fun k ↦ u₁ ≫ u₂ ≫ k ≫ w) h
  have hL : u₁ ≫ u₂ ≫ (v₂ ≫ v₁) ≫ w = w :=
    (congrArg (u₁ ≫ ·) <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) (pullbackSymmetricAlgebraIso (𝟙 X) F).hom_inv_id).trans
              (Category.id_comp _))).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) ((QuasicoherentAlgebra.pullbackId X).inv_hom_id_app _)).trans
          (Category.id_comp _)
  have hsym_id : (symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).hom.app F) ≫ w =
      𝟙 _ :=
    ((symmetricAlgebra X).map_comp _ _).symm.trans <|
      (congrArg (symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).hom_inv_id_app F)).trans
        ((symmetricAlgebra X).map_id _)
  have hR : u₁ ≫ u₂ ≫ (symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).hom.app F) ≫ w =
      u₁ ≫ u₂ :=
    congrArg (u₁ ≫ ·) <| (congrArg (u₂ ≫ ·) hsym_id).trans (Category.comp_id u₂)
  exact hR.symm.trans (h1.symm.trans hL)

/-- **Cartesian square for base change of `Spec_X (Sym F)`.** For any morphism of schemes
`f : Y ⟶ X` and quasicoherent sheaf `F` on `X`, the square formed by
`relativeSpecSymmetricAlgebraPullbackFst f F` and the structure morphisms over `f` is a pullback
square. -/
theorem relativeSpecSymAlg_isPullback_pullbackFst {X Y : Scheme.{u}} (f : Y ⟶ X)
    (F : QuasicoherentSheaf X) :
    IsPullback (relativeSpecSymmetricAlgebraPullbackFst f F).left
      ((relativeSpec Y).obj (op ((symmetricAlgebra Y).obj
        ((QuasicoherentSheaf.pullback f).obj F)))).hom
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).hom f := by
  let e := (MorphismProperty.Over.forget _ _ Y).mapIso
    ((relativeSpecSymmetricAlgebraBaseChangeIso f).app (op F))
  have hpb : IsPullback
      (Limits.pullback.fst ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).hom f)
      (Limits.pullback.snd ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).hom f)
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).hom f :=
    IsPullback.of_hasPullback _ f
  have hinv_hom : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg (·.left) e.inv_hom_id
  refine IsPullback.of_iso hpb ((Over.forget Y).mapIso e).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact ((congrArg (e.inv.left ≫ ·)
      (relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst f F).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) hinv_hom).trans <|
          (Category.id_comp _).trans (Category.comp_id _).symm).symm
  · exact ((MorphismProperty.Over.w
      ((relativeSpecSymmetricAlgebraBaseChangeIso f).inv.app (op F))).trans
        (Category.comp_id _).symm).symm

/-- **Composition compatibility of the projection `relativeSpecSymmetricAlgebraPullbackFst`.**
For `g : Z ⟶ Y`, `f : Y ⟶ X`, and `F : QuasicoherentSheaf X`, the base-change projection for
`g ≫ f` factors through `QuasicoherentSheaf.pullbackComp g f` followed by the projections for `g`
and `f`. -/
theorem relativeSpecSymAlg_baseChange_pullbackFst_comp {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    (relativeSpecSymmetricAlgebraPullbackFst (g ≫ f) F).left =
      CommMon.relativeSpecMap
          ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).hom ≫
        (relativeSpecSymmetricAlgebraPullbackFst g ((QuasicoherentSheaf.pullback f).obj F)).left ≫
          (relativeSpecSymmetricAlgebraPullbackFst f F).left := by
  rw [relativeSpecSymmetricAlgebraPullbackFst_left, relativeSpecSymmetricAlgebraPullbackFst_left,
    relativeSpecSymmetricAlgebraPullbackFst_left, relativeSpecPullbackFst_comp]
  have hnat := relativeSpecMap_pullback_map_relativeSpecPullbackFst
    ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)) g
    (pullbackSymmetricAlgebraIso f F).hom
  have hcoh := pullbackSymmetricAlgebraIso_hom_comp_pullbackComp g f F
  calc
    CommMon.relativeSpecMap (pullbackSymmetricAlgebraIso (g ≫ f) F).hom.hom ≫
        CommMon.relativeSpecMap
          ((QuasicoherentAlgebra.pullbackComp g f).hom.app ((symmetricAlgebra X).obj F)).hom ≫
        relativeSpecPullbackFst
          ((QuasicoherentAlgebra.pullback f).obj ((symmetricAlgebra X).obj F)) g ≫
        relativeSpecPullbackFst ((symmetricAlgebra X).obj F) f
      = (CommMon.relativeSpecMap (pullbackSymmetricAlgebraIso (g ≫ f) F).hom.hom ≫
          CommMon.relativeSpecMap
            ((QuasicoherentAlgebra.pullbackComp g f).hom.app ((symmetricAlgebra X).obj F)).hom) ≫
        relativeSpecPullbackFst
          ((QuasicoherentAlgebra.pullback f).obj ((symmetricAlgebra X).obj F)) g ≫
        relativeSpecPullbackFst ((symmetricAlgebra X).obj F) f := by
          simp only [Category.assoc]
    _ = CommMon.relativeSpecMap
          ((QuasicoherentAlgebra.pullbackComp g f).hom.app ((symmetricAlgebra X).obj F) ≫
            (pullbackSymmetricAlgebraIso (g ≫ f) F).hom).hom ≫
        relativeSpecPullbackFst
          ((QuasicoherentAlgebra.pullback f).obj ((symmetricAlgebra X).obj F)) g ≫
        relativeSpecPullbackFst ((symmetricAlgebra X).obj F) f := by
          rw [ObjectProperty.FullSubcategory.comp_hom, CommMon.relativeSpecMap_comp]
    _ = CommMon.relativeSpecMap
          ((QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).hom ≫
            (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).hom ≫
            (symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).hom ≫
        relativeSpecPullbackFst
          ((QuasicoherentAlgebra.pullback f).obj ((symmetricAlgebra X).obj F)) g ≫
        relativeSpecPullbackFst ((symmetricAlgebra X).obj F) f := by
          rw [hcoh]
    _ = CommMon.relativeSpecMap
          ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).hom ≫
        CommMon.relativeSpecMap
          (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).hom.hom ≫
        (CommMon.relativeSpecMap
            ((QuasicoherentAlgebra.pullback g).map (pullbackSymmetricAlgebraIso f F).hom).hom ≫
          relativeSpecPullbackFst ((QuasicoherentAlgebra.pullback f).obj
            ((symmetricAlgebra X).obj F)) g) ≫
        relativeSpecPullbackFst ((symmetricAlgebra X).obj F) f := by
          simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.relativeSpecMap_comp,
            Category.assoc]
    _ = CommMon.relativeSpecMap
          ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).hom ≫
        CommMon.relativeSpecMap
          (pullbackSymmetricAlgebraIso g ((QuasicoherentSheaf.pullback f).obj F)).hom.hom ≫
        relativeSpecPullbackFst
          ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)) g ≫
        CommMon.relativeSpecMap (pullbackSymmetricAlgebraIso f F).hom.hom ≫
        relativeSpecPullbackFst ((symmetricAlgebra X).obj F) f := by
          rw [hnat, Category.assoc]
    _ = _ := congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

/-- **Functoriality of `relativeSpecSymmetricAlgebraBaseChangeIso` under composition `g ≫ f`.**
The base-change isomorphism for `g ≫ f` is the composite of the comparison for
`QuasicoherentSheaf.pullbackComp g f`, the base-change isomorphisms for `g` and `f`, and the
canonical pullback-composition isomorphism `baseChangeAffineSchemeOverCompIso g f`. -/
theorem relativeSpecSymAlg_baseChange_functorial {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    (relativeSpecSymmetricAlgebraBaseChangeIso (g ≫ f)).hom.app (op F) =
      (relativeSpec Z).map ((symmetricAlgebra Z).map
          ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).op ≫
        (relativeSpecSymmetricAlgebraBaseChangeIso g).hom.app
          (op ((QuasicoherentSheaf.pullback f).obj F)) ≫
        (baseChangeAffineSchemeOver g).map
          ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app (op F)) ≫
        (baseChangeAffineSchemeOverCompIso g f
          ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))).inv := by
  let A := (symmetricAlgebra X).obj F
  let V := (relativeSpec X).obj (op A)
  let e := baseChangeAffineSchemeOverCompIso g f V
  have hfst : e.inv.left ≫ Limits.pullback.fst V.hom (g ≫ f) =
      Limits.pullback.fst (Limits.pullback.snd V.hom f) g ≫ Limits.pullback.fst V.hom f :=
    pullbackLeftPullbackSndIso_hom_fst V.hom f g
  have hsnd : e.inv.left ≫ Limits.pullback.snd V.hom (g ≫ f) =
      Limits.pullback.snd (Limits.pullback.snd V.hom f) g :=
    pullbackLeftPullbackSndIso_hom_snd V.hom f g
  let r := CommMon.relativeSpecMap
    ((symmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp g f).hom.app F)).hom
  let s₁ := ((relativeSpecSymmetricAlgebraBaseChangeIso g).hom.app
    (op ((QuasicoherentSheaf.pullback f).obj F))).left
  let s₂ := ((baseChangeAffineSchemeOver g).map
    ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app (op F))).left
  let s₃ := e.inv.left
  apply MorphismProperty.Over.Hom.ext
  apply Limits.pullback.hom_ext
  · refine (relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst (g ≫ f) F).trans
      ((relativeSpecSymAlg_baseChange_pullbackFst_comp g f F).trans (Eq.symm ?_))
    change (r ≫ s₁ ≫ s₂ ≫ s₃) ≫ Limits.pullback.fst V.hom (g ≫ f) = _
    calc
      (r ≫ s₁ ≫ s₂ ≫ s₃) ≫ Limits.pullback.fst V.hom (g ≫ f)
        = r ≫ s₁ ≫ s₂ ≫ s₃ ≫ Limits.pullback.fst V.hom (g ≫ f) :=
          (Category.assoc _ _ _).trans <| congrArg (r ≫ ·) <|
            (Category.assoc _ _ _).trans <| congrArg (s₁ ≫ ·) (Category.assoc _ _ _)
      _ = r ≫ s₁ ≫ (s₂ ≫ Limits.pullback.fst (Limits.pullback.snd V.hom f) g) ≫
            Limits.pullback.fst V.hom f :=
          congrArg (fun k ↦ r ≫ s₁ ≫ k) <|
            (congrArg (s₂ ≫ ·) hfst).trans (Category.assoc _ _ _).symm
      _ = r ≫ (s₁ ≫ Limits.pullback.fst _ g) ≫
            ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app (op F)).left ≫
              Limits.pullback.fst V.hom f :=
          congrArg (r ≫ ·) <|
            (congrArg (fun k ↦ s₁ ≫ k ≫ Limits.pullback.fst V.hom f)
              (baseChangeAffineSchemeOver_map_left_fst g
                ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app (op F)))).trans <|
              (congrArg (s₁ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = _ := congrArg₂ (fun x y ↦ r ≫ x ≫ y)
          (relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst g _)
          (relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst f F)
  · have hL : ((relativeSpecSymmetricAlgebraBaseChangeIso (g ≫ f)).hom.app (op F)).left ≫
        Limits.pullback.snd V.hom (g ≫ f) =
        ((relativeSpec Z).obj (op ((symmetricAlgebra Z).obj
          ((QuasicoherentSheaf.pullback (g ≫ f)).obj F)))).hom :=
      MorphismProperty.Over.w ((relativeSpecSymmetricAlgebraBaseChangeIso (g ≫ f)).hom.app (op F))
    refine hL.trans (Eq.symm ?_)
    change (r ≫ s₁ ≫ s₂ ≫ s₃) ≫ Limits.pullback.snd V.hom (g ≫ f) = _
    calc
      (r ≫ s₁ ≫ s₂ ≫ s₃) ≫ Limits.pullback.snd V.hom (g ≫ f)
        = r ≫ s₁ ≫ s₂ ≫ s₃ ≫ Limits.pullback.snd V.hom (g ≫ f) :=
          (Category.assoc _ _ _).trans <| congrArg (r ≫ ·) <|
            (Category.assoc _ _ _).trans <| congrArg (s₁ ≫ ·) (Category.assoc _ _ _)
      _ = r ≫ s₁ ≫ Limits.pullback.snd _ g :=
          congrArg (fun k ↦ r ≫ s₁ ≫ k) <|
            (congrArg (s₂ ≫ ·) hsnd).trans
              (baseChangeAffineSchemeOver_map_left_snd g
                ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app (op F)))
      _ = r ≫ ((relativeSpec Z).obj (op ((symmetricAlgebra Z).obj
            ((QuasicoherentSheaf.pullback g).obj
              ((QuasicoherentSheaf.pullback f).obj F))))).hom :=
          congrArg (r ≫ ·) <| MorphismProperty.Over.w
            ((relativeSpecSymmetricAlgebraBaseChangeIso g).hom.app
              (op ((QuasicoherentSheaf.pullback f).obj F)))
      _ = _ := CommMon.relativeSpecMap_relativeSpecToBase _

/-- **Identity coherence for `relativeSpecSymmetricAlgebraBaseChangeIso`.**
Along the identity `𝟙 X`, the base-change projection `relativeSpecSymmetricAlgebraPullbackFst (𝟙 X)`
and the composite of `relativeSpecSymmetricAlgebraBaseChangeIso (𝟙 X)` with `pullback.fst` both
coincide with `Spec_X (Sym ((QuasicoherentSheaf.pullbackId X).inv.app F))`. -/
theorem relativeSpecSymAlg_baseChange_idIso {X : Scheme.{u}} (F : QuasicoherentSheaf X) :
    (relativeSpecSymmetricAlgebraPullbackFst (𝟙 X) F).left =
        CommMon.relativeSpecMap
          ((symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).inv.app F)).hom ∧
      ((relativeSpecSymmetricAlgebraBaseChangeIso (𝟙 X)).hom.app (op F)).left ≫
          Limits.pullback.fst ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).hom (𝟙 X) =
        ((relativeSpec X).map
          ((symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).inv.app F)).op).left := by
  have hfst : (relativeSpecSymmetricAlgebraPullbackFst (𝟙 X) F).left =
      CommMon.relativeSpecMap
        ((symmetricAlgebra X).map ((QuasicoherentSheaf.pullbackId X).inv.app F)).hom := by
    rw [relativeSpecSymmetricAlgebraPullbackFst_left, relativeSpecPullbackFst_id,
      ← CommMon.relativeSpecMap_comp, ← ObjectProperty.FullSubcategory.comp_hom,
      pullbackSymmetricAlgebraIso_hom_comp_pullbackId]
  refine ⟨hfst, ?_⟩
  rw [relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst, hfst]
  rfl

/-- **Base-change compatibility for `relativeSpecSymmetricAlgebraPullbackHomEquiv`.**
For `f : Y ⟶ X`, `F : QuasicoherentSheaf X`, `T : Over Y`, and a morphism
`t : T ⟶ Y ×_X Spec_X (Sym F)` over `Y`, passing across
`(relativeSpecSymmetricAlgebraBaseChangeIso f).inv` and taking its linear functional agrees, via
`Scheme.Modules.pullbackComp T.hom f`, with the linear functional of the projected point
`t.left ≫ pullback.fst _ f` over `X`. -/
theorem relativeSpecSymAlg_pullbackHomEquiv_baseChange_compat {X Y : Scheme.{u}} (f : Y ⟶ X)
    (F : QuasicoherentSheaf X) (T : Over Y)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((baseChangeAffineSchemeOver f).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))) :
    let V := (relativeSpec X).obj (op ((symmetricAlgebra X).obj F))
    relativeSpecSymmetricAlgebraPullbackHomEquiv F ((Over.map f).obj T)
        (Over.homMk (V := (MorphismProperty.Over.forget _ _ X).obj V)
          (t.left ≫ Limits.pullback.fst V.hom f)
          ((Category.assoc _ _ _).trans <|
            (congrArg (t.left ≫ ·) (Limits.pullback.condition (f := V.hom) (g := f))).trans <|
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (Over.w t)))) =
      (Scheme.Modules.pullbackComp T.hom f).inv.app F.obj ≫
        (Scheme.Modules.pullback T.hom).map
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((QuasicoherentSheaf.pullback f).obj F) T
          (t ≫ (MorphismProperty.Over.forget _ _ Y).map
            ((relativeSpecSymmetricAlgebraBaseChangeIso f).inv.app (op F))) := by
  intro V
  let t' := t ≫ (MorphismProperty.Over.forget _ _ Y).map
    ((relativeSpecSymmetricAlgebraBaseChangeIso f).inv.app (op F))
  have hinv : ((relativeSpecSymmetricAlgebraBaseChangeIso f).inv.app (op F)).left ≫
      ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app (op F)).left = 𝟙 _ :=
    congrArg (·.left) ((relativeSpecSymmetricAlgebraBaseChangeIso f).inv_hom_id_app (op F))
  have hpt : Over.homMk (V := (MorphismProperty.Over.forget _ _ X).obj V)
      (t.left ≫ Limits.pullback.fst V.hom f)
      ((Category.assoc _ _ _).trans <|
        (congrArg (t.left ≫ ·) (Limits.pullback.condition (f := V.hom) (g := f))).trans <|
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (Over.w t))) =
      (Over.map f).map t' ≫ relativeSpecSymmetricAlgebraPullbackFst f F := by
    apply Over.OverMorphism.ext
    change t.left ≫ Limits.pullback.fst V.hom f =
      (t.left ≫ ((relativeSpecSymmetricAlgebraBaseChangeIso f).inv.app (op F)).left) ≫
        (relativeSpecSymmetricAlgebraPullbackFst f F).left
    refine Eq.symm ?_
    exact (Category.assoc _ _ _).trans <|
      (congrArg (t.left ≫ ·) <|
        (congrArg (_ ≫ ·)
          (relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst f F).symm).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) hinv).trans (Category.id_comp _))
  exact (congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv F ((Over.map f).obj T)) hpt).trans
    (relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst
      f F t')

/-- **Base-change compatibility for `relativeSpecSymmetricAlgebraHomIso`.**
The functor-of-points natural isomorphism `relativeSpecSymmetricAlgebraHomIso` intertwines the
base-change projection `relativeSpecSymmetricAlgebraPullbackFst` with the pullback–pushforward
adjunction transpose along `f : Y ⟶ X`. -/
theorem relativeSpecSymAlg_homIso_baseChange_compat {X Y : Scheme.{u}} (f : Y ⟶ X)
    (F : QuasicoherentSheaf X) (T : Over Y)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F))))) :
    ((relativeSpecSymmetricAlgebraHomIso X).hom.app (op F)).app (op ((Over.map f).obj T))
        ((Over.map f).map t ≫ relativeSpecSymmetricAlgebraPullbackFst f F) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm ≫
            ((relativeSpecSymmetricAlgebraHomIso Y).hom.app
              (op ((QuasicoherentSheaf.pullback f).obj F))).app (op T) t) ≫
        (Scheme.Modules.pushforwardComp T.hom f).hom.app _ := by
  rw [relativeSpecSymmetricAlgebraHomIso_hom_app_app,
    relativeSpecSymmetricAlgebraHomIso_hom_app_app]
  exact relativeSpecSymmetricAlgebraHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst f F t

/-- **Section adjunction compatibility for free sheaves and linear functionals.**
For a finite index type `I` and a scheme `T` over `X`:
1. the affine-space coordinates of a point of `Spec_X (Sym 𝒪_X^I)` via
   `relativeSpecSymmetricAlgebraFreeIso` match `T.hom.freeHomPushforwardEquiv I` applied to
   `relativeSpecSymmetricAlgebraHomIso`;
2. `relativeSpecSymmetricAlgebraPullbackHomEquiv` is the pullback–pushforward adjunction transpose
   of `relativeSpecSymmetricAlgebraHomIso`. -/
theorem relativeSpecSymAlg_free_section_adjunction_compat {X : Scheme.{u}}
    (I : Type u) [Finite I] (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    AffineSpace.homAsOverEquiv (S := X) T
        (t ≫ (MorphismProperty.Over.forget _ _ X).map
          (relativeSpecSymmetricAlgebraFreeIso X I).hom) =
      T.hom.freeHomPushforwardEquiv I
        (((relativeSpecSymmetricAlgebraHomIso X).hom.app (op (QuasicoherentSheaf.free X I))).app
          (op T) t) ∧
      relativeSpecSymmetricAlgebraPullbackHomEquiv (QuasicoherentSheaf.free X I) T t =
        ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _).symm
          (((relativeSpecSymmetricAlgebraHomIso X).hom.app (op (QuasicoherentSheaf.free X I))).app
            (op T) t) := by
  refine ⟨?_, ?_⟩
  · rw [homAsOverEquiv_comp_relativeSpecSymmetricAlgebraFreeIso_hom I T t,
      relativeSpecSymmetricAlgebraFreeHomEquiv_apply,
      relativeSpecSymmetricAlgebraHomIso_hom_app_app]
  · exact (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply _ T t).trans <|
      congrArg _ (relativeSpecSymmetricAlgebraHomIso_hom_app_app
        (op (QuasicoherentSheaf.free X I)) (op T) t).symm

/-! ### 2. Serre's conditions `(R_k)` and `(S_k)`: locality, monotonicity, stalk depth,
  étale & flat descent -/

/-- For an open immersion `f : U ⟶ X`, a sheaf of `𝒪_X`-modules `F`, and a point `u : U`, the
stalk `(F.restrict f)_u` is isomorphic to `F_{f u}` as an `𝒪_{X, f u}`-module (where `𝒪_{X, f u}`
acts on `(F.restrict f)_u` via the ring isomorphism `f.stalkMap u`). -/
private def restrictStalkLinearEquiv {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (F : X.Modules) (u : U) :
    let : Module (X.presheaf.stalk (f u)) ((F.restrict f).presheaf.stalk u) :=
      Module.compHom _ (f.stalkMap u).hom
    (F.restrict f).presheaf.stalk u ≃ₗ[X.presheaf.stalk (f u)] F.presheaf.stalk (f u) := by
  let : Module (X.presheaf.stalk (f u)) ((F.restrict f).presheaf.stalk u) :=
    Module.compHom _ (f.stalkMap u).hom
  let φ : (F.restrict f).presheaf.stalk u ≅ F.presheaf.stalk (f u) :=
    (Scheme.Modules.restrictStalkNatIso f u).app F
  refine LinearEquiv.ofBijective
    { toFun := φ.hom.hom
      map_add' := map_add φ.hom.hom
      map_smul' := fun r m ↦ ?_ }
    ⟨(ConcreteCategory.bijective_of_isIso φ.hom).1, (ConcreteCategory.bijective_of_isIso φ.hom).2⟩
  obtain ⟨W, huW, s, rfl⟩ := (F.restrict f).presheaf.exists_germ_eq m
  obtain ⟨V, hfuV, a, rfl⟩ := X.presheaf.exists_germ_eq r
  let W' : U.Opens := W ⊓ f ⁻¹ᵁ V
  have huW' : u ∈ W' := ⟨huW, hfuV⟩
  have hW'W : W' ≤ W := inf_le_left
  have hW'V : f ''ᵁ W' ≤ V := (f.opensFunctor.monotone inf_le_right).trans (f.image_preimage_le V)
  let s' : Γ(F.restrict f, W') := (F.restrict f).presheaf.map (homOfLE hW'W).op s
  let a' : Γ(X, f ''ᵁ W') := X.presheaf.map (homOfLE hW'V).op a
  have hm : (F.restrict f).presheaf.germ W u huW s =
      (F.restrict f).presheaf.germ W' u huW' s' := by
    dsimp only [s']
    exact ((F.restrict f).presheaf.germ_res_apply (homOfLE hW'W) u huW' s).symm
  have hr : X.presheaf.germ V (f u) hfuV a =
      X.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ a' := by
    dsimp only [a']
    exact (X.presheaf.germ_res_apply (homOfLE hW'V) (f u) ⟨u, huW', rfl⟩ a).symm
  rw [hm, hr]
  change φ.hom.hom (f.stalkMap u (X.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ a') •
      (F.restrict f).presheaf.germ W' u huW' s') =
    X.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ a' •
      φ.hom.hom ((F.restrict f).presheaf.germ W' u huW' s')
  have hle : W' ≤ f ⁻¹ᵁ (f ''ᵁ W') := le_of_eq (f.preimage_image_eq W').symm
  have hstalk : f.stalkMap u (X.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ a') =
      U.presheaf.germ W' u huW' ((f.appIso W').hom a') := by
    have h1 := Scheme.Hom.germ_stalkMap_apply f (f ''ᵁ W') u (hle huW') a'
    have h2 : U.presheaf.germ (f ⁻¹ᵁ (f ''ᵁ W')) u (hle huW')
        (f.app (f ''ᵁ W') a') =
        U.presheaf.germ W' u huW'
          (U.presheaf.map (homOfLE hle).op (f.app (f ''ᵁ W') a')) :=
      (U.presheaf.germ_res_apply (homOfLE hle) u huW' _).symm
    rw [h1, h2]
    congr 1
    exact ConcreteCategory.congr_hom (f.appIso_hom' W').symm a'
  rw [hstalk, ← (F.restrict f).germ_smul u W' huW']
  have hgerm_φ : ∀ x : Γ(F.restrict f, W'),
      φ.hom.hom ((F.restrict f).presheaf.germ W' u huW' x) =
        F.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ x := fun x ↦
    ConcreteCategory.congr_hom (Scheme.Modules.germ_restrictStalkNatIso_hom_app f u F huW') x
  rw [hgerm_φ, hgerm_φ]
  let s'' : Γ(F, f ''ᵁ W') := s'
  have hsmul : (((f.appIso W').hom a' : Γ(U, W')) • s' : Γ(F, f ''ᵁ W')) = a' • s'' := by
    change ((f.appIso W').inv ((f.appIso W').hom a')) • s'' = a' • s''
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  change F.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩
      ((((f.appIso W').hom a' : Γ(U, W')) • s' : Γ(F, f ''ᵁ W'))) =
    X.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ a' •
      F.presheaf.germ (f ''ᵁ W') (f u) ⟨u, huW', rfl⟩ s''
  rw [hsmul, F.germ_smul (f u) (f ''ᵁ W') ⟨u, huW', rfl⟩]

/-- Stalk support dimension and stalk depth of a module sheaf are invariant under restriction along
any open immersion `f : U ⟶ X`, with no Noetherian or finiteness hypotheses. -/
private theorem supportDim_and_depth_restrict_stalk {U X : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] (F : X.Modules) (u : U) :
    Module.supportDim (U.presheaf.stalk u) ((F.restrict f).presheaf.stalk u) =
        Module.supportDim (X.presheaf.stalk (f u)) (F.presheaf.stalk (f u)) ∧
      depth (ModuleCat.of (U.presheaf.stalk u) ((F.restrict f).presheaf.stalk u)) =
        depth (ModuleCat.of (X.presheaf.stalk (f u)) (F.presheaf.stalk (f u))) := by
  have hiso : IsIso (f.stalkMap u) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance).2 u
  let R := X.presheaf.stalk (f u)
  let S := U.presheaf.stalk u
  let N := (F.restrict f).presheaf.stalk u
  let : Algebra R S := (f.stalkMap u).hom.toAlgebra
  let : Module R N := Module.compHom N (f.stalkMap u).hom
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have hbij : Function.Bijective (algebraMap R S) :=
    ConcreteCategory.bijective_of_isIso (f.stalkMap u)
  let e : N ≃ₗ[R] F.presheaf.stalk (f u) := restrictStalkLinearEquiv f F u
  refine ⟨?_, ?_⟩
  · rw [← Module.supportDim_eq_of_surjective (R := R) (S := S) hbij.2,
      Module.supportDim_eq_of_equiv e]
  · rw [← depth_eq_depth_of_bijective (R := R) (T := S) (M := N) hbij,
      depth_eq_of_linearEquiv e]

/-- **Open-immersion heredity of `Scheme.Modules.SatisfiesSerreS`.**
For any open immersion `f : U ⟶ X` and any sheaf of `𝒪_X`-modules `F` (with no Noetherian
assumptions), if `F` satisfies Serre's condition `(S_n)`, then so does its restriction
`F.restrict f`. -/
theorem serreCondition_modules_of_isOpenImmersion {n : ℕ} {U X : Scheme.{u}}
    (f : U ⟶ X) [IsOpenImmersion f] {F : X.Modules} (hF : F.SatisfiesSerreS n) :
    (F.restrict f).SatisfiesSerreS n := fun u ↦ by
  obtain ⟨hsupp, hdepth⟩ := supportDim_and_depth_restrict_stalk f F u
  rw [hsupp, hdepth]
  exact hF (f u)

/-- **Zariski locality of `Scheme.Modules.SatisfiesSerreS` on open covers.**
For any open cover `𝒰` of a scheme `X` and any sheaf of `𝒪_X`-modules `F`, `F` satisfies `(S_n)`
if and only if every restriction `F.restrict (𝒰.f i)` satisfies `(S_n)`. -/
theorem serreCondition_modules_iff_openCover {n : ℕ} {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (F : X.Modules) :
    F.SatisfiesSerreS n ↔ ∀ i, (F.restrict (𝒰.f i)).SatisfiesSerreS n := by
  refine ⟨fun h i ↦ serreCondition_modules_of_isOpenImmersion (𝒰.f i) h, fun h x ↦ ?_⟩
  obtain ⟨u, hu⟩ := 𝒰.covers x
  rw [← hu]
  obtain ⟨hsupp, hdepth⟩ := supportDim_and_depth_restrict_stalk (𝒰.f (𝒰.idx x)) F u
  rw [← hsupp, ← hdepth]
  exact h (𝒰.idx x) u

/-- **Index monotonicity and open-subscheme heredity for `(R_k)` and `(S_k)`.**
For `m ≤ n`, an open immersion `f : U ⟶ X`, and an `𝒪_X`-module `F`:
1. `(R_n)` on `X` implies `(R_m)` on `U`;
2. `(S_n)` on `X` implies `(S_m)` on `U`;
3. `(S_n)` on `F` implies `(S_m)` on `F.restrict f`. -/
theorem serreCondition_mono_index_and_openRestrict {m n : ℕ} (hmn : m ≤ n)
    {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] (F : X.Modules) :
    (X.SatisfiesSerreR n → U.SatisfiesSerreR m) ∧
      (X.SatisfiesSerreS n → U.SatisfiesSerreS m) ∧
      (F.SatisfiesSerreS n → (F.restrict f).SatisfiesSerreS m) :=
  ⟨fun hR ↦ (hR.mono hmn).of_isOpenImmersion f,
    fun hS ↦ (hS.mono hmn).of_isOpenImmersion f,
    fun hF ↦ serreCondition_modules_of_isOpenImmersion f (hF.mono hmn)⟩

/-- **Unified open-cover and affine-open criteria for `(R_n)` and `(S_n)`.**
On a scheme `X` with open cover `𝒰`:
1. `X.SatisfiesSerreR n` is equivalent both to `(R_n)` on each `𝒰.X i` and to
   `Ring.SatisfiesSerreR n` on every affine-open section ring `Γ(X, U)`;
2. `X.SatisfiesSerreS n` is equivalent both to `(S_n)` on each `𝒰.X i`, to
   `Module.SatisfiesSerreS n` on every affine-open section ring `Γ(X, U)`, and to `(S_n)` for
   `SheafOfModules.unit X.ringCatSheaf`. -/
theorem serreCondition_openCover_and_affineOpens_iff {n : ℕ} {X : Scheme.{u}}
    (𝒰 : X.OpenCover) :
    (X.SatisfiesSerreR n ↔ ∀ i, (𝒰.X i).SatisfiesSerreR n) ∧
      (X.SatisfiesSerreR n ↔ ∀ U : X.affineOpens, Ring.SatisfiesSerreR n Γ(X, U)) ∧
      (X.SatisfiesSerreS n ↔ ∀ i, (𝒰.X i).SatisfiesSerreS n) ∧
      (X.SatisfiesSerreS n ↔ ∀ U : X.affineOpens, Module.SatisfiesSerreS n Γ(X, U) Γ(X, U)) ∧
      (X.SatisfiesSerreS n ↔
        Scheme.Modules.SatisfiesSerreS n (X := X) (SheafOfModules.unit X.ringCatSheaf)) :=
  ⟨Scheme.satisfiesSerreR_iff_openCover 𝒰,
    Scheme.satisfiesSerreR_iff_forall_affineOpens,
    Scheme.satisfiesSerreS_iff_openCover 𝒰,
    Scheme.satisfiesSerreS_iff_forall_affineOpens,
    Scheme.satisfiesSerreS_iff_satisfiesSerreS_unit⟩

/-- **Stalk depth and quasicoherent stalk localization compatibility on affine opens.**
For an affine open `U` of `X`, a point `x : U`, and a quasicoherent `𝒪_X`-module `M`, let
`p = (hU.primeIdealOf x).asIdeal`:
1. The stalk depth of `𝒪_{X, x}` matches both `IsAffineOpen.depth_stalk_eq_depth_localization` and
   `Scheme.Hom.depth_stalk_eq_depth_localization` along `hU.fromSpec`.
2. Both the stalk support dimension and stalk depth of `M_x` over `𝒪_{X, x}` equal those of the
   prime localization `LocalizedModule p.primeCompl Γ(M, U)` over `Localization.AtPrime p`. -/
theorem serreCondition_depth_stalk_localization_compat {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) (M : X.Modules) [M.IsQuasicoherent] :
    let p := (hU.primeIdealOf x).asIdeal
    depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) =
        depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) ∧
      depth (ModuleCat.of (X.presheaf.stalk (hU.fromSpec (hU.primeIdealOf x)))
          (X.presheaf.stalk (hU.fromSpec (hU.primeIdealOf x)))) =
        depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) ∧
      Module.supportDim (X.presheaf.stalk x) (M.presheaf.stalk x) =
        Module.supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl Γ(M, U)) ∧
      depth (ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x)) =
        depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl Γ(M, U))) := by
  intro p
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk x
  have : IsLocalizedModule p.primeCompl (M.germₗ x) := M.isLocalizedModule_germₗ x hU
  let A := Localization.AtPrime p
  let B := X.presheaf.stalk x
  let N := M.presheaf.stalk x
  let e : A ≃ₐ[Γ(X, U)] B := IsLocalization.algEquiv p.primeCompl A B
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  have : IsScalarTower Γ(X, U) A B := IsScalarTower.of_algHom e.toAlgHom
  have : IsScalarTower Γ(X, U) A N := IsScalarTower.to₁₂₄ Γ(X, U) A B N
  let l : LocalizedModule p.primeCompl Γ(M, U) ≃ₗ[A] N :=
    (IsLocalizedModule.iso p.primeCompl (M.germₗ x)).extendScalarsOfIsLocalization p.primeCompl A
  refine ⟨hU.depth_stalk_eq_depth_localization x,
    hU.fromSpec.depth_stalk_eq_depth_localization (hU.primeIdealOf x), ?_, ?_⟩
  · exact Module.supportDim_eq_of_isLocalizedModule p.primeCompl B (M.germₗ x)
  · rw [← depth_eq_depth_of_bijective (R := A) (T := B) (M := N) e.bijective,
      depth_eq_of_linearEquiv l.symm]

/-- **Étale ascent and open-restriction heredity for `(R_n)` and `(S_n)`.**
Given an étale morphism `f : Y ⟶ X` into a locally Noetherian scheme `X` and an open immersion
`j : U ⟶ Y`, `(R_n)` and `(S_n)` ascend along `f` and restrict to `U`. -/
theorem serreCondition_of_etale_and_openRestrict {n : ℕ} {U Y X : Scheme.{u}}
    [IsLocallyNoetherian X] (f : Y ⟶ X) [Etale f] (j : U ⟶ Y) [IsOpenImmersion j] :
    (X.SatisfiesSerreR n → Y.SatisfiesSerreR n ∧ U.SatisfiesSerreR n) ∧
      (X.SatisfiesSerreS n → Y.SatisfiesSerreS n ∧ U.SatisfiesSerreS n) :=
  ⟨fun hR ↦ ⟨hR.of_etale f, (hR.of_etale f).of_isOpenImmersion j⟩,
    fun hS ↦ ⟨hS.of_etale f, (hS.of_etale f).of_isOpenImmersion j⟩⟩

/-- **Flat surjective descent for `(R_n)` and `(S_n)` with Serre criteria.**
For a flat surjective morphism `f : Y ⟶ X` of locally Noetherian schemes, `(R_n)` and `(S_n)`
descend from `Y` to `X`; in particular, reducedness `(R_0) + (S_1)` and normality `(R_1) + (S_2)`
descend along `f`. -/
theorem serreCondition_of_flat_surjective_descend {n : ℕ} {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [Flat f] [Surjective f] :
    (Y.SatisfiesSerreR n → X.SatisfiesSerreR n) ∧
      (Y.SatisfiesSerreS n → X.SatisfiesSerreS n) ∧
      (IsReduced Y → IsReduced X) ∧
      (TauCeti.AlgebraicGeometry.IsNormalScheme Y →
        TauCeti.AlgebraicGeometry.IsNormalScheme X) := by
  refine ⟨fun hR ↦ hR.of_flat_of_surjective f, fun hS ↦ hS.of_flat_of_surjective f,
    fun hRed ↦ ?_, fun hNorm ↦ ?_⟩
  · rw [Scheme.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one] at hRed ⊢
    exact ⟨hRed.1.of_flat_of_surjective f, hRed.2.of_flat_of_surjective f⟩
  · rw [Scheme.isNormalScheme_iff_satisfiesSerreR_one_and_satisfiesSerreS_two] at hNorm ⊢
    exact ⟨hNorm.1.of_flat_of_surjective f, hNorm.2.of_flat_of_surjective f⟩

/-! ### 3. Regularity and Serre conditions for affine spaces and free symmetric algebras -/

/-- **Regularity and Serre conditions for affine space over a regular base.**
If `X` is a regular scheme and `I` is a finite index type, then `𝔸(I; X)` is regular (by
`IsRegular.of_smooth`), locally Noetherian, Cohen--Macaulay, and satisfies `(R_k)` and `(S_k)`
for all `k : ℕ`. -/
theorem serreCondition_affineSpace_of_isRegular {X : Scheme.{u}}
    [TauCeti.AlgebraicGeometry.IsRegular X] (I : Type u) [Finite I] :
    TauCeti.AlgebraicGeometry.IsRegular 𝔸(I; X) ∧
      𝔸(I; X).IsCohenMacaulay ∧
      (∀ k : ℕ, 𝔸(I; X).SatisfiesSerreR k) ∧
      (∀ k : ℕ, 𝔸(I; X).SatisfiesSerreS k) := by
  have : SmoothOfRelativeDimension (Nat.card I) (𝔸(I; X) ↘ X) :=
    AffineSpace.smoothOfRelativeDimension I X
  have : Smooth (𝔸(I; X) ↘ X) := inferInstance
  have hreg : TauCeti.AlgebraicGeometry.IsRegular 𝔸(I; X) :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (𝔸(I; X) ↘ X)
  refine ⟨hreg, ?_, fun k ↦ Scheme.SatisfiesSerreR.of_isRegular k _,
    fun k ↦ Scheme.SatisfiesSerreS.of_isRegular k _⟩
  exact Scheme.isCohenMacaulay_iff_isLocallyNoetherian_and_forall_satisfiesSerreS.mpr
    ⟨inferInstance, fun k ↦ Scheme.SatisfiesSerreS.of_isRegular k _⟩

/-- **Regularity and Serre conditions for `Spec_X (Sym 𝒪_X^I)` over a regular base.**
For a regular scheme `X` and a finite index type `I`, the relative spectrum
`Spec_X (Sym 𝒪_X^I)` is isomorphic over `X` to `𝔸(I; X)`, hence is regular, Cohen--Macaulay, and
satisfies `(R_k)` and `(S_k)` for every `k : ℕ`. -/
theorem serreCondition_relSpecSymAlg_free_of_isRegular {X : Scheme.{u}}
    [TauCeti.AlgebraicGeometry.IsRegular X] (I : Type u) [Finite I] :
    let V := ((relativeSpec X).obj
      (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I)))).left
    TauCeti.AlgebraicGeometry.IsRegular V ∧
      V.IsCohenMacaulay ∧
      (∀ k : ℕ, V.SatisfiesSerreR k) ∧
      (∀ k : ℕ, V.SatisfiesSerreS k) := by
  intro V
  have hA := serreCondition_affineSpace_of_isRegular (X := X) I
  have : TauCeti.AlgebraicGeometry.IsRegular 𝔸(I; X) := hA.1
  let e : V ≅ 𝔸(I; X) :=
    (MorphismProperty.Over.forget _ _ X ⋙ Over.forget X).mapIso
      (relativeSpecSymmetricAlgebraFreeIso X I)
  have hreg : TauCeti.AlgebraicGeometry.IsRegular V :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion e.hom
  refine ⟨hreg, ?_, fun k ↦ Scheme.SatisfiesSerreR.of_isRegular k _,
    fun k ↦ Scheme.SatisfiesSerreS.of_isRegular k _⟩
  exact Scheme.isCohenMacaulay_iff_isLocallyNoetherian_and_forall_satisfiesSerreS.mpr
    ⟨inferInstance, fun k ↦ Scheme.SatisfiesSerreS.of_isRegular k _⟩

/-- **Base-change permanence of regularity and Serre conditions for `Spec_X (Sym 𝒪_X^I)`.**
For any morphism `f : Y ⟶ X` whose source `Y` is regular and any finite index type `I`, the base
change `Y ×_X Spec_X (Sym 𝒪_X^I)` and `Spec_Y (Sym (f^* 𝒪_X^I))` are regular and satisfy `(R_k)`
and `(S_k)` for every `k : ℕ`. -/
theorem serreCondition_relSpecSymAlg_free_baseChange_of_isRegular {X Y : Scheme.{u}}
    (f : Y ⟶ X) [TauCeti.AlgebraicGeometry.IsRegular Y] (I : Type u) [Finite I] :
    let VY := ((relativeSpec Y).obj (op ((symmetricAlgebra Y).obj
      ((QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free X I))))).left
    let Vbc := ((baseChangeAffineSchemeOver f).obj ((relativeSpec X).obj
      (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))).left
    Nonempty (VY ≅ 𝔸(I; Y)) ∧
      Nonempty (VY ≅ Vbc) ∧
      TauCeti.AlgebraicGeometry.IsRegular VY ∧
      TauCeti.AlgebraicGeometry.IsRegular Vbc ∧
      (∀ k : ℕ, VY.SatisfiesSerreR k ∧ VY.SatisfiesSerreS k) ∧
      (∀ k : ℕ, Vbc.SatisfiesSerreR k ∧ Vbc.SatisfiesSerreS k) := by
  intro VY Vbc
  have hA := serreCondition_affineSpace_of_isRegular (X := Y) I
  have : TauCeti.AlgebraicGeometry.IsRegular 𝔸(I; Y) := hA.1
  let e_bc : VY ≅ Vbc :=
    (MorphismProperty.Over.forget _ _ Y ⋙ Over.forget Y).mapIso
      ((relativeSpecSymmetricAlgebraBaseChangeIso f).app (op (QuasicoherentSheaf.free X I)))
  let e_freeX : ((relativeSpec X).obj (op ((symmetricAlgebra X).obj
      (QuasicoherentSheaf.free X I)))) ≅ affineSpaceOver X I :=
    relativeSpecSymmetricAlgebraFreeIso X I
  let e_pbA : (baseChangeAffineSchemeOver f).obj (affineSpaceOver X I) ≅ affineSpaceOver Y I :=
    MorphismProperty.Over.isoMk (AffineSpace.isPullback_map (n := I) f).isoPullback.symm
      (IsPullback.isoPullback_inv_snd _)
  let e_Vbc_A : Vbc ≅ 𝔸(I; Y) :=
    (MorphismProperty.Over.forget _ _ Y ⋙ Over.forget Y).mapIso
      ((baseChangeAffineSchemeOver f).mapIso e_freeX ≪≫ e_pbA)
  let e_VY_A : VY ≅ 𝔸(I; Y) := e_bc ≪≫ e_Vbc_A
  have hregY : TauCeti.AlgebraicGeometry.IsRegular VY :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion e_VY_A.hom
  have hregbc : TauCeti.AlgebraicGeometry.IsRegular Vbc :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion e_Vbc_A.hom
  refine ⟨⟨e_VY_A⟩, ⟨e_bc⟩, hregY, hregbc,
    fun k ↦ ⟨Scheme.SatisfiesSerreR.of_isRegular k _, Scheme.SatisfiesSerreS.of_isRegular k _⟩,
    fun k ↦ ⟨Scheme.SatisfiesSerreR.of_isRegular k _, Scheme.SatisfiesSerreS.of_isRegular k _⟩⟩

/-! ### 4. Concrete arithmetic witness over `Spec ℤ` and base change to `Spec ℚ` -/

private theorem nontrivial_Spec_mvPolynomial {R : Type} [CommRing R] [IsDomain R] :
    Nontrivial (Spec (.of (MvPolynomial (Fin 2) R))) := by
  let ev : MvPolynomial (Fin 2) R →+* R := MvPolynomial.eval (0 : Fin 2 → R)
  have hker_prime : (RingHom.ker ev).IsPrime := by
    have : IsDomain (MvPolynomial (Fin 2) R ⧸ RingHom.ker ev) :=
      (RingHom.quotientKerEquivOfSurjective
        (fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.eval_C r⟩)).toMulEquiv.isDomain R
    exact (Ideal.Quotient.isDomain_iff_prime _).mp this
  refine ⟨⟨RingHom.ker ev, hker_prime⟩, ⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ ?_⟩
  have hmem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ∈ RingHom.ker ev := by
    simp [RingHom.mem_ker, ev]
  have heq : RingHom.ker ev = ⊥ := congrArg PrimeSpectrum.asIdeal h
  have hzero : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 :=
    Ideal.mem_bot.mp (heq ▸ hmem)
  exact MvPolynomial.X_ne_zero (0 : Fin 2) hzero

-- Concrete arithmetic example for `Spec_{Spec ℤ} (Sym 𝒪^2)` and its base change to `Spec ℚ`.
-- For the rank-2 free sheaf `F = QuasicoherentSheaf.free (Spec (.of ℤ)) (Fin 2)` over `Spec ℤ`
-- and the generic-fibre morphism `f : Spec ℚ ⟶ Spec ℤ`:
-- 1. `Spec_{Spec ℤ} (Sym F)` is isomorphic to `𝔸(Fin 2; Spec ℤ)` and to `Spec ℤ[X_0, X_1]`, is
--    `Nontrivial`, `IsRegular`, and satisfies `(R_k)` and `(S_k)` for all `k : ℕ`;
-- 2. its base change `Spec_{Spec ℚ} (Sym (f^* F))` is isomorphic to
--    `Spec ℚ ×_{Spec ℤ} Spec_{Spec ℤ} (Sym F)` and to `Spec ℚ[X_0, X_1]`, is `Nontrivial`,
--    `IsRegular`, and satisfies `(R_k)` and `(S_k)` for all `k : ℕ`.
example :
    let X := Spec (.of ℤ)
    let Y := Spec (.of ℚ)
    let f : Y ⟶ X := Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))
    let F := QuasicoherentSheaf.free X (Fin 2)
    let V := ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).left
    let Vℚ := ((relativeSpec Y).obj
      (op ((symmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)))).left
    let Vℚ_bc := ((baseChangeAffineSchemeOver f).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))).left
    Nonempty (V ≅ 𝔸(Fin 2; X)) ∧
      Nonempty (V ≅ Spec (.of (MvPolynomial (Fin 2) ℤ))) ∧
      Nontrivial V ∧
      TauCeti.AlgebraicGeometry.IsRegular V ∧
      (∀ k : ℕ, V.SatisfiesSerreR k ∧ V.SatisfiesSerreS k) ∧
      Nonempty (Vℚ ≅ Vℚ_bc) ∧
      Nonempty (Vℚ ≅ Spec (.of (MvPolynomial (Fin 2) ℚ))) ∧
      Nontrivial Vℚ ∧
      TauCeti.AlgebraicGeometry.IsRegular Vℚ ∧
      (∀ k : ℕ, Vℚ.SatisfiesSerreR k ∧ Vℚ.SatisfiesSerreS k) := by
  intro X Y f F V Vℚ Vℚ_bc
  have : TauCeti.AlgebraicGeometry.IsRegular X := inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular Y := inferInstance
  let eV_A : V ≅ 𝔸(Fin 2; X) :=
    (MorphismProperty.Over.forget _ _ X ⋙ Over.forget X).mapIso
      (relativeSpecSymmetricAlgebraFreeIso X (Fin 2))
  let eV_Spec : V ≅ Spec (.of (MvPolynomial (Fin 2) ℤ)) :=
    eV_A ≪≫ AffineSpace.SpecIso (Fin 2) (.of ℤ)
  have : Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℤ))) := nontrivial_Spec_mvPolynomial
  have hntV : Nontrivial V := eV_Spec.hom.homeomorph.surjective.nontrivial
  have hserreV := serreCondition_relSpecSymAlg_free_of_isRegular (X := X) (Fin 2)
  have hbc := serreCondition_relSpecSymAlg_free_baseChange_of_isRegular f (Fin 2)
  obtain ⟨⟨eVℚ_A⟩, ⟨eVℚ_bc⟩, hregVℚ, -, hserreVℚ, -⟩ := hbc
  let eVℚ_Spec : Vℚ ≅ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    eVℚ_A ≪≫ AffineSpace.SpecIso (Fin 2) (.of ℚ)
  have : Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℚ))) := nontrivial_Spec_mvPolynomial
  have hntVℚ : Nontrivial Vℚ := eVℚ_Spec.hom.homeomorph.surjective.nontrivial
  exact ⟨⟨eV_A⟩, ⟨eV_Spec⟩, hntV, hserreV.1, fun k ↦ ⟨hserreV.2.2.1 k, hserreV.2.2.2 k⟩,
    ⟨eVℚ_bc⟩, ⟨eVℚ_Spec⟩, hntVℚ, hregVℚ, hserreVℚ⟩

end

end PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop
