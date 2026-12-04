module

public import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Trivial

/-!
# Blowups of Geometric Vector Bundles and Flat Base Change

Given a scheme $X$, a quasi-coherent ideal sheaf $\mathcal{I} \subseteq \mathcal{O}_X$
(`I : X.IdealSheafData`), and a finite locally free $\mathcal{O}_X$-module $\mathcal{E}$
(`E : FiniteLocallyFreeSheaf X`), the geometric total space
$\mathbb{V}(\mathcal{E}) = \underline{\mathrm{Spec}}_X(\mathrm{Sym}\,\mathcal{E}^\vee)$ carries
the affine bundle projection $q_{\mathcal{E}} : \mathbb{V}(\mathcal{E}) \to X$ and the zero
section $0_{\mathcal{E}} : X \to \mathbb{V}(\mathcal{E})$. Because $\mathcal{E}$ is locally free
of finite rank over an open cover of $X$, the projection $q_{\mathcal{E}}$ is locally isomorphic to
a finite-dimensional affine space projection $\mathbb{A}^r_U \to U$ and is therefore smooth and
flat over every base scheme $X$, with no Noetherian, reduced, or constant-rank assumptions.

Combining flatness of $q_{\mathcal{E}}$ with flat base change for blowups (Stacks Project, Tag
`0805`) and base change of geometric vector bundle total spaces
$\mathbb{V}(f^*\mathcal{E}) \cong Y \times_X \mathbb{V}(\mathcal{E})$ yields canonical commuting
identifications between blowing up the total space $\mathbb{V}(\mathcal{E})$ along the inverse
image ideal sheaf $q_{\mathcal{E}}^{-1}\mathcal{I} \cdot \mathcal{O}_{\mathbb{V}(\mathcal{E})}$
and forming the total space $\mathbb{V}(\tau^*\mathcal{E})$ of the pulled-back bundle over any
blowup $\tau : Y \to X$ of $X$ along $\mathcal{I}$:
$$
  \mathrm{Bl}_{q_{\mathcal{E}}^{-1}\mathcal{I} \cdot \mathcal{O}_{\mathbb{V}(\mathcal{E})}}
    \bigl(\mathbb{V}(\mathcal{E})\bigr)
  \;\cong\; \mathbb{V}(\tau^*\mathcal{E})
  \;\cong\; Y \times_X \mathbb{V}(\mathcal{E}).
$$
The same construction specializes directly to invertible sheaves (line bundles) via
`InvertibleSheaf.toFiniteLocallyFree`, and the zero section $0_{\tau^*\mathcal{E}} : Y \to
\mathbb{V}(\tau^*\mathcal{E})$ commutes with the base-change projection
$\mathbb{V}(\tau^*\mathcal{E}) \to \mathbb{V}(\mathcal{E})$ and $0_{\mathcal{E}} : X \to
\mathbb{V}(\mathcal{E})$ over $\tau$.

## Main declarations

* `AlgebraicGeometry.smooth_totalSpaceScheme_hom`,
  `AlgebraicGeometry.instSmoothTotalSpaceSchemeHom`,
  `AlgebraicGeometry.flat_totalSpaceScheme_hom`,
  `AlgebraicGeometry.instFlatTotalSpaceSchemeHom`: the total space projection
  `((totalSpaceScheme X).obj E).hom : ((totalSpaceScheme X).obj E).left ⟶ X` is smooth and flat
  for every finite locally free sheaf `E` on an arbitrary scheme `X`.
* `AlgebraicGeometry.isPullback_totalSpacePullbackFst`: the base-change square relating
  `𝕍(f^* E)` and `𝕍(E)` over any morphism `f : Y ⟶ X` is cartesian.
* `AlgebraicGeometry.totalSpaceZeroSection`,
  `AlgebraicGeometry.totalSpaceZeroSection_comp_totalSpacePullbackFst`,
  `AlgebraicGeometry.isClosedImmersion_totalSpaceZeroSection`: zero-section closed immersion
  `X ⟶ 𝕍(E)` and its compatibility with `totalSpacePullbackFst f E` over any `f : Y ⟶ X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupBaseChangeIsoTotalSpace`: canonical isomorphism
  `(I.comap q).blowup ≅ pullback q I.blowupToBase` for the total space projection `q` of `E`.
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupTotalSpaceIsoPullbackTotalSpace`: canonical
  isomorphism from `(I.comap q).blowup` to the total space `𝕍(τ^* E)` over `I.blowup`, compatible
  with both the blowup projection to `𝕍(E)` and the bundle projection to `I.blowup`.
* `AlgebraicGeometry.IsBlowupAlong.totalSpacePullbackFst`,
  `AlgebraicGeometry.IsBlowupAlong.blowupTotalSpaceIsoPullbackTotalSpace`: universal-property
  formulation for any blowup `τ : Y ⟶ X` satisfying `[IsBlowupAlong I τ]`.
* `AlgebraicGeometry.IsBlowupAlong.totalSpacePullbackFst_invertibleSheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.blowupTotalSpaceIsoPullbackInvertibleSheaf`,
  `AlgebraicGeometry.IsBlowupAlong.blowupTotalSpaceIsoPullbackInvertibleSheaf`: specialization to
  line bundles (`InvertibleSheaf X`).
* `AlgebraicGeometry.nontrivial_blowup_totalSpace_specIntSpanTwoIdeal`,
  `AlgebraicGeometry.isEmpty_blowup_totalSpace_bot_specInt`: concrete nontrivial and degenerate
  witnesses for the trivial line bundle on `Spec (.of ℤ)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### 1. Smoothness and flatness of geometric vector bundle projections -/

section SmoothFlat

variable {X : Scheme.{u}}

/-- The projection `((totalSpaceScheme X).obj E).hom : 𝕍(E) ⟶ X` of the geometric total space of a
finite locally free sheaf `E` on an arbitrary scheme `X` is smooth. -/
theorem smooth_totalSpaceScheme_hom (E : FiniteLocallyFreeSheaf X) :
    Smooth ((totalSpaceScheme X).obj E).hom := by
  have : IsZariskiLocalAtTarget (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{u}) (Q := @RingHom.Smooth)
  obtain ⟨𝒰, h𝒰⟩ :=
    (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  refine IsZariskiLocalAtTarget.of_openCover (P := @Smooth.{u}) 𝒰 fun i ↦ ?_
  obtain ⟨J, hJ, ⟨e⟩⟩ := h𝒰 i
  let eFLF : (FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj E ≅
      FiniteLocallyFreeSheaf.free (𝒰.X i) J :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝒰.f i) E) ≪≫ e ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) J).symm)
  let iso : ((totalSpaceScheme (𝒰.X i)).obj ((FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj E)) ≅
      affineSpaceOver (𝒰.X i) J :=
    (totalSpaceScheme (𝒰.X i)).mapIso eFLF ≪≫ totalSpaceFreeIso (𝒰.X i) J
  let pbIso : ((totalSpaceScheme (𝒰.X i)).obj ((FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj E)) ≅
      (baseChangeAffineSchemeOver (𝒰.f i)).obj ((totalSpaceScheme X).obj E) :=
    (totalSpaceSchemeBaseChangeIso (𝒰.f i)).app E
  let φ : ((baseChangeAffineSchemeOver (𝒰.f i)).obj ((totalSpaceScheme X).obj E)).left ≅
      𝔸(J; 𝒰.X i) :=
    (MorphismProperty.Over.forget _ _ (𝒰.X i) ⋙ Over.forget (𝒰.X i)).mapIso (pbIso.symm ≪≫ iso)
  have hcomm : 𝒰.pullbackHom ((totalSpaceScheme X).obj E).hom i =
      φ.hom ≫ (𝔸(J; 𝒰.X i) ↘ 𝒰.X i) :=
    (MorphismProperty.Over.w (pbIso.inv ≫ iso.hom)).symm
  change Smooth (𝒰.pullbackHom ((totalSpaceScheme X).obj E).hom i)
  have hpb : IsPullback φ.hom (𝒰.pullbackHom ((totalSpaceScheme X).obj E).hom i)
      (𝔸(J; 𝒰.X i) ↘ 𝒰.X i) (𝟙 (𝒰.X i)) :=
    IsPullback.of_horiz_isIso ⟨hcomm.symm.trans (Category.comp_id _).symm⟩
  exact MorphismProperty.of_isPullback (P := @Smooth.{u}) hpb inferInstance

/-- Typeclass instance witnessing that the projection `𝕍(E) ⟶ X` of a geometric vector bundle
is smooth. -/
instance instSmoothTotalSpaceSchemeHom (E : FiniteLocallyFreeSheaf X) :
    Smooth ((totalSpaceScheme X).obj E).hom :=
  smooth_totalSpaceScheme_hom E

/-- The projection `((totalSpaceScheme X).obj E).hom : 𝕍(E) ⟶ X` of the geometric total space of a
finite locally free sheaf `E` on an arbitrary scheme `X` is flat. -/
theorem flat_totalSpaceScheme_hom (E : FiniteLocallyFreeSheaf X) :
    Flat ((totalSpaceScheme X).obj E).hom :=
  inferInstance

/-- Typeclass instance witnessing that the projection `𝕍(E) ⟶ X` of a geometric vector bundle
is flat. -/
instance instFlatTotalSpaceSchemeHom (E : FiniteLocallyFreeSheaf X) :
    Flat ((totalSpaceScheme X).obj E).hom :=
  flat_totalSpaceScheme_hom E

end SmoothFlat

/-! ### 2. Base-change cartesian square and zero-section compatibility -/

section BaseChangeAndZeroSection

variable {X Y : Scheme.{u}}

/-- Underlying scheme isomorphism `𝕍(f^* E) ≅ pullback q f` induced by
`totalSpaceSchemeBaseChangeIso`. -/
def totalSpaceBaseChangeSchemeIso (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).left ≅
      pullback ((totalSpaceScheme X).obj E).hom f :=
  (MorphismProperty.Over.forget _ _ Y ⋙ Over.forget Y).mapIso
    ((totalSpaceSchemeBaseChangeIso f).app E)

/-- The forward morphism of `totalSpaceBaseChangeSchemeIso` followed by `pullback.fst` is
`totalSpacePullbackFst`. -/
@[reassoc (attr := simp), grind =]
theorem totalSpaceBaseChangeSchemeIso_hom_fst (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    (totalSpaceBaseChangeSchemeIso f E).hom ≫ pullback.fst ((totalSpaceScheme X).obj E).hom f =
      (totalSpacePullbackFst f E).left :=
  totalSpaceSchemeBaseChangeIso_hom_app_left_fst f E

/-- The forward morphism of `totalSpaceBaseChangeSchemeIso` followed by `pullback.snd` is the
pulled-back bundle projection to `Y`. -/
@[reassoc (attr := simp), grind =]
theorem totalSpaceBaseChangeSchemeIso_hom_snd (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    (totalSpaceBaseChangeSchemeIso f E).hom ≫ pullback.snd ((totalSpaceScheme X).obj E).hom f =
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).hom :=
  MorphismProperty.Over.w ((totalSpaceSchemeBaseChangeIso f).hom.app E)

/-- The inverse of `totalSpaceBaseChangeSchemeIso` commutes with the bundle projection to `Y`. -/
@[reassoc (attr := simp), grind =]
theorem totalSpaceBaseChangeSchemeIso_inv_bundleHom (f : Y ⟶ X)
    (E : FiniteLocallyFreeSheaf X) :
    (totalSpaceBaseChangeSchemeIso f E).inv ≫
        ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).hom =
      pullback.snd ((totalSpaceScheme X).obj E).hom f :=
  MorphismProperty.Over.w ((totalSpaceSchemeBaseChangeIso f).inv.app E)

/-- The inverse of `totalSpaceBaseChangeSchemeIso` commutes with `totalSpacePullbackFst`. -/
@[reassoc, simp, grind =]
theorem totalSpaceBaseChangeSchemeIso_inv_pullbackFst (f : Y ⟶ X)
    (E : FiniteLocallyFreeSheaf X) :
    (totalSpaceBaseChangeSchemeIso f E).inv ≫ (totalSpacePullbackFst f E).left =
      pullback.fst ((totalSpaceScheme X).obj E).hom f :=
  (congrArg (_ ≫ ·) (totalSpaceBaseChangeSchemeIso_hom_fst f E).symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (totalSpaceBaseChangeSchemeIso f E).inv_hom_id).trans (Category.id_comp _)

/-- The pullback square relating the total space `𝕍(f^* E)` of a pulled-back finite locally free
sheaf to `𝕍(E)` over an arbitrary morphism of schemes `f : Y ⟶ X`. -/
theorem isPullback_totalSpacePullbackFst (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    IsPullback (totalSpacePullbackFst f E).left
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).hom
      ((totalSpaceScheme X).obj E).hom f := by
  have hfst := totalSpaceBaseChangeSchemeIso_hom_fst f E
  have hsnd := totalSpaceBaseChangeSchemeIso_hom_snd f E
  refine IsPullback.of_iso_pullback ⟨?_⟩ (totalSpaceBaseChangeSchemeIso f E) hfst hsnd
  exact (congrArg (· ≫ _) hfst.symm).trans <|
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) pullback.condition).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsnd)

/-- The canonical zero section `X ⟶ 𝕍(E)` of the geometric total space of a finite locally free
sheaf `E` on a scheme `X`, extracted from the additive group scheme structure on `𝕍(E)` over `X`. -/
def totalSpaceZeroSection (E : FiniteLocallyFreeSheaf X) :
    X ⟶ ((totalSpaceScheme X).obj E).left :=
  (AddMonObj.zero (X := (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))).left

/-- Definitional expansion of `totalSpaceZeroSection`. -/
theorem totalSpaceZeroSection_def (E : FiniteLocallyFreeSheaf X) :
    totalSpaceZeroSection E =
      (AddMonObj.zero (X := (MorphismProperty.Over.forget _ _ X).obj
        ((totalSpaceScheme X).obj E))).left :=
  rfl

/-- The zero section `X ⟶ 𝕍(E)` is a section of the bundle projection `𝕍(E) ⟶ X`. -/
@[reassoc (attr := simp), grind =]
theorem totalSpaceZeroSection_comp_hom (E : FiniteLocallyFreeSheaf X) :
    totalSpaceZeroSection E ≫ ((totalSpaceScheme X).obj E).hom = 𝟙 X :=
  Over.w (AddMonObj.zero (X := (MorphismProperty.Over.forget _ _ X).obj
    ((totalSpaceScheme X).obj E)))

/-- **Zero-section compatibility under base change.** For any morphism `f : Y ⟶ X` and finite
locally free sheaf `E` on `X`, the zero section `Y ⟶ 𝕍(f^* E)` followed by the base-change
projection `𝕍(f^* E) ⟶ 𝕍(E)` equals `f` followed by the zero section `X ⟶ 𝕍(E)`. -/
@[reassoc, simp, grind =]
theorem totalSpaceZeroSection_comp_totalSpacePullbackFst (f : Y ⟶ X)
    (E : FiniteLocallyFreeSheaf X) :
    totalSpaceZeroSection ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
        (totalSpacePullbackFst f E).left =
      f ≫ totalSpaceZeroSection E := by
  let zY : 𝟙_ (Over Y) ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)) :=
    AddMonObj.zero
  let zX : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) :=
    AddMonObj.zero
  have hOver : (Over.map f).map zY ≫ totalSpacePullbackFst f E =
      toUnit ((Over.map f).obj (𝟙_ (Over Y))) ≫ zX := by
    apply (totalSpaceHomEquiv E ((Over.map f).obj (𝟙_ (Over Y)))).injective
    rw [totalSpaceHomEquiv_map_comp_totalSpacePullbackFst, totalSpaceHomEquiv_toUnit_comp_zero]
    have hz : totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) (𝟙_ (Over Y)) zY = 0 :=
      totalSpaceHomEquiv_zero_eq_zero _
    rw [hz, Limits.zero_comp]
  have hleft : zY.left ≫ (totalSpacePullbackFst f E).left = f ≫ zX.left := by
    simpa [Over.map_map_left, Over.comp_left] using congrArg CommaMorphism.left hOver
  exact hleft

/-- The zero section `X ⟶ 𝕍(E)` is a closed immersion (as a section of the affine, hence
separated, bundle projection `𝕍(E) ⟶ X`). -/
instance isClosedImmersion_totalSpaceZeroSection (E : FiniteLocallyFreeSheaf X) :
    IsClosedImmersion (totalSpaceZeroSection E) := by
  have : IsClosedImmersion (totalSpaceZeroSection E ≫ ((totalSpaceScheme X).obj E).hom) := by
    rw [totalSpaceZeroSection_comp_hom]
    infer_instance
  exact IsClosedImmersion.of_comp (f := totalSpaceZeroSection E)
    (g := ((totalSpaceScheme X).obj E).hom)

end BaseChangeAndZeroSection

/-! ### 3. Blowups commuting with geometric vector bundle total spaces -/

namespace Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Canonical isomorphism `(I.comap q).blowup ≅ pullback q I.blowupToBase` for the flat total space
projection `q = ((totalSpaceScheme X).obj E).hom` of a finite locally free sheaf `E` on `X`. -/
def blowupBaseChangeIsoTotalSpace (E : FiniteLocallyFreeSheaf X) :
    (I.comap ((totalSpaceScheme X).obj E).hom).blowup ≅
      pullback ((totalSpaceScheme X).obj E).hom I.blowupToBase :=
  asIso (I.blowupBaseChangeHom ((totalSpaceScheme X).obj E).hom)

/-- Definitional expansion of `blowupBaseChangeIsoTotalSpace`. -/
theorem blowupBaseChangeIsoTotalSpace_def (E : FiniteLocallyFreeSheaf X) :
    I.blowupBaseChangeIsoTotalSpace E =
      asIso (I.blowupBaseChangeHom ((totalSpaceScheme X).obj E).hom) :=
  rfl

/-- Compatibility of `blowupBaseChangeIsoTotalSpace` with the first projection to `𝕍(E)`. -/
@[reassoc (attr := simp), grind =]
theorem blowupBaseChangeIsoTotalSpace_hom_fst (E : FiniteLocallyFreeSheaf X) :
    (I.blowupBaseChangeIsoTotalSpace E).hom ≫
        pullback.fst ((totalSpaceScheme X).obj E).hom I.blowupToBase =
      (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase :=
  I.blowupBaseChangeHom_fst ((totalSpaceScheme X).obj E).hom

/-- Compatibility of `blowupBaseChangeIsoTotalSpace` with the second projection to `I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupBaseChangeIsoTotalSpace_hom_snd (E : FiniteLocallyFreeSheaf X) :
    (I.blowupBaseChangeIsoTotalSpace E).hom ≫
        pullback.snd ((totalSpaceScheme X).obj E).hom I.blowupToBase =
      I.blowupMap ((totalSpaceScheme X).obj E).hom :=
  I.blowupBaseChangeHom_snd ((totalSpaceScheme X).obj E).hom

/-- Compatibility of the inverse of `blowupBaseChangeIsoTotalSpace` with the blowup projection to
`𝕍(E)`. -/
@[reassoc (attr := simp), grind =]
theorem blowupBaseChangeIsoTotalSpace_inv_blowupToBase (E : FiniteLocallyFreeSheaf X) :
    (I.blowupBaseChangeIsoTotalSpace E).inv ≫
        (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase =
      pullback.fst ((totalSpaceScheme X).obj E).hom I.blowupToBase := by
  rw [← blowupBaseChangeIsoTotalSpace_hom_fst, Iso.inv_hom_id_assoc]

/-- Compatibility of the inverse of `blowupBaseChangeIsoTotalSpace` with `I.blowupMap`. -/
@[reassoc (attr := simp), grind =]
theorem blowupBaseChangeIsoTotalSpace_inv_blowupMap (E : FiniteLocallyFreeSheaf X) :
    (I.blowupBaseChangeIsoTotalSpace E).inv ≫
        I.blowupMap ((totalSpaceScheme X).obj E).hom =
      pullback.snd ((totalSpaceScheme X).obj E).hom I.blowupToBase := by
  rw [← blowupBaseChangeIsoTotalSpace_hom_snd, Iso.inv_hom_id_assoc]

/-- **Blowing up commutes with passing to the total space of a vector bundle.**
For any scheme `X`, quasi-coherent ideal sheaf `I : X.IdealSheafData`, and finite locally free
sheaf `E` on `X`, the blowup of `𝕍(E)` along `I.comap q` is canonically isomorphic to the total
space `𝕍(τ^* E)` of the pulled-back vector bundle over `I.blowup` (`τ = I.blowupToBase`). -/
def blowupTotalSpaceIsoPullbackTotalSpace (E : FiniteLocallyFreeSheaf X) :
    (I.comap ((totalSpaceScheme X).obj E).hom).blowup ≅
      ((totalSpaceScheme I.blowup).obj
        ((FiniteLocallyFreeSheaf.pullback I.blowupToBase).obj E)).left :=
  I.blowupBaseChangeIsoTotalSpace E ≪≫ (totalSpaceBaseChangeSchemeIso I.blowupToBase E).symm

/-- Definitional expansion of `blowupTotalSpaceIsoPullbackTotalSpace`. -/
theorem blowupTotalSpaceIsoPullbackTotalSpace_def (E : FiniteLocallyFreeSheaf X) :
    I.blowupTotalSpaceIsoPullbackTotalSpace E =
      I.blowupBaseChangeIsoTotalSpace E ≪≫
        (totalSpaceBaseChangeSchemeIso I.blowupToBase E).symm :=
  rfl

/-- The isomorphism `blowupTotalSpaceIsoPullbackTotalSpace` commutes with the bundle projection to
`I.blowup` and `I.blowupMap`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_hom_bundleHom (E : FiniteLocallyFreeSheaf X) :
    (I.blowupTotalSpaceIsoPullbackTotalSpace E).hom ≫
        ((totalSpaceScheme I.blowup).obj
          ((FiniteLocallyFreeSheaf.pullback I.blowupToBase).obj E)).hom =
      I.blowupMap ((totalSpaceScheme X).obj E).hom :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (totalSpaceBaseChangeSchemeIso_inv_bundleHom I.blowupToBase E)).trans
      (I.blowupBaseChangeIsoTotalSpace_hom_snd E)

/-- The isomorphism `blowupTotalSpaceIsoPullbackTotalSpace` commutes with `totalSpacePullbackFst`
and the blowup projection to `𝕍(E)`. -/
@[reassoc, simp, grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_hom_pullbackFst (E : FiniteLocallyFreeSheaf X) :
    (I.blowupTotalSpaceIsoPullbackTotalSpace E).hom ≫
        (totalSpacePullbackFst I.blowupToBase E).left =
      (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (totalSpaceBaseChangeSchemeIso_inv_pullbackFst I.blowupToBase E)).trans
      (I.blowupBaseChangeIsoTotalSpace_hom_fst E)

/-- The inverse of `blowupTotalSpaceIsoPullbackTotalSpace` commutes with the blowup projection to
`𝕍(E)`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupToBase (E : FiniteLocallyFreeSheaf X) :
    (I.blowupTotalSpaceIsoPullbackTotalSpace E).inv ≫
        (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase =
      (totalSpacePullbackFst I.blowupToBase E).left :=
  (congrArg (_ ≫ ·) (I.blowupTotalSpaceIsoPullbackTotalSpace_hom_pullbackFst E).symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (I.blowupTotalSpaceIsoPullbackTotalSpace E).inv_hom_id).trans
        (Category.id_comp _)

/-- The inverse of `blowupTotalSpaceIsoPullbackTotalSpace` commutes with `I.blowupMap` and the
bundle projection to `I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupMap (E : FiniteLocallyFreeSheaf X) :
    (I.blowupTotalSpaceIsoPullbackTotalSpace E).inv ≫
        I.blowupMap ((totalSpaceScheme X).obj E).hom =
      ((totalSpaceScheme I.blowup).obj
        ((FiniteLocallyFreeSheaf.pullback I.blowupToBase).obj E)).hom :=
  (congrArg (_ ≫ ·) (I.blowupTotalSpaceIsoPullbackTotalSpace_hom_bundleHom E).symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (I.blowupTotalSpaceIsoPullbackTotalSpace E).inv_hom_id).trans
        (Category.id_comp _)

/-- The zero section `I.blowup ⟶ 𝕍(τ^* E)` followed by the inverse isomorphism to
`Bl_{I.comap q}(𝕍(E))` and the blowup projection lands in the zero section `X ⟶ 𝕍(E)` over
`I.blowupToBase`. -/
@[reassoc]
theorem zeroSection_comp_blowupTotalSpaceIso_inv_blowupToBase
    (E : FiniteLocallyFreeSheaf X) :
    totalSpaceZeroSection ((FiniteLocallyFreeSheaf.pullback I.blowupToBase).obj E) ≫
        (I.blowupTotalSpaceIsoPullbackTotalSpace E).inv ≫
          (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase =
      I.blowupToBase ≫ totalSpaceZeroSection E :=
  (congrArg (_ ≫ ·) (I.blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupToBase E)).trans
    (totalSpaceZeroSection_comp_totalSpacePullbackFst I.blowupToBase E)

end Scheme.IdealSheafData

/-! ### 4. Universal-property formulation and invertible-sheaf specialization -/

namespace IsBlowupAlong

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (τ : Y ⟶ X)

/-- **Universal-property base change for vector bundle total spaces.**
If `τ : Y ⟶ X` is a blowup of `X` along `I` (`[IsBlowupAlong I τ]`) and `E` is a finite locally
free sheaf on `X`, then the canonical base-change projection
`(totalSpacePullbackFst τ E).left : 𝕍(τ^* E) ⟶ 𝕍(E)` is a blowup of `𝕍(E)` along `I.comap q`,
where `q = ((totalSpaceScheme X).obj E).hom`. -/
theorem totalSpacePullbackFst [IsBlowupAlong I τ] (E : FiniteLocallyFreeSheaf X) :
    IsBlowupAlong (I.comap ((totalSpaceScheme X).obj E).hom)
      (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left := by
  have hpb : IsPullback (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom
      ((totalSpaceScheme X).obj E).hom τ :=
    isPullback_totalSpacePullbackFst τ E
  have hblow : IsBlowupAlong (I.comap ((totalSpaceScheme X).obj E).hom)
      (pullback.fst ((totalSpaceScheme X).obj E).hom τ) :=
    IsBlowupAlong.pullback_fst_of_flat I τ ((totalSpaceScheme X).obj E).hom
  exact @IsBlowupAlong.of_iso_source _ _ _ (I.comap ((totalSpaceScheme X).obj E).hom) _ _
    hpb.isoPullback (IsPullback.isoPullback_hom_fst hpb) hblow

/-- Typeclass instance for `IsBlowupAlong.totalSpacePullbackFst`. -/
instance instIsBlowupAlongTotalSpacePullbackFst [IsBlowupAlong I τ]
    (E : FiniteLocallyFreeSheaf X) :
    IsBlowupAlong (I.comap ((totalSpaceScheme X).obj E).hom)
      (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left :=
  totalSpacePullbackFst I τ E

/-- Canonical isomorphism `(I.comap q).blowup ≅ 𝕍(τ^* E)` for any blowup `τ : Y ⟶ X` along `I`
and any finite locally free sheaf `E` on `X`. -/
def blowupTotalSpaceIsoPullbackTotalSpace [IsBlowupAlong I τ] (E : FiniteLocallyFreeSheaf X) :
    (I.comap ((totalSpaceScheme X).obj E).hom).blowup ≅
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).left :=
  @IsBlowupAlong.isoOfIsBlowupAlong _ _ _ (I.comap ((totalSpaceScheme X).obj E).hom)
    (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase
    (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left inferInstance
    (totalSpacePullbackFst I τ E)

/-- The canonical isomorphism `blowupTotalSpaceIsoPullbackTotalSpace` commutes with the projections
to `𝕍(E)`. -/
@[reassoc, simp, grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_hom_pullbackFst [IsBlowupAlong I τ]
    (E : FiniteLocallyFreeSheaf X) :
    (blowupTotalSpaceIsoPullbackTotalSpace I τ E).hom ≫
        (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left =
      (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase :=
  @IsBlowupAlong.isoOfIsBlowupAlong_hom_comp _ _ _ (I.comap ((totalSpaceScheme X).obj E).hom)
    (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase
    (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left inferInstance
    (totalSpacePullbackFst I τ E)

/-- The inverse of `blowupTotalSpaceIsoPullbackTotalSpace` commutes with the projections to
`𝕍(E)`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupToBase [IsBlowupAlong I τ]
    (E : FiniteLocallyFreeSheaf X) :
    (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫
        (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase =
      (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left :=
  @IsBlowupAlong.isoOfIsBlowupAlong_inv_comp _ _ _ (I.comap ((totalSpaceScheme X).obj E).hom)
    (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase
    (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ E).left inferInstance
    (totalSpacePullbackFst I τ E)

/-- The isomorphism `blowupTotalSpaceIsoPullbackTotalSpace` commutes with the bundle projection to
`Y` and the canonical blowup comparison `I.blowupMap q ≫ (isoBlowup I τ).inv`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_hom_bundleHom [IsBlowupAlong I τ]
    (E : FiniteLocallyFreeSheaf X) :
    (blowupTotalSpaceIsoPullbackTotalSpace I τ E).hom ≫
        ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom =
      I.blowupMap ((totalSpaceScheme X).obj E).hom ≫ (IsBlowupAlong.isoBlowup I τ).inv := by
  have hsq : (blowupTotalSpaceIsoPullbackTotalSpace I τ E).hom ≫
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom ≫ τ =
      (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase ≫
        ((totalSpaceScheme X).obj E).hom :=
    (congrArg (_ ≫ ·) (isPullback_totalSpacePullbackFst τ E).w.symm).trans
      (blowupTotalSpaceIsoPullbackTotalSpace_hom_pullbackFst_assoc I τ E _)
  refine IsBlowupAlong.hom_ext I τ ?_ ?_
  · exact (Category.assoc _ _ _).trans <| hsq.trans <|
      (Scheme.IdealSheafData.blowupMap_blowupToBase I _).symm.trans <|
        (congrArg (_ ≫ ·) (IsBlowupAlong.isoBlowup_inv_comp I τ).symm).trans
          (Category.assoc _ _ _).symm
  · have heq : ((blowupTotalSpaceIsoPullbackTotalSpace I τ E).hom ≫
        ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom) ≫ τ =
        (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase ≫
          ((totalSpaceScheme X).obj E).hom :=
      (Category.assoc _ _ _).trans hsq
    rw [heq, Scheme.IdealSheafData.comap_comp]
    exact (I.comap ((totalSpaceScheme X).obj E).hom).isEffectiveCartier_comap_blowupToBase

/-- The inverse of `blowupTotalSpaceIsoPullbackTotalSpace` commutes with `I.blowupMap` and the
bundle projection to `Y` followed by `isoBlowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupMap [IsBlowupAlong I τ]
    (E : FiniteLocallyFreeSheaf X) :
    (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫
        I.blowupMap ((totalSpaceScheme X).obj E).hom =
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom ≫
        (IsBlowupAlong.isoBlowup I τ).hom := by
  have h := congrArg (fun g ↦ (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫ g ≫
      (IsBlowupAlong.isoBlowup I τ).hom)
    (blowupTotalSpaceIsoPullbackTotalSpace_hom_bundleHom I τ E)
  have hl : (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫
      ((blowupTotalSpaceIsoPullbackTotalSpace I τ E).hom ≫
        ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom) ≫
        (IsBlowupAlong.isoBlowup I τ).hom =
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback τ).obj E)).hom ≫
        (IsBlowupAlong.isoBlowup I τ).hom :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv_hom_id).trans
          (Category.id_comp _)))
  have hr : (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫
      (I.blowupMap ((totalSpaceScheme X).obj E).hom ≫ (IsBlowupAlong.isoBlowup I τ).inv) ≫
        (IsBlowupAlong.isoBlowup I τ).hom =
      (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫
        I.blowupMap ((totalSpaceScheme X).obj E).hom :=
    congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (IsBlowupAlong.isoBlowup I τ).inv_hom_id).trans (Category.comp_id _))
  exact hr.symm.trans (h.symm.trans hl)

/-- The zero section `Y ⟶ 𝕍(τ^* E)` followed by the inverse isomorphism to
`Bl_{I.comap q}(𝕍(E))` and the blowup projection lands in the zero section `X ⟶ 𝕍(E)` over
`τ`. -/
@[reassoc]
theorem zeroSection_comp_blowupTotalSpaceIso_inv_blowupToBase
    [IsBlowupAlong I τ] (E : FiniteLocallyFreeSheaf X) :
    totalSpaceZeroSection ((FiniteLocallyFreeSheaf.pullback τ).obj E) ≫
        (blowupTotalSpaceIsoPullbackTotalSpace I τ E).inv ≫
          (I.comap ((totalSpaceScheme X).obj E).hom).blowupToBase =
      τ ≫ totalSpaceZeroSection E :=
  (congrArg (_ ≫ ·) (blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupToBase I τ E)).trans
    (totalSpaceZeroSection_comp_totalSpacePullbackFst τ E)

/-- Canonical identification between pulling back an invertible sheaf as a finite locally free
sheaf and converting its invertible-sheaf pullback to a finite locally free sheaf. -/
def pullbackToFiniteLocallyFreeIso (f : Y ⟶ X) (L : InvertibleSheaf X) :
    (FiniteLocallyFreeSheaf.pullback f).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree Y).obj ((InvertibleSheaf.pullback f).obj L) :=
  ObjectProperty.isoMk _
    (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj f _).trans
      (InvertibleSheaf.pullback_obj_obj f L).symm))

/-- **Line-bundle specialization (universal property).**
If `τ : Y ⟶ X` is a blowup of `X` along `I` and `L` is an invertible sheaf (line bundle) on `X`,
then the base-change projection `𝕍(τ^* L) ⟶ 𝕍(L)` is a blowup of `𝕍(L)` along `I.comap q_L`. -/
theorem totalSpacePullbackFst_invertibleSheaf [IsBlowupAlong I τ] (L : InvertibleSheaf X) :
    IsBlowupAlong
      (I.comap ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom)
      (TauCeti.AlgebraicGeometry.totalSpacePullbackFst τ
        ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left :=
  totalSpacePullbackFst I τ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)

/-- Canonical isomorphism between the blowup of a line bundle total space `𝕍(L)` along
`I.comap q_L` and the total space `𝕍(τ^* L)` of the pulled-back invertible sheaf over a blowup
`τ : Y ⟶ X` along `I`. -/
def blowupTotalSpaceIsoPullbackInvertibleSheaf [IsBlowupAlong I τ] (L : InvertibleSheaf X) :
    (I.comap
      ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom).blowup ≅
      ((totalSpaceScheme Y).obj
        ((InvertibleSheaf.toFiniteLocallyFree Y).obj ((InvertibleSheaf.pullback τ).obj L))).left :=
  blowupTotalSpaceIsoPullbackTotalSpace I τ ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≪≫
    (MorphismProperty.Over.forget _ _ Y ⋙ Over.forget Y).mapIso
      ((totalSpaceScheme Y).mapIso (pullbackToFiniteLocallyFreeIso τ L))

/-- Compatibility of `blowupTotalSpaceIsoPullbackInvertibleSheaf` with the bundle projection to
`Y`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackInvertibleSheaf_hom_bundleHom [IsBlowupAlong I τ]
    (L : InvertibleSheaf X) :
    (blowupTotalSpaceIsoPullbackInvertibleSheaf I τ L).hom ≫
        ((totalSpaceScheme Y).obj
          ((InvertibleSheaf.toFiniteLocallyFree Y).obj
            ((InvertibleSheaf.pullback τ).obj L))).hom =
      I.blowupMap ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom ≫
        (IsBlowupAlong.isoBlowup I τ).inv :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (MorphismProperty.Over.w
      ((totalSpaceScheme Y).map (pullbackToFiniteLocallyFreeIso τ L).hom))).trans
      (blowupTotalSpaceIsoPullbackTotalSpace_hom_bundleHom I τ _)

/-- The inverse of `blowupTotalSpaceIsoPullbackInvertibleSheaf` commutes with `I.blowupMap` and
the bundle projection to `Y` followed by `isoBlowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackInvertibleSheaf_inv_blowupMap [IsBlowupAlong I τ]
    (L : InvertibleSheaf X) :
    (blowupTotalSpaceIsoPullbackInvertibleSheaf I τ L).inv ≫
        I.blowupMap
          ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom =
      ((totalSpaceScheme Y).obj
        ((InvertibleSheaf.toFiniteLocallyFree Y).obj ((InvertibleSheaf.pullback τ).obj L))).hom ≫
        (IsBlowupAlong.isoBlowup I τ).hom :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupMap I τ _)).trans <|
      (Category.assoc _ _ _).symm.trans <|
        congrArg (· ≫ _) (MorphismProperty.Over.w
          ((totalSpaceScheme Y).map (pullbackToFiniteLocallyFreeIso τ L).inv))

end IsBlowupAlong

namespace Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Canonical isomorphism between the blowup of a line bundle total space `𝕍(L)` along
`I.comap q_L` and the total space `𝕍(τ^* L)` over `I.blowup` (`τ = I.blowupToBase`). -/
def blowupTotalSpaceIsoPullbackInvertibleSheaf (L : InvertibleSheaf X) :
    (I.comap
      ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom).blowup ≅
      ((totalSpaceScheme I.blowup).obj
        ((InvertibleSheaf.toFiniteLocallyFree I.blowup).obj
          ((InvertibleSheaf.pullback I.blowupToBase).obj L))).left :=
  I.blowupTotalSpaceIsoPullbackTotalSpace ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≪≫
    (MorphismProperty.Over.forget _ _ I.blowup ⋙ Over.forget I.blowup).mapIso
      ((totalSpaceScheme I.blowup).mapIso
        (IsBlowupAlong.pullbackToFiniteLocallyFreeIso I.blowupToBase L))

/-- Compatibility of `Scheme.IdealSheafData.blowupTotalSpaceIsoPullbackInvertibleSheaf` with the
bundle projection to `I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackInvertibleSheaf_hom_bundleHom (L : InvertibleSheaf X) :
    (I.blowupTotalSpaceIsoPullbackInvertibleSheaf L).hom ≫
        ((totalSpaceScheme I.blowup).obj
          ((InvertibleSheaf.toFiniteLocallyFree I.blowup).obj
            ((InvertibleSheaf.pullback I.blowupToBase).obj L))).hom =
      I.blowupMap
        ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (MorphismProperty.Over.w
      ((totalSpaceScheme I.blowup).map
        (IsBlowupAlong.pullbackToFiniteLocallyFreeIso I.blowupToBase L).hom))).trans
      (I.blowupTotalSpaceIsoPullbackTotalSpace_hom_bundleHom _)

/-- The inverse of `Scheme.IdealSheafData.blowupTotalSpaceIsoPullbackInvertibleSheaf` commutes
with `I.blowupMap` and the bundle projection to `I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupTotalSpaceIsoPullbackInvertibleSheaf_inv_blowupMap (L : InvertibleSheaf X) :
    (I.blowupTotalSpaceIsoPullbackInvertibleSheaf L).inv ≫
        I.blowupMap
          ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).hom =
      ((totalSpaceScheme I.blowup).obj
        ((InvertibleSheaf.toFiniteLocallyFree I.blowup).obj
          ((InvertibleSheaf.pullback I.blowupToBase).obj L))).hom :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (I.blowupTotalSpaceIsoPullbackTotalSpace_inv_blowupMap _)).trans
      (MorphismProperty.Over.w
        ((totalSpaceScheme I.blowup).map
          (IsBlowupAlong.pullbackToFiniteLocallyFreeIso I.blowupToBase L).inv))

end Scheme.IdealSheafData

/-! ### 5. Concrete nontrivial and degenerate witnesses on `Spec ℤ` -/

section Witnesses

/-- **Nontrivial witness:** blowing up the total space of the trivial line bundle over `Spec ℤ`
along the pullback of the principal ideal `(2)` yields a nontrivial scheme (admitting an
isomorphism to the affine line over `Bl_{(2)}(Spec ℤ) ≅ Spec ℤ`). -/
theorem nontrivial_blowup_totalSpace_specIntSpanTwoIdeal :
    Nontrivial
      (specIntSpanTwoIdeal.comap
        ((totalSpaceScheme (Spec (.of ℤ))).obj
          ((InvertibleSheaf.toFiniteLocallyFree (Spec (.of ℤ))).obj
            (InvertibleSheaf.trivial (Spec (.of ℤ))))).hom).blowup := by
  let L := InvertibleSheaf.trivial (Spec (.of ℤ))
  let E := (InvertibleSheaf.toFiniteLocallyFree (Spec (.of ℤ))).obj L
  let B := specIntSpanTwoIdeal.blowup
  have hB : Nontrivial B := nontrivial_blowup_specIntSpanTwoIdeal
  obtain ⟨b₁, b₂, hb⟩ := hB
  let e : (specIntSpanTwoIdeal.comap ((totalSpaceScheme (Spec (.of ℤ))).obj E).hom).blowup ≅
      ((totalSpaceScheme B).obj
        ((FiniteLocallyFreeSheaf.pullback specIntSpanTwoIdeal.blowupToBase).obj E)).left :=
    specIntSpanTwoIdeal.blowupTotalSpaceIsoPullbackTotalSpace E
  let s : B ⟶ ((totalSpaceScheme B).obj
      ((FiniteLocallyFreeSheaf.pullback specIntSpanTwoIdeal.blowupToBase).obj E)).left :=
    totalSpaceZeroSection _
  refine ⟨e.inv (s b₁), e.inv (s b₂), fun h ↦ hb ?_⟩
  have h1 : (s ≫ ((totalSpaceScheme B).obj
      ((FiniteLocallyFreeSheaf.pullback specIntSpanTwoIdeal.blowupToBase).obj E)).hom) b₁ = b₁ := by
    rw [totalSpaceZeroSection_comp_hom]; rfl
  have h2 : (s ≫ ((totalSpaceScheme B).obj
      ((FiniteLocallyFreeSheaf.pullback specIntSpanTwoIdeal.blowupToBase).obj E)).hom) b₂ = b₂ := by
    rw [totalSpaceZeroSection_comp_hom]; rfl
  have hs : s b₁ = s b₂ := by
    have h' := congrArg e.hom h
    have hinv₁ : (e.inv ≫ e.hom) (s b₁) = s b₁ := by rw [e.inv_hom_id]; rfl
    have hinv₂ : (e.inv ≫ e.hom) (s b₂) = s b₂ := by rw [e.inv_hom_id]; rfl
    exact hinv₁.symm.trans (h'.trans hinv₂)
  exact h1.symm.trans ((congrArg
    ((totalSpaceScheme B).obj
      ((FiniteLocallyFreeSheaf.pullback specIntSpanTwoIdeal.blowupToBase).obj E)).hom hs).trans h2)

/-- **Degenerate witness:** blowing up the total space of the trivial line bundle over `Spec ℤ`
along the pullback of the zero ideal sheaf `⊥` yields the empty scheme. -/
theorem isEmpty_blowup_totalSpace_bot_specInt :
    IsEmpty
      (((⊥ : (Spec (.of ℤ)).IdealSheafData).comap
        ((totalSpaceScheme (Spec (.of ℤ))).obj
          ((InvertibleSheaf.toFiniteLocallyFree (Spec (.of ℤ))).obj
            (InvertibleSheaf.trivial (Spec (.of ℤ))))).hom)).blowup := by
  let L := InvertibleSheaf.trivial (Spec (.of ℤ))
  let E := (InvertibleSheaf.toFiniteLocallyFree (Spec (.of ℤ))).obj L
  let q := ((totalSpaceScheme (Spec (.of ℤ))).obj E).hom
  have hbot : (⊥ : (Spec (.of ℤ)).IdealSheafData).comap q = ⊥ :=
    Scheme.IdealSheafData.comap_bot q
  rw [hbot]
  infer_instance

end Witnesses

end

end AlgebraicGeometry
