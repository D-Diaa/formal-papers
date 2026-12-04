module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Bifunctor.Unitor
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Resolution

/-!
# K-Flat Symmetry, Resolutions, and Model Independence

Totalized tensor products of `ℤ`-indexed cochain complexes on module sheaves and scheme modules,
Koszul-signed total-tensor symmetry `CochainComplex.koszulSymmIso`, the unbounded `K`-flat
resolution interface `CochainComplex.HasKFlatResolutions`, model independence for right and left
`K`-flat tensoring, and flat/bounded-above total-complex properties.

## Main declarations

* `SheafOfModules.instHasTensor`, `AlgebraicGeometry.Scheme.Modules.instMonoidalPreadditive`,
  `AlgebraicGeometry.Scheme.Modules.instHasTensor`.
* `CochainComplex.koszulSymmIso`, `CochainComplex.ιTensorObj_koszulSymmIso_hom_f`,
  `CochainComplex.koszulSymmIso_hom_naturality`.
* `CochainComplex.HasKFlatResolutions`, `CochainComplex.instHasKFlatResolutionsModuleCat`,
  `CochainComplex.instHasKFlatResolutionsSheafOfModules`,
  `AlgebraicGeometry.Scheme.Modules.instHasKFlatResolutions`.
* `CochainComplex.quasiIso_tensorHom_id_of_braided`, `CochainComplex.kFlatTensorRight`,
  `CochainComplex.kFlatTensorRightModelIso`, `CochainComplex.kFlatTensorRightMap`,
  `CochainComplex.quasiIso_tensorHom_id_of_isKFlat`,
  `CochainComplex.quasiIso_id_tensorHom_of_isKFlat`,
  `CochainComplex.isIso_kFlatTensorMap_of_hasKFlatResolutions`,
  `CochainComplex.isIso_kFlatTensorRightMap_of_hasKFlatResolutions`.
* `CochainComplex.isKFlat_single_unit`, `CochainComplex.kFlatTensorUnitIso`,
  `CochainComplex.isKFlat_single_of_flat_of_monoidalClosed`,
  `CochainComplex.isStrictlyLE_tensorObj`, `CochainComplex.tensorSingleRightZeroIso`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory HomologicalComplex
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Type u} [SmallCategory S] {J : GrothendieckTopology S}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Pairwise totalized tensor products exist for `ℤ`-indexed cochain complexes of module sheaves. -/
instance instHasTensor (R : Sheaf J CommRingCat.{u}) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    ∀ K L : CochainComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) ℤ,
      HasTensor K L := by
  let _ := TauCeti.SheafOfModules.monoidalCategory R
  let _ := TauCeti.SheafOfModules.monoidalPreadditive R
  let _ : HasColimitsOfSize.{0, 0} (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    hasColimitsOfSizeShrink.{0, 0, u, u} _
  intro K L; infer_instance

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

/-- The monoidal category `X.Modules` of `𝒪_X`-modules on a scheme `X` is monoidal preadditive. -/
instance instMonoidalPreadditive (X : Scheme.{u}) : MonoidalPreadditive X.Modules :=
  TauCeti.SheafOfModules.monoidalPreadditive X.sheaf

/-- Pairwise totalized tensor products exist for `ℤ`-indexed cochain complexes of `𝒪_X`-modules. -/
instance instHasTensor (X : Scheme.{u}) (K L : CochainComplex X.Modules ℤ) : HasTensor K L := by
  let _ : HasColimitsOfSize.{0, 0} X.Modules :=
    hasColimitsOfSizeShrink.{0, 0, u, u} (SheafOfModules.{u} X.ringCatSheaf)
  infer_instance

end AlgebraicGeometry.Scheme.Modules

namespace CochainComplex

section KoszulSymmetry

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

private def koszulSymmSummand (K L : CochainComplex C ℤ) [HasTensor L K] (p q j : ℤ)
    (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = j) :
    K.X p ⊗ L.X q ⟶ (tensorObj L K).X j :=
  (p * q).negOnePow • ((β_ (K.X p) (L.X q)).hom ≫ ιTensorObj L K q p j (by dsimp at h ⊢; omega))

private def koszulSymmInvSummand (K L : CochainComplex C ℤ) [HasTensor K L] (q p j : ℤ)
    (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (q, p) = j) :
    L.X q ⊗ K.X p ⟶ (tensorObj K L).X j :=
  (p * q).negOnePow • ((β_ (K.X p) (L.X q)).inv ≫ ιTensorObj K L p q j (by dsimp at h ⊢; omega))

/-- Koszul-signed symmetry isomorphism `tensorObj K L ≅ tensorObj L K` of totalized tensor
complexes. -/
def koszulSymmIso (K L : CochainComplex C ℤ) [HasTensor K L] [HasTensor L K] :
    tensorObj K L ≅ tensorObj L K :=
  Hom.isoOfComponents
    (fun j ↦
      { hom := mapBifunctorDesc (koszulSymmSummand K L · · j ·)
        inv := mapBifunctorDesc (koszulSymmInvSummand K L · · j ·)
        hom_inv_id := mapBifunctor.hom_ext fun p q _ ↦ by
          simp only [ι_mapBifunctorDesc_assoc, koszulSymmSummand, Linear.units_smul_comp,
            Category.assoc, ι_mapBifunctorDesc, koszulSymmInvSummand, Linear.comp_units_smul,
            smul_smul, Iso.hom_inv_id_assoc, Category.comp_id]
          rw [← Int.negOnePow_add, Int.negOnePow_even _ ⟨p * q, rfl⟩, one_smul]
        inv_hom_id := mapBifunctor.hom_ext fun q p _ ↦ by
          simp only [ι_mapBifunctorDesc_assoc, koszulSymmInvSummand, Linear.units_smul_comp,
            Category.assoc, ι_mapBifunctorDesc, koszulSymmSummand, Linear.comp_units_smul,
            smul_smul, Iso.inv_hom_id_assoc, Category.comp_id]
          rw [← Int.negOnePow_add, Int.negOnePow_even _ ⟨p * q, rfl⟩, one_smul] })
    (fun j j' hjj' ↦ by
      obtain rfl : j + 1 = j' := hjj'
      refine mapBifunctor.hom_ext fun p q h ↦ ?_
      rw [ι_mapBifunctorDesc_assoc, mapBifunctor.d_eq L K, mapBifunctor.d_eq K L, koszulSymmSummand]
      replace h : p + q = j := h
      simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
        mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc]
      rw [mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk q (q + 1) rfl) p (j + 1) (by dsimp; omega),
        mapBifunctor.d₂_eq _ _ _ _ q (ComplexShape.up_mk p (p + 1) rfl) (j + 1) (by dsimp; omega),
        mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk p (p + 1) rfl) q (j + 1) (by dsimp; omega),
        mapBifunctor.d₂_eq _ _ _ _ p (ComplexShape.up_mk q (q + 1) rfl) (j + 1) (by dsimp; omega)]
      simp only [ComplexShape.ε₁_def, ComplexShape.ε₂_def, ComplexShape.ε_up_ℤ, one_smul,
        curriedTensor_map_app, curriedTensor_obj_map, Linear.units_smul_comp,
        Linear.comp_units_smul, Category.assoc, ι_mapBifunctorDesc, koszulSymmSummand, smul_smul]
      have hs₁ : ((p + 1) * q).negOnePow = (p * q).negOnePow * q.negOnePow := by
        rw [show (p + 1) * q = p * q + q by ring, Int.negOnePow_add]
      have hs₂ : p.negOnePow * (p * (q + 1)).negOnePow = (p * q).negOnePow := by
        rw [show p * (q + 1) = p * q + p by ring, Int.negOnePow_add, ← mul_assoc,
          mul_comm p.negOnePow (p * q).negOnePow, mul_assoc, ← Int.negOnePow_add,
          Int.negOnePow_even _ ⟨p, rfl⟩, mul_one]
      rw [hs₁, hs₂, ← BraidedCategory.braiding_naturality_left_assoc,
        ← BraidedCategory.braiding_naturality_right_assoc]
      exact add_comm _ _)

/-- On the `(p, q)`-summand inclusion, `(koszulSymmIso K L).hom` acts by the braiding
`β_ (K.X p) (L.X q)` scaled by the Koszul sign `(-1)^(p * q)`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_koszulSymmIso_hom_f (K L : CochainComplex C ℤ)
    [HasTensor K L] [HasTensor L K] (p q j : ℤ)
    (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = j) :
    ιTensorObj K L p q j h ≫ (koszulSymmIso K L).hom.f j =
      (p * q).negOnePow • ((β_ (K.X p) (L.X q)).hom ≫
        ιTensorObj L K q p j (by dsimp at h ⊢; omega)) := by
  simp [koszulSymmIso, koszulSymmSummand]

/-- Naturality of `koszulSymmIso` with respect to morphisms in both factors. -/
@[reassoc]
theorem koszulSymmIso_hom_naturality {K K' L L' : CochainComplex C ℤ}
    [HasTensor K L] [HasTensor L K] [HasTensor K' L'] [HasTensor L' K']
    (f : K ⟶ K') (g : L ⟶ L') :
    tensorHom f g ≫ (koszulSymmIso K' L').hom = (koszulSymmIso K L).hom ≫ tensorHom g f := by
  ext j : 1; refine mapBifunctor.hom_ext fun p q h ↦ ?_
  simp only [HomologicalComplex.comp_f, HomologicalComplex.tensorHom, ι_mapBifunctorMap_assoc,
    ιTensorObj_koszulSymmIso_hom_f, ιTensorObj_koszulSymmIso_hom_f_assoc, curriedTensor_map_app,
    curriedTensor_obj_map, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
    ι_mapBifunctorMap]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, MonoidalCategory.whisker_exchange_assoc]

end KoszulSymmetry

/-- Existence of unbounded `K`-flat resolutions for all `ℤ`-indexed cochain complexes in `C`. -/
class HasKFlatResolutions (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L] : Prop where
  /-- Every cochain complex in `C` admits a quasi-isomorphism from a `K`-flat complex. -/
  exists_quasiIso_isKFlat (K : CochainComplex C ℤ) :
    ∃ (P : CochainComplex C ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsKFlat

/-- Modules over a commutative ring admit unbounded `K`-flat resolutions. -/
instance instHasKFlatResolutionsModuleCat {R : Type u} [CommRing R] :
    HasKFlatResolutions (ModuleCat.{u} R) where
  exists_quasiIso_isKFlat K :=
    let ⟨P, π, hπ, hP⟩ := K.exists_quasiIso_isKFlat_moduleCat; ⟨P, π, hπ, hP⟩

section SheafHasKFlatResolutions

variable {S : Type u} [SmallCategory S] {J : GrothendieckTopology S}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Module sheaves over a sheaf of commutative rings on a small site admit `K`-flat resolutions. -/
instance instHasKFlatResolutionsSheafOfModules (R : Sheaf J CommRingCat.{u}) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    HasKFlatResolutions (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) := by
  let _ := TauCeti.SheafOfModules.monoidalCategory R
  let _ := TauCeti.SheafOfModules.monoidalPreadditive R
  let _ := SheafOfModules.instHasTensor R
  exact ⟨fun K ↦ let ⟨P, π, hπ, _, hP⟩ := exists_quasiIso_isKFlat_sheafOfModules K; ⟨P, π, hπ, hP⟩⟩

end SheafHasKFlatResolutions

section ModelIndependence

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [∀ K L : CochainComplex C ℤ, HasTensor K L]

/-- Tensoring on the right with a `K`-flat complex preserves quasi-isomorphisms. -/
instance quasiIso_tensorHom_id_of_braided (Q : CochainComplex C ℤ) [Q.IsKFlat]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] : QuasiIso (tensorHom f (𝟙 Q)) :=
  quasiIso_of_arrow_mk_iso (tensorHom (𝟙 Q) f) (tensorHom f (𝟙 Q))
    (Arrow.isoMk (koszulSymmIso Q K) (koszulSymmIso Q L)
      (koszulSymmIso_hom_naturality (𝟙 Q) f).symm)

/-- Right-sided tensoring with a `K`-flat complex, followed by `Q`, inverts quasi-isomorphisms. -/
theorem isInvertedBy_tensorRight_comp_Q [HasDerivedCategory C]
    (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    (quasiIso C (.up ℤ)).IsInvertedBy
      (((curriedTensor C).map₂CochainComplex.flip.obj Q) ⋙ DerivedCategory.Q) := by
  intro A B f hf; have : QuasiIso f := hf
  simpa only [Functor.comp_map, Functor.comp_obj, Functor.flip_obj_obj, Functor.flip_obj_map,
    curriedTensor_map₂CochainComplex_obj_obj, curriedTensor_map₂CochainComplex_map_app] using
    (inferInstance : IsIso (DerivedCategory.Q.map (tensorHom f (𝟙 Q))))

/-- Tensoring a derived object on the right with a specified `K`-flat complex `Q`. -/
def kFlatTensorRight [HasDerivedCategory C] (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    DerivedCategory C ⥤ DerivedCategory C :=
  Localization.lift (((curriedTensor C).map₂CochainComplex.flip.obj Q) ⋙ DerivedCategory.Q)
    Q.isInvertedBy_tensorRight_comp_Q DerivedCategory.Q

/-- Defining characterization of `CochainComplex.kFlatTensorRight` as a localization lift. -/
theorem kFlatTensorRight_def [HasDerivedCategory C] (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    Q.kFlatTensorRight = Localization.lift
      (((curriedTensor C).map₂CochainComplex.flip.obj Q) ⋙ DerivedCategory.Q)
      Q.isInvertedBy_tensorRight_comp_Q DerivedCategory.Q := (rfl)

/-- `kFlatTensorRight` lifts totalized right tensoring along `DerivedCategory.Q`. -/
instance instLiftingKFlatTensorRight [HasDerivedCategory C] (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    Localization.Lifting DerivedCategory.Q (quasiIso C (.up ℤ))
      (((curriedTensor C).map₂CochainComplex.flip.obj Q) ⋙ DerivedCategory.Q)
      Q.kFlatTensorRight := by rw [kFlatTensorRight_def]; infer_instance

/-- Model isomorphism identifying `Q ⋙ Q.kFlatTensorRight` with totalized right tensoring. -/
def kFlatTensorRightModelIso [HasDerivedCategory C] (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    DerivedCategory.Q ⋙ Q.kFlatTensorRight ≅
      ((curriedTensor C).map₂CochainComplex.flip.obj Q) ⋙ DerivedCategory.Q :=
  Localization.Lifting.iso DerivedCategory.Q (quasiIso C (.up ℤ)) _ _

/-- Natural transformation between right-sided derived tensor functors induced by `g : Q₁ ⟶ Q₂`. -/
def kFlatTensorRightMap [HasDerivedCategory C] {Q₁ Q₂ : CochainComplex C ℤ}
    [Q₁.IsKFlat] [Q₂.IsKFlat] (g : Q₁ ⟶ Q₂) : Q₁.kFlatTensorRight ⟶ Q₂.kFlatTensorRight :=
  Localization.liftNatTrans DerivedCategory.Q (quasiIso C (.up ℤ)) _ _ _ _
    (whiskerRight ((curriedTensor C).map₂CochainComplex.flip.map g) DerivedCategory.Q)

/-- `kFlatTensorRightMap` sends the identity morphism on `Q` to the identity natural
transformation on `Q.kFlatTensorRight`. -/
@[simp]
theorem kFlatTensorRightMap_id [HasDerivedCategory C] (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    kFlatTensorRightMap (𝟙 Q) = 𝟙 Q.kFlatTensorRight := by simp [kFlatTensorRightMap]

/-- `kFlatTensorRightMap` preserves composition of morphisms between `K`-flat complexes. -/
@[simp]
theorem kFlatTensorRightMap_comp [HasDerivedCategory C] {Q₁ Q₂ Q₃ : CochainComplex C ℤ}
    [Q₁.IsKFlat] [Q₂.IsKFlat] [Q₃.IsKFlat] (g₁ : Q₁ ⟶ Q₂) (g₂ : Q₂ ⟶ Q₃) :
    kFlatTensorRightMap (g₁ ≫ g₂) = kFlatTensorRightMap g₁ ≫ kFlatTensorRightMap g₂ := by
  simp only [kFlatTensorRightMap, Functor.map_comp, whiskerRight_comp]
  exact (Localization.comp_liftNatTrans DerivedCategory.Q (quasiIso C (.up ℤ))
    _ _ _ _ _ _ _ _).symm

section WithResolutions

variable [HasKFlatResolutions C]

/-- Any quasi-isomorphism between `K`-flat complexes remains a quasi-isomorphism after tensoring on
the right with an arbitrary cochain complex. -/
instance quasiIso_tensorHom_id_of_isKFlat {P₁ P₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] (f : P₁ ⟶ P₂) [QuasiIso f] (A : CochainComplex C ℤ) :
    QuasiIso (tensorHom f (𝟙 A)) := by
  obtain ⟨Q, q, hq, hQ⟩ := HasKFlatResolutions.exists_quasiIso_isKFlat A
  have : QuasiIso q := hq; have : Q.IsKFlat := hQ
  have hsq : tensorHom (𝟙 P₁) q ≫ tensorHom f (𝟙 A) = tensorHom f (𝟙 Q) ≫ tensorHom (𝟙 P₂) q := by
    simp only [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp, Category.id_comp,
      Category.comp_id]
  refine (quasiIso_iff_comp_left (tensorHom (𝟙 P₁) q) (tensorHom f (𝟙 A))).1 ?_
  rw [hsq]; infer_instance

/-- Any quasi-isomorphism between `K`-flat complexes remains a quasi-isomorphism after tensoring on
the left with an arbitrary cochain complex. -/
instance quasiIso_id_tensorHom_of_isKFlat (A : CochainComplex C ℤ)
    {Q₁ Q₂ : CochainComplex C ℤ} [Q₁.IsKFlat] [Q₂.IsKFlat] (g : Q₁ ⟶ Q₂) [QuasiIso g] :
    QuasiIso (tensorHom (𝟙 A) g) :=
  quasiIso_of_arrow_mk_iso (tensorHom g (𝟙 A)) (tensorHom (𝟙 A) g)
    (Arrow.isoMk (koszulSymmIso Q₁ A) (koszulSymmIso Q₂ A)
      (koszulSymmIso_hom_naturality g (𝟙 A)).symm)

/-- A quasi-isomorphism `f : P₁ ⟶ P₂` between `K`-flat models induces an isomorphism
`kFlatTensorMap f` of endofunctors of `DerivedCategory C`. -/
instance isIso_kFlatTensorMap_of_hasKFlatResolutions [HasDerivedCategory C]
    {P₁ P₂ : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat] (f : P₁ ⟶ P₂) [QuasiIso f] :
    IsIso (kFlatTensorMap f) := by
  have : IsIso (whiskerRight ((curriedTensor C).map₂CochainComplex.map f) DerivedCategory.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]; intro A
    simp only [whiskerRight_app, curriedTensor_map₂CochainComplex_map_app,
      Functor.comp_obj, curriedTensor_map₂CochainComplex_obj_obj]
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map (tensorHom f (𝟙 A))))
  rw [kFlatTensorMap_eq_liftNatTrans]
  exact (Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ)) _ _
    P₁.kFlatTensor P₂.kFlatTensor
    (asIso (whiskerRight ((curriedTensor C).map₂CochainComplex.map f) DerivedCategory.Q))).isIso_hom

/-- A quasi-isomorphism `g : Q₁ ⟶ Q₂` between `K`-flat models induces an isomorphism
`kFlatTensorRightMap g` of endofunctors of `DerivedCategory C`. -/
instance isIso_kFlatTensorRightMap_of_hasKFlatResolutions [HasDerivedCategory C]
    {Q₁ Q₂ : CochainComplex C ℤ} [Q₁.IsKFlat] [Q₂.IsKFlat] (g : Q₁ ⟶ Q₂) [QuasiIso g] :
    IsIso (kFlatTensorRightMap g) := by
  have : IsIso
      (whiskerRight ((curriedTensor C).map₂CochainComplex.flip.map g) DerivedCategory.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]; intro A
    simp only [whiskerRight_app, Functor.flip_obj_obj, Functor.flip_map_app, Functor.comp_obj,
      curriedTensor_map₂CochainComplex_obj_obj, curriedTensor_map₂CochainComplex_obj_map]
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map (tensorHom (𝟙 A) g)))
  exact (Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ)) _ _
    Q₁.kFlatTensorRight Q₂.kFlatTensorRight
    (asIso (whiskerRight
      ((curriedTensor C).map₂CochainComplex.flip.map g) DerivedCategory.Q))).isIso_hom

end WithResolutions

end ModelIndependence

section GeneralComplexProperties

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L]

/-- The monoidal unit placed in degree `0` is `K`-flat. -/
instance isKFlat_single_unit : IsKFlat ((CochainComplex.singleFunctor C 0).obj (𝟙_ C)) := by
  have : PreservesFiniteLimits (tensorLeft (𝟙_ C)) :=
    preservesFiniteLimits_of_natIso (MonoidalCategory.leftUnitorNatIso C).symm
  have : PreservesFiniteColimits (tensorLeft (𝟙_ C)) :=
    preservesFiniteColimits_of_natIso (MonoidalCategory.leftUnitorNatIso C).symm
  exact isKFlat_single_of_flat (𝟙_ C) 0

/-- Left derived tensoring with `(𝟙_ C)[0]` is naturally isomorphic to `𝟭 (DerivedCategory C)`. -/
def kFlatTensorUnitIso [HasDerivedCategory C] :
    ((CochainComplex.singleFunctor C 0).obj (𝟙_ C)).kFlatTensor ≅ 𝟭 (DerivedCategory C) :=
  Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ))
    (((curriedTensor C).map₂CochainComplex.obj ((CochainComplex.singleFunctor C 0).obj (𝟙_ C))) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q _ (𝟭 (DerivedCategory C))
    (Functor.isoWhiskerRight
      (NatIso.ofComponents
        (fun K ↦ Functor.mapBifunctorLeftUnitor (curriedTensor C) (𝟙_ C)
          (MonoidalCategory.leftUnitorNatIso C) K)
        (fun f ↦ Functor.mapBifunctorLeftUnitor_naturality (curriedTensor C) (𝟙_ C)
          (MonoidalCategory.leftUnitorNatIso C) f))
      DerivedCategory.Q ≪≫ DerivedCategory.Q.leftUnitor)

/-- In a closed monoidal abelian category, any flat object `F` placed in degree `n` is `K`-flat. -/
theorem isKFlat_single_of_flat_of_monoidalClosed [MonoidalClosed C] (F : C) (n : ℤ)
    [PreservesFiniteLimits (tensorLeft F)] :
    IsKFlat ((CochainComplex.singleFunctor C n).obj F) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft F) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft F)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (tensorLeft F) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft F)
  exact isKFlat_single_of_flat F n

/-- Upper support of `tensorObj P B`: if `P.IsStrictlyLE a`, `B.IsStrictlyLE b`, and `a + b ≤ ab`,
then `(tensorObj P B).IsStrictlyLE ab`. -/
theorem isStrictlyLE_tensorObj (P B : CochainComplex C ℤ) (a b ab : ℤ) (hab : a + b ≤ ab)
    [P.IsStrictlyLE a] [B.IsStrictlyLE b] : IsStrictlyLE (tensorObj P B) ab := by
  rw [isStrictlyLE_iff]; intro n hn; rw [IsZero.iff_id_eq_zero]
  refine mapBifunctor.hom_ext fun p q (hpq : p + q = n) ↦ ?_
  rcases (show a < p ∨ b < q by omega) with hp | hq
  · exact ((tensorRight (B.X q)).map_isZero (P.isZero_of_isStrictlyLE a p hp)).eq_of_src _ _
  · exact ((tensorLeft (P.X p)).map_isZero (B.isZero_of_isStrictlyLE b q hq)).eq_of_src _ _

private def tensorSingleRightZeroX (P : CochainComplex C ℤ) (G : C) (j : ℤ) :
    (tensorObj P ((CochainComplex.singleFunctor C 0).obj G)).X j ≅ P.X j ⊗ G :=
  mapBifunctorSingleSummandIso P ((CochainComplex.singleFunctor C 0).obj G)
    (curriedTensor C) (.up ℤ) j 0 j (add_zero j) (fun p q hpq hne ↦ by
      have hq : q ≠ 0 := by rintro rfl; exact hne ⟨by dsimp at hpq; omega, rfl⟩
      exact (tensorLeft (P.X p)).map_isZero (isZero_single_obj_X (.up ℤ) 0 G q hq)) ≪≫
    whiskerLeftIso (P.X j) (singleObjXSelf (.up ℤ) 0 G)

/-- Totalized tensoring of `P` on the right with `G[0]` is isomorphic to applying `tensorRight G`
termwise to `P`. -/
def tensorSingleRightZeroIso (P : CochainComplex C ℤ) (G : C) :
    tensorObj P ((CochainComplex.singleFunctor C 0).obj G) ≅
      ((tensorRight G).mapHomologicalComplex (.up ℤ)).obj P :=
  (Hom.isoOfComponents (fun j ↦ (tensorSingleRightZeroX P G j).symm) (fun j j' hjj' ↦ by
    obtain rfl : j + 1 = j' := hjj'
    have hd₂ : mapBifunctor.d₂ P ((CochainComplex.singleFunctor C 0).obj G)
        (curriedTensor C) (.up ℤ) j 0 (j + 1) = 0 := by
      rw [mapBifunctor.d₂_eq _ _ _ _ j (show (ComplexShape.up ℤ).Rel 0 1 from zero_add 1) (j + 1)
        rfl]
      simp [CochainComplex.singleFunctor, HomologicalComplex.single_obj_d]
    change (tensorSingleRightZeroX P G j).inv ≫
        (tensorObj P ((CochainComplex.singleFunctor C 0).obj G)).d j (j + 1) =
      (P.d j (j + 1) ▷ G) ≫ (tensorSingleRightZeroX P G (j + 1)).inv
    simp only [tensorSingleRightZeroX, Iso.trans_inv, whiskerLeftIso_inv,
      mapBifunctorSingleSummandIso_inv, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
      mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, hd₂, comp_zero, add_zero]
    rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl)
      0 (j + 1) (add_zero (j + 1))]
    simp only [ComplexShape.ε₁_def, one_smul, curriedTensor_map_app]
    rw [← MonoidalCategory.whisker_exchange_assoc])).symm

end GeneralComplexProperties

end CochainComplex

namespace AlgebraicGeometry.Scheme.Modules

/-- Sheaves of `𝒪_X`-modules on any scheme `X` admit unbounded `K`-flat resolutions. -/
instance instHasKFlatResolutions (X : Scheme.{u}) :
    CochainComplex.HasKFlatResolutions X.Modules :=
  ⟨fun K ↦
    let ⟨P, π, hπ, _, hP⟩ :=
      CochainComplex.exists_quasiIso_isKFlat_sheafOfModules (R := X.sheaf) K
    ⟨P, π, hπ, hP⟩⟩

end AlgebraicGeometry.Scheme.Modules
