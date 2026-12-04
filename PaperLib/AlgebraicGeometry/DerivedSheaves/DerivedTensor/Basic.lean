module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.DerivedTensor.KFlat
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift

/-!
# Derived Tensor Bifunctor and Ringed-Site Amplitude

Using Koszul symmetry and model independence from
`PaperLib.AlgebraicGeometry.DerivedSheaves.DerivedTensor.KFlat`, we construct the canonical
model-independent derived tensor bifunctor `DerivedCategory.derivedTensor`, prove model
computation, left unitality, Koszul symmetry, left/right shift compatibility, and flat
single-complex collapse, and establish sharp `a + b` bounded-above amplitude (`D^-`) and global
degree-`0` homology identification on arbitrary ringed sites.

## Main declarations

* `DerivedCategory.derivedTensor`, `DerivedCategory.derivedTensorKFlatIso`,
  `DerivedCategory.derivedTensor_map_Q_map`, `DerivedCategory.derivedTensorModelIso`,
  `DerivedCategory.derivedTensorModelIso_hom_naturality`,
  `DerivedCategory.derivedTensorUnitLeftIso`, `DerivedCategory.derivedTensorSymmIso`,
  `DerivedCategory.derivedTensorSymmNatIso`, `DerivedCategory.commShiftDerivedTensorObj`,
  `DerivedCategory.derivedTensorShiftLeftIso`,
  `DerivedCategory.homologyDerivedTensorSingleIsoOfKFlatRes`,
  `DerivedCategory.derivedTensorSingleIso`,
  `DerivedCategory.isZero_homology_derivedTensor_single_of_ne`,
  `DerivedCategory.derivedTensorSingleIsoOfMonoidalClosed`,
  `DerivedCategory.isZero_homology_derivedTensor_single_of_ne_of_monoidalClosed`.
* `DerivedCategory.isLE_derivedTensor_sheafOfModules`,
  `DerivedCategory.mem_minus_derivedTensor_sheafOfModules`,
  `DerivedCategory.Minus.derivedTensorSheafOfModules`,
  `DerivedCategory.homologyZeroDerivedTensorSingleSheafOfModulesIso`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory HomologicalComplex

universe u

namespace DerivedCategory

section Helpers

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

private lemma Q_map_comp_eq_of_roof {W R₁ R₂ P : CochainComplex C ℤ}
    (t₁ : W ⟶ R₁) [QuasiIso t₁] (a : R₁ ⟶ P) (t₂ : W ⟶ R₂) (s₂ : R₂ ⟶ P) [QuasiIso s₂]
    (ht : Q.map a ≫ inv (Q.map s₂) = inv (Q.map t₁) ≫ Q.map t₂) :
    Q.map (t₁ ≫ a) = Q.map (t₂ ≫ s₂) := by
  have ht' : Q.map t₁ ≫ Q.map a ≫ inv (Q.map s₂) = Q.map t₂ := by rw [ht, IsIso.hom_inv_id_assoc]
  rw [Q.map_comp, Q.map_comp, ← ht', Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

section WithTensor

variable [MonoidalCategory C] [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]

private lemma kFlatTensorMap_eq_of_homotopy {P₁ P₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] {f₁ f₂ : P₁ ⟶ P₂} (h : Homotopy f₁ f₂) :
    CochainComplex.kFlatTensorMap f₁ = CochainComplex.kFlatTensorMap f₂ := by
  apply Localization.natTrans_ext Q (quasiIso C (.up ℤ)); intro A
  rw [CochainComplex.kFlatTensorMap_app_Q, CochainComplex.kFlatTensorMap_app_Q]
  exact congrArg ((P₁.kFlatTensorModelIso.app A).hom ≫ · ≫ (P₂.kFlatTensorModelIso.app A).inv)
    (Q_map_eq_of_homotopy (C := C) (mapBifunctorMapHomotopy₁ h (𝟙 A) (curriedTensor C) (.up ℤ)))

private def kFlatModelObjIso (P A : CochainComplex C ℤ) [P.IsKFlat] :
    P.kFlatTensor.obj (Q.obj A) ≅ Q.obj (tensorObj P A) := P.kFlatTensorModelIso.app A

@[reassoc]
private lemma kFlatModelObjIso_hom_naturality (P : CochainComplex C ℤ) [P.IsKFlat]
    {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    P.kFlatTensor.map (Q.map f) ≫ (kFlatModelObjIso P B).hom =
      (kFlatModelObjIso P A).hom ≫ Q.map (tensorHom (𝟙 P) f) :=
  P.kFlatTensorModelIso.hom.naturality f

@[reassoc]
private lemma kFlatTensorMap_comp_kFlatModelObjIso {P₁ P₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] (f : P₁ ⟶ P₂) (A : CochainComplex C ℤ) :
    (CochainComplex.kFlatTensorMap f).app (Q.obj A) ≫ (kFlatModelObjIso P₂ A).hom =
      (kFlatModelObjIso P₁ A).hom ≫ Q.map (tensorHom f (𝟙 A)) :=
  CochainComplex.kFlatTensorMap_app_Q_comp f A

private lemma exists_kFlatRoof [CochainComplex.HasKFlatResolutions C] {P₁ P₂ : CochainComplex C ℤ}
    (φ : Q.obj P₁ ⟶ Q.obj P₂) :
    ∃ (R : CochainComplex C ℤ) (_ : R.IsKFlat) (s : R ⟶ P₁) (_ : QuasiIso s) (g : R ⟶ P₂),
      φ = inv (Q.map s) ≫ Q.map g := by
  obtain ⟨X', s₀, hs₀, g₀, rfl⟩ := right_fac φ
  have : QuasiIso s₀ := (isIso_Q_map_iff_quasiIso (C := C) s₀).1 hs₀
  obtain ⟨R, π, hπ, hR⟩ := CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat X'
  have : QuasiIso π := hπ
  refine ⟨R, hR, π ≫ s₀, inferInstance, π ≫ g₀, ?_⟩
  simp only [Q.map_comp, IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id_assoc]

end WithTensor

end Helpers

section DerivedTensorBifunctor

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]
  [HasDerivedCategory C] [BraidedCategory C] [CochainComplex.HasKFlatResolutions C]

private lemma kFlatTensorMap_eq_of_Q_map_eq {P₁ P₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] {f₁ f₂ : P₁ ⟶ P₂} (h : Q.map f₁ = Q.map f₂) :
    CochainComplex.kFlatTensorMap f₁ = CochainComplex.kFlatTensorMap f₂ := by
  have hQh : Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f₁) =
      Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f₂) :=
    (cancel_mono ((quotientCompQhIso C).app P₂).hom).1 <|
      ((quotientCompQhIso C).hom.naturality f₁).trans <|
        (((quotientCompQhIso C).app P₁).hom ≫= h).trans
          ((quotientCompQhIso C).hom.naturality f₂).symm
  rw [MorphismProperty.map_eq_iff_precomp Qh (HomotopyCategory.quasiIso C (.up ℤ))] at hQh
  obtain ⟨Z_h, u_h, hu_h, heq_h⟩ := hQh
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z_h
  obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective u_h
  have : QuasiIso u := by
    rw [← isIso_Q_map_iff_quasiIso (C := C)]; rw [← isIso_Qh_map_iff] at hu_h
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (quotientCompQhIso C) (Arrow.mk u))).1 hu_h
  obtain ⟨R, π, hπ_q, hR_flat⟩ := CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat Z
  have : QuasiIso π := hπ_q; have : R.IsKFlat := hR_flat
  let w : R ⟶ P₁ := π ≫ u; have : QuasiIso w := inferInstanceAs (QuasiIso (π ≫ u))
  have hquot : (HomotopyCategory.quotient C (.up ℤ)).map (w ≫ f₁) =
      (HomotopyCategory.quotient C (.up ℤ)).map (w ≫ f₂) := by
    simp only [w, Functor.map_comp, Category.assoc, heq_h]
  have heq := kFlatTensorMap_eq_of_homotopy (HomotopyCategory.homotopyOfEq _ _ hquot)
  rw [CochainComplex.kFlatTensorMap_comp w f₁, CochainComplex.kFlatTensorMap_comp w f₂] at heq
  exact (cancel_epi (CochainComplex.kFlatTensorMap w)).1 heq

private lemma kFlatRoof_eq {P₁ P₂ R₁ R₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] [R₁.IsKFlat] [R₂.IsKFlat]
    (s₁ : R₁ ⟶ P₁) [QuasiIso s₁] (g₁ : R₁ ⟶ P₂) (s₂ : R₂ ⟶ P₁) [QuasiIso s₂] (g₂ : R₂ ⟶ P₂)
    (h : inv (Q.map s₁) ≫ Q.map g₁ = inv (Q.map s₂) ≫ Q.map g₂) :
    inv (CochainComplex.kFlatTensorMap s₁) ≫ CochainComplex.kFlatTensorMap g₁ =
      inv (CochainComplex.kFlatTensorMap s₂) ≫ CochainComplex.kFlatTensorMap g₂ := by
  obtain ⟨W, _, t₁, _, t₂, ht⟩ := exists_kFlatRoof (Q.map s₁ ≫ inv (Q.map s₂))
  have hQt := Q_map_comp_eq_of_roof t₁ s₁ t₂ s₂ ht
  have hQg : Q.map (t₁ ≫ g₁) = Q.map (t₂ ≫ g₂) := by
    have hg' : Q.map s₁ ≫ inv (Q.map s₂) ≫ Q.map g₂ = Q.map g₁ := by
      rw [← h, IsIso.hom_inv_id_assoc]
    rw [Q.map_comp, ← hg', ← Category.assoc, ← Q.map_comp, hQt, Q.map_comp, Category.assoc,
      IsIso.hom_inv_id_assoc, Q.map_comp]
  have hkt := kFlatTensorMap_eq_of_Q_map_eq hQt; have hkg := kFlatTensorMap_eq_of_Q_map_eq hQg
  rw [CochainComplex.kFlatTensorMap_comp, CochainComplex.kFlatTensorMap_comp] at hkt hkg
  rw [← cancel_epi (CochainComplex.kFlatTensorMap t₁ ≫ CochainComplex.kFlatTensorMap s₁),
    Category.assoc, IsIso.hom_inv_id_assoc, hkg, hkt, Category.assoc, IsIso.hom_inv_id_assoc]

private def kFlatRoofMap {P₁ P₂ : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat]
    (φ : Q.obj P₁ ⟶ Q.obj P₂) : P₁.kFlatTensor ⟶ P₂.kFlatTensor :=
  let h := exists_kFlatRoof φ
  let _ : h.choose.IsKFlat := h.choose_spec.choose
  let _ : QuasiIso h.choose_spec.choose_spec.choose := h.choose_spec.choose_spec.choose_spec.choose
  inv (CochainComplex.kFlatTensorMap h.choose_spec.choose_spec.choose) ≫
    CochainComplex.kFlatTensorMap h.choose_spec.choose_spec.choose_spec.choose_spec.choose

private lemma kFlatRoofMap_eq {P₁ P₂ R : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat] [R.IsKFlat]
    (φ : Q.obj P₁ ⟶ Q.obj P₂) (s : R ⟶ P₁) [QuasiIso s] (g : R ⟶ P₂)
    (hφ : φ = inv (Q.map s) ≫ Q.map g) :
    kFlatRoofMap φ = inv (CochainComplex.kFlatTensorMap s) ≫ CochainComplex.kFlatTensorMap g := by
  let h := exists_kFlatRoof φ
  let _ : h.choose.IsKFlat := h.choose_spec.choose
  let _ : QuasiIso h.choose_spec.choose_spec.choose := h.choose_spec.choose_spec.choose_spec.choose
  exact kFlatRoof_eq _ _ s g
    (h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.symm.trans hφ)

private lemma kFlatRoofMap_Q_map {P₁ P₂ : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat]
    (f : P₁ ⟶ P₂) : kFlatRoofMap (Q.map f) = CochainComplex.kFlatTensorMap f := by
  rw [kFlatRoofMap_eq (Q.map f) (𝟙 P₁) f (by simp),
    show inv (CochainComplex.kFlatTensorMap (𝟙 P₁)) = 𝟙 _ from IsIso.inv_eq_of_hom_inv_id (by simp),
    Category.id_comp]

private lemma kFlatRoofMap_id (P : CochainComplex C ℤ) [P.IsKFlat] :
    kFlatRoofMap (𝟙 (Q.obj P)) = 𝟙 P.kFlatTensor := by
  rw [← Q.map_id, kFlatRoofMap_Q_map, CochainComplex.kFlatTensorMap_id]

private lemma kFlatRoofMap_comp {P₁ P₂ P₃ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] [P₃.IsKFlat]
    (φ₁ : Q.obj P₁ ⟶ Q.obj P₂) (φ₂ : Q.obj P₂ ⟶ Q.obj P₃) :
    kFlatRoofMap (φ₁ ≫ φ₂) = kFlatRoofMap φ₁ ≫ kFlatRoofMap φ₂ := by
  obtain ⟨R₁, _, s₁, _, g₁, rfl⟩ := exists_kFlatRoof φ₁
  obtain ⟨R₂, _, s₂, _, g₂, rfl⟩ := exists_kFlatRoof φ₂
  obtain ⟨W, _, t₁, _, t₂, ht⟩ := exists_kFlatRoof (Q.map g₁ ≫ inv (Q.map s₂))
  have hcomp : (inv (Q.map s₁) ≫ Q.map g₁) ≫ (inv (Q.map s₂) ≫ Q.map g₂) =
      inv (Q.map (t₁ ≫ s₁)) ≫ Q.map (t₂ ≫ g₂) := by
    simp only [Q.map_comp, IsIso.inv_comp, Category.assoc]
    rw [← Category.assoc (Q.map g₁), ht, Category.assoc]
  rw [kFlatRoofMap_eq _ s₁ g₁ rfl, kFlatRoofMap_eq _ s₂ g₂ rfl,
    kFlatRoofMap_eq _ (t₁ ≫ s₁) (t₂ ≫ g₂) hcomp]
  have hkts := kFlatTensorMap_eq_of_Q_map_eq (Q_map_comp_eq_of_roof t₁ g₁ t₂ s₂ ht)
  rw [CochainComplex.kFlatTensorMap_comp, CochainComplex.kFlatTensorMap_comp] at hkts
  have hinv : inv (CochainComplex.kFlatTensorMap (t₁ ≫ s₁)) =
      inv (CochainComplex.kFlatTensorMap s₁) ≫ inv (CochainComplex.kFlatTensorMap t₁) :=
    IsIso.inv_eq_of_hom_inv_id (by
      rw [CochainComplex.kFlatTensorMap_comp, Category.assoc, IsIso.hom_inv_id_assoc,
        IsIso.hom_inv_id])
  have hmid : inv (CochainComplex.kFlatTensorMap t₁) ≫ CochainComplex.kFlatTensorMap t₂ =
      CochainComplex.kFlatTensorMap g₁ ≫ inv (CochainComplex.kFlatTensorMap s₂) := by
    rw [← cancel_epi (CochainComplex.kFlatTensorMap t₁), IsIso.hom_inv_id_assoc,
      ← cancel_mono (CochainComplex.kFlatTensorMap s₂), Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, hkts]
  rw [hinv, CochainComplex.kFlatTensorMap_comp, Category.assoc, reassoc_of% hmid, Category.assoc]

private def kFlatRepObj (K : DerivedCategory C) : CochainComplex C ℤ :=
  (CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat (Q.objPreimage K)).choose

private def kFlatRepπ (K : DerivedCategory C) : kFlatRepObj K ⟶ Q.objPreimage K :=
  (CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat (Q.objPreimage K)).choose_spec.choose

private instance isKFlat_kFlatRepObj (K : DerivedCategory C) : (kFlatRepObj K).IsKFlat :=
  (CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat
    (Q.objPreimage K)).choose_spec.choose_spec.2

private instance quasiIso_kFlatRepπ (K : DerivedCategory C) : QuasiIso (kFlatRepπ K) :=
  (CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat
    (Q.objPreimage K)).choose_spec.choose_spec.1

private def kFlatRepIso (K : DerivedCategory C) : Q.obj (kFlatRepObj K) ≅ K :=
  asIso (Q.map (kFlatRepπ K)) ≪≫ Q.objObjPreimageIso K

variable (C) in
/-- The canonical model-independent derived tensor product bifunctor on `DerivedCategory C`. -/
def derivedTensor : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C where
  obj K := (kFlatRepObj K).kFlatTensor
  map {K₁ K₂} φ := kFlatRoofMap ((kFlatRepIso K₁).hom ≫ φ ≫ (kFlatRepIso K₂).inv)
  map_id K := by simp [kFlatRoofMap_id]
  map_comp φ₁ φ₂ := by rw [← kFlatRoofMap_comp]; congr 1; simp

/-- Canonical natural isomorphism `(derivedTensor C).obj (Q.obj P) ≅ P.kFlatTensor` for `K`-flat
`P`. -/
def derivedTensorKFlatIso (P : CochainComplex C ℤ) [P.IsKFlat] :
    (derivedTensor C).obj (Q.obj P) ≅ P.kFlatTensor where
  hom := kFlatRoofMap (kFlatRepIso (Q.obj P)).hom
  inv := kFlatRoofMap (kFlatRepIso (Q.obj P)).inv
  hom_inv_id := by
    change kFlatRoofMap (kFlatRepIso (Q.obj P)).hom ≫ kFlatRoofMap (kFlatRepIso (Q.obj P)).inv =
      𝟙 (kFlatRepObj (Q.obj P)).kFlatTensor
    rw [← kFlatRoofMap_comp, Iso.hom_inv_id, kFlatRoofMap_id]
  inv_hom_id := by
    change kFlatRoofMap (kFlatRepIso (Q.obj P)).inv ≫ kFlatRoofMap (kFlatRepIso (Q.obj P)).hom =
      𝟙 P.kFlatTensor
    rw [← kFlatRoofMap_comp, Iso.inv_hom_id, kFlatRoofMap_id]

/-- Naturality of `derivedTensorKFlatIso` with respect to chain maps between `K`-flat complexes. -/
@[reassoc]
theorem derivedTensor_map_Q_map {P₁ P₂ : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat]
    (f : P₁ ⟶ P₂) : (derivedTensor C).map (Q.map f) ≫ (derivedTensorKFlatIso P₂).hom =
      (derivedTensorKFlatIso P₁).hom ≫ CochainComplex.kFlatTensorMap f := by
  dsimp only [derivedTensor, derivedTensorKFlatIso]
  rw [← kFlatRoofMap_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← kFlatRoofMap_Q_map, ← kFlatRoofMap_comp]

/-- Model computation of `derivedTensor` when `P` is `K`-flat. -/
def derivedTensorModelIso (P B : CochainComplex C ℤ) [P.IsKFlat] :
    ((derivedTensor C).obj (Q.obj P)).obj (Q.obj B) ≅ Q.obj (tensorObj P B) :=
  (derivedTensorKFlatIso P).app (Q.obj B) ≪≫ kFlatModelObjIso P B

/-- Naturality of `derivedTensorModelIso` in the `K`-flat left factor `P` and right factor `B`. -/
@[reassoc]
theorem derivedTensorModelIso_hom_naturality {P₁ P₂ B₁ B₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] (f : P₁ ⟶ P₂) (g : B₁ ⟶ B₂) :
    (((derivedTensor C).map (Q.map f)).app (Q.obj B₁) ≫
        ((derivedTensor C).obj (Q.obj P₂)).map (Q.map g)) ≫ (derivedTensorModelIso P₂ B₂).hom =
      (derivedTensorModelIso P₁ B₁).hom ≫ Q.map (tensorHom f g) := by
  have hdef (P B : CochainComplex C ℤ) [P.IsKFlat] : (derivedTensorModelIso P B).hom =
      (derivedTensorKFlatIso P).hom.app (Q.obj B) ≫ (kFlatModelObjIso P B).hom := rfl
  have hf := NatTrans.congr_app (derivedTensor_map_Q_map f) (Q.obj B₁)
  simp only [NatTrans.comp_app] at hf
  rw [hdef, hdef, Category.assoc, reassoc_of% ((derivedTensorKFlatIso P₂).hom.naturality (Q.map g)),
    ← Category.assoc, hf, Category.assoc, kFlatModelObjIso_hom_naturality,
    kFlatTensorMap_comp_kFlatModelObjIso_assoc, Category.assoc, ← Q.map_comp]
  congr 2; simp only [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp, Category.id_comp,
    Category.comp_id]

variable (C) in
/-- Left unitality: `(derivedTensor C).obj ((𝟙_ C)[0]) ≅ 𝟭 (DerivedCategory C)`. -/
def derivedTensorUnitLeftIso :
    (derivedTensor C).obj ((singleFunctor C 0).obj (𝟙_ C)) ≅ 𝟭 (DerivedCategory C) :=
  (derivedTensor C).mapIso ((singleFunctorIsoCompQ C 0).app (𝟙_ C)) ≪≫
    derivedTensorKFlatIso ((CochainComplex.singleFunctor C 0).obj (𝟙_ C)) ≪≫
    CochainComplex.kFlatTensorUnitIso

private def kFlatTensorKoszulSymm (P₁ P₂ : CochainComplex C ℤ) [P₁.IsKFlat] [P₂.IsKFlat] :
    P₁.kFlatTensor.obj (Q.obj P₂) ≅ P₂.kFlatTensor.obj (Q.obj P₁) :=
  kFlatModelObjIso P₁ P₂ ≪≫ Q.mapIso (CochainComplex.koszulSymmIso P₁ P₂) ≪≫
    (kFlatModelObjIso P₂ P₁).symm

private lemma kFlatRoofMap_app_Q_koszul {P₁ P₂ Q₁ Q₂ : CochainComplex C ℤ}
    [P₁.IsKFlat] [P₂.IsKFlat] [Q₁.IsKFlat] [Q₂.IsKFlat]
    (φ : Q.obj P₁ ⟶ Q.obj P₂) (ψ : Q.obj Q₁ ⟶ Q.obj Q₂) :
    (kFlatRoofMap φ).app (Q.obj Q₁) ≫ P₂.kFlatTensor.map ψ ≫ (kFlatTensorKoszulSymm P₂ Q₂).hom =
      (kFlatTensorKoszulSymm P₁ Q₁).hom ≫
        (kFlatRoofMap ψ).app (Q.obj P₁) ≫ Q₂.kFlatTensor.map φ := by
  have hchain {A₁ A₂ B₁ B₂ : CochainComplex C ℤ}
      [A₁.IsKFlat] [A₂.IsKFlat] [B₁.IsKFlat] [B₂.IsKFlat] (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
      (CochainComplex.kFlatTensorMap f).app (Q.obj B₁) ≫
          A₂.kFlatTensor.map (Q.map g) ≫ (kFlatTensorKoszulSymm A₂ B₂).hom =
        (kFlatTensorKoszulSymm A₁ B₁).hom ≫
          (CochainComplex.kFlatTensorMap g).app (Q.obj A₁) ≫ B₂.kFlatTensor.map (Q.map f) := by
    apply (cancel_mono (kFlatModelObjIso B₂ A₂).hom).1
    dsimp only [kFlatTensorKoszulSymm, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [kFlatModelObjIso_hom_naturality_assoc, kFlatTensorMap_comp_kFlatModelObjIso_assoc,
      kFlatModelObjIso_hom_naturality, kFlatTensorMap_comp_kFlatModelObjIso_assoc,
      Iso.inv_hom_id_assoc, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp]
    congr 2
    have hfg : tensorHom f (𝟙 B₁) ≫ tensorHom (𝟙 A₂) g = tensorHom f g := by
      simp only [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp, Category.id_comp,
        Category.comp_id]
    have hgf : tensorHom g (𝟙 A₁) ≫ tensorHom (𝟙 B₂) f = tensorHom g f := by
      simp only [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp, Category.id_comp,
        Category.comp_id]
    rw [reassoc_of% hfg, hgf, CochainComplex.koszulSymmIso_hom_naturality]
  have hinv_comm {X₁ X₂ Y₁ Y₂ : DerivedCategory C} {u : X₁ ⟶ X₂} {v : Y₁ ⟶ Y₂} [IsIso u] [IsIso v]
      {k₁ : X₁ ⟶ Y₁} {k₂ : X₂ ⟶ Y₂} (h : u ≫ k₂ = k₁ ≫ v) : inv u ≫ k₁ = k₂ ≫ inv v := by
    rw [← cancel_epi u, IsIso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨R₁, _, s₁, _, g₁, rfl⟩ := exists_kFlatRoof φ
  obtain ⟨R₂, _, s₂, _, g₂, rfl⟩ := exists_kFlatRoof ψ
  rw [kFlatRoofMap_eq _ s₁ g₁ rfl, kFlatRoofMap_eq _ s₂ g₂ rfl]
  have hs₁_inv : (inv (CochainComplex.kFlatTensorMap s₁)).app (Q.obj Q₁) ≫
      (kFlatTensorKoszulSymm R₁ Q₁).hom =
    (kFlatTensorKoszulSymm P₁ Q₁).hom ≫ inv (Q₁.kFlatTensor.map (Q.map s₁)) := by
    rw [NatIso.isIso_inv_app]; exact hinv_comm (by simpa using hchain s₁ (𝟙 Q₁))
  have hs₂_inv : P₂.kFlatTensor.map (inv (Q.map s₂)) ≫ (kFlatTensorKoszulSymm P₂ R₂).hom =
      (kFlatTensorKoszulSymm P₂ Q₁).hom ≫
        (inv (CochainComplex.kFlatTensorMap s₂)).app (Q.obj P₂) := by
    rw [P₂.kFlatTensor.map_inv, NatIso.isIso_inv_app]
    exact hinv_comm (by simpa using hchain (𝟙 P₂) s₂)
  simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [show P₂.kFlatTensor.map (Q.map g₂) ≫ (kFlatTensorKoszulSymm P₂ Q₂).hom = _ from
      by simpa using hchain (𝟙 P₂) g₂,
    ← Category.assoc (P₂.kFlatTensor.map (inv (Q.map s₂))), hs₂_inv, Category.assoc,
    ← Category.assoc ((CochainComplex.kFlatTensorMap g₁).app (Q.obj Q₁)),
    show (CochainComplex.kFlatTensorMap g₁).app (Q.obj Q₁) ≫ (kFlatTensorKoszulSymm P₂ Q₁).hom = _
      from by simpa using hchain g₁ (𝟙 Q₁),
    Category.assoc, ← Category.assoc ((inv (CochainComplex.kFlatTensorMap s₁)).app (Q.obj Q₁)),
    hs₁_inv, Category.assoc]
  congr 1
  simpa only [Functor.map_comp, Functor.map_inv, NatTrans.comp_app, Category.assoc] using
    (inv (CochainComplex.kFlatTensorMap s₂) ≫
      CochainComplex.kFlatTensorMap g₂).naturality (inv (Q.map s₁) ≫ Q.map g₁)

/-- Koszul symmetry `((derivedTensor C).obj K).obj L ≅ ((derivedTensor C).obj L).obj K`. -/
def derivedTensorSymmIso (K L : DerivedCategory C) :
    ((derivedTensor C).obj K).obj L ≅ ((derivedTensor C).obj L).obj K :=
  ((derivedTensor C).obj K).mapIso (kFlatRepIso L).symm ≪≫
    kFlatTensorKoszulSymm (kFlatRepObj K) (kFlatRepObj L) ≪≫
    ((derivedTensor C).obj L).mapIso (kFlatRepIso K)

variable (C) in
/-- Koszul symmetry as a natural isomorphism `derivedTensor C ≅ (derivedTensor C).flip`. -/
def derivedTensorSymmNatIso : derivedTensor C ≅ (derivedTensor C).flip :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun L ↦ derivedTensorSymmIso K L) (fun {L₁ L₂} ψ ↦ by
      let α := (kFlatRepIso L₁).hom ≫ ψ ≫ (kFlatRepIso L₂).inv
      let F_K := (kFlatRepObj K).kFlatTensor
      change F_K.map ψ ≫ (F_K.map (kFlatRepIso L₂).inv ≫
          (kFlatTensorKoszulSymm (kFlatRepObj K) (kFlatRepObj L₂)).hom ≫
          (kFlatRepObj L₂).kFlatTensor.map (kFlatRepIso K).hom) =
        (F_K.map (kFlatRepIso L₁).inv ≫
          (kFlatTensorKoszulSymm (kFlatRepObj K) (kFlatRepObj L₁)).hom ≫
          (kFlatRepObj L₁).kFlatTensor.map (kFlatRepIso K).hom) ≫ (kFlatRoofMap α).app K
      have hk := kFlatRoofMap_app_Q_koszul (𝟙 (Q.obj (kFlatRepObj K))) α
      rw [kFlatRoofMap_id, NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id,
        Category.comp_id] at hk
      have h1 : F_K.map ψ ≫ F_K.map (kFlatRepIso L₂).inv =
          F_K.map (kFlatRepIso L₁).inv ≫ F_K.map α := by
        rw [← F_K.map_comp, ← F_K.map_comp, Iso.inv_hom_id_assoc]
      simp only [Category.assoc]; rw [reassoc_of% h1, reassoc_of% hk]; congr 2
      exact ((kFlatRoofMap α).naturality (kFlatRepIso K).hom).symm))
    (fun {K₁ K₂} φ ↦ by
      ext L; let β := (kFlatRepIso K₁).hom ≫ φ ≫ (kFlatRepIso K₂).inv
      let F_L := (kFlatRepObj L).kFlatTensor
      change (kFlatRoofMap β).app L ≫ ((kFlatRepObj K₂).kFlatTensor.map (kFlatRepIso L).inv ≫
          (kFlatTensorKoszulSymm (kFlatRepObj K₂) (kFlatRepObj L)).hom ≫
          F_L.map (kFlatRepIso K₂).hom) =
        ((kFlatRepObj K₁).kFlatTensor.map (kFlatRepIso L).inv ≫
          (kFlatTensorKoszulSymm (kFlatRepObj K₁) (kFlatRepObj L)).hom ≫
          F_L.map (kFlatRepIso K₁).hom) ≫ F_L.map φ
      have hk : (kFlatRoofMap β).app (Q.obj (kFlatRepObj L)) ≫
          (kFlatTensorKoszulSymm (kFlatRepObj K₂) (kFlatRepObj L)).hom =
        (kFlatTensorKoszulSymm (kFlatRepObj K₁) (kFlatRepObj L)).hom ≫ F_L.map β := by
        simpa [kFlatRoofMap_id] using kFlatRoofMap_app_Q_koszul β (𝟙 (Q.obj (kFlatRepObj L)))
      have hmap : F_L.map β ≫ F_L.map (kFlatRepIso K₂).hom =
          F_L.map (kFlatRepIso K₁).hom ≫ F_L.map φ := by
        rw [← F_L.map_comp, ← F_L.map_comp]
        simp only [β, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      simp only [Category.assoc]
      rw [← reassoc_of% ((kFlatRoofMap β).naturality (kFlatRepIso L).inv), reassoc_of% hk, hmap])

/-- Componentwise evaluation of `derivedTensorSymmNatIso C` at `K` and `L`. -/
@[simp]
theorem derivedTensorSymmNatIso_app_app (K L : DerivedCategory C) :
    ((derivedTensorSymmNatIso C).app K).app L = derivedTensorSymmIso K L := (rfl)

/-- Right-variable shift compatibility for `(derivedTensor C).obj K`. -/
@[instance_reducible]
def commShiftDerivedTensorObj (K : DerivedCategory C) :
    ((derivedTensor C).obj K).CommShift ℤ := by
  change (kFlatRepObj K).kFlatTensor.CommShift ℤ; infer_instance

attribute [instance] commShiftDerivedTensorObj

/-- Left-variable shift compatibility of `derivedTensor C`. -/
def derivedTensorShiftLeftIso (K : DerivedCategory C) (n : ℤ) :
    (derivedTensor C).obj (K⟦n⟧) ≅
      (derivedTensor C).obj K ⋙ CategoryTheory.shiftFunctor (DerivedCategory C) n :=
  (derivedTensor C).mapIso
      ((CategoryTheory.shiftFunctor (DerivedCategory C) n).mapIso (kFlatRepIso K).symm ≪≫
        (Q.commShiftIso n).symm.app (kFlatRepObj K)) ≪≫
    derivedTensorKFlatIso ((kFlatRepObj K)⟦n⟧) ≪≫ (kFlatRepObj K).kFlatTensorShiftIso n

/-- Computing `H^n(F[0] ⊗^L G[0])` via any `K`-flat resolution `π : P ⟶ F[0]`. -/
def homologyDerivedTensorSingleIsoOfKFlatRes {F : C} (G : C)
    {P : CochainComplex C ℤ} (π : P ⟶ (CochainComplex.singleFunctor C 0).obj F)
    [QuasiIso π] [P.IsKFlat] (n : ℤ) :
    (homologyFunctor C n).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj F)).obj ((singleFunctor C 0).obj G)) ≅
      (((tensorRight G).mapHomologicalComplex (.up ℤ)).obj P).homology n :=
  let eF := (singleFunctorIsoCompQ C 0).app F ≪≫ (asIso (Q.map π)).symm
  (homologyFunctor C n).mapIso
    ((((derivedTensor C).mapIso eF).app ((singleFunctor C 0).obj G)) ≪≫
      ((derivedTensor C).obj (Q.obj P)).mapIso ((singleFunctorIsoCompQ C 0).app G) ≪≫
      derivedTensorModelIso P ((CochainComplex.singleFunctor C 0).obj G) ≪≫
      Q.mapIso (CochainComplex.tensorSingleRightZeroIso P G)) ≪≫
    (homologyFunctorFactors C n).app (((tensorRight G).mapHomologicalComplex (.up ℤ)).obj P)

/-- When `tensorLeft F` preserves finite limits and colimits, `F[0] ⊗^L G[0] ≅ (F ⊗ G)[0]`. -/
def derivedTensorSingleIso (F G : C)
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)] :
    ((derivedTensor C).obj ((singleFunctor C 0).obj F)).obj ((singleFunctor C 0).obj G) ≅
      (singleFunctor C 0).obj (F ⊗ G) := by
  have := CochainComplex.isKFlat_single_of_flat F 0
  let P := (CochainComplex.singleFunctor C 0).obj F
  exact (((derivedTensor C).mapIso ((singleFunctorIsoCompQ C 0).app F)).app _) ≪≫
    ((derivedTensor C).obj (Q.obj P)).mapIso ((singleFunctorIsoCompQ C 0).app G) ≪≫
    derivedTensorModelIso P ((CochainComplex.singleFunctor C 0).obj G) ≪≫
    Q.mapIso (CochainComplex.tensorSingleRightZeroIso P G ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorRight G) (.up ℤ) 0).app F) ≪≫
    ((singleFunctorIsoCompQ C 0).app (F ⊗ G)).symm

/-- When `tensorLeft F` preserves finite limits and colimits, `H^n(F[0] ⊗^L G[0])` vanishes for
`n ≠ 0`. -/
theorem isZero_homology_derivedTensor_single_of_ne (F G : C)
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)]
    (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor C n).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj F)).obj ((singleFunctor C 0).obj G))) :=
  (hn.lt_or_gt.elim (fun hlt ↦ isZero_of_isGE _ 0 n hlt)
    (fun hgt ↦ isZero_of_isLE _ 0 n hgt)).of_iso
    ((homologyFunctor C n).mapIso (derivedTensorSingleIso F G))

/-- In a closed monoidal abelian category, flatness of `F` yields `F[0] ⊗^L G[0] ≅ (F ⊗ G)[0]`. -/
def derivedTensorSingleIsoOfMonoidalClosed [MonoidalClosed C] (F G : C)
    [PreservesFiniteLimits (tensorLeft F)] :
    ((derivedTensor C).obj ((singleFunctor C 0).obj F)).obj ((singleFunctor C 0).obj G) ≅
      (singleFunctor C 0).obj (F ⊗ G) := by
  have := (Adjunction.ofIsLeftAdjoint (tensorLeft F)).leftAdjoint_preservesColimits
  have := PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft F)
  exact derivedTensorSingleIso F G

/-- In a closed monoidal abelian category, flat `F` gives `H^n(F[0] ⊗^L G[0]) = 0` for `n ≠ 0`. -/
theorem isZero_homology_derivedTensor_single_of_ne_of_monoidalClosed [MonoidalClosed C]
    (F G : C) [PreservesFiniteLimits (tensorLeft F)] (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor C n).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj F)).obj ((singleFunctor C 0).obj G))) := by
  have := (Adjunction.ofIsLeftAdjoint (tensorLeft F)).leftAdjoint_preservesColimits
  have := PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft F)
  exact isZero_homology_derivedTensor_single_of_ne F G n hn

end DerivedTensorBifunctor

end DerivedCategory

section RingedSiteAmplitude

private def mapHomologicalComplexHomologyIsoOfIsStrictlyLE
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteColimits Φ]
    (P : CochainComplex C ℤ) (n : ℤ) [P.IsStrictlyLE n] :
    ((Φ.mapHomologicalComplex (.up ℤ)).obj P).homology n ≅ Φ.obj (P.homology n) := by
  let Q := (Φ.mapHomologicalComplex (.up ℤ)).obj P
  have hPd : P.d n (n + 1) = 0 := (P.isZero_of_isStrictlyLE n (n + 1) (by omega)).eq_of_tgt _ _
  have hQd : Q.d n (n + 1) = 0 := by change Φ.map (P.d n (n + 1)) = 0; rw [hPd, Φ.map_zero]
  let eP_op : P.opcycles n ≅ cokernel (P.d (n - 1) n) :=
    (P.opcyclesIsCokernel (n - 1) n (by simp)).coconePointUniqueUpToIso
      (colimit.isColimit (parallelPair (P.d (n - 1) n) 0))
  let eQ_op : Q.opcycles n ≅ cokernel (Q.d (n - 1) n) :=
    (Q.opcyclesIsCokernel (n - 1) n (by simp)).coconePointUniqueUpToIso
      (colimit.isColimit (parallelPair (Q.d (n - 1) n) 0))
  exact Q.isoHomologyι n (n + 1) (by simp) hQd ≪≫ eQ_op ≪≫
    (PreservesCokernel.iso Φ (P.d (n - 1) n)).symm ≪≫
    Φ.mapIso (eP_op.symm ≪≫ (P.isoHomologyι n (n + 1) (by simp) hPd).symm)

variable {S : Type u} [SmallCategory S] {J : GrothendieckTopology S}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}
  [HasDerivedCategory (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))]

namespace DerivedCategory

/-- Sharp `a + b` cohomological amplitude of `derivedTensor` on a ringed site. -/
instance isLE_derivedTensor_sheafOfModules
    (K L : DerivedCategory (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)))
    (a b : ℤ) [K.IsLE a] [L.IsLE b] :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    (((derivedTensor
      (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).obj K).obj L).IsLE (a + b) := by
  let _ := TauCeti.SheafOfModules.monoidalCategory R
  let _ := TauCeti.SheafOfModules.symmetricCategory R
  let _ := TauCeti.SheafOfModules.monoidalPreadditive R; let _ := SheafOfModules.instHasTensor R
  obtain ⟨A, _, ⟨eK⟩⟩ := K.exists_iso_Q_obj_of_isLE a
  obtain ⟨B, _, ⟨eL⟩⟩ := L.exists_iso_Q_obj_of_isLE b
  obtain ⟨P, π, hπ, _, hP_flat, hP_le⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE A a
  have : QuasiIso π := hπ; have : P.IsKFlat := hP_flat; have : P.IsStrictlyLE a := hP_le
  have := CochainComplex.isStrictlyLE_tensorObj P B a b (a + b) le_rfl
  let M := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)
  exact ⟨HomologicalComplex.tensorObj P B,
    (((derivedTensor M).mapIso (eK ≪≫ (asIso (Q.map π)).symm)).app
        L) ≪≫ ((derivedTensor M).obj _).mapIso eL ≪≫
      derivedTensorModelIso P B, inferInstance⟩

/-- The derived tensor product on a ringed site preserves bounded-above complexes (`D^-`). -/
theorem mem_minus_derivedTensor_sheafOfModules
    {K L : DerivedCategory (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))}
    (hK : (TStructure.t
      (C := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).minus K)
    (hL : (TStructure.t
      (C := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).minus L) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    (TStructure.t
      (C := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).minus
      (((derivedTensor
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).obj K).obj L) := by
  let _ := TauCeti.SheafOfModules.monoidalCategory R
  let _ := TauCeti.SheafOfModules.symmetricCategory R
  let _ := TauCeti.SheafOfModules.monoidalPreadditive R; let _ := SheafOfModules.instHasTensor R
  obtain ⟨a, _⟩ := hK; obtain ⟨b, _⟩ := hL
  exact ⟨a + b, isLE_derivedTensor_sheafOfModules K L a b⟩

variable (R) in
/-- Restriction of `derivedTensor` on a ringed site to the bounded-above derived category `D^-`. -/
@[expose] def Minus.derivedTensorSheafOfModules :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) ⥤
      Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) ⥤
        Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
  let _ := TauCeti.SheafOfModules.monoidalCategory R
  let _ := TauCeti.SheafOfModules.symmetricCategory R
  let _ := TauCeti.SheafOfModules.monoidalPreadditive R; let _ := SheafOfModules.instHasTensor R
  let M := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)
  { obj K := (TStructure.t (C := M)).minus.lift
      (Minus.ι (C := M) ⋙ (derivedTensor M).obj K.obj)
      (fun L ↦ mem_minus_derivedTensor_sheafOfModules K.property L.property)
    map {K₁ K₂} φ :=
      { app L := ObjectProperty.homMk (((derivedTensor M).map φ.hom).app L.obj)
        naturality _ _ ψ := ObjectProperty.hom_ext _
          (((derivedTensor M).map φ.hom).naturality ψ.hom) }
    map_id K := by ext L; simp
    map_comp φ₁ φ₂ := by ext L; simp }

/-- On objects, `derivedTensorSheafOfModules R` agrees with `derivedTensor` on underlying
objects. -/
@[simp]
theorem Minus.derivedTensorSheafOfModules_obj_obj_obj
    (K L : Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    ((((Minus.derivedTensorSheafOfModules R).obj K).obj L).obj) =
      (((derivedTensor
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).obj K.obj).obj L.obj) :=
  (rfl)

/-- On morphisms in the right variable, `derivedTensorSheafOfModules R` agrees with
`derivedTensor`. -/
@[simp]
theorem Minus.derivedTensorSheafOfModules_obj_map_hom
    (K : Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)))
    {L₁ L₂ : Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))}
    (ψ : L₁ ⟶ L₂) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    ((((Minus.derivedTensorSheafOfModules R).obj K).map ψ).hom) =
      (((derivedTensor
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).obj K.obj).map ψ.hom) :=
  (rfl)

/-- On morphisms in the left variable, `derivedTensorSheafOfModules R` agrees with
`derivedTensor`. -/
@[simp]
theorem Minus.derivedTensorSheafOfModules_map_app_hom
    {K₁ K₂ : Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))}
    (φ : K₁ ⟶ K₂)
    (L : Minus (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    ((((Minus.derivedTensorSheafOfModules R).map φ).app L).hom) =
      (((derivedTensor
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).map φ.hom).app L.obj) :=
  (rfl)

/-- Global degree-`0` homology identification on a ringed site: `H^0(F[0] ⊗^L G[0]) ≅ F ⊗ G`. -/
def homologyZeroDerivedTensorSingleSheafOfModulesIso
    (F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    let _ := TauCeti.SheafOfModules.monoidalCategory R
    let _ := TauCeti.SheafOfModules.symmetricCategory R
    let _ := TauCeti.SheafOfModules.monoidalPreadditive R
    let _ := SheafOfModules.instHasTensor R
    (homologyFunctor
      (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) 0).obj
      (((derivedTensor
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))).obj
          ((singleFunctor _ 0).obj F)).obj
        ((singleFunctor _ 0).obj G)) ≅ F ⊗ G := by
  let _ := TauCeti.SheafOfModules.monoidalCategory R
  let _ := TauCeti.SheafOfModules.symmetricCategory R
  let _ := TauCeti.SheafOfModules.monoidalClosed R
  let _ := TauCeti.SheafOfModules.monoidalPreadditive R; let _ := SheafOfModules.instHasTensor R
  let M := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)
  let hres := CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE
    ((CochainComplex.singleFunctor M 0).obj F) 0
  let P := hres.choose; let π := hres.choose_spec.choose
  have : QuasiIso π := hres.choose_spec.choose_spec.choose
  have : P.IsKFlat := hres.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have : P.IsStrictlyLE 0 := hres.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have : (tensorRight G).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight G)
  have : PreservesColimitsOfSize.{0, 0} (tensorRight G) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight G)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (tensorRight G) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorRight G)
  exact homologyDerivedTensorSingleIsoOfKFlatRes G π 0 ≪≫
    mapHomologicalComplexHomologyIsoOfIsStrictlyLE (tensorRight G) P 0 ≪≫
    (tensorRight G).mapIso (asIso (HomologicalComplex.homologyMap π 0) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 F)

end DerivedCategory

end RingedSiteAmplitude
