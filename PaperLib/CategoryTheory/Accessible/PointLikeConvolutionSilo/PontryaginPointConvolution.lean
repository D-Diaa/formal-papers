module

public import PaperLib.AlgebraicGeometry.DerivedCategory.IntegralTransform
public import PaperLib.AlgebraicGeometry.DerivedCategory.PointLike

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Bondal–Orlov Point-Like Objects and Pontryagin Integral-Transform Convolution Unification

Under standard Lean axioms, this module bridges Bondal–Orlov point-like objects
(`CategoryTheory.IsPointLike`, `CategoryTheory.IsBondalOrlovPoint`) with categorical Pontryagin
integral-transform convolutions (`AlgebraicGeometry.pontryaginConvolution`,
`AlgebraicGeometry.pontryaginConvolutionMap`, `AlgebraicGeometry.integralTransformFunctor`) inside
`PaperLib.CategoryTheory.Accessible`.

## Main definitions

* `PaperLib.CategoryTheory.Accessible.pontryaginConvolutionUnitLeftIso` and
  `PaperLib.CategoryTheory.Accessible.pontryaginConvolutionUnitRightIso`: left and right
  unitality of identity-functor Pontryagin convolution at `𝟙_ C`.
* `PaperLib.CategoryTheory.Accessible.pointLikeTranslationFunctor`,
  `PaperLib.CategoryTheory.Accessible.pointLikeTranslationFunctorMap`, and
  `PaperLib.CategoryTheory.Accessible.pointLikeTranslationFunctorIso`: translation endofunctor
  associated to a Fourier–Mukai kernel `P` and its functoriality in `P`.
* `PaperLib.CategoryTheory.Accessible.pointLikeTranslationIsoIntegralTransform`: braided
  intertwining isomorphism between translation and `integralTransformFunctor`.
* `PaperLib.CategoryTheory.Accessible.pointLikeTranslationSkyscraperIsoSelf` and
  `PaperLib.CategoryTheory.Accessible.pontryaginConvolutionAffinePointSkyscraperSelfIso`: unit
  skyscraper translation identity on `ModuleCat k` and self-convolution isomorphism of
  `ModuleCat.affinePointSkyscraper x`.

## Main results

* **Bondal–Orlov point-object rigidity & codimension uniqueness**:
  `isBondalOrlovPoint_toPointLike_nonzero`, `isBondalOrlovPoint_of_iso`,
  `isBondalOrlovPoint_iff_of_iso`, `isBondalOrlovPoint_iff_of_natIso`,
  `isBondalOrlovPoint_id_zero_iff`, `isBondalOrlovPoint_shiftFunctor_iff`,
  `isBondalOrlovPoint_shift_iff_of_commShift`, `isBondalOrlovPoint_shift_iff`,
  `isBondalOrlovPoint_comp_serre`, `isBondalOrlovPoint_hom_serre_shift_eq_zero`,
  `isBondalOrlovPoint_serre_isPointLike`, `isBondalOrlovPoint_indecomposable_and_serre`,
  `isBondalOrlovPoint_codim_unique_of_heart`.
* **Pontryagin convolution functoriality**:
  `pontryaginConvolutionMap_id_comp_simp`, `pontryaginConvolution_naturality_comp`,
  `pontryaginConvolutionMap_naturality_left`, `pontryaginConvolutionMap_naturality_right`,
  `pontryaginConvolutionIso_refl`, `pontryaginConvolutionIso_symm`,
  `pontryaginConvolutionIso_trans`.
* **Translation-action intertwining & preservation**:
  `pointLikeTranslationMapIsoIntegralTransformMap`, `isPointLike_pointLikeTranslation_iff`,
  `isBondalOrlovPoint_pointLikeTranslation_iff`.
* **Skyscraper Pontryagin naturality, scalar action & vanishing**:
  `pontryaginConvolution_skyscraper_natural`, `pontryaginConvolution_skyscraper_scalar_comp`,
  `pontryaginConvolution_affinePointSkyscraper_isZero_of_ne`.

## References

* A. Bondal and D. Orlov, *Reconstruction of a variety from the derived category and groups of
  autoequivalences*, Compositio Math. **125** (2001), 327–344, `doi:10.1023/A:1002470302976`.
* A. Bondal and M. Van den Bergh, *Generators and representability of functors in commutative and
  noncommutative geometry*, Mosc. Math. J. **3** (2003), no. 1, 1–36,
  `doi:10.17323/1609-4514-2003-3-1-1-36`.
* D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, Oxford Mathematical Monographs,
  Oxford University Press, 2006, `doi:10.1093/acprof:oso/9780199296866.001.0001`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer, 2006, `doi:10.1007/3-540-27950-4`.
* J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239**, 1996,
  Zbl 0882.18010.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  AlgebraicGeometry
open scoped MonoidalCategory ModuleCat ModuleCat.Algebra Polynomial

namespace PaperLib.CategoryTheory.Accessible

universe w v v' u u'

/-! ### 1. Bondal–Orlov Point Objects, Shift Rigidity, and Codimension Uniqueness -/

section BondalOrlovPointTheory

section GeneralRigidity

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasShift C ℤ]

/-- Every codimension-`n` Bondal–Orlov point object over a nontrivial semiring `k` is point-like,
nonzero, has vanishing negative self-extensions `E ⟶ E⟦m⟧` (`m < 0`), and admits an isomorphism
`S.obj E ≅ E⟦n⟧`. -/
theorem isBondalOrlovPoint_toPointLike_nonzero [Nontrivial k] {S : C ⥤ C} {n : ℤ} {E : C}
    (hE : IsBondalOrlovPoint k S n E) :
    IsPointLike k E ∧ ¬ IsZero E ∧ (∀ ⦃m : ℤ⦄, m < 0 → ∀ f : E ⟶ E⟦m⟧, f = 0) ∧
      Nonempty (S.obj E ≅ E⟦n⟧) :=
  ⟨hE.1, hE.1.not_isZero, fun _ hm f ↦ hE.1.hom_shift_eq_zero hm f, hE.2⟩

/-- Being a codimension-`n` Bondal–Orlov point object is invariant along isomorphisms `E ≅ E'`. -/
theorem isBondalOrlovPoint_of_iso {S : C ⥤ C} {n : ℤ} {E E' : C} (e : E ≅ E')
    (hE : IsBondalOrlovPoint k S n E) : IsBondalOrlovPoint k S n E' :=
  ⟨hE.1.of_iso e, ⟨(S.mapIso e).symm ≪≫ hE.2.some ≪≫ (shiftFunctor C n).mapIso e⟩⟩

variable (k) in
/-- Isomorphisms `E ≅ E'` preserve and reflect `IsBondalOrlovPoint k S n`. -/
theorem isBondalOrlovPoint_iff_of_iso (S : C ⥤ C) (n : ℤ) {E E' : C} (e : E ≅ E') :
    IsBondalOrlovPoint k S n E ↔ IsBondalOrlovPoint k S n E' :=
  ⟨isBondalOrlovPoint_of_iso e, isBondalOrlovPoint_of_iso e.symm⟩

variable (k) in
/-- Natural isomorphisms `S ≅ S'` preserve and reflect `IsBondalOrlovPoint k · n E`. -/
theorem isBondalOrlovPoint_iff_of_natIso {S S' : C ⥤ C} (eS : S ≅ S') (n : ℤ) (E : C) :
    IsBondalOrlovPoint k S n E ↔ IsBondalOrlovPoint k S' n E :=
  and_congr_right fun _ ↦
    ⟨fun ⟨e⟩ ↦ ⟨(eS.app E).symm ≪≫ e⟩, fun ⟨e⟩ ↦ ⟨eS.app E ≪≫ e⟩⟩

variable (k) in
/-- Relative to the identity functor `𝟭 C` in codimension `0`, Bondal–Orlov pointness coincides
with `IsPointLike k E`. -/
theorem isBondalOrlovPoint_id_zero_iff (E : C) :
    IsBondalOrlovPoint k (𝟭 C) 0 E ↔ IsPointLike k E :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨((shiftFunctorZero C ℤ).app E).symm⟩⟩⟩

variable (k) in
/-- Relative to `shiftFunctor C n` in codimension `n`, Bondal–Orlov pointness coincides with
`IsPointLike k E`. -/
theorem isBondalOrlovPoint_shiftFunctor_iff (n : ℤ) (E : C) :
    IsBondalOrlovPoint k (shiftFunctor C n) n E ↔ IsPointLike k E :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨Iso.refl _⟩⟩⟩

variable (k) in
/-- Shift invariance of `IsBondalOrlovPoint k S n` when `S` commutes with `shiftFunctor C d`. -/
theorem isBondalOrlovPoint_shift_iff_of_commShift [∀ m : ℤ, (shiftFunctor C m).Additive]
    [∀ m : ℤ, (shiftFunctor C m).Linear k] (S : C ⥤ C) {d : ℤ}
    (hS : Nonempty (S ⋙ shiftFunctor C d ≅ shiftFunctor C d ⋙ S)) (n : ℤ) (E : C) :
    IsBondalOrlovPoint k S n (E⟦d⟧) ↔ IsBondalOrlovPoint k S n E := by
  obtain ⟨eS⟩ := hS
  have hShift : IsPointLike k (E⟦d⟧) ↔ IsPointLike k E := isPointLike_shift_iff k E d
  have hComm : (E⟦n⟧)⟦d⟧ ≅ (E⟦d⟧)⟦n⟧ := (shiftFunctorComm C n d).app E
  refine ⟨fun ⟨hPL, ⟨e⟩⟩ ↦ ⟨hShift.mp hPL, ⟨?_⟩⟩, fun ⟨hPL, ⟨e⟩⟩ ↦ ⟨hShift.mpr hPL, ⟨?_⟩⟩⟩
  · exact ((shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).app (S.obj E)).symm ≪≫
      (shiftFunctor C (-d)).mapIso (eS.app E ≪≫ e ≪≫ hComm.symm) ≪≫
      (shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).app (E⟦n⟧)
  · exact (eS.symm.app E) ≪≫ (shiftFunctor C d).mapIso e ≪≫ hComm

variable (k) in
/-- `Functor.CommShift ℤ` specialization of `isBondalOrlovPoint_shift_iff_of_commShift`. -/
theorem isBondalOrlovPoint_shift_iff [∀ m : ℤ, (shiftFunctor C m).Additive]
    [∀ m : ℤ, (shiftFunctor C m).Linear k] (S : C ⥤ C) [S.CommShift ℤ] (d n : ℤ) (E : C) :
    IsBondalOrlovPoint k S n (E⟦d⟧) ↔ IsBondalOrlovPoint k S n E :=
  isBondalOrlovPoint_shift_iff_of_commShift k S ⟨(S.commShiftIso d).symm⟩ n E

/-- Composing two Serre-like functors `S₁` and `S₂` for which `E` is a Bondal–Orlov point object
of codimensions `n₁` and `n₂` adds codimensions to `n₁ + n₂` whenever `S₂` commutes with
`shiftFunctor C n₁`. -/
theorem isBondalOrlovPoint_comp_serre {S₁ S₂ : C ⥤ C} {n₁ n₂ : ℤ} {E : C}
    (h₁ : IsBondalOrlovPoint k S₁ n₁ E) (h₂ : IsBondalOrlovPoint k S₂ n₂ E)
    (hComm : Nonempty (S₂ ⋙ shiftFunctor C n₁ ≅ shiftFunctor C n₁ ⋙ S₂)) :
    IsBondalOrlovPoint k (S₁ ⋙ S₂) (n₁ + n₂) E := by
  obtain ⟨e₁⟩ := h₁.2
  obtain ⟨e₂⟩ := h₂.2
  obtain ⟨eC⟩ := hComm
  refine ⟨h₁.1, ⟨S₂.mapIso e₁ ≪≫ eC.symm.app E ≪≫ (shiftFunctor C n₁).mapIso e₂ ≪≫
    (shiftFunctorAdd' C n₂ n₁ (n₁ + n₂) (add_comm n₂ n₁)).symm.app E⟩⟩

/-- For a codimension-`n` Bondal–Orlov point object `E` relative to `S`, every morphism
`E ⟶ (S.obj E)⟦m⟧` with `m + n < 0` vanishes. -/
theorem isBondalOrlovPoint_hom_serre_shift_eq_zero {S : C ⥤ C} {n : ℤ} {E : C}
    (hE : IsBondalOrlovPoint k S n E) {m : ℤ} (hm : m + n < 0) (f : E ⟶ (S.obj E)⟦m⟧) :
    f = 0 := by
  obtain ⟨e⟩ := hE.2
  let eShift : (S.obj E)⟦m⟧ ≅ E⟦m + n⟧ :=
    (shiftFunctor C m).mapIso e ≪≫
      (shiftFunctorAdd' C n m (m + n) (add_comm n m)).symm.app E
  have h0 : f ≫ eShift.hom = 0 := hE.1.hom_shift_eq_zero hm (f ≫ eShift.hom)
  exact (cancel_mono eShift.hom).mp (by simp [h0])

/-- If `E` is a codimension-`n` Bondal–Orlov point object relative to `S` and `shiftFunctor C n` is
additive and `k`-linear, then `S.obj E` is also `k`-point-like. -/
theorem isBondalOrlovPoint_serre_isPointLike {S : C ⥤ C} {n : ℤ} {E : C}
    [(shiftFunctor C n).Additive] [(shiftFunctor C n).Linear k]
    (hE : IsBondalOrlovPoint k S n E) : IsPointLike k (S.obj E) :=
  (hE.2.some.symm.isPointLike_iff k).mp (hE.1.shift n)

end GeneralRigidity

section DivisionRingAndHeart

/-- Over a division ring `k` with binary biproducts, both a Bondal–Orlov point object `E` and its
Serre image `S.obj E` are indecomposable, and `S.obj E` is `k`-point-like. -/
theorem isBondalOrlovPoint_indecomposable_and_serre {k : Type w} [DivisionRing k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    [HasBinaryBiproducts C] {S : C ⥤ C} {n : ℤ} {E : C}
    [(shiftFunctor C n).Additive] [(shiftFunctor C n).Linear k]
    (hE : IsBondalOrlovPoint k S n E) :
    Indecomposable E ∧ Indecomposable (S.obj E) ∧ IsPointLike k (S.obj E) :=
  have hS : IsPointLike k (S.obj E) := isBondalOrlovPoint_serre_isPointLike hE
  ⟨hE.1.indecomposable, hS.indecomposable, hS⟩

/-- Codimension uniqueness in a `t`-structure heart: if `E` lies in `t.heart` (over `[Nontrivial
k]`) and is a Bondal–Orlov point object relative to `S` of codimensions `n₁` and `n₂`, then
`n₁ = n₂`. -/
theorem isBondalOrlovPoint_codim_unique_of_heart {k : Type w} [Semiring k] [Nontrivial k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasZeroObject C]
    [HasShift C ℤ] [∀ d : ℤ, (shiftFunctor C d).Additive] [Pretriangulated C]
    (t : TStructure C) {S : C ⥤ C} {n₁ n₂ : ℤ} {E : C} (ht : t.heart E)
    (h₁ : IsBondalOrlovPoint k S n₁ E) (h₂ : IsBondalOrlovPoint k S n₂ E) : n₁ = n₂ := by
  obtain ⟨e₁⟩ := h₁.2
  obtain ⟨e₂⟩ := h₂.2
  let e : E⟦n₁⟧ ≅ E⟦n₂⟧ := e₁.symm ≪≫ e₂
  have hE0 : ¬ IsZero E := h₁.1.not_isZero
  have hSupp : t.cohomologySupport (E⟦n₁⟧) = t.cohomologySupport (E⟦n₂⟧) := by
    ext i
    simp only [TStructure.mem_cohomologySupport_iff]
    exact not_congr ((t.truncGELT i (i + 1)).mapIso e).isZero_iff
  rw [t.cohomologySupport_shift_of_heart ht hE0 n₁,
    t.cohomologySupport_shift_of_heart ht hE0 n₂, Set.singleton_eq_singleton_iff] at hSupp
  omega

end DivisionRingAndHeart

end BondalOrlovPointTheory

/-! ### 2. Pontryagin Convolution Functoriality and Unitality -/

section PontryaginCalculus

variable {C : Type u} [Category.{v} C] {C₂ : Type u'} [Category.{v'} C₂] [MonoidalCategory C₂]

/-- Packaged identity preservation, vertical composition, and isomorphism-inverse cancellation for
`AlgebraicGeometry.pontryaginConvolutionMap`. -/
theorem pontryaginConvolutionMap_id_comp_simp
    (pull₁ pull₁' pull₁'' pull₂ pull₂' pull₂'' : C ⥤ C₂)
    (pushMul pushMul' pushMul'' : C₂ ⥤ C)
    (τ₁ : pull₁ ⟶ pull₁') (τ₁' : pull₁' ⟶ pull₁'')
    (τ₂ : pull₂ ⟶ pull₂') (τ₂' : pull₂' ⟶ pull₂'')
    (τMul : pushMul ⟶ pushMul') (τMul' : pushMul' ⟶ pushMul'')
    (e₁ : pull₁ ≅ pull₁') (e₂ : pull₂ ≅ pull₂') (eMul : pushMul ≅ pushMul') :
    (pontryaginConvolutionMap (𝟙 pull₁) (𝟙 pull₂) (𝟙 pushMul) =
        𝟙 (pontryaginConvolution pull₁ pull₂ pushMul)) ∧
      (pontryaginConvolutionMap (τ₁ ≫ τ₁') (τ₂ ≫ τ₂') (τMul ≫ τMul') =
        pontryaginConvolutionMap τ₁ τ₂ τMul ≫
          pontryaginConvolutionMap τ₁' τ₂' τMul') ∧
      (pontryaginConvolutionMap e₁.hom e₂.hom eMul.hom ≫
          pontryaginConvolutionMap e₁.inv e₂.inv eMul.inv =
        𝟙 (pontryaginConvolution pull₁ pull₂ pushMul)) ∧
      (pontryaginConvolutionMap e₁.inv e₂.inv eMul.inv ≫
          pontryaginConvolutionMap e₁.hom e₂.hom eMul.hom =
        𝟙 (pontryaginConvolution pull₁' pull₂' pushMul')) := by
  refine ⟨pontryaginConvolutionMap_id pull₁ pull₂ pushMul,
    pontryaginConvolutionMap_comp τ₁ τ₁' τ₂ τ₂' τMul τMul', ?_, ?_⟩
  · rw [← pontryaginConvolutionMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, eMul.hom_inv_id,
      pontryaginConvolutionMap_id]
  · rw [← pontryaginConvolutionMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, eMul.inv_hom_id,
      pontryaginConvolutionMap_id]

/-- Composite bifunctorial naturality of `pontryaginConvolution` with respect to composable
morphisms `f₁, f₂` in the first variable and `g₁, g₂` in the second variable. -/
theorem pontryaginConvolution_naturality_comp (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).obj X₁).map (g₁ ≫ g₂) ≫
        ((pontryaginConvolution pull₁ pull₂ pushMul).map (f₁ ≫ f₂)).app Y₃ =
      ((pontryaginConvolution pull₁ pull₂ pushMul).map f₁).app Y₁ ≫
        ((pontryaginConvolution pull₁ pull₂ pushMul).obj X₂).map g₁ ≫
        ((pontryaginConvolution pull₁ pull₂ pushMul).map f₂).app Y₂ ≫
        ((pontryaginConvolution pull₁ pull₂ pushMul).obj X₃).map g₂ := by
  rw [(pontryaginConvolution pull₁ pull₂ pushMul).map_comp f₁ f₂, NatTrans.comp_app,
    ← Category.assoc, pontryaginConvolution_naturality pull₁ pull₂ pushMul f₁ (g₁ ≫ g₂),
    Functor.map_comp, Category.assoc, Category.assoc,
    pontryaginConvolution_naturality pull₁ pull₂ pushMul f₂ g₂]

/-- Naturality of `pontryaginConvolutionMap` with respect to morphisms `f : X₁ ⟶ X₂` in the first
variable at component `Y`. -/
theorem pontryaginConvolutionMap_naturality_left
    {pull₁ pull₁' pull₂ pull₂' : C ⥤ C₂} {pushMul pushMul' : C₂ ⥤ C}
    (τ₁ : pull₁ ⟶ pull₁') (τ₂ : pull₂ ⟶ pull₂') (τMul : pushMul ⟶ pushMul')
    {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).map f).app Y ≫
        ((pontryaginConvolutionMap τ₁ τ₂ τMul).app X₂).app Y =
      ((pontryaginConvolutionMap τ₁ τ₂ τMul).app X₁).app Y ≫
        ((pontryaginConvolution pull₁' pull₂' pushMul').map f).app Y :=
  NatTrans.congr_app ((pontryaginConvolutionMap τ₁ τ₂ τMul).naturality f) Y

/-- Naturality of `pontryaginConvolutionMap` with respect to morphisms `g : Y₁ ⟶ Y₂` in the second
variable at object `X`. -/
theorem pontryaginConvolutionMap_naturality_right
    {pull₁ pull₁' pull₂ pull₂' : C ⥤ C₂} {pushMul pushMul' : C₂ ⥤ C}
    (τ₁ : pull₁ ⟶ pull₁') (τ₂ : pull₂ ⟶ pull₂') (τMul : pushMul ⟶ pushMul')
    (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).obj X).map g ≫
        ((pontryaginConvolutionMap τ₁ τ₂ τMul).app X).app Y₂ =
      ((pontryaginConvolutionMap τ₁ τ₂ τMul).app X).app Y₁ ≫
        ((pontryaginConvolution pull₁' pull₂' pushMul').obj X).map g :=
  ((pontryaginConvolutionMap τ₁ τ₂ τMul).app X).naturality g

/-- Reflexivity law for `pontryaginConvolutionIso`. -/
@[simp, grind =]
theorem pontryaginConvolutionIso_refl (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) :
    pontryaginConvolutionIso (Iso.refl pull₁) (Iso.refl pull₂) (Iso.refl pushMul) =
      Iso.refl (pontryaginConvolution pull₁ pull₂ pushMul) := by
  ext X Y
  simp

/-- Symmetry law for `pontryaginConvolutionIso`. -/
@[simp, grind =]
theorem pontryaginConvolutionIso_symm
    {pull₁ pull₁' pull₂ pull₂' : C ⥤ C₂} {pushMul pushMul' : C₂ ⥤ C}
    (e₁ : pull₁ ≅ pull₁') (e₂ : pull₂ ≅ pull₂') (eMul : pushMul ≅ pushMul') :
    pontryaginConvolutionIso e₁.symm e₂.symm eMul.symm =
      (pontryaginConvolutionIso e₁ e₂ eMul).symm := by
  ext X Y
  simp

/-- Transitivity law for `pontryaginConvolutionIso`. -/
theorem pontryaginConvolutionIso_trans
    {pull₁ pull₁' pull₁'' pull₂ pull₂' pull₂'' : C ⥤ C₂}
    {pushMul pushMul' pushMul'' : C₂ ⥤ C}
    (e₁ : pull₁ ≅ pull₁') (e₁' : pull₁' ≅ pull₁'')
    (e₂ : pull₂ ≅ pull₂') (e₂' : pull₂' ≅ pull₂'')
    (eMul : pushMul ≅ pushMul') (eMul' : pushMul' ≅ pushMul'') :
    pontryaginConvolutionIso (e₁ ≪≫ e₁') (e₂ ≪≫ e₂') (eMul ≪≫ eMul') =
      pontryaginConvolutionIso e₁ e₂ eMul ≪≫ pontryaginConvolutionIso e₁' e₂' eMul' := by
  ext X Y
  simp only [pontryaginConvolution_obj_obj, pontryaginConvolutionIso_hom_app_app, Iso.trans_hom,
    NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Functor.map_comp]

/-- Left unitality of identity-functor Pontryagin convolution on any monoidal category `C`:
evaluation at the tensor unit `𝟙_ C` on the left is naturally isomorphic to `𝟭 C`. -/
def pontryaginConvolutionUnitLeftIso (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (pontryaginConvolution (𝟭 C) (𝟭 C) (𝟭 C)).obj (𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents MonoidalCategory.leftUnitor fun {X Y} f ↦ by
    dsimp
    exact MonoidalCategory.leftUnitor_naturality f

/-- Forward component of `pontryaginConvolutionUnitLeftIso`. -/
@[simp, grind =]
theorem pontryaginConvolutionUnitLeftIso_hom_app (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (X : C) :
    (pontryaginConvolutionUnitLeftIso C).hom.app X = (λ_ X).hom := by
  rfl

/-- Inverse component of `pontryaginConvolutionUnitLeftIso`. -/
@[simp, grind =]
theorem pontryaginConvolutionUnitLeftIso_inv_app (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (X : C) :
    (pontryaginConvolutionUnitLeftIso C).inv.app X = (λ_ X).inv := by
  rfl

/-- Right unitality of identity-functor Pontryagin convolution on any monoidal category `C`:
evaluation at the tensor unit `𝟙_ C` on the right is naturally isomorphic to `𝟭 C`. -/
def pontryaginConvolutionUnitRightIso (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (pontryaginConvolution (𝟭 C) (𝟭 C) (𝟭 C)).flip.obj (𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents MonoidalCategory.rightUnitor fun {X Y} f ↦ by
    dsimp
    exact MonoidalCategory.rightUnitor_naturality f

/-- Forward component of `pontryaginConvolutionUnitRightIso`. -/
@[simp, grind =]
theorem pontryaginConvolutionUnitRightIso_hom_app (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (X : C) :
    (pontryaginConvolutionUnitRightIso C).hom.app X = (ρ_ X).hom := by
  rfl

/-- Inverse component of `pontryaginConvolutionUnitRightIso`. -/
@[simp, grind =]
theorem pontryaginConvolutionUnitRightIso_inv_app (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (X : C) :
    (pontryaginConvolutionUnitRightIso C).inv.app X = (ρ_ X).inv := by
  rfl

end PontryaginCalculus

/-! ### 3. Translation-Action Functoriality of Point-Like Fourier–Mukai Kernels -/

section PointLikeTranslation

variable {C : Type u} [Category.{v} C] {C₂ : Type u'} [Category.{v'} C₂] [MonoidalCategory C₂]

/-- Translation endofunctor `X ↦ pushMul.obj (pull₁.obj P ⊗ pull₂.obj X)` obtained by
specializing `pontryaginConvolution pull₁ pull₂ pushMul` at a kernel object `P : C`. -/
@[expose]
def pointLikeTranslationFunctor (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (P : C) : C ⥤ C :=
  (pontryaginConvolution pull₁ pull₂ pushMul).obj P

/-- Definitional unfolding of `pointLikeTranslationFunctor`. -/
theorem pointLikeTranslationFunctor_def (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (P : C) :
    pointLikeTranslationFunctor pull₁ pull₂ pushMul P =
      (pontryaginConvolution pull₁ pull₂ pushMul).obj P := by
  rfl

/-- Object evaluation of `pointLikeTranslationFunctor`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctor_obj (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (P X : C) :
    (pointLikeTranslationFunctor pull₁ pull₂ pushMul P).obj X =
      pushMul.obj (pull₁.obj P ⊗ pull₂.obj X) := by
  rfl

/-- Morphism action of `pointLikeTranslationFunctor`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctor_map (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (P : C)
    {X Y : C} (f : X ⟶ Y) :
    (pointLikeTranslationFunctor pull₁ pull₂ pushMul P).map f =
      pushMul.map (pull₁.obj P ◁ pull₂.map f) := by
  rfl

/-- Natural transformation between translation functors induced by a kernel morphism `φ : P ⟶ Q`. -/
def pointLikeTranslationFunctorMap (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) {P Q : C}
    (φ : P ⟶ Q) :
    pointLikeTranslationFunctor pull₁ pull₂ pushMul P ⟶
      pointLikeTranslationFunctor pull₁ pull₂ pushMul Q :=
  (pontryaginConvolution pull₁ pull₂ pushMul).map φ

/-- Definitional unfolding of `pointLikeTranslationFunctorMap`. -/
theorem pointLikeTranslationFunctorMap_def (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {P Q : C} (φ : P ⟶ Q) :
    pointLikeTranslationFunctorMap pull₁ pull₂ pushMul φ =
      (pontryaginConvolution pull₁ pull₂ pushMul).map φ := by
  rfl

/-- Component evaluation of `pointLikeTranslationFunctorMap`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctorMap_app (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {P Q : C} (φ : P ⟶ Q) (X : C) :
    (pointLikeTranslationFunctorMap pull₁ pull₂ pushMul φ).app X =
      pushMul.map (pull₁.map φ ▷ pull₂.obj X) := by
  rfl

/-- Identity functoriality of `pointLikeTranslationFunctorMap`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctorMap_id (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (P : C) :
    pointLikeTranslationFunctorMap pull₁ pull₂ pushMul (𝟙 P) =
      𝟙 (pointLikeTranslationFunctor pull₁ pull₂ pushMul P) := by
  exact (pontryaginConvolution pull₁ pull₂ pushMul).map_id P

/-- Composition functoriality of `pointLikeTranslationFunctorMap`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctorMap_comp (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {P Q R : C} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    pointLikeTranslationFunctorMap pull₁ pull₂ pushMul (φ ≫ ψ) =
      pointLikeTranslationFunctorMap pull₁ pull₂ pushMul φ ≫
        pointLikeTranslationFunctorMap pull₁ pull₂ pushMul ψ := by
  exact (pontryaginConvolution pull₁ pull₂ pushMul).map_comp φ ψ

/-- Natural isomorphism between translation functors induced by a kernel isomorphism `e : P ≅ Q`. -/
def pointLikeTranslationFunctorIso (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) {P Q : C}
    (e : P ≅ Q) :
    pointLikeTranslationFunctor pull₁ pull₂ pushMul P ≅
      pointLikeTranslationFunctor pull₁ pull₂ pushMul Q :=
  (pontryaginConvolution pull₁ pull₂ pushMul).mapIso e

/-- Forward morphism of `pointLikeTranslationFunctorIso`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctorIso_hom (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {P Q : C} (e : P ≅ Q) :
    (pointLikeTranslationFunctorIso pull₁ pull₂ pushMul e).hom =
      pointLikeTranslationFunctorMap pull₁ pull₂ pushMul e.hom := by
  rfl

/-- Inverse morphism of `pointLikeTranslationFunctorIso`. -/
@[simp, grind =]
theorem pointLikeTranslationFunctorIso_inv (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {P Q : C} (e : P ≅ Q) :
    (pointLikeTranslationFunctorIso pull₁ pull₂ pushMul e).inv =
      pointLikeTranslationFunctorMap pull₁ pull₂ pushMul e.inv := by
  rfl

section BraidedIntertwining

variable [BraidedCategory C₂]

/-- In a braided monoidal category `C₂`, braiding canonically identifies the Pontryagin
translation functor `pointLikeTranslationFunctor pull₁ pull₂ pushMul P` with the Fourier–Mukai
integral transform `integralTransformFunctor pull₂ pushMul (pull₁.obj P)`. -/
def pointLikeTranslationIsoIntegralTransform (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    (P : C) :
    pointLikeTranslationFunctor pull₁ pull₂ pushMul P ≅
      integralTransformFunctor pull₂ pushMul (pull₁.obj P) :=
  (pontryaginConvolutionFlipIso pull₁ pull₂ pushMul).app P

/-- Forward component of `pointLikeTranslationIsoIntegralTransform`. -/
@[simp, grind =]
theorem pointLikeTranslationIsoIntegralTransform_hom_app (pull₁ pull₂ : C ⥤ C₂)
    (pushMul : C₂ ⥤ C) (P X : C) :
    (pointLikeTranslationIsoIntegralTransform pull₁ pull₂ pushMul P).hom.app X =
      pushMul.map (BraidedCategory.braiding (pull₁.obj P) (pull₂.obj X)).hom := by
  rfl

/-- Inverse component of `pointLikeTranslationIsoIntegralTransform`. -/
@[simp, grind =]
theorem pointLikeTranslationIsoIntegralTransform_inv_app (pull₁ pull₂ : C ⥤ C₂)
    (pushMul : C₂ ⥤ C) (P X : C) :
    (pointLikeTranslationIsoIntegralTransform pull₁ pull₂ pushMul P).inv.app X =
      pushMul.map (BraidedCategory.braiding (pull₁.obj P) (pull₂.obj X)).inv := by
  rfl

/-- Naturality of `pointLikeTranslationIsoIntegralTransform` with respect to kernel morphisms
`φ : P ⟶ Q` and `integralTransformFunctorMap pull₂ pushMul (pull₁.map φ)`. -/
theorem pointLikeTranslationMapIsoIntegralTransformMap (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    {P Q : C} (φ : P ⟶ Q) :
    pointLikeTranslationFunctorMap pull₁ pull₂ pushMul φ ≫
        (pointLikeTranslationIsoIntegralTransform pull₁ pull₂ pushMul Q).hom =
      (pointLikeTranslationIsoIntegralTransform pull₁ pull₂ pushMul P).hom ≫
        integralTransformFunctorMap pull₂ pushMul (pull₁.map φ) := by
  ext X
  simp only [NatTrans.comp_app, pointLikeTranslationFunctorMap_app,
    pointLikeTranslationIsoIntegralTransform_hom_app, integralTransformFunctorMap_app]
  change pushMul.map (pull₁.map φ ▷ pull₂.obj X) ≫
      pushMul.map (BraidedCategory.braiding (pull₁.obj Q) (pull₂.obj X)).hom =
    pushMul.map (BraidedCategory.braiding (pull₁.obj P) (pull₂.obj X)).hom ≫
      pushMul.map (pull₂.obj X ◁ pull₁.map φ)
  rw [← pushMul.map_comp, ← pushMul.map_comp, BraidedCategory.braiding_naturality_left]

end BraidedIntertwining

section PointLikePreservation

variable (k : Type w) [Semiring k] [Preadditive C] [Linear k C] [HasShift C ℤ]

/-- Any fully faithful `k`-linear translation functor `pointLikeTranslationFunctor pull₁ pull₂
pushMul P` commuting with shifts preserves and reflects `IsPointLike k`. -/
theorem isPointLike_pointLikeTranslation_iff (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (P : C)
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Additive]
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Linear k]
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Full]
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Faithful]
    (hShift : ∀ m : ℤ,
      Nonempty (pointLikeTranslationFunctor pull₁ pull₂ pushMul P ⋙ shiftFunctor C m ≅
        shiftFunctor C m ⋙ pointLikeTranslationFunctor pull₁ pull₂ pushMul P))
    (E : C) :
    IsPointLike k ((pointLikeTranslationFunctor pull₁ pull₂ pushMul P).obj E) ↔
      IsPointLike k E :=
  (pointLikeTranslationFunctor pull₁ pull₂ pushMul P).isPointLike_obj_iff_of_commShift
    k hShift E

/-- Any fully faithful `k`-linear translation functor `T := pointLikeTranslationFunctor pull₁ pull₂
pushMul P` commuting with shifts and intertwining `S : C ⥤ C` preserves and reflects codimension-`n`
Bondal–Orlov pointness relative to `S`. -/
theorem isBondalOrlovPoint_pointLikeTranslation_iff (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    (P : C)
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Additive]
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Linear k]
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Full]
    [(pointLikeTranslationFunctor pull₁ pull₂ pushMul P).Faithful]
    (hShift : ∀ m : ℤ,
      Nonempty (pointLikeTranslationFunctor pull₁ pull₂ pushMul P ⋙ shiftFunctor C m ≅
        shiftFunctor C m ⋙ pointLikeTranslationFunctor pull₁ pull₂ pushMul P))
    (S : C ⥤ C)
    (hS : Nonempty (pointLikeTranslationFunctor pull₁ pull₂ pushMul P ⋙ S ≅
      S ⋙ pointLikeTranslationFunctor pull₁ pull₂ pushMul P))
    (n : ℤ) (E : C) :
    IsBondalOrlovPoint k S n ((pointLikeTranslationFunctor pull₁ pull₂ pushMul P).obj E) ↔
      IsBondalOrlovPoint k S n E := by
  let T := pointLikeTranslationFunctor pull₁ pull₂ pushMul P
  obtain ⟨eS⟩ := hS
  obtain ⟨eN⟩ := hShift n
  have hFF : T.FullyFaithful := .ofFullyFaithful T
  have hPL : IsPointLike k (T.obj E) ↔ IsPointLike k E :=
    isPointLike_pointLikeTranslation_iff k pull₁ pull₂ pushMul P hShift E
  refine ⟨fun ⟨hT, ⟨eO⟩⟩ ↦ ⟨hPL.mp hT, ⟨hFF.preimageIso ((eS.app E).symm ≪≫ eO ≪≫ eN.app E)⟩⟩,
    fun ⟨hE, ⟨eO⟩⟩ ↦ ⟨hPL.mpr hE, ⟨eS.app E ≪≫ T.mapIso eO ≪≫ (eN.app E).symm⟩⟩⟩

end PointLikePreservation

end PointLikeTranslation

/-! ### 4. Skyscraper Pontryagin Naturality, Scalar Action, and Self-Convolution -/

section SkyscraperPontryagin

private theorem algebraMap_smul_moduleCat {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {M N : ModuleCat.{u} R} (c : k) (f : M ⟶ N) : (algebraMap k R c) • f = c • f :=
  ModuleCat.hom_ext (LinearMap.ext fun m ↦ algebraMap_smul R c (f.hom m))

private theorem whiskerRight_smul_id_moduleCat {k R : Type u} [CommRing k] [CommRing R]
    [Algebra k R] (M N : ModuleCat.{u} R) (c : k) :
    (c • 𝟙 M) ▷ N = c • 𝟙 (M ⊗ N) := by
  rw [← algebraMap_smul_moduleCat, ← algebraMap_smul_moduleCat]
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext₂ fun m n ↦ ?_))
  change TensorProduct.tmul R ((algebraMap k R c) • m) n =
    (algebraMap k R c) • TensorProduct.tmul R m n
  rw [TensorProduct.smul_tmul']

private theorem whiskerLeft_smul_id_moduleCat {k R : Type u} [CommRing k] [CommRing R]
    [Algebra k R] (M N : ModuleCat.{u} R) (c : k) :
    M ◁ (c • 𝟙 N) = c • 𝟙 (M ⊗ N) := by
  rw [← algebraMap_smul_moduleCat, ← algebraMap_smul_moduleCat]
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext₂ fun m n ↦ ?_))
  change TensorProduct.tmul R m ((algebraMap k R c) • n) =
    (algebraMap k R c) • TensorProduct.tmul R m n
  rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']

section SkyscraperTensorCalculus

open scoped TensorProduct

/-- Bifunctorial naturality of `pontryaginConvolution` and `pontryaginConvolutionMap` evaluated
on affine point skyscraper modules `ModuleCat.affinePointSkyscraper`. -/
theorem pontryaginConvolution_skyscraper_natural
    {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {C₂ : Type u'} [Category.{v'} C₂] [MonoidalCategory C₂]
    {pull₁ pull₁' pull₂ pull₂' : ModuleCat.{u} R ⥤ C₂}
    {pushMul pushMul' : C₂ ⥤ ModuleCat.{u} R}
    (τ₁ : pull₁ ⟶ pull₁') (τ₂ : pull₂ ⟶ pull₂') (τMul : pushMul ⟶ pushMul')
    {x₁ x₂ y₁ y₂ : R →ₐ[k] k}
    (f : ModuleCat.affinePointSkyscraper x₁ ⟶ ModuleCat.affinePointSkyscraper x₂)
    (g : ModuleCat.affinePointSkyscraper y₁ ⟶ ModuleCat.affinePointSkyscraper y₂) :
    (((pontryaginConvolution pull₁ pull₂ pushMul).obj
        (ModuleCat.affinePointSkyscraper x₁)).map g ≫
      ((pontryaginConvolution pull₁ pull₂ pushMul).map f).app
        (ModuleCat.affinePointSkyscraper y₂) =
      ((pontryaginConvolution pull₁ pull₂ pushMul).map f).app
        (ModuleCat.affinePointSkyscraper y₁) ≫
      ((pontryaginConvolution pull₁ pull₂ pushMul).obj
        (ModuleCat.affinePointSkyscraper x₂)).map g) ∧
    ((((pontryaginConvolution pull₁ pull₂ pushMul).obj
        (ModuleCat.affinePointSkyscraper x₁)).map g ≫
      (((pontryaginConvolutionMap τ₁ τ₂ τMul).app
        (ModuleCat.affinePointSkyscraper x₁)).app
        (ModuleCat.affinePointSkyscraper y₂)) =
      (((pontryaginConvolutionMap τ₁ τ₂ τMul).app
        (ModuleCat.affinePointSkyscraper x₁)).app
        (ModuleCat.affinePointSkyscraper y₁)) ≫
      ((pontryaginConvolution pull₁' pull₂' pushMul').obj
        (ModuleCat.affinePointSkyscraper x₁)).map g) ∧
    (((pontryaginConvolution pull₁ pull₂ pushMul).map f).app
        (ModuleCat.affinePointSkyscraper y₁) ≫
      (((pontryaginConvolutionMap τ₁ τ₂ τMul).app
        (ModuleCat.affinePointSkyscraper x₂)).app
        (ModuleCat.affinePointSkyscraper y₁)) =
      (((pontryaginConvolutionMap τ₁ τ₂ τMul).app
        (ModuleCat.affinePointSkyscraper x₁)).app
        (ModuleCat.affinePointSkyscraper y₁)) ≫
      ((pontryaginConvolution pull₁' pull₂' pushMul').map f).app
        (ModuleCat.affinePointSkyscraper y₁))) :=
  ⟨pontryaginConvolution_naturality pull₁ pull₂ pushMul f g,
    pontryaginConvolutionMap_naturality_right τ₁ τ₂ τMul _ g,
    pontryaginConvolutionMap_naturality_left τ₁ τ₂ τMul f _⟩

/-- Under identity-functor Pontryagin convolution on `ModuleCat.{u} R`, scalar endomorphisms
`c • 𝟙 (affinePointSkyscraper x)` and `d • 𝟙 (affinePointSkyscraper y)` compose as
`(c * d) • 𝟙 _` on the tensor product. -/
theorem pontryaginConvolution_skyscraper_scalar_comp
    {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (x y : R →ₐ[k] k) (c d : k) :
    let F := pontryaginConvolution (𝟭 (ModuleCat.{u} R)) (𝟭 (ModuleCat.{u} R))
      (𝟭 (ModuleCat.{u} R))
    let Sₓ := ModuleCat.affinePointSkyscraper x
    let Sᵧ := ModuleCat.affinePointSkyscraper y
    (F.obj Sₓ).map (d • 𝟙 Sᵧ) ≫ (F.map (c • 𝟙 Sₓ)).app Sᵧ =
      (c * d) • 𝟙 ((F.obj Sₓ).obj Sᵧ) := by
  dsimp only [pontryaginConvolution_obj_map, pontryaginConvolution_map_app, Functor.id_obj,
    Functor.id_map, pontryaginConvolution_obj_obj]
  change (ModuleCat.affinePointSkyscraper x ◁ (d • 𝟙 (ModuleCat.affinePointSkyscraper y))) ≫
      ((c • 𝟙 (ModuleCat.affinePointSkyscraper x)) ▷ ModuleCat.affinePointSkyscraper y) =
    (c * d) • 𝟙 (ModuleCat.affinePointSkyscraper x ⊗ ModuleCat.affinePointSkyscraper y)
  rw [whiskerLeft_smul_id_moduleCat, whiskerRight_smul_id_moduleCat,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    smul_smul, mul_comm d c]

/-- Over a commutative ring `k`, convolving with the unit skyscraper
`ModuleCat.affinePointSkyscraper (AlgHom.id k k)` in `ModuleCat.{u} k` recovers the identity
functor `𝟭 (ModuleCat.{u} k)`. -/
noncomputable def pointLikeTranslationSkyscraperIsoSelf (k : Type u) [CommRing k] :
    pointLikeTranslationFunctor (𝟭 (ModuleCat.{u} k)) (𝟭 (ModuleCat.{u} k))
        (𝟭 (ModuleCat.{u} k)) (ModuleCat.affinePointSkyscraper (AlgHom.id k k)) ≅
      𝟭 (ModuleCat.{u} k) :=
  let P := ModuleCat.affinePointSkyscraper (AlgHom.id k k)
  let eqP : (k ⧸ RingHom.ker (AlgHom.id k k)) ≃ₗ[k] k :=
    ModuleCat.affinePointSkyscraperLinearEquiv (AlgHom.id k k)
  let eP : P ≅ 𝟙_ (ModuleCat.{u} k) :=
    { hom := ModuleCat.ofHom eqP.toLinearMap
      inv := ModuleCat.ofHom eqP.symm.toLinearMap
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun q ↦ eqP.left_inv q)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun c ↦ eqP.right_inv c) }
  { hom :=
      { app X := eP.hom ▷ X ≫ (λ_ X).hom
        naturality {X Y} f := by
          change (P ◁ f) ≫ (eP.hom ▷ Y ≫ (λ_ Y).hom) = (eP.hom ▷ X ≫ (λ_ X).hom) ≫ f
          rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
            MonoidalCategory.leftUnitor_naturality, Category.assoc] }
    inv :=
      { app X := (λ_ X).inv ≫ eP.inv ▷ X
        naturality {X Y} f := by
          change f ≫ ((λ_ Y).inv ≫ eP.inv ▷ Y) = ((λ_ X).inv ≫ eP.inv ▷ X) ≫ (P ◁ f)
          rw [Category.assoc, MonoidalCategory.leftUnitor_inv_naturality_assoc,
            ← MonoidalCategory.whisker_exchange, ← Category.assoc] }
    hom_inv_id := by
      refine NatTrans.ext (funext fun X ↦ ?_)
      change (eP.hom ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ eP.inv ▷ X = 𝟙 (P ⊗ X)
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
        Iso.hom_inv_id, MonoidalCategory.id_whiskerRight]
    inv_hom_id := by
      refine NatTrans.ext (funext fun X ↦ ?_)
      change ((λ_ X).inv ≫ eP.inv ▷ X) ≫ eP.hom ▷ X ≫ (λ_ X).hom = 𝟙 X
      rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id] }

/-- Forward component evaluation of `pointLikeTranslationSkyscraperIsoSelf`. -/
@[grind =]
theorem pointLikeTranslationSkyscraperIsoSelf_hom_app (k : Type u) [CommRing k]
    (X : ModuleCat.{u} k) (q : ModuleCat.affinePointSkyscraper (AlgHom.id k k)) (x : X) :
    ((pointLikeTranslationSkyscraperIsoSelf k).hom.app X).hom (q ⊗ₜ[k] x) =
      (ModuleCat.affinePointSkyscraperLinearEquiv (AlgHom.id k k) q) • x := by
  rfl

/-- Self-convolution of any affine point skyscraper `ModuleCat.affinePointSkyscraper x` over `R`
is canonically isomorphic to `ModuleCat.affinePointSkyscraper x`. -/
noncomputable def pontryaginConvolutionAffinePointSkyscraperSelfIso
    {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (x : R →ₐ[k] k) :
    ((pontryaginConvolution (𝟭 (ModuleCat.{u} R)) (𝟭 (ModuleCat.{u} R))
        (𝟭 (ModuleCat.{u} R))).obj (ModuleCat.affinePointSkyscraper x)).obj
      (ModuleCat.affinePointSkyscraper x) ≅ ModuleCat.affinePointSkyscraper x :=
  let Q := R ⧸ RingHom.ker x
  { hom := ModuleCat.ofHom (LinearMap.mul' R Q)
    inv := ModuleCat.ofHom (TensorProduct.mk R Q Q 1)
    hom_inv_id := ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext₂ fun (a b : Q) ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (1 : Q) ⊗ₜ[R] (algebraMap R Q r * b) = algebraMap R Q r ⊗ₜ[R] b
      rw [← Algebra.smul_def r b, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun (q : Q) ↦ by
      change (1 : Q) * q = q
      rw [one_mul] }

/-- Forward action of `pontryaginConvolutionAffinePointSkyscraperSelfIso` on pure tensors. -/
@[grind =]
theorem pontryaginConvolutionAffinePointSkyscraperSelfIso_hom_tmul
    {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (x : R →ₐ[k] k)
    (a b : R ⧸ RingHom.ker x) :
    (pontryaginConvolutionAffinePointSkyscraperSelfIso x).hom.hom
        ((a : ModuleCat.affinePointSkyscraper x) ⊗ₜ[R]
          (b : ModuleCat.affinePointSkyscraper x)) = a * b := by
  rfl

/-- Distinct `k`-points `x ≠ y` have zero Pontryagin convolution in `ModuleCat.{u} R` over a
field `k`. -/
theorem pontryaginConvolution_affinePointSkyscraper_isZero_of_ne
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] {x y : R →ₐ[k] k} (hxy : x ≠ y) :
    IsZero (((pontryaginConvolution (𝟭 (ModuleCat.{u} R)) (𝟭 (ModuleCat.{u} R))
      (𝟭 (ModuleCat.{u} R))).obj (ModuleCat.affinePointSkyscraper x)).obj
      (ModuleCat.affinePointSkyscraper y)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  obtain ⟨r, hr⟩ := DFunLike.ne_iff.mp hxy
  have hdiff : x r - y r ≠ 0 := sub_ne_zero.mpr hr
  have hactL : ∀ (s : R) (t : ↑(ModuleCat.affinePointSkyscraper x) ⊗[R]
      ↑(ModuleCat.affinePointSkyscraper y)), s • t = (algebraMap k R (x s)) • t := fun s t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a
      congr 1
      exact Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr (by simp))
    | add t₁ t₂ h₁ h₂ => rw [smul_add, smul_add, h₁, h₂]
  have hactR : ∀ (s : R) (t : ↑(ModuleCat.affinePointSkyscraper x) ⊗[R]
      ↑(ModuleCat.affinePointSkyscraper y)), s • t = (algebraMap k R (y s)) • t := fun s t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective b
      congr 1
      exact Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr (by simp))
    | add t₁ t₂ h₁ h₂ => rw [smul_add, smul_add, h₁, h₂]
  have hzero : ∀ t : ↑(ModuleCat.affinePointSkyscraper x) ⊗[R]
      ↑(ModuleCat.affinePointSkyscraper y), t = 0 := fun t ↦ by
    have h0 : (algebraMap k R (x r - y r)) • t = 0 := by
      rw [map_sub, sub_smul, ← hactL r t, ← hactR r t, sub_self]
    rw [← one_smul R t, ← map_one (algebraMap k R), ← inv_mul_cancel₀ hdiff, map_mul, mul_smul,
      h0, smul_zero]
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

end SkyscraperTensorCalculus

end SkyscraperPontryagin

/-! ### 5. Concrete Non-Degenerate Positive and Negative Witnesses -/

section ConcreteWitnesses

open scoped TensorProduct

/- Concrete positive and negative sharpness witnesses for `IsBondalOrlovPoint` on
`DerivedCategory (ModuleCat.{0} (Polynomial ℚ))`:
* the affine skyscraper `S₀` at the origin is a codimension-`2` Bondal–Orlov point object relative
  to `shiftFunctor _ 2`, nonzero, indecomposable, and of unique codimension (`≠ 1`);
* the free rank-`1` structure module `ℚ[X][0]` fails to be a Bondal–Orlov point object for any
  endofunctor `S` and any codimension `n`. -/
example :
    let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
    let D := DerivedCategory (ModuleCat.{0} (Polynomial ℚ))
    let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
    let E := ModuleCat.affinePointSkyscraperComplex x₀
    let O := (DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj
      (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))
    IsBondalOrlovPoint ℚ (shiftFunctor D (2 : ℤ)) 2 E ∧
      ¬ IsZero E ∧
      Indecomposable E ∧
      ¬ IsBondalOrlovPoint ℚ (shiftFunctor D (2 : ℤ)) 1 E ∧
      ∀ (S : D ⥤ D) (n : ℤ), ¬ IsBondalOrlovPoint ℚ S n O := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
  let D := DerivedCategory (ModuleCat.{0} (Polynomial ℚ))
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let E := ModuleCat.affinePointSkyscraperComplex x₀
  let O := (DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj
    (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))
  have hPL : IsPointLike ℚ E := DerivedCategory.isPointLike_affinePointSkyscraperComplex x₀
  have hBO : IsBondalOrlovPoint ℚ (shiftFunctor D (2 : ℤ)) 2 E :=
    (isBondalOrlovPoint_shiftFunctor_iff ℚ 2 E).mpr hPL
  have hNZ : ¬ IsZero E := hPL.not_isZero
  have hInd : Indecomposable E := hPL.indecomposable
  have hHeart : (DerivedCategory.TStructure.t (C := ModuleCat.{0} (Polynomial ℚ))).heart E := by
    rw [DerivedCategory.TStructure.t.mem_heart_iff]
    dsimp only [E]
    rw [ModuleCat.affinePointSkyscraperComplex_def]
    exact ⟨inferInstance, inferInstance⟩
  have hNot1 : ¬ IsBondalOrlovPoint ℚ (shiftFunctor D (2 : ℤ)) 1 E := fun h1 ↦ by
    have heq := isBondalOrlovPoint_codim_unique_of_heart
      (DerivedCategory.TStructure.t (C := ModuleCat.{0} (Polynomial ℚ))) hHeart hBO h1
    omega
  have hNotO : ∀ (S : D ⥤ D) (n : ℤ), ¬ IsBondalOrlovPoint ℚ S n O := fun S n hO ↦ by
    have hSurj := ((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ))
      0).bijective_toSpanSingleton_id_obj_iff ℚ
      (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))).mp hO.1.1
    let mulX : ModuleCat.of (Polynomial ℚ) (Polynomial ℚ) ⟶
        ModuleCat.of (Polynomial ℚ) (Polynomial ℚ) :=
      ModuleCat.ofHom (LinearMap.mulLeft (Polynomial ℚ) Polynomial.X)
    obtain ⟨c, hc⟩ := hSurj.surjective mulX
    rw [LinearMap.toSpanSingleton_apply, ← algebraMap_smul_moduleCat] at hc
    have h1 := congrArg (fun f : ModuleCat.of (Polynomial ℚ) (Polynomial ℚ) ⟶
        ModuleCat.of (Polynomial ℚ) (Polynomial ℚ) ↦ f.hom (1 : Polynomial ℚ)) hc
    rw [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, Polynomial.algebraMap_eq, ModuleCat.hom_ofHom, LinearMap.mulLeft_apply,
      mul_one, mul_one] at h1
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h1
    simp only [Polynomial.coeff_C, one_ne_zero, ↓reduceIte, Polynomial.coeff_X_one] at hcoeff
    exact zero_ne_one hcoeff
  exact ⟨hBO, hNZ, hInd, hNot1, hNotO⟩

/- Concrete positive and negative witnesses for `pointLikeTranslationFunctor` and
`pointLikeTranslationIsoIntegralTransform` on `ModuleCat.{0} ℚ`:
* with kernel `P := ModuleCat.affinePointSkyscraper (AlgHom.id ℚ ℚ)`, `P` is nonzero,
  `pointLikeTranslationFunctor (𝟭 _) (𝟭 _) (𝟭 _) P` is naturally isomorphic both to
  `integralTransformFunctor (𝟭 _) (𝟭 _) P` and to `𝟭 (ModuleCat.{0} ℚ)`, and
  `((pointLikeTranslationFunctor (𝟭 _) (𝟭 _) (𝟭 _) P).obj P)` is nontrivial;
* with zero kernel `Z := ModuleCat.of ℚ PUnit`, the translation functor is not naturally
  isomorphic to `𝟭 (ModuleCat.{0} ℚ)`. -/
example :
    let P := ModuleCat.affinePointSkyscraper (AlgHom.id ℚ ℚ)
    let Z := ModuleCat.of ℚ PUnit
    let idF := 𝟭 (ModuleCat.{0} ℚ)
    ¬ IsZero P ∧
      Nonempty (pointLikeTranslationFunctor idF idF idF P ≅
        integralTransformFunctor idF idF P) ∧
      Nonempty (pointLikeTranslationFunctor idF idF idF P ≅ idF) ∧
      Nontrivial ((pointLikeTranslationFunctor idF idF idF P).obj P) ∧
      ¬ Nonempty (pointLikeTranslationFunctor idF idF idF Z ≅ idF) := by
  let P := ModuleCat.affinePointSkyscraper (AlgHom.id ℚ ℚ)
  let Z := ModuleCat.of ℚ PUnit
  let idF := 𝟭 (ModuleCat.{0} ℚ)
  let oneQ : ℚ ⧸ RingHom.ker (AlgHom.id ℚ ℚ) := Ideal.Quotient.mk _ 1
  have hP : ¬ IsZero P := fun hz ↦ by
    have h1 : oneQ = 0 :=
      congrArg (fun φ : P ⟶ P ↦ φ.hom oneQ) (hz.eq_of_src (𝟙 P) 0)
    have h10 := congrArg (ModuleCat.affinePointSkyscraperLinearEquiv (AlgHom.id ℚ ℚ)) h1
    simp only [oneQ, ModuleCat.affinePointSkyscraperLinearEquiv_apply, AlgHom.coe_id, id_eq,
      map_zero] at h10
    exact one_ne_zero h10
  have hNontriv : Nontrivial ((pointLikeTranslationFunctor idF idF idF P).obj P) := by
    let e := pontryaginConvolutionAffinePointSkyscraperSelfIso (AlgHom.id ℚ ℚ)
    refine ⟨⟨e.inv.hom oneQ, 0, fun h0 ↦ ?_⟩⟩
    have h1 : oneQ = 0 := by
      have h' := congrArg e.hom.hom h0
      have hinv := congrArg (fun φ : P ⟶ P ↦ φ.hom oneQ) e.inv_hom_id
      simp only [ModuleCat.hom_comp] at h' hinv
      exact hinv.symm.trans h'
    have h10 := congrArg (ModuleCat.affinePointSkyscraperLinearEquiv (AlgHom.id ℚ ℚ)) h1
    simp only [oneQ, ModuleCat.affinePointSkyscraperLinearEquiv_apply, AlgHom.coe_id, id_eq,
      map_zero] at h10
    exact one_ne_zero h10
  refine ⟨hP, ⟨pointLikeTranslationIsoIntegralTransform idF idF idF P⟩,
    ⟨pointLikeTranslationSkyscraperIsoSelf ℚ⟩, hNontriv, ?_⟩
  rintro ⟨e⟩
  have hsub : Subsingleton ((pointLikeTranslationFunctor idF idF idF Z).obj (ModuleCat.of ℚ ℚ)) :=
    by
      refine ⟨fun a b ↦ ?_⟩
      have hzero : ∀ t : PUnit ⊗[ℚ] ℚ, t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
        | add x y hx hy => rw [hx, hy, add_zero]
      exact (hzero a).trans (hzero b).symm
  have h10 : (1 : ℚ) = 0 := by
    have hcomp := congrArg (fun g ↦ g.hom (1 : ℚ)) (e.app (ModuleCat.of ℚ ℚ)).inv_hom_id
    have hcomp0 := congrArg (fun g ↦ g.hom (0 : ℚ)) (e.app (ModuleCat.of ℚ ℚ)).inv_hom_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] at hcomp hcomp0
    rw [← hcomp, Subsingleton.elim ((e.app (ModuleCat.of ℚ ℚ)).inv.hom (1 : ℚ))
      ((e.app (ModuleCat.of ℚ ℚ)).inv.hom (0 : ℚ)), hcomp0]
  exact one_ne_zero h10

end ConcreteWitnesses

end PaperLib.CategoryTheory.Accessible
