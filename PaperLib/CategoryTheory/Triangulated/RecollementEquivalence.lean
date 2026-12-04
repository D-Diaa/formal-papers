module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.Recollement
public import PaperLib.CategoryTheory.Triangulated.TriangleFunctor

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.CategoryTheory.Shift.CommShift

/-!
# Triangulated Essential Images, Localization–Kernel Equivalences, and Recollement Transfer

Let `C` and `D` be pretriangulated categories and let `F : C ⥤ D` be a shift-commuting
triangulated functor. This module develops general criteria for triangulated closure of essential
images, equivalence transfer across localization–kernel triangles, and equivalence and
conservativity transfer between triangulated recollements:

1. **Triangulated closure of essential images**:
   Building on Mathlib's `CategoryTheory.ObjectProperty.IsTriangulated` instance for `F.essImage`
   when `F` is full and triangulated, we provide the complete `Functor.essImage_*` dot-notation
   API: zero-object containment (`Functor.essImage_of_isZero`, `Functor.essImage_zero`,
   `Functor.essImage_containsZero`), group-shift stability (`Functor.essImage_shift`,
   `Functor.essImage_shift_iff`), intertwining essential-image inclusion
   (`Functor.essImage_of_comp_iso`, `Functor.essImage_le_of_comp_iso`), `2`-out-of-`3` closure on
   distinguished triangles (`Functor.essImage_extension`, `Functor.essImage_ext₁`,
   `Functor.essImage_ext₃`), binary biproduct closure (`Functor.essImage_biprod`), extension
   product idempotence (`Functor.extensionProduct_essImage_eq`,
   `Functor.extensionProduct_le_essImage`), and the packaged triangulated subcategory theorem
   (`Functor.essImage_isTriangulated`).
2. **Localization–kernel equivalence criteria**:
   A full triangulated functor `F : C ⥤ D` is essentially surjective whenever every object of `D`
   fits into a distinguished triangle whose outer vertices lie in `F.essImage`
   (`Functor.essSurj_of_full_triangulated_of_localization`,
   `Functor.essSurj_of_extensionProduct_eq_top`). When `F` is also faithful, `F` is an equivalence
   (`Functor.isEquivalence_of_fullyFaithful_triangulated_of_localization`, together with rotated
   forms `...₁`, `...₃`). In particular, if `F` intertwines functors `iLowerStar₀, iLowerStar` via
   an essentially surjective `F_Z` and `jLowerStar₀, jLowerStar` via an essentially surjective
   `F_U`, and every object of `D` fits into a distinguished triangle
   `iLowerStar.obj z ⟶ Y ⟶ jLowerStar.obj u ⟶ (iLowerStar.obj z)⟦1⟧`, then `F.IsEquivalence`
   (`Functor.isEquivalence_of_distinguished_factorization`). We also record general intertwining
   transfer of fullness, faithfulness, and equivalence (`Functor.faithful_of_intertwining`,
   `Functor.full_of_intertwining`, `Functor.isEquivalence_of_intertwining`).
3. **Recollement generation, equivalence transfer, and conservativity**:
   For a recollement `R : Recollement D_Z D_X D_U`, the three restriction functors `R.iStar`,
   `R.iShriek`, and `R.jStar` are essentially surjective, and both extension products
   `extensionProduct R.iLowerStar.essImage R.jLowerStar.essImage` and
   `extensionProduct R.jShriek.essImage R.iLowerStar.essImage` equal `⊤`, so any
   isomorphism-closed extension-closed subcategory containing either pair of pushforward images
   is all of `D_X`. Between two recollements `R₁` and `R₂`, a fully faithful triangulated functor
   `F : D_X₁ ⥤ D_X₂` intertwining `(iLowerStar, jLowerStar)` or `(iLowerStar, jShriek)` with
   essentially surjective `F_Z` and `F_U` is an equivalence
   (`Recollement.isEquivalence_of_fullyFaithful`,
   `Recollement.isEquivalence_of_fullyFaithful_jShriek`), and full faithfulness of `F` forces full
   faithfulness of `F_Z` and `F_U`. Conversely, essential surjectivity of `F` descends to `F_Z` and
   `F_U` along intertwining isomorphisms for `iStar`, `iShriek`, or `jStar` (and along
   `(iLowerStar, jStar)` when `F_U` reflects zero objects). Intertwining `(iStar, jStar)` or
   `(iShriek, jStar)` decomposes `F.kernel` and transfers `Functor.ReflectsIsomorphisms` via
   `Functor.reflectsIsomorphisms_iff_forall_isZero_of_kernel`.
4. **Nontrivial derived-category witnesses over `ℚ`**:
   On `D = DerivedCategory (ModuleCat.{0} ℚ)`, we exhibit a positive non-identity autoequivalence
   witness `(shiftFunctor D m).prod (shiftFunctor D n)` on `Recollement.prod D D` proved to be an
   equivalence via `Recollement.isEquivalence_of_fullyFaithful`, and a negative sharpness
   counterexample `F = (𝟭 D).prod (Prod.sectL D 0) : D × D ⥤ D × (D × D)` between
   `Recollement.prod D D` and `Recollement.prod D (D × D)` where `F` is fully faithful
   triangulated and `F_Z = 𝟭 D` is essentially surjective, yet `F_U` is not essentially surjective
   and `F` is not an equivalence.

## Main declarations

- `CategoryTheory.Functor.essImage_of_comp_iso`,
  `CategoryTheory.Functor.essImage_le_of_comp_iso`,
  `CategoryTheory.Functor.essImage_of_isZero`,
  `CategoryTheory.Functor.essImage_zero`,
  `CategoryTheory.Functor.essImage_containsZero`,
  `CategoryTheory.Functor.essImage_shift`,
  `CategoryTheory.Functor.essImage_shift_iff`,
  `CategoryTheory.Functor.essImage_extension`,
  `CategoryTheory.Functor.essImage_ext₁`,
  `CategoryTheory.Functor.essImage_ext₃`,
  `CategoryTheory.Functor.essImage_isTriangulated`,
  `CategoryTheory.Functor.extensionProduct_essImage_eq`,
  `CategoryTheory.Functor.extensionProduct_le_essImage`,
  `CategoryTheory.Functor.essImage_biprod`:
  essential-image closure and triangulated-subcategory API for full triangulated functors.
- `CategoryTheory.Functor.essSurj_of_full_triangulated_of_localization`,
  `CategoryTheory.Functor.essSurj_of_extensionProduct_eq_top`,
  `CategoryTheory.Functor.isEquivalence_of_fullyFaithful_triangulated_of_localization`,
  `CategoryTheory.Functor.isEquivalence_of_fullyFaithful_triangulated_of_localization₁`,
  `CategoryTheory.Functor.isEquivalence_of_fullyFaithful_triangulated_of_localization₃`,
  `CategoryTheory.Functor.isEquivalence_of_distinguished_factorization`,
  `CategoryTheory.Functor.faithful_of_intertwining`,
  `CategoryTheory.Functor.full_of_intertwining`,
  `CategoryTheory.Functor.isEquivalence_of_intertwining`:
  localization–kernel equivalence criteria and intertwining full-faithfulness transfer.
- `CategoryTheory.Triangulated.Recollement.instEssSurjIStar`,
  `CategoryTheory.Triangulated.Recollement.instEssSurjIShriek`,
  `CategoryTheory.Triangulated.Recollement.instEssSurjJStar`,
  `CategoryTheory.Triangulated.Recollement.extensionProduct_essImage_iLowerStar_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.extensionProduct_essImage_jShriek_iLowerStar`,
  `CategoryTheory.Triangulated.Recollement.eq_top_of_iLowerStar_of_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.eq_top_of_jShriek_of_iLowerStar`,
  `CategoryTheory.Triangulated.Recollement.isEquivalence_of_fullyFaithful`,
  `CategoryTheory.Triangulated.Recollement.isEquivalence_of_fullyFaithful_jShriek`,
  `CategoryTheory.Triangulated.Recollement.full_closed_of_iLowerStar_iso`,
  `CategoryTheory.Triangulated.Recollement.faithful_closed_of_iLowerStar_iso`,
  `CategoryTheory.Triangulated.Recollement.isEquivalence_closed_of_iLowerStar_iso`,
  `CategoryTheory.Triangulated.Recollement.full_open_of_jLowerStar_iso`,
  `CategoryTheory.Triangulated.Recollement.faithful_open_of_jLowerStar_iso`,
  `CategoryTheory.Triangulated.Recollement.isEquivalence_open_of_jLowerStar_iso`,
  `CategoryTheory.Triangulated.Recollement.full_open_of_jShriek_iso`,
  `CategoryTheory.Triangulated.Recollement.faithful_open_of_jShriek_iso`,
  `CategoryTheory.Triangulated.Recollement.isEquivalence_open_of_jShriek_iso`,
  `CategoryTheory.Triangulated.Recollement.essSurj_closed_of_iStar_iso`,
  `CategoryTheory.Triangulated.Recollement.essSurj_closed_of_iShriek_iso`,
  `CategoryTheory.Triangulated.Recollement.essSurj_open_of_jStar_iso`,
  `CategoryTheory.Triangulated.Recollement.essSurj_closed_of_iLowerStar_jStar_iso`,
  `CategoryTheory.Triangulated.Recollement.mem_kernel_iff_jStar_and_iStar`,
  `CategoryTheory.Triangulated.Recollement.mem_kernel_iff_jStar_and_iShriek`,
  `CategoryTheory.Triangulated.Recollement.reflectsIsomorphisms_of_iStar_jStar`,
  `CategoryTheory.Triangulated.Recollement.reflectsIsomorphisms_of_iShriek_jStar`:
  recollement generation, equivalence transfer, full faithfulness of induced closed/open
  functors, essential-surjectivity descent, and conservativity transfer.
- `CategoryTheory.Triangulated.Recollement.isEquivalence_prod_shift_derivedRat`,
  `CategoryTheory.Triangulated.Recollement.not_essSurj_sectL_derivedRat`,
  `CategoryTheory.Triangulated.Recollement.not_isEquivalence_prod_sectL_derivedRat`,
  `CategoryTheory.Triangulated.Recollement.exists_recollement_not_isEquivalence_derivedRat`:
  nontrivial positive and negative derived-category witnesses over `ℚ`.
-/

@[expose] public section

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

/-! ### Essential image of full triangulated functors -/

namespace Functor

section EssentialImageBasic

variable {C D : Type*} [Category* C] [Category* D]

/-- If `G₀ ⋙ F ≅ H ⋙ G` with `H` essentially surjective, then every object `G.obj u` lies in the
essential image of `F`. -/
theorem essImage_of_comp_iso {U₀ U : Type*} [Category* U₀] [Category* U]
    {F : C ⥤ D} {G₀ : U₀ ⥤ C} {G : U ⥤ D} {H : U₀ ⥤ U} [H.EssSurj]
    (e : G₀ ⋙ F ≅ H ⋙ G) (u : U) :
    F.essImage (G.obj u) :=
  ⟨G₀.obj (H.objPreimage u), ⟨e.app (H.objPreimage u) ≪≫ G.mapIso (H.objObjPreimageIso u)⟩⟩

/-- If `G₀ ⋙ F ≅ H ⋙ G` with `H` essentially surjective, then `G.essImage ≤ F.essImage`. -/
theorem essImage_le_of_comp_iso {U₀ U : Type*} [Category* U₀] [Category* U]
    {F : C ⥤ D} {G₀ : U₀ ⥤ C} {G : U ⥤ D} {H : U₀ ⥤ U} [H.EssSurj]
    (e : G₀ ⋙ F ≅ H ⋙ G) :
    G.essImage ≤ F.essImage := by
  rintro Y ⟨u, ⟨α⟩⟩
  exact F.essImage.prop_of_iso α (essImage_of_comp_iso e u)

/-- Any zero object of `D` lies in `F.essImage` whenever `C` has a zero object and `F : C ⥤ D`
preserves zero morphisms. -/
theorem essImage_of_isZero [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {Y : D} (hY : IsZero Y) :
    F.essImage Y :=
  ⟨0, ⟨(F.map_isZero (isZero_zero C)).iso hY⟩⟩

/-- The chosen zero object `0 : D` lies in `F.essImage` whenever `C` and `D` have zero objects and
`F : C ⥤ D` preserves zero morphisms. -/
theorem essImage_zero [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.essImage (0 : D) :=
  F.essImage_of_isZero (isZero_zero D)

/-- The essential image of a zero-preserving functor between categories with zero objects contains
a zero object. -/
theorem essImage_containsZero [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D]
    [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.essImage.ContainsZero :=
  ⟨0, isZero_zero D, F.essImage_zero⟩

/-- If `F : C ⥤ D` commutes with shifts by an additive monoid `A`, then `F.essImage` is preserved
by every shift `(- )⟦a⟧`. -/
theorem essImage_shift {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    (F : C ⥤ D) [F.CommShift A] {Y : D} (hY : F.essImage Y) (a : A) :
    F.essImage (Y⟦a⟧) := by
  obtain ⟨X, ⟨e⟩⟩ := hY
  exact ⟨X⟦a⟧, ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e⟩⟩

/-- If `F : C ⥤ D` commutes with shifts by an additive group `G`, then `Y⟦g⟧` lies in `F.essImage`
if and only if `Y` lies in `F.essImage`. -/
@[grind =]
theorem essImage_shift_iff {G : Type*} [AddGroup G] [HasShift C G] [HasShift D G]
    (F : C ⥤ D) [F.CommShift G] (Y : D) (g : G) :
    F.essImage (Y⟦g⟧) ↔ F.essImage Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ F.essImage_shift h g⟩
  exact F.essImage.prop_of_iso ((shiftEquiv D g).unitIso.symm.app Y) (F.essImage_shift h (-g))

/-- Intertwining transfer of faithfulness: if `i₁ ⋙ F ≅ F_Z ⋙ i₂` with `i₁` and `F` faithful,
then `F_Z` is faithful. -/
theorem faithful_of_intertwining {Z₁ Z₂ X₁ X₂ : Type*}
    [Category* Z₁] [Category* Z₂] [Category* X₁] [Category* X₂]
    {i₁ : Z₁ ⥤ X₁} {i₂ : Z₂ ⥤ X₂} {F : X₁ ⥤ X₂} {F_Z : Z₁ ⥤ Z₂}
    [i₁.Faithful] [F.Faithful] (e : i₁ ⋙ F ≅ F_Z ⋙ i₂) :
    F_Z.Faithful := by
  have : (F_Z ⋙ i₂).Faithful := Functor.Faithful.of_iso e
  exact Functor.Faithful.of_comp F_Z i₂

/-- Intertwining transfer of fullness: if `i₁ ⋙ F ≅ F_Z ⋙ i₂` with `i₁` and `F` full and `i₂`
faithful, then `F_Z` is full. -/
theorem full_of_intertwining {Z₁ Z₂ X₁ X₂ : Type*}
    [Category* Z₁] [Category* Z₂] [Category* X₁] [Category* X₂]
    {i₁ : Z₁ ⥤ X₁} {i₂ : Z₂ ⥤ X₂} {F : X₁ ⥤ X₂} {F_Z : Z₁ ⥤ Z₂}
    [i₁.Full] [F.Full] [i₂.Faithful] (e : i₁ ⋙ F ≅ F_Z ⋙ i₂) :
    F_Z.Full :=
  Functor.Full.of_comp_faithful_iso e.symm

/-- Intertwining transfer of equivalence: if `i₁ ⋙ F ≅ F_Z ⋙ i₂` with `i₁` and `F` fully faithful,
`i₂` faithful, and `F_Z` essentially surjective, then `F_Z` is an equivalence. -/
theorem isEquivalence_of_intertwining {Z₁ Z₂ X₁ X₂ : Type*}
    [Category* Z₁] [Category* Z₂] [Category* X₁] [Category* X₂]
    {i₁ : Z₁ ⥤ X₁} {i₂ : Z₂ ⥤ X₂} {F : X₁ ⥤ X₂} {F_Z : Z₁ ⥤ Z₂}
    [i₁.Full] [i₁.Faithful] [F.Full] [F.Faithful] [i₂.Faithful] [F_Z.EssSurj]
    (e : i₁ ⋙ F ≅ F_Z ⋙ i₂) :
    F_Z.IsEquivalence := by
  have : F_Z.Full := full_of_intertwining e
  have : F_Z.Faithful := faithful_of_intertwining e
  exact {}

end EssentialImageBasic

section EssentialImagePretriangulated

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- The essential image of a full shift-commuting triangulated functor `F : C ⥤ D` is a
triangulated subcategory of `D`. -/
theorem essImage_isTriangulated (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] :
    F.essImage.IsTriangulated :=
  inferInstance

/-- Extension closure (`2`-out-of-`3`, middle vertex) of `F.essImage`: in any distinguished
triangle `T` in `D`, if `T.obj₁` and `T.obj₃` lie in `F.essImage`, then `T.obj₂` lies in
`F.essImage`. -/
theorem essImage_extension (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    {T : Triangle D} (hT : T ∈ distTriang D)
    (h₁ : F.essImage T.obj₁) (h₃ : F.essImage T.obj₃) :
    F.essImage T.obj₂ :=
  F.essImage.ext_of_isTriangulatedClosed₂ T hT h₁ h₃

/-- First `2`-out-of-`3` closure rule for `F.essImage`: in any distinguished triangle `T` in `D`, if
`T.obj₂` and `T.obj₃` lie in `F.essImage`, then `T.obj₁` lies in `F.essImage`. -/
theorem essImage_ext₁ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    {T : Triangle D} (hT : T ∈ distTriang D)
    (h₂ : F.essImage T.obj₂) (h₃ : F.essImage T.obj₃) :
    F.essImage T.obj₁ :=
  F.essImage.ext_of_isTriangulatedClosed₁ T hT h₂ h₃

/-- Third `2`-out-of-`3` closure rule for `F.essImage`: in any distinguished triangle `T` in `D`, if
`T.obj₁` and `T.obj₂` lie in `F.essImage`, then `T.obj₃` lies in `F.essImage`. -/
theorem essImage_ext₃ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    {T : Triangle D} (hT : T ∈ distTriang D)
    (h₁ : F.essImage T.obj₁) (h₂ : F.essImage T.obj₂) :
    F.essImage T.obj₃ :=
  F.essImage.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- The essential image of a full shift-commuting triangulated functor `F : C ⥤ D` is closed under
binary biproducts. -/
theorem essImage_biprod (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    {Y₁ Y₂ : D} [HasBinaryBiproduct Y₁ Y₂]
    (h₁ : F.essImage Y₁) (h₂ : F.essImage Y₂) :
    F.essImage (Y₁ ⊞ Y₂) :=
  F.essImage_extension (binaryBiproductTriangle_distinguished Y₁ Y₂) h₁ h₂

/-- If `P ≤ F.essImage` and `Q ≤ F.essImage` for a full shift-commuting triangulated functor
`F : C ⥤ D`, then `ObjectProperty.extensionProduct P Q ≤ F.essImage`. -/
theorem extensionProduct_le_essImage (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    {P Q : ObjectProperty D} (hP : P ≤ F.essImage) (hQ : Q ≤ F.essImage) :
    ObjectProperty.extensionProduct P Q ≤ F.essImage :=
  ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ hP hQ

/-- Extension-product idempotence: for any full shift-commuting triangulated functor `F : C ⥤ D`,
`ObjectProperty.extensionProduct F.essImage F.essImage = F.essImage`. -/
@[simp]
theorem extensionProduct_essImage_eq (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] :
    ObjectProperty.extensionProduct F.essImage F.essImage = F.essImage :=
  le_antisymm (F.extensionProduct_le_essImage le_rfl le_rfl)
    (ObjectProperty.le_extensionProduct_left F.essImage)

/-! ### Localization–kernel equivalence criteria -/

/-- **Essential surjectivity from localization triangles**: if `F : C ⥤ D` is full and
triangulated, and every object `Y : D` sits in a distinguished triangle whose first and third
vertices lie in `F.essImage`, then `F` is essentially surjective. -/
theorem essSurj_of_full_triangulated_of_localization
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    (hcover : ∀ Y : D, ∃ T : Triangle D,
      T ∈ distTriang D ∧ T.obj₂ = Y ∧ F.essImage T.obj₁ ∧ F.essImage T.obj₃) :
    F.EssSurj where
  mem_essImage Y := by
    obtain ⟨T, hT, rfl, h₁, h₃⟩ := hcover Y
    exact F.essImage_extension hT h₁ h₃

/-- **Essential surjectivity from an extension-product cover**: if `F : C ⥤ D` is full and
triangulated, `P ≤ F.essImage`, `Q ≤ F.essImage`, and `ObjectProperty.extensionProduct P Q = ⊤`,
then `F` is essentially surjective. -/
theorem essSurj_of_extensionProduct_eq_top
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    {P Q : ObjectProperty D} (hP : P ≤ F.essImage) (hQ : Q ≤ F.essImage)
    (htop : ObjectProperty.extensionProduct P Q = ⊤) :
    F.EssSurj where
  mem_essImage Y := by
    have hY : ObjectProperty.extensionProduct P Q Y := htop.symm ▸ trivial
    exact F.extensionProduct_le_essImage hP hQ Y hY

/-- **Localization–kernel equivalence criterion**: if `F : C ⥤ D` is fully faithful and
triangulated, and every object `Y : D` fits into a distinguished triangle `T` in `D` with
`T.obj₂ = Y`, `F.essImage T.obj₁`, and `F.essImage T.obj₃`, then `F` is an equivalence. -/
theorem isEquivalence_of_fullyFaithful_triangulated_of_localization
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    (hcover : ∀ Y : D, ∃ T : Triangle D,
      T ∈ distTriang D ∧ T.obj₂ = Y ∧ F.essImage T.obj₁ ∧ F.essImage T.obj₃) :
    F.IsEquivalence := by
  have : F.EssSurj := F.essSurj_of_full_triangulated_of_localization hcover
  exact {}

/-- First rotated localization–kernel equivalence criterion: if `F : C ⥤ D` is fully faithful and
triangulated, and every `Y : D` fits as `T.obj₁` in a distinguished triangle with `T.obj₂` and
`T.obj₃` in `F.essImage`, then `F` is an equivalence. -/
theorem isEquivalence_of_fullyFaithful_triangulated_of_localization₁
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    (hcover : ∀ Y : D, ∃ T : Triangle D,
      T ∈ distTriang D ∧ T.obj₁ = Y ∧ F.essImage T.obj₂ ∧ F.essImage T.obj₃) :
    F.IsEquivalence := by
  have : F.EssSurj := ⟨fun Y ↦ by
    obtain ⟨T, hT, rfl, h₂, h₃⟩ := hcover Y
    exact F.essImage_ext₁ hT h₂ h₃⟩
  exact {}

/-- Third rotated localization–kernel equivalence criterion: if `F : C ⥤ D` is fully faithful and
triangulated, and every `Y : D` fits as `T.obj₃` in a distinguished triangle with `T.obj₁` and
`T.obj₂` in `F.essImage`, then `F` is an equivalence. -/
theorem isEquivalence_of_fullyFaithful_triangulated_of_localization₃
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    (hcover : ∀ Y : D, ∃ T : Triangle D,
      T ∈ distTriang D ∧ T.obj₃ = Y ∧ F.essImage T.obj₁ ∧ F.essImage T.obj₂) :
    F.IsEquivalence := by
  have : F.EssSurj := ⟨fun Y ↦ by
    obtain ⟨T, hT, rfl, h₁, h₂⟩ := hcover Y
    exact F.essImage_ext₃ hT h₁ h₂⟩
  exact {}

/-- **Distinguished factorization equivalence criterion**: let `F : C ⥤ D` be a fully faithful
triangulated functor intertwining `iLowerStar₀ : Z₀ ⥤ C` with `iLowerStar : Z ⥤ D` via an
essentially surjective `F_Z : Z₀ ⥤ Z`, and intertwining `jLowerStar₀ : U₀ ⥤ C` with
`jLowerStar : U ⥤ D` via an essentially surjective `F_U : U₀ ⥤ U`. If every object `Y : D` fits
into a distinguished triangle `iLowerStar.obj z ⟶ Y ⟶ jLowerStar.obj u ⟶ (iLowerStar.obj z)⟦1⟧`,
then `F` is an equivalence. -/
theorem isEquivalence_of_distinguished_factorization
    {Z₀ Z U₀ U : Type*} [Category* Z₀] [Category* Z] [Category* U₀] [Category* U]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    (iLowerStar₀ : Z₀ ⥤ C) (iLowerStar : Z ⥤ D) (F_Z : Z₀ ⥤ Z) [F_Z.EssSurj]
    (eZ : iLowerStar₀ ⋙ F ≅ F_Z ⋙ iLowerStar)
    (jLowerStar₀ : U₀ ⥤ C) (jLowerStar : U ⥤ D) (F_U : U₀ ⥤ U) [F_U.EssSurj]
    (eU : jLowerStar₀ ⋙ F ≅ F_U ⋙ jLowerStar)
    (hcover : ∀ Y : D, ∃ (z : Z) (u : U)
      (f : iLowerStar.obj z ⟶ Y) (g : Y ⟶ jLowerStar.obj u)
      (h : jLowerStar.obj u ⟶ (iLowerStar.obj z)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D) :
    F.IsEquivalence :=
  F.isEquivalence_of_fullyFaithful_triangulated_of_localization fun Y ↦ by
    obtain ⟨z, u, f, g, h, hT⟩ := hcover Y
    exact ⟨Triangle.mk f g h, hT, rfl,
      essImage_of_comp_iso eZ z, essImage_of_comp_iso eU u⟩

end EssentialImagePretriangulated

end Functor

/-! ### Recollement generation, equivalence transfer, and conservativity -/

namespace Triangulated.Recollement

section SingleRecollement

variable {D_Z : Type*} [Category* D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  {D_X : Type*} [Category* D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasShift D_X ℤ] [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  {D_U : Type*} [Category* D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U)

/-- In any recollement `R`, closed pullback `R.iStar` is essentially surjective because
`R.iLowerStar ⋙ R.iStar ≅ 𝟭 D_Z`. -/
instance instEssSurjIStar : R.iStar.EssSurj where
  mem_essImage A := ⟨R.iLowerStar.obj A, ⟨asIso (R.adjIStarILowerStar.counit.app A)⟩⟩

/-- In any recollement `R`, closed exceptional pullback `R.iShriek` is essentially surjective
because `R.iLowerStar ⋙ R.iShriek ≅ 𝟭 D_Z`. -/
instance instEssSurjIShriek : R.iShriek.EssSurj where
  mem_essImage A := ⟨R.iLowerStar.obj A, ⟨(asIso (R.adjILowerStarIShriek.unit.app A)).symm⟩⟩

/-- In any recollement `R`, open restriction `R.jStar` is essentially surjective because
`R.jShriek ⋙ R.jStar ≅ 𝟭 D_U`. -/
instance instEssSurjJStar : R.jStar.EssSurj where
  mem_essImage B := ⟨R.jShriek.obj B, ⟨(asIso (R.adjJShriekJStar.unit.app B)).symm⟩⟩

/-- In any recollement `R`, every object of `D_X` is an extension of an object in
`R.jLowerStar.essImage` by an object in `R.iLowerStar.essImage`. -/
@[simp]
theorem extensionProduct_essImage_iLowerStar_jLowerStar :
    ObjectProperty.extensionProduct R.iLowerStar.essImage R.jLowerStar.essImage = ⊤ := by
  ext K
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact ⟨R.iLowerStar.obj (R.iShriek.obj K), R.jLowerStar.obj (R.jStar.obj K),
    R.adjILowerStarIShriek.counit.app K, R.adjJStarJLowerStar.unit.app K, R.δ₂ K,
    R.distTriang₂ K, R.iLowerStar.obj_mem_essImage _, R.jLowerStar.obj_mem_essImage _⟩

/-- In any recollement `R`, every object of `D_X` is an extension of an object in
`R.iLowerStar.essImage` by an object in `R.jShriek.essImage`. -/
@[simp]
theorem extensionProduct_essImage_jShriek_iLowerStar :
    ObjectProperty.extensionProduct R.jShriek.essImage R.iLowerStar.essImage = ⊤ := by
  ext K
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact ⟨R.jShriek.obj (R.jStar.obj K), R.iLowerStar.obj (R.iStar.obj K),
    R.adjJShriekJStar.counit.app K, R.adjIStarILowerStar.unit.app K, R.δ₁ K,
    R.distTriang₁ K, R.jShriek.obj_mem_essImage _, R.iLowerStar.obj_mem_essImage _⟩

/-- Any isomorphism-closed, extension-closed object property on `D_X` containing all images of
`R.iLowerStar` and `R.jLowerStar` equals `⊤`. -/
theorem eq_top_of_iLowerStar_of_jLowerStar (P : ObjectProperty D_X)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (hZ : ∀ A : D_Z, P (R.iLowerStar.obj A))
    (hU : ∀ B : D_U, P (R.jLowerStar.obj B)) :
    P = ⊤ := by
  ext K
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact P.ext_of_isTriangulatedClosed₂ _ (R.distTriang₂ K) (hZ (R.iShriek.obj K))
    (hU (R.jStar.obj K))

/-- Any isomorphism-closed, extension-closed object property on `D_X` containing all images of
`R.jShriek` and `R.iLowerStar` equals `⊤`. -/
theorem eq_top_of_jShriek_of_iLowerStar (P : ObjectProperty D_X)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (hU : ∀ B : D_U, P (R.jShriek.obj B))
    (hZ : ∀ A : D_Z, P (R.iLowerStar.obj A)) :
    P = ⊤ := by
  ext K
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact P.ext_of_isTriangulatedClosed₂ _ (R.distTriang₁ K) (hU (R.jStar.obj K))
    (hZ (R.iStar.obj K))

end SingleRecollement

section Transfer

variable {D_Z₁ : Type*} [Category* D_Z₁] [Preadditive D_Z₁] [HasZeroObject D_Z₁]
  [HasShift D_Z₁ ℤ] [∀ n : ℤ, (shiftFunctor D_Z₁ n).Additive] [Pretriangulated D_Z₁]
  {D_X₁ : Type*} [Category* D_X₁] [Preadditive D_X₁] [HasZeroObject D_X₁]
  [HasShift D_X₁ ℤ] [∀ n : ℤ, (shiftFunctor D_X₁ n).Additive] [Pretriangulated D_X₁]
  {D_U₁ : Type*} [Category* D_U₁] [Preadditive D_U₁] [HasZeroObject D_U₁]
  [HasShift D_U₁ ℤ] [∀ n : ℤ, (shiftFunctor D_U₁ n).Additive] [Pretriangulated D_U₁]
  {D_Z₂ : Type*} [Category* D_Z₂] [Preadditive D_Z₂] [HasZeroObject D_Z₂]
  [HasShift D_Z₂ ℤ] [∀ n : ℤ, (shiftFunctor D_Z₂ n).Additive] [Pretriangulated D_Z₂]
  {D_X₂ : Type*} [Category* D_X₂] [Preadditive D_X₂] [HasZeroObject D_X₂]
  [HasShift D_X₂ ℤ] [∀ n : ℤ, (shiftFunctor D_X₂ n).Additive] [Pretriangulated D_X₂]
  {D_U₂ : Type*} [Category* D_U₂] [Preadditive D_U₂] [HasZeroObject D_U₂]
  [HasShift D_U₂ ℤ] [∀ n : ℤ, (shiftFunctor D_U₂ n).Additive] [Pretriangulated D_U₂]
  (R₁ : Recollement D_Z₁ D_X₁ D_U₁) (R₂ : Recollement D_Z₂ D_X₂ D_U₂)

/-- **Recollement equivalence transfer (`i_*` and `j_*`)**: if `F : D_X₁ ⥤ D_X₂` is fully faithful
and triangulated, intertwines `i_*` with an essentially surjective `F_Z : D_Z₁ ⥤ D_Z₂`, and
intertwines `j_*` with an essentially surjective `F_U : D_U₁ ⥤ D_U₂`, then `F` is an
equivalence. -/
theorem isEquivalence_of_fullyFaithful
    (F : D_X₁ ⥤ D_X₂) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    (F_Z : D_Z₁ ⥤ D_Z₂) [F_Z.EssSurj] (eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar)
    (F_U : D_U₁ ⥤ D_U₂) [F_U.EssSurj] (eU : R₁.jLowerStar ⋙ F ≅ F_U ⋙ R₂.jLowerStar) :
    F.IsEquivalence :=
  F.isEquivalence_of_distinguished_factorization
    R₁.iLowerStar R₂.iLowerStar F_Z eZ R₁.jLowerStar R₂.jLowerStar F_U eU fun K ↦
      ⟨R₂.iShriek.obj K, R₂.jStar.obj K,
        R₂.adjILowerStarIShriek.counit.app K, R₂.adjJStarJLowerStar.unit.app K, R₂.δ₂ K,
        R₂.distTriang₂ K⟩

/-- **Symmetric recollement equivalence transfer (`j_!` and `i_*`)**: if `F : D_X₁ ⥤ D_X₂` is fully
faithful and triangulated, intertwines `j_!` with an essentially surjective `F_U : D_U₁ ⥤ D_U₂`,
and intertwines `i_*` with an essentially surjective `F_Z : D_Z₁ ⥤ D_Z₂`, then `F` is an
equivalence. -/
theorem isEquivalence_of_fullyFaithful_jShriek
    (F : D_X₁ ⥤ D_X₂) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    (F_U : D_U₁ ⥤ D_U₂) [F_U.EssSurj] (eU : R₁.jShriek ⋙ F ≅ F_U ⋙ R₂.jShriek)
    (F_Z : D_Z₁ ⥤ D_Z₂) [F_Z.EssSurj] (eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar) :
    F.IsEquivalence :=
  F.isEquivalence_of_distinguished_factorization
    R₁.jShriek R₂.jShriek F_U eU R₁.iLowerStar R₂.iLowerStar F_Z eZ fun K ↦
      ⟨R₂.jStar.obj K, R₂.iStar.obj K,
        R₂.adjJShriekJStar.counit.app K, R₂.adjIStarILowerStar.unit.app K, R₂.δ₁ K,
        R₂.distTriang₁ K⟩

/-- If `F : D_X₁ ⥤ D_X₂` is full and intertwines `i_*` with `F_Z : D_Z₁ ⥤ D_Z₂`, then `F_Z` is
full. -/
theorem full_closed_of_iLowerStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.Full] (F_Z : D_Z₁ ⥤ D_Z₂)
    (eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar) :
    F_Z.Full :=
  Functor.full_of_intertwining eZ

/-- If `F : D_X₁ ⥤ D_X₂` is faithful and intertwines `i_*` with `F_Z : D_Z₁ ⥤ D_Z₂`, then `F_Z` is
faithful. -/
theorem faithful_closed_of_iLowerStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.Faithful] (F_Z : D_Z₁ ⥤ D_Z₂)
    (eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar) :
    F_Z.Faithful :=
  Functor.faithful_of_intertwining eZ

/-- If `F : D_X₁ ⥤ D_X₂` is fully faithful and intertwines `i_*` with an essentially surjective
`F_Z : D_Z₁ ⥤ D_Z₂`, then `F_Z` is an equivalence. -/
theorem isEquivalence_closed_of_iLowerStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.Full] [F.Faithful] (F_Z : D_Z₁ ⥤ D_Z₂) [F_Z.EssSurj]
    (eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar) :
    F_Z.IsEquivalence :=
  Functor.isEquivalence_of_intertwining eZ

/-- If `F : D_X₁ ⥤ D_X₂` is full and intertwines `j_*` with `F_U : D_U₁ ⥤ D_U₂`, then `F_U` is
full. -/
theorem full_open_of_jLowerStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.Full] (F_U : D_U₁ ⥤ D_U₂)
    (eU : R₁.jLowerStar ⋙ F ≅ F_U ⋙ R₂.jLowerStar) :
    F_U.Full :=
  Functor.full_of_intertwining eU

/-- If `F : D_X₁ ⥤ D_X₂` is faithful and intertwines `j_*` with `F_U : D_U₁ ⥤ D_U₂`, then `F_U` is
faithful. -/
theorem faithful_open_of_jLowerStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.Faithful] (F_U : D_U₁ ⥤ D_U₂)
    (eU : R₁.jLowerStar ⋙ F ≅ F_U ⋙ R₂.jLowerStar) :
    F_U.Faithful :=
  Functor.faithful_of_intertwining eU

/-- If `F : D_X₁ ⥤ D_X₂` is fully faithful and intertwines `j_*` with an essentially surjective
`F_U : D_U₁ ⥤ D_U₂`, then `F_U` is an equivalence. -/
theorem isEquivalence_open_of_jLowerStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.Full] [F.Faithful] (F_U : D_U₁ ⥤ D_U₂) [F_U.EssSurj]
    (eU : R₁.jLowerStar ⋙ F ≅ F_U ⋙ R₂.jLowerStar) :
    F_U.IsEquivalence :=
  Functor.isEquivalence_of_intertwining eU

/-- If `F : D_X₁ ⥤ D_X₂` is full and intertwines `j_!` with `F_U : D_U₁ ⥤ D_U₂`, then `F_U` is
full. -/
theorem full_open_of_jShriek_iso
    (F : D_X₁ ⥤ D_X₂) [F.Full] (F_U : D_U₁ ⥤ D_U₂)
    (eU : R₁.jShriek ⋙ F ≅ F_U ⋙ R₂.jShriek) :
    F_U.Full :=
  Functor.full_of_intertwining eU

/-- If `F : D_X₁ ⥤ D_X₂` is faithful and intertwines `j_!` with `F_U : D_U₁ ⥤ D_U₂`, then `F_U` is
faithful. -/
theorem faithful_open_of_jShriek_iso
    (F : D_X₁ ⥤ D_X₂) [F.Faithful] (F_U : D_U₁ ⥤ D_U₂)
    (eU : R₁.jShriek ⋙ F ≅ F_U ⋙ R₂.jShriek) :
    F_U.Faithful :=
  Functor.faithful_of_intertwining eU

/-- If `F : D_X₁ ⥤ D_X₂` is fully faithful and intertwines `j_!` with an essentially surjective
`F_U : D_U₁ ⥤ D_U₂`, then `F_U` is an equivalence. -/
theorem isEquivalence_open_of_jShriek_iso
    (F : D_X₁ ⥤ D_X₂) [F.Full] [F.Faithful] (F_U : D_U₁ ⥤ D_U₂) [F_U.EssSurj]
    (eU : R₁.jShriek ⋙ F ≅ F_U ⋙ R₂.jShriek) :
    F_U.IsEquivalence :=
  Functor.isEquivalence_of_intertwining eU

/-- Essential-surjectivity descent along `i^*`: if `F : D_X₁ ⥤ D_X₂` is essentially surjective and
`F ⋙ R₂.iStar ≅ R₁.iStar ⋙ F_Z`, then `F_Z` is essentially surjective. -/
theorem essSurj_closed_of_iStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.EssSurj] (F_Z : D_Z₁ ⥤ D_Z₂)
    (eI : F ⋙ R₂.iStar ≅ R₁.iStar ⋙ F_Z) :
    F_Z.EssSurj where
  mem_essImage A := by
    let X : D_X₁ := F.objPreimage (R₂.iLowerStar.obj A)
    have hIso : F_Z.obj (R₁.iStar.obj X) ≅ A :=
      (eI.symm.app X) ≪≫ R₂.iStar.mapIso (F.objObjPreimageIso (R₂.iLowerStar.obj A)) ≪≫
        asIso (R₂.adjIStarILowerStar.counit.app A)
    exact ⟨R₁.iStar.obj X, ⟨hIso⟩⟩

/-- Essential-surjectivity descent along `i^!`: if `F : D_X₁ ⥤ D_X₂` is essentially surjective and
`F ⋙ R₂.iShriek ≅ R₁.iShriek ⋙ F_Z`, then `F_Z` is essentially surjective. -/
theorem essSurj_closed_of_iShriek_iso
    (F : D_X₁ ⥤ D_X₂) [F.EssSurj] (F_Z : D_Z₁ ⥤ D_Z₂)
    (eI : F ⋙ R₂.iShriek ≅ R₁.iShriek ⋙ F_Z) :
    F_Z.EssSurj where
  mem_essImage A := by
    let X : D_X₁ := F.objPreimage (R₂.iLowerStar.obj A)
    have hIso : F_Z.obj (R₁.iShriek.obj X) ≅ A :=
      (eI.symm.app X) ≪≫ R₂.iShriek.mapIso (F.objObjPreimageIso (R₂.iLowerStar.obj A)) ≪≫
        (asIso (R₂.adjILowerStarIShriek.unit.app A)).symm
    exact ⟨R₁.iShriek.obj X, ⟨hIso⟩⟩

/-- Essential-surjectivity descent along `j^*`: if `F : D_X₁ ⥤ D_X₂` is essentially surjective and
`F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U`, then `F_U` is essentially surjective. -/
theorem essSurj_open_of_jStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.EssSurj] (F_U : D_U₁ ⥤ D_U₂)
    (eJ : F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U) :
    F_U.EssSurj where
  mem_essImage B := by
    let X : D_X₁ := F.objPreimage (R₂.jShriek.obj B)
    have hIso : F_U.obj (R₁.jStar.obj X) ≅ B :=
      (eJ.symm.app X) ≪≫ R₂.jStar.mapIso (F.objObjPreimageIso (R₂.jShriek.obj B)) ≪≫
        (asIso (R₂.adjJShriekJStar.unit.app B)).symm
    exact ⟨R₁.jStar.obj X, ⟨hIso⟩⟩

/-- Essential-surjectivity descent to the closed subcategory from `(i_*, j^*)`: if `F` is
essentially surjective, intertwines `i_*` with `F_Z` and `j^*` with `F_U`, and `F_U` reflects zero
objects, then `F_Z` is essentially surjective. -/
theorem essSurj_closed_of_iLowerStar_jStar_iso
    (F : D_X₁ ⥤ D_X₂) [F.EssSurj] (F_Z : D_Z₁ ⥤ D_Z₂) (F_U : D_U₁ ⥤ D_U₂)
    (eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar)
    (eJ : F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U)
    (hZero : ∀ B : D_U₁, IsZero (F_U.obj B) → IsZero B) :
    F_Z.EssSurj where
  mem_essImage A := by
    let X : D_X₁ := F.objPreimage (R₂.iLowerStar.obj A)
    let eX : F.obj X ≅ R₂.iLowerStar.obj A := F.objObjPreimageIso (R₂.iLowerStar.obj A)
    have hjFU : IsZero (F_U.obj (R₁.jStar.obj X)) :=
      (R₂.isZero_jStar_iLowerStar A).of_iso (eJ.symm.app X ≪≫ R₂.jStar.mapIso eX)
    obtain ⟨A₁, ⟨eA₁⟩⟩ := (R₁.isZero_jStar_iff_essImage_iLowerStar X).mp (hZero _ hjFU)
    have hPush : R₂.iLowerStar.obj (F_Z.obj A₁) ≅ R₂.iLowerStar.obj A :=
      (eZ.symm.app A₁) ≪≫ F.mapIso eA₁ ≪≫ eX
    exact ⟨A₁, ⟨R₂.iLowerStar.preimageIso hPush⟩⟩

/-- Kernel decomposition via `(j^*, i^*)`: if `F` intertwines `i^*` with `F_Z` and `j^*` with
`F_U`, then `K` lies in `F.kernel` if and only if `R₁.jStar.obj K ∈ F_U.kernel` and
`R₁.iStar.obj K ∈ F_Z.kernel`. -/
theorem mem_kernel_iff_jStar_and_iStar
    (F : D_X₁ ⥤ D_X₂) (F_Z : D_Z₁ ⥤ D_Z₂) (F_U : D_U₁ ⥤ D_U₂)
    (eI : F ⋙ R₂.iStar ≅ R₁.iStar ⋙ F_Z)
    (eJ : F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U) (K : D_X₁) :
    F.kernel K ↔ F_U.kernel (R₁.jStar.obj K) ∧ F_Z.kernel (R₁.iStar.obj K) := by
  rw [Functor.mem_kernel_iff, R₂.isZero_iff_jStar_and_iStar (F.obj K),
    Functor.mem_kernel_iff, Functor.mem_kernel_iff]
  exact and_congr
    ⟨fun h ↦ h.of_iso (eJ.symm.app K), fun h ↦ h.of_iso (eJ.app K)⟩
    ⟨fun h ↦ h.of_iso (eI.symm.app K), fun h ↦ h.of_iso (eI.app K)⟩

/-- Kernel decomposition via `(j^*, i^!)`: if `F` intertwines `i^!` with `F_Z` and `j^*` with
`F_U`, then `K` lies in `F.kernel` if and only if `R₁.jStar.obj K ∈ F_U.kernel` and
`R₁.iShriek.obj K ∈ F_Z.kernel`. -/
theorem mem_kernel_iff_jStar_and_iShriek
    (F : D_X₁ ⥤ D_X₂) (F_Z : D_Z₁ ⥤ D_Z₂) (F_U : D_U₁ ⥤ D_U₂)
    (eI : F ⋙ R₂.iShriek ≅ R₁.iShriek ⋙ F_Z)
    (eJ : F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U) (K : D_X₁) :
    F.kernel K ↔ F_U.kernel (R₁.jStar.obj K) ∧ F_Z.kernel (R₁.iShriek.obj K) := by
  rw [Functor.mem_kernel_iff, R₂.isZero_iff_jStar_and_iShriek (F.obj K),
    Functor.mem_kernel_iff, Functor.mem_kernel_iff]
  exact and_congr
    ⟨fun h ↦ h.of_iso (eJ.symm.app K), fun h ↦ h.of_iso (eJ.app K)⟩
    ⟨fun h ↦ h.of_iso (eI.symm.app K), fun h ↦ h.of_iso (eI.app K)⟩

private lemma isZero_of_reflectsIsomorphisms_of_kernel
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroObject C]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.ReflectsIsomorphisms]
    {X : C} (hX : F.kernel X) :
    IsZero X := by
  have hMapIso : IsIso (F.map (0 : X ⟶ 0)) :=
    ⟨⟨0, hX.eq_of_src _ _, (F.map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩
  have hZeroIso : IsIso (0 : X ⟶ 0) := isIso_of_reflects_iso (0 : X ⟶ 0) F
  exact (isZero_zero C).of_iso (asIso (0 : X ⟶ 0))

/-- **Conservativity transfer via `(i^*, j^*)`**: if `F : D_X₁ ⥤ D_X₂` is shift-commuting
triangulated and intertwines `i^*` with `F_Z : D_Z₁ ⥤ D_Z₂` and `j^*` with `F_U : D_U₁ ⥤ D_U₂`,
where `F_Z` and `F_U` preserve zero morphisms and reflect isomorphisms, then `F` reflects
isomorphisms. -/
theorem reflectsIsomorphisms_of_iStar_jStar
    (F : D_X₁ ⥤ D_X₂) [F.CommShift ℤ] [F.IsTriangulated]
    (F_Z : D_Z₁ ⥤ D_Z₂) [Functor.PreservesZeroMorphisms F_Z] [Functor.ReflectsIsomorphisms F_Z]
    (F_U : D_U₁ ⥤ D_U₂) [Functor.PreservesZeroMorphisms F_U] [Functor.ReflectsIsomorphisms F_U]
    (eI : F ⋙ R₂.iStar ≅ R₁.iStar ⋙ F_Z)
    (eJ : F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U) :
    F.ReflectsIsomorphisms := by
  rw [F.reflectsIsomorphisms_iff_forall_isZero_of_kernel]
  intro K hK
  obtain ⟨hU, hZ⟩ := (R₁.mem_kernel_iff_jStar_and_iStar R₂ F F_Z F_U eI eJ K).mp hK
  exact (R₁.isZero_iff_jStar_and_iStar K).mpr
    ⟨isZero_of_reflectsIsomorphisms_of_kernel F_U hU,
      isZero_of_reflectsIsomorphisms_of_kernel F_Z hZ⟩

/-- **Conservativity transfer via `(i^!, j^*)`**: if `F : D_X₁ ⥤ D_X₂` is shift-commuting
triangulated and intertwines `i^!` with `F_Z : D_Z₁ ⥤ D_Z₂` and `j^*` with `F_U : D_U₁ ⥤ D_U₂`,
where `F_Z` and `F_U` preserve zero morphisms and reflect isomorphisms, then `F` reflects
isomorphisms. -/
theorem reflectsIsomorphisms_of_iShriek_jStar
    (F : D_X₁ ⥤ D_X₂) [F.CommShift ℤ] [F.IsTriangulated]
    (F_Z : D_Z₁ ⥤ D_Z₂) [Functor.PreservesZeroMorphisms F_Z] [Functor.ReflectsIsomorphisms F_Z]
    (F_U : D_U₁ ⥤ D_U₂) [Functor.PreservesZeroMorphisms F_U] [Functor.ReflectsIsomorphisms F_U]
    (eI : F ⋙ R₂.iShriek ≅ R₁.iShriek ⋙ F_Z)
    (eJ : F ⋙ R₂.jStar ≅ R₁.jStar ⋙ F_U) :
    F.ReflectsIsomorphisms := by
  rw [F.reflectsIsomorphisms_iff_forall_isZero_of_kernel]
  intro K hK
  obtain ⟨hU, hZ⟩ := (R₁.mem_kernel_iff_jStar_and_iShriek R₂ F F_Z F_U eI eJ K).mp hK
  exact (R₁.isZero_iff_jStar_and_iShriek K).mpr
    ⟨isZero_of_reflectsIsomorphisms_of_kernel F_U hU,
      isZero_of_reflectsIsomorphisms_of_kernel F_Z hZ⟩

end Transfer

/-! ### Nontrivial derived-category witnesses over `ℚ` -/

section DerivedRatWitnesses

private lemma singleFunctor_rat_not_isZero :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only
  intro h
  have h1 : 𝟙 (ModuleCat.of ℚ ℚ) = 0 :=
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_injective
      ((Functor.map_id _ _).trans
        ((h.eq_of_src _ _).trans (Functor.map_zero _ _ _).symm))
  exact one_ne_zero (ConcreteCategory.congr_hom h1 (1 : ℚ))

private lemma shiftFunctor_isTriangulated
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (n : ℤ) :
    let _ := TauCeti.shiftFunctorCommShift C n
    (shiftFunctor C n).IsTriangulated := by
  let _ := TauCeti.shiftFunctorCommShift C n
  exact ⟨fun T hT ↦
    isomorphic_distinguished _ (Triangle.shift_distinguished T hT n) _
      (TauCeti.shiftFunctorMapTriangleIso C n T)⟩

private lemma prod_full {C₁ C₂ D₁ D₂ : Type*}
    [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    (F : C₁ ⥤ D₁) (G : C₂ ⥤ D₂) [F.Full] [G.Full] :
    (F.prod G).Full where
  map_surjective f := ⟨(F.preimage f.1, G.preimage f.2), Prod.hom_ext (F.map_preimage _)
    (G.map_preimage _)⟩

private lemma prod_faithful {C₁ C₂ D₁ D₂ : Type*}
    [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    (F : C₁ ⥤ D₁) (G : C₂ ⥤ D₂) [F.Faithful] [G.Faithful] :
    (F.prod G).Faithful where
  map_injective h :=
    Prod.hom_ext (F.map_injective (congrArg _root_.Prod.fst h))
      (G.map_injective (congrArg _root_.Prod.snd h))

private lemma sectLZero_full {C D : Type*} [Category* C] [Category* D] [HasZeroObject D] :
    (CategoryTheory.Prod.sectL C (0 : D)).Full where
  map_surjective f := ⟨f.1, Prod.hom_ext rfl ((isZero_zero D).eq_of_tgt _ _)⟩

private lemma sectLZero_faithful {C D : Type*} [Category* C] [Category* D] [HasZeroObject D] :
    (CategoryTheory.Prod.sectL C (0 : D)).Faithful where
  map_injective h := congrArg _root_.Prod.fst h

/-- **Positive recollement equivalence witness on `D(Mod_ℚ) × D(Mod_ℚ)`**: for any integers
`m, n : ℤ`, the componentwise shift functor `F = (shiftFunctor D m).prod (shiftFunctor D n)` on
`Recollement.prod D D` (`D = DerivedCategory (ModuleCat.{0} ℚ)`) is fully faithful and
triangulated, intertwines `i_*` and `j_*` with the essentially surjective shift functors
`shiftFunctor D m` and `shiftFunctor D n`, and is therefore an equivalence by
`Recollement.isEquivalence_of_fullyFaithful`. -/
theorem isEquivalence_prod_shift_derivedRat (m n : ℤ) :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ((shiftFunctor D m).prod (shiftFunctor D n)).IsEquivalence := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let R := Recollement.prod D D
  let _ : (shiftFunctor D m).CommShift ℤ := TauCeti.shiftFunctorCommShift D m
  let _ : (shiftFunctor D n).CommShift ℤ := TauCeti.shiftFunctorCommShift D n
  have _ : (shiftFunctor D m).IsTriangulated := shiftFunctor_isTriangulated m
  have _ : (shiftFunctor D n).IsTriangulated := shiftFunctor_isTriangulated n
  let F : D × D ⥤ D × D := (shiftFunctor D m).prod (shiftFunctor D n)
  have _ : F.Full := prod_full (shiftFunctor D m) (shiftFunctor D n)
  have _ : F.Faithful := prod_faithful (shiftFunctor D m) (shiftFunctor D n)
  let eZ : R.iLowerStar ⋙ F ≅ shiftFunctor D m ⋙ R.iLowerStar :=
    NatIso.ofComponents
      (fun A ↦ Iso.prod (Iso.refl _) ((shiftFunctor D n).mapZeroObject))
      (fun _ ↦ Prod.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((isZero_zero D).eq_of_tgt _ _))
  let eU : R.jLowerStar ⋙ F ≅ shiftFunctor D n ⋙ R.jLowerStar :=
    NatIso.ofComponents
      (fun B ↦ Iso.prod ((shiftFunctor D m).mapZeroObject) (Iso.refl _))
      (fun _ ↦ Prod.hom_ext
        ((isZero_zero D).eq_of_tgt _ _)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact R.isEquivalence_of_fullyFaithful R F (shiftFunctor D m) eZ (shiftFunctor D n) eU

/-- On `D = DerivedCategory (ModuleCat.{0} ℚ)`, the zero-padded inclusion
`Prod.sectL D (0 : D) : D ⥤ D × D` is not essentially surjective, since `(0, ℚ[0])` has nonzero
second coordinate. -/
theorem not_essSurj_sectL_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ¬ (CategoryTheory.Prod.sectL D (0 : D)).EssSurj := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  dsimp only
  intro hSurj
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨B, ⟨e⟩⟩ := hSurj.mem_essImage (0, Q0)
  have hQ0 : IsZero Q0 :=
    (isZero_zero D).of_iso ((CategoryTheory.Prod.snd D D).mapIso e).symm
  exact singleFunctor_rat_not_isZero hQ0

/-- On `D = DerivedCategory (ModuleCat.{0} ℚ)`, the fully faithful triangulated functor
`F = (𝟭 D).prod (Prod.sectL D 0) : D × D ⥤ D × (D × D)` is not an equivalence. -/
theorem not_isEquivalence_prod_sectL_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ¬ ((𝟭 D).prod (CategoryTheory.Prod.sectL D (0 : D))).IsEquivalence := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  dsimp only
  intro hEq
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨X, ⟨e⟩⟩ := hEq.essSurj.mem_essImage (0, (0, Q0))
  have hQ0 : IsZero Q0 :=
    (isZero_zero D).of_iso
      ((CategoryTheory.Prod.snd D (D × D) ⋙ CategoryTheory.Prod.snd D D).mapIso e).symm
  exact singleFunctor_rat_not_isZero hQ0

/-- **Sharpness counterexample for recollement equivalence transfer**: on
`D = DerivedCategory (ModuleCat.{0} ℚ)`, the product recollements `R₁ = Recollement.prod D D` and
`R₂ = Recollement.prod D (D × D)` admit a fully faithful shift-commuting triangulated functor
`F = (𝟭 D).prod (Prod.sectL D 0) : D × D ⥤ D × (D × D)` intertwining `i_*` with the essentially
surjective `F_Z = 𝟭 D` and intertwining `j_*` and `j_!` with `F_U = Prod.sectL D 0`, yet `F_U` is
not essentially surjective and `F` is not an equivalence. -/
theorem exists_recollement_not_isEquivalence_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R₁ := Recollement.prod D D
    let R₂ := Recollement.prod D (D × D)
    let F : D × D ⥤ D × (D × D) := (𝟭 D).prod (CategoryTheory.Prod.sectL D (0 : D))
    let F_Z : D ⥤ D := 𝟭 D
    let F_U : D ⥤ D × D := CategoryTheory.Prod.sectL D (0 : D)
    F.Full ∧ F.Faithful ∧ F.IsTriangulated ∧
      Nonempty (R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar) ∧
      Nonempty (R₁.jLowerStar ⋙ F ≅ F_U ⋙ R₂.jLowerStar) ∧
      Nonempty (R₁.jShriek ⋙ F ≅ F_U ⋙ R₂.jShriek) ∧
      F_Z.EssSurj ∧ ¬ F_U.EssSurj ∧ ¬ F.IsEquivalence := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let R₁ := Recollement.prod D D
  let R₂ := Recollement.prod D (D × D)
  let F : D × D ⥤ D × (D × D) := (𝟭 D).prod (CategoryTheory.Prod.sectL D (0 : D))
  let F_Z : D ⥤ D := 𝟭 D
  let F_U : D ⥤ D × D := CategoryTheory.Prod.sectL D (0 : D)
  have _ : F_U.Full := sectLZero_full
  have _ : F_U.Faithful := sectLZero_faithful
  have hFull : F.Full := prod_full (𝟭 D) F_U
  have hFaith : F.Faithful := prod_faithful (𝟭 D) F_U
  have hTri : F.IsTriangulated := inferInstance
  have hZeroProd : IsZero ((0 : D), (0 : D)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Prod.hom_ext ((isZero_zero D).eq_of_src _ _) ((isZero_zero D).eq_of_src _ _)
  let eZ : R₁.iLowerStar ⋙ F ≅ F_Z ⋙ R₂.iLowerStar :=
    NatIso.ofComponents
      (fun A ↦ Iso.prod (Iso.refl A) (hZeroProd.iso (isZero_zero (D × D))))
      (fun _ ↦ Prod.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((isZero_zero (D × D)).eq_of_tgt _ _))
  let eU : R₁.jLowerStar ⋙ F ≅ F_U ⋙ R₂.jLowerStar :=
    NatIso.ofComponents
      (fun B ↦ Iso.refl (0, (B, 0)))
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨hFull, hFaith, hTri, ⟨eZ⟩, ⟨eU⟩, ⟨eU⟩, inferInstance,
    not_essSurj_sectL_derivedRat, not_isEquivalence_prod_sectL_derivedRat⟩

end DerivedRatWitnesses

end Triangulated.Recollement

end CategoryTheory
