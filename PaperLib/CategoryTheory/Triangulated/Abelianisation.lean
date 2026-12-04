/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Equivalence
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Triangulated.WeakKernels
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Exactness
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Cohomological Functors, Verdier Quotients, and the Abelianisation of a Triangulated Category

Following Verdier (`[Ve1996, II.1.2, II.2, & II.3]`) and Freyd (`[Fr1966, §3]`), a covariant
functor `F : T ⥤ A` from a pretriangulated category `T` into an abelian category `A` that sends
every distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` to an exact sequence `F X ⟶ F Y ⟶ F Z` is called a
*cohomological functor* ($\mathcal{H}\mathit{om}_{\mathrm{coh}}(\mathcal{T}, \mathcal{A})$),
represented in Mathlib by the mixin `CategoryTheory.Functor.IsHomological F`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

This module develops three foundational components of the abelianisation theory for pretriangulated
and triangulated categories:

1. **Bundled cohomological functors (`CategoryTheory.HomologicalFunctor T A`)**:
   the isomorphism-closed object property `CategoryTheory.homologicalFunctor T A` on `T ⥤ A`, its
   full subcategory `CategoryTheory.HomologicalFunctor T A`, precomposition
   `CategoryTheory.HomologicalFunctor.precomp L A` along triangulated functors `L : T ⥤ T'`, and
   closure of `Functor.IsHomological` under postcomposition with exact functors between abelian
   categories (`CategoryTheory.Triangulated.instIsHomologicalCompExact`).
2. **Verdier's universal property of triangulated quotients (`[Ve1996, II, Théorème 2.2.6]`)**:
   a cohomological functor `G : T ⥤ A` inverts the Verdier localizer `S.trW` of a shift-stable
   object property `S` if and only if `G` annihilates `S` (`S ≤ G.kernel`,
   `CategoryTheory.ObjectProperty.trW_isInvertedBy_iff_le_kernel`). Consequently, for any Verdier
   localization `L : T ⥤ QCat` of a triangulated category `T` with respect to a triangulated
   subcategory `S`, precomposition `HomologicalFunctor.precomp L A` is fully faithful
   (`CategoryTheory.HomologicalFunctor.fullyFaithfulPrecompOfIsLocalization`) with essential image
   consisting precisely of the cohomological functors annihilating `S`
   (`CategoryTheory.HomologicalFunctor.essImage_precomp_of_isLocalization`).
3. **Verdier–Freyd abelianisation (`CategoryTheory.Triangulated.Abelianisation T`)**:
   realized as Auslander–Freyd's category of finitely presented contravariant additive functors
   `Triangulated.Abelianisation T := (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory`, which
   is automatically abelian because every pretriangulated category has a zero object, binary
   biproducts, and weak kernels. We prove that the fully faithful additive Yoneda embedding
   `Triangulated.toAbelianisation T : T ⥤ Triangulated.Abelianisation T` is cohomological, establish
   local `w`-smallness invariance (`CategoryTheory.Triangulated.locallySmall_abelianisation_iff`)
   for every universe `w`, and construct Verdier's universal equivalence
   `Triangulated.abelianisationEquivalence T A : (Triangulated.Abelianisation T ⥤ₑ A) ≌
   HomologicalFunctor T A` across arbitrary independent universes. Finally, we exhibit concrete
   non-degenerate `[Nontrivial]` witnesses on
   `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` and its Verdier quotient by acyclic
   complexes.

## Main definitions

- `CategoryTheory.homologicalFunctor`, `CategoryTheory.HomologicalFunctor`,
  `CategoryTheory.HomologicalFunctor.of`, `CategoryTheory.HomologicalFunctor.precomp`: bundled
  cohomological functors and precomposition along triangulated functors.
- `CategoryTheory.Triangulated.Abelianisation`, `CategoryTheory.Triangulated.toAbelianisation`,
  `CategoryTheory.Triangulated.abelianisationPrecomp`,
  `CategoryTheory.Triangulated.abelianisationExtend`,
  `CategoryTheory.Triangulated.abelianisationEquivalence`: the Verdier–Freyd abelianisation, its
  Yoneda embedding, and its restriction and exact-extension functors.
- `CategoryTheory.Triangulated.homotopyDegreeZeroCohomology`: degree-zero cohomology `H⁰` on
  `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` as a bundled cohomological functor.

## Main results

- `CategoryTheory.Triangulated.instIsHomologicalZero`,
  `CategoryTheory.Triangulated.instIsHomologicalCompExact`: zero and exact-postcomposition
  closure of cohomological functors.
- `CategoryTheory.ObjectProperty.trW_isInvertedBy_iff_le_kernel`,
  `CategoryTheory.HomologicalFunctor.fullyFaithfulPrecompOfIsLocalization`,
  `CategoryTheory.HomologicalFunctor.essImage_precomp_of_isLocalization`: Verdier's characterization
  of cohomological functors factoring through a triangulated quotient.
- `CategoryTheory.Triangulated.instAbelianAbelianisation`,
  `CategoryTheory.Triangulated.instIsHomologicalToAbelianisation`,
  `CategoryTheory.Triangulated.locallySmall_abelianisation_iff`,
  `CategoryTheory.Triangulated.preservesFiniteLimits_modExtend_iff_isHomological`,
  `CategoryTheory.Triangulated.instIsEquivalenceAbelianisationPrecomp`: abelianness of
  `Abelianisation T`, cohomologicality of `toAbelianisation T`, local `w`-smallness invariance,
  weak-kernel exactness characterization, and Verdier's universal equivalence.
- `CategoryTheory.Triangulated.not_isZero_homotopyDegreeZeroCohomology_obj`,
  `CategoryTheory.Triangulated.instNontrivialHomologicalFunctorHomotopyAddCommGrp`,
  `CategoryTheory.Triangulated.instNontrivialAbelianisationHomotopyAddCommGrp`,
  `CategoryTheory.Triangulated.instNontrivialExactFunctorAbelianisationHomotopyAddCommGrp`,
  `CategoryTheory.Triangulated.essImage_homotopyDegreeZeroCohomology_subcategoryAcyclic`:
  nontriviality and Verdier-descent witnesses on
  `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)`.

## References

- Apostolos Beligiannis, *On the Freyd categories of an additive category*, Homology Homotopy
  Appl. **2** (2000), 147–185, `doi:10.4310/hha.2000.v2.n1.a11`.
- Peter J. Freyd, *Abelian categories*, Harper & Row, New York, 1964.
- Peter J. Freyd, *Representations in abelian categories*, Proc. Conf. Categorical Algebra (La
  Jolla, Calif., 1965), Springer, New York, 1966, pp. 95–120, `Zbl 0202.32402`.
- Henning Krause, *Homological Theory of Representations*, Cambridge Stud. Adv. Math. **195**,
  Cambridge University Press, 2021, `doi:10.1017/9781108979108`.
- Amnon Neeman, *Triangulated Categories*, Ann. of Math. Stud. **148**, Princeton University
  Press, 2001, `doi:10.1515/9781400837212`.
- Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239**
  (1996), Société Mathématique de France.
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory

/-! ### 1. Bundled cohomological / homological functors -/

section HomologicalFunctor

variable (T : Type u₁) [Category.{v₁} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
variable (A : Type u₂) [Category.{v₂} A] [Abelian A]

/-- The object property on `T ⥤ A` selecting homological functors (`F.IsHomological`), called
*cohomological functors* ($\mathcal{H}\mathit{om}_{\mathrm{coh}}(\mathcal{T}, \mathcal{A})$) in the
terminology of Verdier (`[Ve1996, II.1.2 & II.3]`) and Krause: covariant functors sending
distinguished triangles `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` in `T` to exact sequences `F X ⟶ F Y ⟶ F Z` in `A`. -/
@[expose] def homologicalFunctor : ObjectProperty (T ⥤ A) :=
  fun F ↦ F.IsHomological

variable {T A} in
/-- Defining equation for `CategoryTheory.homologicalFunctor`. -/
theorem homologicalFunctor_def (F : T ⥤ A) :
    homologicalFunctor T A F = F.IsHomological :=
  rfl

variable {T A} in
/-- Membership in `homologicalFunctor T A` is equivalent to `F.IsHomological`. -/
@[simp, grind =]
theorem mem_homologicalFunctor_iff (F : T ⥤ A) :
    homologicalFunctor T A F ↔ F.IsHomological :=
  Iff.rfl

namespace Triangulated

variable {T A} in
/-- The zero functor `0 : T ⥤ A` from a pretriangulated category to an abelian category is
cohomological. -/
scoped instance instIsHomologicalZero : (0 : T ⥤ A).IsHomological where
  exact Δ _ := ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero (T ⥤ A)).obj Δ.obj₂)

end Triangulated

/-- Closure of `homologicalFunctor T A` under natural isomorphisms in `T ⥤ A`. -/
instance instIsClosedUnderIsomorphismsHomologicalFunctor :
    (homologicalFunctor T A).IsClosedUnderIsomorphisms where
  of_iso {F₁ F₂} e hF₁ := by
    have : F₁.IsHomological := hF₁
    exact Functor.IsHomological.of_iso e

/-- `homologicalFunctor T A` contains the zero functor `0 : T ⥤ A`. -/
instance instContainsZeroHomologicalFunctor :
    (homologicalFunctor T A).ContainsZero where
  exists_zero := ⟨0, isZero_zero (T ⥤ A), Triangulated.instIsHomologicalZero⟩

/-- The full subcategory of `T ⥤ A` spanned by cohomological (homological) functors
($\mathcal{H}\mathit{om}_{\mathrm{coh}}(\mathcal{T}, \mathcal{A})$ in Verdier
`[Ve1996, II.1.2 & II.3]` and Krause), i.e. covariant functors `F : T ⥤ A` satisfying
`CategoryTheory.Functor.IsHomological`. -/
abbrev HomologicalFunctor :=
  (homologicalFunctor T A).FullSubcategory

variable {T A} in
/-- Bundle a functor `F : T ⥤ A` satisfying `[F.IsHomological]` as an object of
`HomologicalFunctor T A`. -/
@[expose] def HomologicalFunctor.of (F : T ⥤ A) [F.IsHomological] : HomologicalFunctor T A :=
  ⟨F, ‹F.IsHomological›⟩

variable {T A} in
/-- Defining equation for `HomologicalFunctor.of`. -/
theorem HomologicalFunctor.of_def (F : T ⥤ A) [F.IsHomological] :
    HomologicalFunctor.of F = ⟨F, ‹F.IsHomological›⟩ :=
  rfl

variable {T A} in
/-- Underlying functor of `HomologicalFunctor.of F`. -/
@[simp, grind =]
theorem HomologicalFunctor.of_obj (F : T ⥤ A) [F.IsHomological] :
    (HomologicalFunctor.of F).obj = F :=
  rfl

variable {T A} in
/-- Every bundled `F : HomologicalFunctor T A` satisfies `F.obj.IsHomological`. -/
instance instIsHomologicalHomologicalFunctorObj (F : HomologicalFunctor T A) :
    F.obj.IsHomological :=
  F.property

end HomologicalFunctor

section PrecompAndPostcomp

variable {T : Type u₁} [Category.{v₁} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
variable {T' : Type u₃} [Category.{v₃} T'] [HasZeroObject T'] [HasShift T' ℤ] [Preadditive T']
  [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']

/-- Precomposition of bundled cohomological functors along a triangulated functor `L : T ⥤ T'`. -/
@[expose] def HomologicalFunctor.precomp (L : T ⥤ T') [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    HomologicalFunctor T' A ⥤ HomologicalFunctor T A where
  obj F := HomologicalFunctor.of (L ⋙ F.obj)
  map α := ObjectProperty.homMk (Functor.whiskerLeft L α.hom)

/-- Defining equation for `HomologicalFunctor.precomp`. -/
theorem HomologicalFunctor.precomp_def (L : T ⥤ T') [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    HomologicalFunctor.precomp L A =
      { obj := fun F ↦ HomologicalFunctor.of (L ⋙ F.obj)
        map := fun α ↦ ObjectProperty.homMk (Functor.whiskerLeft L α.hom) } :=
  rfl

/-- Underlying functor of `(HomologicalFunctor.precomp L A).obj F`. -/
@[simp, grind =]
theorem HomologicalFunctor.precomp_obj_obj (L : T ⥤ T') [L.CommShift ℤ] [L.IsTriangulated]
    {A : Type u₂} [Category.{v₂} A] [Abelian A] (F : HomologicalFunctor T' A) :
    ((HomologicalFunctor.precomp L A).obj F).obj = L ⋙ F.obj :=
  rfl

/-- Underlying natural transformation of `(HomologicalFunctor.precomp L A).map α`. -/
@[simp, grind =]
theorem HomologicalFunctor.precomp_map_hom (L : T ⥤ T') [L.CommShift ℤ] [L.IsTriangulated]
    {A : Type u₂} [Category.{v₂} A] [Abelian A] {F₁ F₂ : HomologicalFunctor T' A}
    (α : F₁ ⟶ F₂) :
    ((HomologicalFunctor.precomp L A).map α).hom = Functor.whiskerLeft L α.hom :=
  rfl

/-- Additivity of `HomologicalFunctor.precomp L A`. -/
instance HomologicalFunctor.instAdditivePrecomp (L : T ⥤ T') [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp L A).Additive where
  map_add := rfl

namespace Triangulated

/-- Postcomposing a cohomological functor `F : T ⥤ A` with an exact functor `G : A ⥤ B` between
abelian categories yields a cohomological functor `F ⋙ G : T ⥤ B`. -/
scoped instance instIsHomologicalCompExact {A : Type u₂} [Category.{v₂} A] [Abelian A]
    {B : Type u₃} [Category.{v₃} B] [Abelian B]
    (F : T ⥤ A) [F.IsHomological] (G : A ⥤ B)
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).IsHomological := by
  have : G.Additive := preservesFiniteLimits_le_additiveFunctor A B G ‹_›
  refine { exact := fun Δ hΔ ↦ ?_ }
  rw [ShortComplex.map_comp]
  exact (F.map_distinguished_exact Δ hΔ).map G

end Triangulated

end PrecompAndPostcomp

/-! ### 2. Verdier's universal property of triangulated quotients -/

section VerdierQuotient

variable {T : Type u₁} [Category.{v₁} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- For a shift-stable object property `S` in a pretriangulated category `T`, a cohomological
functor `G : T ⥤ A` into an abelian category `A` inverts the Verdier localizer `S.trW` if and only
if `G` annihilates every object of `S` (`S ≤ G.kernel`). -/
theorem ObjectProperty.trW_isInvertedBy_iff_le_kernel (S : ObjectProperty T)
    [S.IsStableUnderShift ℤ] {A : Type u₂} [Category.{v₂} A] [Abelian A]
    (G : T ⥤ A) [G.IsHomological] :
    S.trW.IsInvertedBy G ↔ S ≤ G.kernel := by
  constructor
  · intro hG X hX
    have h0 : IsIso (G.map (0 : (0 : T) ⟶ X)) :=
      hG _ (ObjectProperty.trW.mk S (contractible_distinguished₁ X) hX)
    exact (G.map_isZero (isZero_zero T)).of_iso (asIso (G.map (0 : (0 : T) ⟶ X))).symm
  · intro hS X Y f ⟨Z, g, h, hT, hZ⟩
    have hGZ : IsZero (G.obj Z) := hS Z hZ
    have hGZm : IsZero (G.obj (Z⟦(-1 : ℤ)⟧)) := hS _ (S.le_shift (-1 : ℤ) Z hZ)
    have hex₁ := G.map_distinguished_exact _ hT
    have hex₂ := G.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)
    have hepi : Epi (G.map f) := hex₁.epi_f_iff.2 (hGZ.eq_of_tgt _ _)
    have hmono : Mono (G.map f) := hex₂.mono_g_iff.2 (hGZm.eq_of_src _ _)
    exact isIso_of_mono_of_epi (G.map f)

section Localization

variable {QCat : Type u₃} [Category.{v₃} QCat] [HasZeroObject QCat] [HasShift QCat ℤ]
  [Preadditive QCat] [∀ n : ℤ, (shiftFunctor QCat n).Additive] [Pretriangulated QCat]

/-- Full faithfulness of `HomologicalFunctor.precomp L A` for any triangulated localization functor
`L : T ⥤ QCat` at a morphism property `W : MorphismProperty T`. -/
@[expose] noncomputable def HomologicalFunctor.fullyFaithfulPrecompOfLocalization
    (W : MorphismProperty T) (L : T ⥤ QCat) [L.IsLocalization W]
    [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp L A).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (homologicalFunctor T A).ι)
    ((homologicalFunctor QCat A).fullyFaithfulι.comp
      (Localization.fullyFaithfulWhiskeringLeft L W A))

/-- **Verdier's Quotient Property (Full Faithfulness, `[Ve1996, II, Théorème 2.2.6]`).**
When `L : T ⥤ QCat` is a triangulated localization functor for `S.trW`, precomposition
`HomologicalFunctor.precomp L A : HomologicalFunctor QCat A ⥤ HomologicalFunctor T A` is fully
faithful for every abelian category `A`. -/
@[expose] noncomputable def HomologicalFunctor.fullyFaithfulPrecompOfIsLocalization
    (S : ObjectProperty T) (L : T ⥤ QCat) [L.IsLocalization S.trW]
    [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp L A).FullyFaithful :=
  HomologicalFunctor.fullyFaithfulPrecompOfLocalization S.trW L A

/-- Faithfulness of `HomologicalFunctor.precomp L A` for any localization `L` at `S.trW`. -/
theorem HomologicalFunctor.faithful_precomp_of_isLocalization
    (S : ObjectProperty T) (L : T ⥤ QCat) [L.IsLocalization S.trW]
    [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp L A).Faithful :=
  (HomologicalFunctor.fullyFaithfulPrecompOfIsLocalization S L A).faithful

/-- Fullness of `HomologicalFunctor.precomp L A` for any localization `L` at `S.trW`. -/
theorem HomologicalFunctor.full_precomp_of_isLocalization
    (S : ObjectProperty T) (L : T ⥤ QCat) [L.IsLocalization S.trW]
    [L.CommShift ℤ] [L.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp L A).Full :=
  (HomologicalFunctor.fullyFaithfulPrecompOfIsLocalization S L A).full

/-- `HomologicalFunctor.precomp W.Q A` is faithful on the canonical localization `W.Q`. -/
instance HomologicalFunctor.instFaithfulPrecompQ (W : MorphismProperty T)
    [HasZeroObject W.Localization] [HasShift W.Localization ℤ] [Preadditive W.Localization]
    [∀ n : ℤ, (shiftFunctor W.Localization n).Additive] [Pretriangulated W.Localization]
    [W.Q.CommShift ℤ] [W.Q.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp W.Q A).Faithful :=
  (HomologicalFunctor.fullyFaithfulPrecompOfLocalization W W.Q A).faithful

/-- `HomologicalFunctor.precomp W.Q A` is full on the canonical localization `W.Q`. -/
instance HomologicalFunctor.instFullPrecompQ (W : MorphismProperty T)
    [HasZeroObject W.Localization] [HasShift W.Localization ℤ] [Preadditive W.Localization]
    [∀ n : ℤ, (shiftFunctor W.Localization n).Additive] [Pretriangulated W.Localization]
    [W.Q.CommShift ℤ] [W.Q.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp W.Q A).Full :=
  (HomologicalFunctor.fullyFaithfulPrecompOfLocalization W W.Q A).full

/-- `HomologicalFunctor.precomp W.Q' A` is faithful on a chosen localization `W.Q'`. -/
instance HomologicalFunctor.instFaithfulPrecompQ' (W : MorphismProperty T) [W.HasLocalization]
    [HasZeroObject W.Localization'] [HasShift W.Localization' ℤ] [Preadditive W.Localization']
    [∀ n : ℤ, (shiftFunctor W.Localization' n).Additive] [Pretriangulated W.Localization']
    [W.Q'.CommShift ℤ] [W.Q'.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp W.Q' A).Faithful :=
  (HomologicalFunctor.fullyFaithfulPrecompOfLocalization W W.Q' A).faithful

/-- `HomologicalFunctor.precomp W.Q' A` is full on a chosen localization `W.Q'`. -/
instance HomologicalFunctor.instFullPrecompQ' (W : MorphismProperty T) [W.HasLocalization]
    [HasZeroObject W.Localization'] [HasShift W.Localization' ℤ] [Preadditive W.Localization']
    [∀ n : ℤ, (shiftFunctor W.Localization' n).Additive] [Pretriangulated W.Localization']
    [W.Q'.CommShift ℤ] [W.Q'.IsTriangulated]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] :
    (HomologicalFunctor.precomp W.Q' A).Full :=
  (HomologicalFunctor.fullyFaithfulPrecompOfLocalization W W.Q' A).full

/-- **Verdier's Quotient Property (Essential Image, `[Ve1996, II, Théorème 2.2.6]`).**
Let `T` be a triangulated category, `S` a triangulated subcategory, and `L : T ⥤ QCat` a
triangulated localization functor for `S.trW`. For any abelian category `A`, a cohomological
functor `G : HomologicalFunctor T A` lies in the essential image of `HomologicalFunctor.precomp L A`
if and only if `G` annihilates `S` (`S ≤ G.obj.kernel`). -/
theorem HomologicalFunctor.essImage_precomp_of_isLocalization
    [IsTriangulated T] (S : ObjectProperty T) [S.IsTriangulated]
    (L : T ⥤ QCat) [L.IsLocalization S.trW] [L.CommShift ℤ] [L.IsTriangulated]
    {A : Type u₂} [Category.{v₂} A] [Abelian A] (G : HomologicalFunctor T A) :
    (HomologicalFunctor.precomp L A).essImage G ↔ S ≤ G.obj.kernel := by
  rw [← S.trW_isInvertedBy_iff_le_kernel G.obj]
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    have e' : L ⋙ F.obj ≅ G.obj := (homologicalFunctor T A).ι.mapIso e
    exact (MorphismProperty.IsInvertedBy.iff_of_iso S.trW e').1
      (MorphismProperty.IsInvertedBy.of_comp S.trW L (Localization.inverts L S.trW) F.obj)
  · intro hG
    let F₀ : QCat ⥤ A := Localization.lift G.obj hG L
    let e : L ⋙ F₀ ≅ G.obj := Localization.fac G.obj hG L
    have : L.mapArrow.EssSurj := Localization.essSurj_mapArrow L S.trW
    have : F₀.IsHomological := Functor.isHomological_of_localization L F₀ G.obj e
    exact ⟨HomologicalFunctor.of F₀, ⟨ObjectProperty.isoMk _ e⟩⟩

end Localization

end VerdierQuotient

/-! ### 3. Verdier–Freyd abelianisation of a triangulated category -/

namespace Triangulated

section Preadditive

/-- When a preadditive category `T` has a zero object, `TauCeti.isFinitelyPresentedFunctor T`
contains a zero object without requiring an explicit `Nonempty T` assumption. -/
scoped instance instContainsZeroIsFinitelyPresentedFunctorOfHasZeroObject
    (T : Type u₁) [Category.{v₁} T] [Preadditive T] [HasZeroObject T] :
    (TauCeti.isFinitelyPresentedFunctor T).ContainsZero :=
  have : Nonempty T := HasZeroObject.zero.nonempty
  inferInstance

/-- When a preadditive category `T` has a zero object and binary biproducts,
`TauCeti.isFinitelyPresentedFunctor T` is closed under finite coproducts. -/
scoped instance instIsClosedUnderFiniteCoproductsIsFinitelyPresentedFunctorOfHasZeroObject
    (T : Type u₁) [Category.{v₁} T] [Preadditive T] [HasZeroObject T] [HasBinaryBiproducts T] :
    (TauCeti.isFinitelyPresentedFunctor T).IsClosedUnderFiniteCoproducts :=
  have : Nonempty T := HasZeroObject.zero.nonempty
  inferInstance

/-- When a preadditive category `T` has a zero object and binary biproducts,
`TauCeti.isFinitelyPresentedFunctor T` is closed under finite products. -/
scoped instance instIsClosedUnderFiniteProductsIsFinitelyPresentedFunctorOfHasZeroObject
    (T : Type u₁) [Category.{v₁} T] [Preadditive T] [HasZeroObject T] [HasBinaryBiproducts T] :
    (TauCeti.isFinitelyPresentedFunctor T).IsClosedUnderFiniteProducts :=
  have : Nonempty T := HasZeroObject.zero.nonempty
  inferInstance

/-- The **Verdier–Freyd abelianisation** $\mathrm{Ab}(\mathcal{T})$ (`[Ve1996, II.3]`,
`[Fr1966]`), realized as the full subcategory
`(TauCeti.isFinitelyPresentedFunctor T).FullSubcategory` of finitely presented contravariant
additive functors `Tᵒᵖ ⥤ AddCommGrpCat`. When `T` is pretriangulated, `T` has a zero object,
binary biproducts, and weak kernels, so `Abelianisation T` is automatically an `Abelian`
category. -/
@[expose] def Abelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :=
  (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory

/-- Category structure on `Triangulated.Abelianisation T`. -/
instance instCategoryAbelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    Category (Abelianisation T) :=
  inferInstanceAs (Category (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory)

/-- Preadditive structure on `Triangulated.Abelianisation T`. -/
instance instPreadditiveAbelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    Preadditive (Abelianisation T) :=
  inferInstanceAs (Preadditive (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory)

/-- The canonical Yoneda embedding `T ⥤ Triangulated.Abelianisation T` (`TauCeti.modYoneda`)
into the Verdier–Freyd abelianisation. -/
@[expose] def toAbelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    T ⥤ Abelianisation T :=
  TauCeti.modYoneda

/-- Defining equation for `Triangulated.toAbelianisation`. -/
theorem toAbelianisation_def (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    toAbelianisation T = TauCeti.modYoneda :=
  rfl

/-- `Triangulated.toAbelianisation T` is full. -/
instance instFullToAbelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    (toAbelianisation T).Full :=
  inferInstanceAs TauCeti.modYoneda.Full

/-- `Triangulated.toAbelianisation T` is faithful. -/
instance instFaithfulToAbelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    (toAbelianisation T).Faithful :=
  inferInstanceAs TauCeti.modYoneda.Faithful

/-- `Triangulated.toAbelianisation T` is fully faithful. -/
@[expose] noncomputable def fullyFaithfulToAbelianisation
    (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    (toAbelianisation T).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (toAbelianisation T)

/-- `Triangulated.toAbelianisation T` is an additive functor. -/
instance instAdditiveToAbelianisation (T : Type u₁) [Category.{v₁} T] [Preadditive T] :
    (toAbelianisation T).Additive :=
  inferInstanceAs TauCeti.modYoneda.Additive

/-- If `T` is locally `w`-small, then `Triangulated.Abelianisation T` is locally `w`-small. -/
instance instLocallySmallAbelianisation {T : Type u₁} [Category.{v₁} T] [Preadditive T]
    [LocallySmall.{w} T] : LocallySmall.{w} (Abelianisation T) where
  hom_small F G := by
    obtain ⟨Y₁, p₁, hp₁⟩ :=
      TauCeti.isFinitelyGeneratedFunctor_def.1 F.property.isFinitelyGeneratedFunctor
    obtain ⟨Y₂, p₂, hp₂⟩ :=
      TauCeti.isFinitelyGeneratedFunctor_def.1 G.property.isFinitelyGeneratedFunctor
    refine small_of_injective_of_exists (α := Y₁ ⟶ Y₂)
      (fun β ↦ preadditiveYoneda.map β ≫ p₂)
      (g := fun θ : F ⟶ G ↦ p₁ ≫ θ.hom)
      (fun θ₁ θ₂ h ↦ ObjectProperty.hom_ext _ ((cancel_epi p₁).1 h))
      (fun θ ↦ exists_preadditiveYoneda_map_comp_eq p₂ (p₁ ≫ θ.hom))

/-- **Local `w`-smallness invariance of `Triangulated.Abelianisation`.** For any universe `w` and
any preadditive category `T`, `Triangulated.Abelianisation T` is locally `w`-small if and only if
`T` is locally `w`-small. -/
theorem locallySmall_abelianisation_iff {T : Type u₁} [Category.{v₁} T] [Preadditive T] :
    LocallySmall.{w} (Abelianisation T) ↔ LocallySmall.{w} T :=
  ⟨fun _ ↦ locallySmall_of_faithful (toAbelianisation T), fun _ ↦ inferInstance⟩

end Preadditive

section Pretriangulated

variable (T : Type u₁) [Category.{v₁} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- For a pretriangulated category `T`, its Verdier–Freyd abelianisation `Abelianisation T` is an
`Abelian` category. -/
noncomputable instance instAbelianAbelianisation : Abelian (Abelianisation T) :=
  inferInstanceAs (Abelian (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory)

private theorem toAbelianisation_exact_of_distTriang
    (Δ : Triangle T) (hΔ : Δ ∈ distTriang T) :
    ((shortComplexOfDistTriangle Δ hΔ).map (toAbelianisation T)).Exact := by
  refine (((shortComplexOfDistTriangle Δ hΔ).map
    (TauCeti.modYoneda (C := T))).exact_map_iff_of_faithful
    (TauCeti.isFinitelyPresentedFunctor T).ι).1 ?_
  change (ShortComplex.mk (preadditiveYoneda.map Δ.mor₁) (preadditiveYoneda.map Δ.mor₂)
    (by rw [← preadditiveYoneda.map_comp, comp_distTriang_mor_zero₁₂ _ hΔ,
      preadditiveYoneda.map_zero])).Exact
  rw [exact_preadditiveYoneda_map_iff]
  intro V z hz
  have hcomp : z ≫ Δ.mor₂ = 0 := hz
  obtain ⟨x, hx⟩ := Δ.coyoneda_exact₂ hΔ z hcomp
  exact ⟨x, hx.symm⟩

/-- The canonical embedding `toAbelianisation T : T ⥤ Abelianisation T` of a pretriangulated
category into its Verdier–Freyd abelianisation is a cohomological (`IsHomological`) functor. -/
instance instIsHomologicalToAbelianisation : (toAbelianisation T).IsHomological where
  exact := toAbelianisation_exact_of_distTriang T

section UniversalProperty

variable {T}
variable {A : Type u₂} [Category.{v₂} A] [Abelian A]

/-- When `F : T ⥤ A` is a cohomological functor from a pretriangulated category to an abelian
category, its cokernel extension `TauCeti.modExtend F` preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsModExtendOfIsHomological
    (F : T ⥤ A) [F.IsHomological] :
    PreservesFiniteColimits (TauCeti.modExtend F) :=
  have : Nonempty T := HasZeroObject.zero.nonempty
  TauCeti.preservesFiniteColimits_modExtend F

/-- When `F : T ⥤ A` is a cohomological functor from a pretriangulated category to an abelian
category, its cokernel extension `TauCeti.modExtend F` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsModExtendOfIsHomological
    (F : T ⥤ A) [F.IsHomological] :
    PreservesFiniteLimits (TauCeti.modExtend F) := by
  have : Nonempty T := HasZeroObject.zero.nonempty
  rw [TauCeti.preservesFiniteLimits_modExtend_iff_forall_isWeakLimit,
    TauCeti.forall_isWeakLimit_exact_map_iff]
  intro X Y f
  obtain ⟨Z, g, h, hΔ⟩ := distinguished_cocone_triangle₁ f
  have hgf : g ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ hΔ
  let c₀ : KernelFork f := KernelFork.ofι g hgf
  have hex₀ := F.map_distinguished_exact _ hΔ
  have hfac : (weakKernelIsWeakKernel f).lift c₀ ≫ weakKernel.ι f = g :=
    (weakKernelIsWeakKernel f).fac c₀ WalkingParallelPair.zero
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  have hw₀ : kernel.ι (F.map f) ≫ cokernel.π (F.map g) = 0 :=
    (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).1 hex₀
  dsimp
  have hπ : cokernel.π (F.map g) ≫
      cokernel.desc (F.map g) (cokernel.π (F.map (weakKernel.ι f)))
        (by rw [← hfac, F.map_comp_assoc, cokernel.condition, comp_zero]) =
      cokernel.π (F.map (weakKernel.ι f)) :=
    cokernel.π_desc _ _ _
  rw [← hπ, reassoc_of% hw₀, zero_comp]

/-- For an additive functor `F : T ⥤ A` from a pretriangulated category `T` to an abelian category
`A`, its right-exact extension `TauCeti.modExtend F : Abelianisation T ⥤ A` preserves finite limits
(and is therefore exact) if and only if `F` is cohomological (`F.IsHomological`). -/
theorem preservesFiniteLimits_modExtend_iff_isHomological (F : T ⥤ A) [F.Additive] :
    PreservesFiniteLimits (TauCeti.modExtend F : Abelianisation T ⥤ A) ↔ F.IsHomological := by
  refine ⟨fun hlim ↦ ?_, fun _ ↦
    inferInstanceAs (PreservesFiniteLimits (TauCeti.modExtend F))⟩
  let E : Abelianisation T ⥤ A := TauCeti.modExtend F
  have : PreservesFiniteLimits E := hlim
  have : Nonempty T := HasZeroObject.zero.nonempty
  have : PreservesFiniteColimits E :=
    inferInstanceAs (PreservesFiniteColimits (TauCeti.modExtend F))
  have : (toAbelianisation T ⋙ E).IsHomological :=
    instIsHomologicalCompExact (toAbelianisation T) E
  exact Functor.IsHomological.of_iso (F₁ := toAbelianisation T ⋙ E) (F₂ := F)
    (TauCeti.modYonedaCompModExtendIso F : toAbelianisation T ⋙ E ≅ F)

variable (T A)

/-- Restriction functor `(Abelianisation T ⥤ₑ A) ⥤ HomologicalFunctor T A` given by precomposition
with `toAbelianisation T : T ⥤ Abelianisation T`. -/
@[expose] def abelianisationPrecomp :
    (Abelianisation T ⥤ₑ A) ⥤ HomologicalFunctor T A where
  obj G := HomologicalFunctor.of (toAbelianisation T ⋙ G.obj)
  map α := ObjectProperty.homMk (Functor.whiskerLeft (toAbelianisation T) α.hom)

/-- Defining equation for `Triangulated.abelianisationPrecomp`. -/
theorem abelianisationPrecomp_def :
    abelianisationPrecomp T A =
      { obj := fun G ↦ HomologicalFunctor.of (toAbelianisation T ⋙ G.obj)
        map := fun α ↦ ObjectProperty.homMk (Functor.whiskerLeft (toAbelianisation T) α.hom) } :=
  rfl

/-- Underlying functor of `(abelianisationPrecomp T A).obj G`. -/
@[simp, grind =]
theorem abelianisationPrecomp_obj_obj (G : Abelianisation T ⥤ₑ A) :
    ((abelianisationPrecomp T A).obj G).obj = toAbelianisation T ⋙ G.obj :=
  rfl

/-- Underlying natural transformation of `(abelianisationPrecomp T A).map α`. -/
@[simp, grind =]
theorem abelianisationPrecomp_map_hom {G₁ G₂ : Abelianisation T ⥤ₑ A} (α : G₁ ⟶ G₂) :
    ((abelianisationPrecomp T A).map α).hom = Functor.whiskerLeft (toAbelianisation T) α.hom :=
  rfl

/-- Additivity of `Triangulated.abelianisationPrecomp T A`. -/
instance instAdditiveAbelianisationPrecomp :
    (abelianisationPrecomp T A).Additive where
  map_add := rfl

/-- Exact extension functor `HomologicalFunctor T A ⥤ (Abelianisation T ⥤ₑ A)` sending every
bundled cohomological functor `F` to `ExactFunctor.of (TauCeti.modExtend F.obj)`. -/
@[expose] noncomputable def abelianisationExtend :
    HomologicalFunctor T A ⥤ (Abelianisation T ⥤ₑ A) where
  obj F :=
    let E : Abelianisation T ⥤ A := TauCeti.modExtend F.obj
    have : PreservesFiniteLimits E :=
      inferInstanceAs (PreservesFiniteLimits (TauCeti.modExtend F.obj))
    have : PreservesFiniteColimits E :=
      inferInstanceAs (PreservesFiniteColimits (TauCeti.modExtend F.obj))
    ExactFunctor.of E
  map τ := ObjectProperty.homMk (TauCeti.modExtendNatTrans τ.hom)
  map_id F := ObjectProperty.hom_ext _ (TauCeti.modExtendNatTrans_id F.obj)
  map_comp τ₁ τ₂ := ObjectProperty.hom_ext _ (TauCeti.modExtendNatTrans_comp τ₁.hom τ₂.hom)

/-- Defining equation for `Triangulated.abelianisationExtend`. -/
theorem abelianisationExtend_def :
    abelianisationExtend T A =
      { obj := fun F ↦
          let E : Abelianisation T ⥤ A := TauCeti.modExtend F.obj
          have : PreservesFiniteLimits E :=
            inferInstanceAs (PreservesFiniteLimits (TauCeti.modExtend F.obj))
          have : PreservesFiniteColimits E :=
            inferInstanceAs (PreservesFiniteColimits (TauCeti.modExtend F.obj))
          ExactFunctor.of E
        map := fun τ ↦ ObjectProperty.homMk (TauCeti.modExtendNatTrans τ.hom)
        map_id := fun F ↦ ObjectProperty.hom_ext _ (TauCeti.modExtendNatTrans_id F.obj)
        map_comp := fun τ₁ τ₂ ↦
          ObjectProperty.hom_ext _ (TauCeti.modExtendNatTrans_comp τ₁.hom τ₂.hom) } :=
  rfl

/-- Underlying functor of `(abelianisationExtend T A).obj F`. -/
@[simp, grind =]
theorem abelianisationExtend_obj_obj (F : HomologicalFunctor T A) :
    ((abelianisationExtend T A).obj F).obj = (TauCeti.modExtend F.obj : Abelianisation T ⥤ A) :=
  rfl

/-- Underlying natural transformation of `(abelianisationExtend T A).map τ`. -/
@[simp, grind =]
theorem abelianisationExtend_map_hom {F₁ F₂ : HomologicalFunctor T A} (τ : F₁ ⟶ F₂) :
    ((abelianisationExtend T A).map τ).hom =
      (TauCeti.modExtendNatTrans τ.hom :
        (TauCeti.modExtend F₁.obj : Abelianisation T ⥤ A) ⟶
          (TauCeti.modExtend F₂.obj : Abelianisation T ⥤ A)) :=
  rfl

/-- Additivity of `Triangulated.abelianisationExtend T A`. -/
instance instAdditiveAbelianisationExtend :
    (abelianisationExtend T A).Additive where
  map_add {_ _ τ₁ τ₂} := ObjectProperty.hom_ext _ (TauCeti.modExtendNatTrans_add τ₁.hom τ₂.hom)

/-- **Universal Equivalence of the Verdier–Freyd Abelianisation (`[Ve1996, II.3]`).**
For any pretriangulated category `T` and any abelian category `A` (in independent universes),
precomposition with `toAbelianisation T : T ⥤ Abelianisation T` defines an equivalence of
categories `(Abelianisation T ⥤ₑ A) ≌ HomologicalFunctor T A` between exact functors out of
`Abelianisation T` and cohomological functors out of `T`. -/
@[expose] noncomputable def abelianisationEquivalence :
    (Abelianisation T ⥤ₑ A) ≌ HomologicalFunctor T A where
  functor := abelianisationPrecomp T A
  inverse := abelianisationExtend T A
  unitIso := NatIso.ofComponents
    (fun G ↦ by
      let G₀ : (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory ⥤ A := G.obj
      have : PreservesFiniteColimits G₀ := G.property.2
      have : G₀.Additive :=
        exactFunctor_le_additiveFunctor (Abelianisation T) A G.obj G.property
      let e₀ := (TauCeti.modExtendCompModYonedaIso G₀).symm
      exact ObjectProperty.isoMk _
        (e₀ : G.obj ≅ ((abelianisationPrecomp T A ⋙ abelianisationExtend T A).obj G).obj))
    (fun {G₁ G₂} α ↦ by
      let G₁₀ : (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory ⥤ A := G₁.obj
      let G₂₀ : (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory ⥤ A := G₂.obj
      let α₀ : G₁₀ ⟶ G₂₀ := α.hom
      have : PreservesFiniteColimits G₁₀ := G₁.property.2
      have : PreservesFiniteColimits G₂₀ := G₂.property.2
      have : G₁₀.Additive :=
        exactFunctor_le_additiveFunctor (Abelianisation T) A G₁.obj G₁.property
      have : G₂₀.Additive :=
        exactFunctor_le_additiveFunctor (Abelianisation T) A G₂.obj G₂.property
      refine ObjectProperty.hom_ext _ ?_
      let lhs : G₁₀ ⟶ TauCeti.modExtend (TauCeti.modYoneda ⋙ G₂₀) :=
        α₀ ≫ (TauCeti.modExtendCompModYonedaIso G₂₀).inv
      let rhs : G₁₀ ⟶ TauCeti.modExtend (TauCeti.modYoneda ⋙ G₂₀) :=
        (TauCeti.modExtendCompModYonedaIso G₁₀).inv ≫
          TauCeti.modExtendNatTrans (Functor.whiskerLeft TauCeti.modYoneda α₀)
      change (lhs : G₁.obj ⟶ ((abelianisationPrecomp T A ⋙ abelianisationExtend T A).obj G₂).obj) =
        (rhs : G₁.obj ⟶ ((abelianisationPrecomp T A ⋙ abelianisationExtend T A).obj G₂).obj)
      refine (TauCeti.modExtend_natTrans_ext (Ψ := G₁₀)
        (Ψ' := TauCeti.modExtend (TauCeti.modYoneda ⋙ G₂₀))
        (fun _ _ _ ↦ inferInstance)).2 ?_
      dsimp only [lhs, rhs]
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
        TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv,
        TauCeti.whiskerLeft_modYoneda_modExtendNatTrans,
        TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv,
        Iso.inv_hom_id_assoc])
  counitIso := NatIso.ofComponents
    (fun F ↦
      let e₀ := TauCeti.modYonedaCompModExtendIso F.obj
      ObjectProperty.isoMk _
        (e₀ : ((abelianisationExtend T A ⋙ abelianisationPrecomp T A).obj F).obj ≅ F.obj))
    (fun {F₁ F₂} τ ↦ ObjectProperty.hom_ext _ (by
      ext Y
      exact TauCeti.modExtendNatTrans_app_modYoneda_comp_hom τ.hom Y))
  functor_unitIso_comp G := by
    let G₀ : (TauCeti.isFinitelyPresentedFunctor T).FullSubcategory ⥤ A := G.obj
    have : PreservesFiniteColimits G₀ := G.property.2
    have : G₀.Additive :=
      exactFunctor_le_additiveFunctor (Abelianisation T) A G.obj G.property
    refine ObjectProperty.hom_ext _ ?_
    change Functor.whiskerLeft TauCeti.modYoneda
        (TauCeti.modExtendCompModYonedaIso G₀).inv ≫
      (TauCeti.modYonedaCompModExtendIso (TauCeti.modYoneda ⋙ G₀)).hom =
        𝟙 (TauCeti.modYoneda ⋙ G₀)
    rw [TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv, Iso.inv_hom_id]

/-- Functor component of `abelianisationEquivalence T A`. -/
@[simp, grind =]
theorem abelianisationEquivalence_functor :
    (abelianisationEquivalence T A).functor = abelianisationPrecomp T A :=
  rfl

/-- Inverse functor component of `abelianisationEquivalence T A`. -/
@[simp, grind =]
theorem abelianisationEquivalence_inverse :
    (abelianisationEquivalence T A).inverse = abelianisationExtend T A :=
  rfl

/-- Precomposition `abelianisationPrecomp T A` along `toAbelianisation T` is an equivalence of
categories `(Abelianisation T ⥤ₑ A) ⥤ HomologicalFunctor T A`. -/
instance instIsEquivalenceAbelianisationPrecomp :
    (abelianisationPrecomp T A).IsEquivalence :=
  (abelianisationEquivalence T A).isEquivalence_functor

end UniversalProperty

end Pretriangulated

/-! ### 4. Concrete homotopy-category witnesses -/

section Witnesses

/-- Degree-zero cohomology `H⁰ : K(Ab) ⥤ Ab` bundled as an object of
`HomologicalFunctor (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) AddCommGrpCat.{0}`. -/
@[expose] noncomputable def homotopyDegreeZeroCohomology :
    HomologicalFunctor
      (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) AddCommGrpCat.{0} :=
  HomologicalFunctor.of
    (HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) 0)

private lemma not_isZero_addCommGrpOfInt : ¬ IsZero (AddCommGrpCat.of ℤ) := by
  intro hZ
  have hid := (IsZero.iff_id_eq_zero _).1 hZ
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : ℤ))

private lemma not_isZero_homologyFunctor_single_zero :
    ¬ IsZero ((HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
      ((HomotopyCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ))) := by
  intro hHZ
  let Z0 : CochainComplex AddCommGrpCat.{0} ℤ :=
    (CochainComplex.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)
  let e₁ := (HomotopyCategory.homologyFunctorFactors AddCommGrpCat.{0}
    (ComplexShape.up ℤ) 0).app Z0
  let e₂ := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (0 : ℤ)
    (AddCommGrpCat.of ℤ)
  exact not_isZero_addCommGrpOfInt ((hHZ.of_iso e₁.symm).of_iso e₂.symm)

/-- Degree-zero cohomology on `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` is not a zero
functor: it evaluates on the degree-`0` single complex `ℤ[0]` to an object isomorphic to `ℤ`. -/
theorem not_isZero_homotopyDegreeZeroCohomology_obj :
    ¬ IsZero homotopyDegreeZeroCohomology.obj :=
  fun h0 ↦ not_isZero_homologyFunctor_single_zero (h0.obj _)

/-- The category of cohomological functors
`HomologicalFunctor (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) AddCommGrpCat.{0}` is
nontrivial, separating `H⁰` from the zero cohomological functor. -/
scoped instance instNontrivialHomologicalFunctorHomotopyAddCommGrp :
    Nontrivial (HomologicalFunctor
      (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) AddCommGrpCat.{0}) := by
  refine ⟨homotopyDegreeZeroCohomology,
    HomologicalFunctor.of (0 : HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ) ⥤
      AddCommGrpCat.{0}),
    fun h ↦ not_isZero_homotopyDegreeZeroCohomology_obj ?_⟩
  have hobj : homotopyDegreeZeroCohomology.obj = 0 := congrArg ObjectProperty.FullSubcategory.obj h
  rw [hobj]
  exact isZero_zero _

/-- The Verdier–Freyd abelianisation of `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` is
nontrivial on objects. -/
scoped instance instNontrivialAbelianisationHomotopyAddCommGrp :
    Nontrivial (Abelianisation (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ))) := by
  let K := HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)
  let X₁ : K := (HomotopyCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)
  refine ⟨(toAbelianisation K).obj X₁, (toAbelianisation K).obj 0, fun h ↦ ?_⟩
  have hX₁ : IsZero X₁ := IsZero.of_full_of_faithful_of_isZero (toAbelianisation K) X₁
    (h ▸ (toAbelianisation K).map_isZero (isZero_zero K))
  exact not_isZero_homologyFunctor_single_zero
    ((HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).map_isZero hX₁)

/-- The category of exact functors
`Abelianisation (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) ⥤ₑ AddCommGrpCat.{0}` is
nontrivial, separating the exact extension of `H⁰` from that of `0`. -/
scoped instance instNontrivialExactFunctorAbelianisationHomotopyAddCommGrp :
    Nontrivial
      (Abelianisation (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) ⥤ₑ
        AddCommGrpCat.{0}) := by
  let K := HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)
  let E := abelianisationExtend K AddCommGrpCat.{0}
  let F₀ : HomologicalFunctor K AddCommGrpCat.{0} :=
    HomologicalFunctor.of (0 : K ⥤ AddCommGrpCat.{0})
  refine ⟨E.obj homotopyDegreeZeroCohomology, E.obj F₀, fun h ↦ ?_⟩
  have heq : ((abelianisationEquivalence K AddCommGrpCat.{0}).functor.obj
      (E.obj homotopyDegreeZeroCohomology)).obj ≅
      ((abelianisationEquivalence K AddCommGrpCat.{0}).functor.obj (E.obj F₀)).obj :=
    eqToIso (congrArg
      (fun G ↦ ((abelianisationEquivalence K AddCommGrpCat.{0}).functor.obj G).obj) h)
  let eL : homotopyDegreeZeroCohomology.obj ≅
      ((abelianisationEquivalence K AddCommGrpCat.{0}).functor.obj
        (E.obj homotopyDegreeZeroCohomology)).obj :=
    ((homologicalFunctor K AddCommGrpCat.{0}).ι.mapIso
      ((abelianisationEquivalence K AddCommGrpCat.{0}).counitIso.app
        homotopyDegreeZeroCohomology)).symm
  let eR : ((abelianisationEquivalence K AddCommGrpCat.{0}).functor.obj (E.obj F₀)).obj ≅ F₀.obj :=
    (homologicalFunctor K AddCommGrpCat.{0}).ι.mapIso
      ((abelianisationEquivalence K AddCommGrpCat.{0}).counitIso.app F₀)
  have hF₀ : IsZero (0 : K ⥤ AddCommGrpCat.{0}) := isZero_zero _
  exact not_isZero_homotopyDegreeZeroCohomology_obj (hF₀.of_iso (eL ≪≫ heq ≪≫ eR))

/-- Degree-zero cohomology `H⁰` descends along the Verdier localization
`K(Ab) ⥤ D(Ab) = (subcategoryAcyclic Ab).trW.Localization`, witnessing
`HomologicalFunctor.essImage_precomp_of_isLocalization` on a non-zero cohomological functor. -/
theorem essImage_homotopyDegreeZeroCohomology_subcategoryAcyclic :
    (HomologicalFunctor.precomp
      (HomotopyCategory.subcategoryAcyclic AddCommGrpCat.{0}).trW.Q AddCommGrpCat.{0}).essImage
      homotopyDegreeZeroCohomology := by
  rw [HomologicalFunctor.essImage_precomp_of_isLocalization
    (HomotopyCategory.subcategoryAcyclic AddCommGrpCat.{0})
    (HomotopyCategory.subcategoryAcyclic AddCommGrpCat.{0}).trW.Q]
  intro X hX
  exact (HomotopyCategory.mem_subcategoryAcyclic_iff X).1 hX 0

end Witnesses

end Triangulated

end CategoryTheory
