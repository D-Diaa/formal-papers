/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Pushforward
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.CategoryTheory.Products.Preadditive
public import TauCeti.CategoryTheory.Triangulated.Prod

import PaperLib.AlgebraicGeometry.IdealSheaf.FiniteType
import TauCeti.Algebra.Regular.SMul
import TauCeti.CategoryTheory.Shift.CommShift

/-!
# Blow-Up Null Categories, Orlov's Equivalence, and Perverse Single Tilts

This module develops functor null subcategories, Bondal–Orlov's categorical codimension-$2$
blow-up equivalence onto functor null subcategories, the scheme-theoretic blow-up square,
exceptional-support and bounded-below blow-up null subcategories, Cartier triviality, and
Van den Bergh's $0$-perverse single-tilt inclusions, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Functor null subcategories, conservativity, and Orlov's equivalence**:
   kernel triviality and isomorphism reflection (`PaperLib.CategoryTheory.Functor`), unit-iso
   equivalence detection (`PaperLib.CategoryTheory.Adjunction`), the untwisted and twisted blow-up
   functors with corestriction into `R_s.kernel.FullSubcategory` and adjunction
   `orlovBlowupToNullAdjunction`, and full faithfulness and equivalence `orlovBlowupEquiv`.
2. **Scheme blow-up square, exceptional support, and Cartier triviality**:
   canonically proper exceptional projection `exceptionalProj`, pushforward square isomorphism
   `exceptionalSquarePushforwardIso`, thick subcategories `exceptionalSupportSubcategory` and
   `blowupNullPlus`, affine-plane origin blow-up witnesses on
   $\mathrm{Bl}_{(X_0, X_1)}(\mathbb{A}^2_K)$ over any field `K`, and triviality of
   `blowupNullPlus` along isomorphisms and effective Cartier blow-ups.
3. **Faithful $t$-exactness, discrepancy cone, and $0$-perverse single tilts**:
   aisle/heart reflection along faithful $t$-exact functors, nullity of the adjoint-triple
   comparison cone, the glued lower aisle `perverseGluedLE`, and both single-tilt inclusions
   `t_Per^{≤ 0} ≤ t_X^{≤ 0} ≤ t_Per^{≤ 1}` together with strict separation on
   `DerivedCategory (ModuleCat ℚ) × DerivedCategory (ModuleCat ℚ)`.

## Main definitions

* `PaperLib.CategoryTheory.Functor.untwistedBlowupFunctor`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupFunctor`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupToNull`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupRightAdjoint`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupToNullAdjunction`: Orlov's blow-up functors, null
  corestriction, right adjoint, and induced adjunction.
* `PaperLib.CategoryTheory.Functor.untwistedBlowupFunctorFullyFaithful`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupFunctorFullyFaithful`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupToNullFullyFaithful`,
  `PaperLib.CategoryTheory.Functor.orlovBlowupEquiv`: categorical Bondal–Orlov full-faithfulness
  and equivalence constructions.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.exceptionalProj`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.exceptionalSquarePushforwardIso`: exceptional
  projection and module pushforward square isomorphism.
* `PaperLib.AlgebraicGeometry.exceptionalSupportSubcategory`,
  `PaperLib.AlgebraicGeometry.blowupNullPlus`,
  `PaperLib.AlgebraicGeometry.originAffinePlaneIdealSheaf`: exceptional-support and bounded-below
  blow-up null subcategories, and the origin ideal sheaf on $\mathbb{A}^2_K$.
* `PaperLib.CategoryTheory.Adjunction.adjointTripleComparison`,
  `PaperLib.CategoryTheory.Triangulated.perverseGluedLE`: adjoint-triple comparison natural
  transformation and glued $0$-perverse lower aisle.

## Main results

* `PaperLib.CategoryTheory.Functor.kernel_eq_isZero_of_reflectsIsomorphisms`,
  `PaperLib.CategoryTheory.Functor.reflectsIsomorphisms_of_kernel_le_isZero`,
  `PaperLib.CategoryTheory.Adjunction.isIso_counit_of_isIso_unit_of_reflectsIsomorphisms`,
  `PaperLib.CategoryTheory.Adjunction.isEquivalence_of_isIso_unit_of_reflectsIsomorphisms`:
  conservativity and unit-isomorphism equivalence criteria.
* `PaperLib.CategoryTheory.Functor.full_untwistedBlowupFunctor`,
  `PaperLib.CategoryTheory.Functor.faithful_untwistedBlowupFunctor`,
  `PaperLib.CategoryTheory.Functor.full_orlovBlowupFunctor`,
  `PaperLib.CategoryTheory.Functor.faithful_orlovBlowupFunctor`,
  `PaperLib.CategoryTheory.Functor.full_orlovBlowupToNull`,
  `PaperLib.CategoryTheory.Functor.faithful_orlovBlowupToNull`: full faithfulness criteria for
  Orlov's blow-up functors.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_comp_eq_exceptionalProj_subschemeι`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.isProper_exceptionalProj_blowupToBase`,
  `PaperLib.AlgebraicGeometry.shift_singleFunctor_pushforward_mem_exceptionalSupportSubcategory`,
  `PaperLib.AlgebraicGeometry.exceptionalStructureObj_mem_and_not_isZero_originAffinePlane`,
  `PaperLib.AlgebraicGeometry.not_structureObj_mem_exceptionalSupportSubcategory_originAffinePlane`,
  `PaperLib.AlgebraicGeometry.blowupNullPlus_eq_isZero_of_isIso`,
  `PaperLib.AlgebraicGeometry.blowupNullPlus_blowupToBase_eq_isZero_of_isEffectiveCartier`:
  blow-up square properness, exceptional support, affine-plane witnesses, and Cartier triviality.
* `PaperLib.CategoryTheory.Functor.TExact.isLE_iff_of_faithful`,
  `PaperLib.CategoryTheory.Functor.TExact.isGE_iff_of_faithful`,
  `PaperLib.CategoryTheory.Functor.TExact.heart_iff_of_faithful`,
  `PaperLib.CategoryTheory.Adjunction.isIso_map_adjointTripleComparison_app`,
  `PaperLib.CategoryTheory.Adjunction.mem_kernel_of_adjointTripleComparison_triangle`,
  `PaperLib.CategoryTheory.Triangulated.perverseGluedLE_zero_le`,
  `PaperLib.CategoryTheory.Triangulated.le_perverseGluedLE_one`,
  `PaperLib.CategoryTheory.Triangulated.le_perverseGluedLE_one_of_tExact`,
  `PaperLib.CategoryTheory.Triangulated.exists_rat_prod_perverseGluedLE_strict_single_tilt`:
  faithful $t$-exact reflection, discrepancy cone nullity, $0$-perverse single-tilt inclusions,
  and strict inclusion separation.

## References

* D. O. Orlov, *Projective bundles, monoidal transformations, and derived categories of coherent
  sheaves*, Russian Acad. Sci. Izv. Math. **41** (1993), no. 1, 133–141,
  `doi:10.1070/im1993v041n01abeh002182`.
* A. Bondal and D. Orlov, *Reconstruction of a variety from the derived category and groups of
  autoequivalences*, Compositio Math. **125** (2001), no. 3, 327–344,
  `doi:10.1023/a:1002470302976`, `arXiv:alg-geom/9712029`.
* M. Van den Bergh, *Three-dimensional flops and noncommutative rings*, Duke Math. J. **122**
  (2004), no. 3, 423–455, §3.
* D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, Oxford Mathematical
  Monographs, Oxford Univ. Press, 2006, `doi:10.1093/acprof:oso/9780199296866.001.0001`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  1977, `doi:10.1007/978-1-4757-3849-0`, ISBN `0-387-90244-9`.

## Tags

derived category, blow-up, null category, Bondal–Orlov equivalence, perverse t-structure,
single tilt
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
open CategoryTheory.Triangulated AlgebraicGeometry
open CategoryTheory.Functor (CommShift IsTriangulated RightTExact LeftTExact
  PreservesZeroMorphisms)
open CategoryTheory.Adjunction (mkOfUnitCounit comp_unit_app homEquiv_unit)
open CategoryTheory.Prod (sectL sectR hom_ext)

namespace PaperLib

/-! ### 1. Functor null subcategories, conservativity, and Orlov's blow-up equivalence -/

namespace CategoryTheory

section NullAndConservativity

namespace Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- When `G : C ⥤ D` preserves zero morphisms and reflects isomorphisms, `G.kernel = IsZero`. -/
theorem kernel_eq_isZero_of_reflectsIsomorphisms [HasZeroObject C] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.ReflectsIsomorphisms] :
    G.kernel = IsZero (C := C) := by
  ext E
  refine ⟨fun h ↦ ?_, G.map_isZero⟩
  have : IsIso (G.map (0 : (0 : C) ⟶ E)) :=
    ⟨⟨0, (G.map_isZero (isZero_zero C)).eq_of_src _ _, h.eq_of_tgt _ _⟩⟩
  have : IsIso (0 : (0 : C) ⟶ E) := isIso_of_reflects_iso (0 : (0 : C) ⟶ E) G
  exact (isZero_zero C).of_iso (asIso (0 : (0 : C) ⟶ E)).symm

/-- Any shift-commuting triangulated functor `G : C ⥤ D` between pretriangulated categories whose
null subcategory satisfies `G.kernel ≤ Limits.IsZero` reflects isomorphisms. -/
theorem reflectsIsomorphisms_of_kernel_le_isZero [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    (hZero : G.kernel ≤ IsZero (C := C)) : G.ReflectsIsomorphisms where
  reflects {_ _} f hf := by
    obtain ⟨Z, _, _, hT⟩ := distinguished_cocone_triangle f
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp
      (hZero Z ((Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hT)).mpr hf))

end Functor

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}

/-- In `adj : L ⊣ R` with invertible unit and isomorphism-reflecting `R`, `IsIso adj.counit`. -/
theorem isIso_counit_of_isIso_unit_of_reflectsIsomorphisms (adj : L ⊣ R) [IsIso adj.unit]
    [R.ReflectsIsomorphisms] : IsIso adj.counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  have : IsIso (adj.unit.app (R.obj Y) ≫ R.map (adj.counit.app Y)) := by
    rw [adj.right_triangle_components]
    exact IsIso.id (R.obj Y)
  have := IsIso.of_isIso_comp_left (adj.unit.app (R.obj Y)) (R.map (adj.counit.app Y))
  exact isIso_of_reflects_iso (adj.counit.app Y) R

/-- In `adj : L ⊣ R` with invertible unit and isomorphism-reflecting `R`, `L.IsEquivalence`. -/
theorem isEquivalence_of_isIso_unit_of_reflectsIsomorphisms (adj : L ⊣ R) [IsIso adj.unit]
    [R.ReflectsIsomorphisms] : L.IsEquivalence :=
  have := isIso_counit_of_isIso_unit_of_reflectsIsomorphisms adj
  adj.toEquivalence.isEquivalence_functor

end Adjunction

end NullAndConservativity

namespace Functor

section OrlovBlowupFunctors

variable {D_B D_E D_Z' D_Z : Type*} [Category* D_B] [Category* D_E] [Category* D_Z'] [Category* D_Z]

section AmbientFunctors

variable (L_p : D_B ⥤ D_E) (R_ζ : D_E ⥤ D_Z') (T_E : D_Z' ⥤ D_Z')

/-- The **untwisted blow-up functor** $\Phi_0 := R_\zeta \circ L_p$. -/
@[expose]
def untwistedBlowupFunctor : D_B ⥤ D_Z' := L_p ⋙ R_ζ

/-- Object action of `untwistedBlowupFunctor L_p R_ζ`. -/
@[simp, grind =]
lemma untwistedBlowupFunctor_obj (F : D_B) :
    (untwistedBlowupFunctor L_p R_ζ).obj F = R_ζ.obj (L_p.obj F) := rfl

/-- Morphism action of `untwistedBlowupFunctor L_p R_ζ`. -/
@[simp, grind =]
lemma untwistedBlowupFunctor_map {F G : D_B} (f : F ⟶ G) :
    (untwistedBlowupFunctor L_p R_ζ).map f = R_ζ.map (L_p.map f) := rfl

/-- **Orlov's twisted blow-up functor** $\theta := T_E \circ R_\zeta \circ L_p$. -/
@[expose]
def orlovBlowupFunctor : D_B ⥤ D_Z' := L_p ⋙ R_ζ ⋙ T_E

/-- Object action of `orlovBlowupFunctor L_p R_ζ T_E`. -/
@[simp, grind =]
lemma orlovBlowupFunctor_obj (F : D_B) :
    (orlovBlowupFunctor L_p R_ζ T_E).obj F = T_E.obj (R_ζ.obj (L_p.obj F)) := rfl

/-- Morphism action of `orlovBlowupFunctor L_p R_ζ T_E`. -/
@[simp, grind =]
lemma orlovBlowupFunctor_map {F G : D_B} (f : F ⟶ G) :
    (orlovBlowupFunctor L_p R_ζ T_E).map f = T_E.map (R_ζ.map (L_p.map f)) := rfl

variable (R_s : D_Z' ⥤ D_Z)

/-- Corestriction $\bar{\theta} : \mathcal{D}_B \to \mathcal{C}_{R_s}$ into `R_s.kernel`. -/
@[expose]
def orlovBlowupToNull (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E).obj F)) :
    D_B ⥤ R_s.kernel.FullSubcategory := R_s.kernel.lift (orlovBlowupFunctor L_p R_ζ T_E) hMem

/-- Underlying object in `D_Z'` of `(orlovBlowupToNull L_p R_ζ T_E R_s hMem).obj F`. -/
@[simp, grind =]
lemma orlovBlowupToNull_obj_obj (hMem) (F : D_B) :
    ((orlovBlowupToNull L_p R_ζ T_E R_s hMem).obj F).obj = T_E.obj (R_ζ.obj (L_p.obj F)) := rfl

/-- Underlying morphism in `D_Z'` of `(orlovBlowupToNull L_p R_ζ T_E R_s hMem).map f`. -/
@[simp, grind =]
lemma orlovBlowupToNull_map_hom (hMem) {F G : D_B} (f : F ⟶ G) :
    ((orlovBlowupToNull L_p R_ζ T_E R_s hMem).map f).hom = T_E.map (R_ζ.map (L_p.map f)) := rfl

end AmbientFunctors

section RightAdjoint

variable (R_p : D_E ⥤ D_B) (ζ_shriek : D_Z' ⥤ D_E) (T_E_inv : D_Z' ⥤ D_Z') (R_s : D_Z' ⥤ D_Z)

/-- Candidate right adjoint $\theta^! := R_p \circ \zeta^! \circ T_E^{-1}|_{\mathcal{C}_{R_s}}$. -/
@[expose]
def orlovBlowupRightAdjoint : R_s.kernel.FullSubcategory ⥤ D_B :=
  R_s.kernel.ι ⋙ T_E_inv ⋙ ζ_shriek ⋙ R_p

/-- Object action of `orlovBlowupRightAdjoint R_p ζ_shriek T_E_inv R_s`. -/
@[simp, grind =]
lemma orlovBlowupRightAdjoint_obj (Y : R_s.kernel.FullSubcategory) :
    (orlovBlowupRightAdjoint R_p ζ_shriek T_E_inv R_s).obj Y =
      R_p.obj (ζ_shriek.obj (T_E_inv.obj Y.obj)) := rfl

/-- Morphism action of `orlovBlowupRightAdjoint R_p ζ_shriek T_E_inv R_s`. -/
@[simp, grind =]
lemma orlovBlowupRightAdjoint_map {X Y : R_s.kernel.FullSubcategory} (f : X ⟶ Y) :
    (orlovBlowupRightAdjoint R_p ζ_shriek T_E_inv R_s).map f =
      R_p.map (ζ_shriek.map (T_E_inv.map f.hom)) := rfl

end RightAdjoint

/-- Canonical corestricted adjunction $\bar{\theta} \dashv \theta^!$ induced by `adj_p : L_p ⊣ R_p`,
`adj_ζ : R_ζ ⊣ ζ_shriek`, and `T_E : D_Z' ≌ D_Z'`. -/
@[expose]
noncomputable def orlovBlowupToNullAdjunction
    {L_p : D_B ⥤ D_E} {R_p : D_E ⥤ D_B} {R_ζ : D_E ⥤ D_Z'} {ζ_shriek : D_Z' ⥤ D_E}
    (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (T_E : D_Z' ≌ D_Z') (R_s : D_Z' ⥤ D_Z)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)) :
    orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem ⊣
      orlovBlowupRightAdjoint R_p ζ_shriek T_E.inverse R_s :=
  let ambAdj := (adj_p.comp adj_ζ).comp T_E.toAdjunction
  mkOfUnitCounit
    { unit := ambAdj.unit
      counit := { app Y := ObjectProperty.homMk (ambAdj.counit.app Y.obj)
                  naturality _ _ g := ObjectProperty.hom_ext _ (ambAdj.counit.naturality g.hom) }
      left_triangle := by
        ext X
        dsimp [orlovBlowupToNull, orlovBlowupFunctor, orlovBlowupRightAdjoint, ObjectProperty.lift]
        simpa using ambAdj.left_triangle_components X
      right_triangle := by
        ext Y
        dsimp [orlovBlowupToNull, orlovBlowupFunctor, orlovBlowupRightAdjoint, ObjectProperty.lift]
        simpa using ambAdj.right_triangle_components Y.obj }

/-- The unit of `orlovBlowupToNullAdjunction` agrees with the composite ambient adjunction unit. -/
@[simp, grind =]
lemma orlovBlowupToNullAdjunction_unit
    {L_p : D_B ⥤ D_E} {R_p : D_E ⥤ D_B} {R_ζ : D_E ⥤ D_Z'} {ζ_shriek : D_Z' ⥤ D_E}
    (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (T_E : D_Z' ≌ D_Z') (R_s : D_Z' ⥤ D_Z)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)) :
    (orlovBlowupToNullAdjunction adj_p adj_ζ T_E R_s hMem).unit =
      ((adj_p.comp adj_ζ).comp T_E.toAdjunction).unit := rfl

/-- Underlying morphism in `D_Z'` of the counit component of `orlovBlowupToNullAdjunction`. -/
@[simp, grind =]
lemma orlovBlowupToNullAdjunction_counit_app_hom
    {L_p : D_B ⥤ D_E} {R_p : D_E ⥤ D_B} {R_ζ : D_E ⥤ D_Z'} {ζ_shriek : D_Z' ⥤ D_E}
    (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (T_E : D_Z' ≌ D_Z') (R_s : D_Z' ⥤ D_Z)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F))
    (Y : R_s.kernel.FullSubcategory) :
    ((orlovBlowupToNullAdjunction adj_p adj_ζ T_E R_s hMem).counit.app Y).hom =
      ((adj_p.comp adj_ζ).comp T_E.toAdjunction).counit.app Y.obj := rfl

end OrlovBlowupFunctors

section OrlovEquivalence

section FullyFaithful

variable {D_B D_E D_Z' D_Z : Type*} [Category* D_B] [Category* D_E] [Category* D_Z'] [Category* D_Z]
  [Preadditive D_B] [Preadditive D_E] [HasZeroObject D_B] [HasZeroObject D_E]
  [HasShift D_B ℤ] [HasShift D_E ℤ]
  [∀ n : ℤ, (shiftFunctor D_B n).Additive] [∀ n : ℤ, (shiftFunctor D_E n).Additive]
  [Pretriangulated D_B] [Pretriangulated D_E]
  {L_p : D_B ⥤ D_E} {R_p : D_E ⥤ D_B} {R_ζ : D_E ⥤ D_Z'} {ζ_shriek : D_Z' ⥤ D_E}

/-- **Full faithfulness of the untwisted blow-up functor $\Phi_0$** under hypothesis (a). -/
@[expose]
noncomputable def untwistedBlowupFunctorFullyFaithful (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C) :
    (untwistedBlowupFunctor L_p R_ζ).FullyFaithful := by
  have : IsIso (adj_p.comp adj_ζ).unit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro F
    rcases hKoszul F with ⟨C, v, w, hT, hC⟩
    rw [comp_unit_app]
    have : IsIso (R_p.map (adj_ζ.unit.app (L_p.obj F))) :=
      (Triangle.isZero₃_iff_isIso₁ _ (R_p.map_distinguished _ hT)).mp hC
    exact IsIso.comp_isIso
  exact (adj_p.comp adj_ζ).fullyFaithfulLOfIsIsoUnit

/-- Fullness of `untwistedBlowupFunctor L_p R_ζ` under hypothesis (a). -/
theorem full_untwistedBlowupFunctor (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C) :
    (untwistedBlowupFunctor L_p R_ζ).Full :=
  (untwistedBlowupFunctorFullyFaithful adj_p adj_ζ hKoszul).full

/-- Faithfulness of `untwistedBlowupFunctor L_p R_ζ` under hypothesis (a). -/
theorem faithful_untwistedBlowupFunctor (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C) :
    (untwistedBlowupFunctor L_p R_ζ).Faithful :=
  (untwistedBlowupFunctorFullyFaithful adj_p adj_ζ hKoszul).faithful

/-- **Full faithfulness of Orlov's blow-up functor $\theta$** under hypothesis (a). -/
@[expose]
noncomputable def orlovBlowupFunctorFullyFaithful (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    (T_E : D_Z' ≌ D_Z') [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C) :
    (orlovBlowupFunctor L_p R_ζ T_E.functor).FullyFaithful :=
  (untwistedBlowupFunctorFullyFaithful adj_p adj_ζ hKoszul).comp T_E.fullyFaithfulFunctor

/-- Fullness of `orlovBlowupFunctor L_p R_ζ T_E.functor` under hypothesis (a). -/
theorem full_orlovBlowupFunctor (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (T_E : D_Z' ≌ D_Z')
    [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C) :
    (orlovBlowupFunctor L_p R_ζ T_E.functor).Full :=
  (orlovBlowupFunctorFullyFaithful adj_p adj_ζ T_E hKoszul).full

/-- Faithfulness of `orlovBlowupFunctor L_p R_ζ T_E.functor` under hypothesis (a). -/
theorem faithful_orlovBlowupFunctor (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    (T_E : D_Z' ≌ D_Z') [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C) :
    (orlovBlowupFunctor L_p R_ζ T_E.functor).Faithful :=
  (orlovBlowupFunctorFullyFaithful adj_p adj_ζ T_E hKoszul).faithful

/-- **Full faithfulness of the corestricted blow-up functor $\bar{\theta}$** under (a) and (b). -/
@[expose]
noncomputable def orlovBlowupToNullFullyFaithful (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    (T_E : D_Z' ≌ D_Z') (R_s : D_Z' ⥤ D_Z) [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)) :
    (orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem).FullyFaithful :=
  let hFF := orlovBlowupFunctorFullyFaithful adj_p adj_ζ T_E hKoszul
  { preimage f := hFF.preimage f.hom
    map_preimage f := ObjectProperty.hom_ext _ (hFF.map_preimage f.hom)
    preimage_map f := hFF.preimage_map f }

/-- Fullness of `orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem` under (a) and (b). -/
theorem full_orlovBlowupToNull (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (T_E : D_Z' ≌ D_Z')
    (R_s : D_Z' ⥤ D_Z) [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)) :
    (orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem).Full :=
  (orlovBlowupToNullFullyFaithful adj_p adj_ζ T_E R_s hKoszul hMem).full

/-- Faithfulness of `orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem` under (a) and (b). -/
theorem faithful_orlovBlowupToNull (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek)
    (T_E : D_Z' ≌ D_Z') (R_s : D_Z' ⥤ D_Z) [CommShift R_p ℤ] [R_p.IsTriangulated]
    [IsIso adj_p.unit]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)) :
    (orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem).Faithful :=
  (orlovBlowupToNullFullyFaithful adj_p adj_ζ T_E R_s hKoszul hMem).faithful

end FullyFaithful

section Equivalence

variable {D_B D_E D_Z' D_Z : Type*} [Category* D_B] [Category* D_E] [Category* D_Z'] [Category* D_Z]
  [Preadditive D_B] [Preadditive D_E] [Preadditive D_Z'] [Preadditive D_Z]
  [HasZeroObject D_B] [HasZeroObject D_E] [HasZeroObject D_Z'] [HasZeroObject D_Z]
  [HasShift D_B ℤ] [HasShift D_E ℤ] [HasShift D_Z' ℤ] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_B n).Additive] [∀ n : ℤ, (shiftFunctor D_E n).Additive]
  [∀ n : ℤ, (shiftFunctor D_Z' n).Additive] [∀ n : ℤ, (shiftFunctor D_Z n).Additive]
  [Pretriangulated D_B] [Pretriangulated D_E] [Pretriangulated D_Z'] [Pretriangulated D_Z]
  {L_p : D_B ⥤ D_E} {R_p : D_E ⥤ D_B} {R_ζ : D_E ⥤ D_Z'} {ζ_shriek : D_Z' ⥤ D_E}
  {L_s : D_Z ⥤ D_Z'} {R_s : D_Z' ⥤ D_Z}

/-- **Categorical Bondal–Orlov codimension-$2$ null-category equivalence**: under invertible
`adj_p.unit`, divisor Koszul vanishing (a), null-subcategory landing (b), the excess-intersection
triangle (c), and joint conservativity of `(R_p, R_p ⋙ T_EE)` and `(R_s, ζ_shriek)` (d),
`orlovBlowupToNull` is an equivalence `D_B ≌ R_s.kernel.FullSubcategory` with quasi-inverse
`orlovBlowupRightAdjoint`. -/
@[expose]
noncomputable def orlovBlowupEquiv
    (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (adj_s : L_s ⊣ R_s) (T_E : D_Z' ≌ D_Z')
    (T_EE : D_E ⥤ D_E) (zetaShriekTwistIso : T_E.functor ⋙ ζ_shriek ≅ ζ_shriek ⋙ T_EE)
    (R_j : D_B ⥤ D_Z) [CommShift L_p ℤ] [CommShift R_ζ ℤ] [CommShift T_E.functor ℤ]
    [T_E.functor.IsTriangulated] [CommShift R_s ℤ] [R_s.IsTriangulated] [CommShift ζ_shriek ℤ]
    [ζ_shriek.IsTriangulated] [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    [PreservesZeroMorphisms T_EE]
    (hKoszul : ∀ F : D_B, ∃ (C : D_E) (v : ζ_shriek.obj (R_ζ.obj (L_p.obj F)) ⟶ C)
      (w : C ⟶ (L_p.obj F)⟦(1 : ℤ)⟧),
      Triangle.mk (adj_ζ.unit.app (L_p.obj F)) v w ∈ distTriang D_E ∧ R_p.kernel C)
    (hMem : ∀ F : D_B, R_s.kernel ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F))
    (hExcess : ∀ F : D_B,
      ∃ (u : ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)⟦(2 : ℤ)⟧ ⟶
          (untwistedBlowupFunctor L_p R_ζ).obj F)
        (v : (untwistedBlowupFunctor L_p R_ζ).obj F ⟶ L_s.obj (R_j.obj F))
        (w : L_s.obj (R_j.obj F) ⟶
          (((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)⟦(2 : ℤ)⟧)⟦(1 : ℤ)⟧),
        Triangle.mk u v w ∈ distTriang D_Z')
    (hJoint : ∀ K : D_E, IsZero (R_p.obj K) → IsZero (R_p.obj (T_EE.obj K)) → IsZero K)
    (hExcision : ∀ M : D_Z', IsZero (R_s.obj M) → IsZero (ζ_shriek.obj M) → IsZero M) :
    D_B ≌ R_s.kernel.FullSubcategory := by
  -- Step 1: Establish full faithfulness and invertible unit for the corestricted adjunction.
  let adj := orlovBlowupToNullAdjunction adj_p adj_ζ T_E R_s hMem
  have := full_orlovBlowupToNull adj_p adj_ζ T_E R_s hKoszul hMem
  have := faithful_orlovBlowupToNull adj_p adj_ζ T_E R_s hKoszul hMem
  have : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
  -- Step 2: Equip `orlovBlowupRightAdjoint` with triangulated and shift-commuting structures.
  let : CommShift T_E.inverse ℤ := T_E.commShiftInverse ℤ
  have : T_E.CommShift ℤ := T_E.commShift_of_functor ℤ
  have : T_E.IsTriangulated := Equivalence.IsTriangulated.mk' T_E inferInstance
  have : T_E.inverse.IsTriangulated := inferInstance
  let : CommShift (orlovBlowupRightAdjoint R_p ζ_shriek T_E.inverse R_s) ℤ :=
    inferInstanceAs (CommShift (R_s.kernel.ι ⋙ T_E.inverse ⋙ ζ_shriek ⋙ R_p) ℤ)
  have : (orlovBlowupRightAdjoint R_p ζ_shriek T_E.inverse R_s).IsTriangulated :=
    inferInstanceAs (R_s.kernel.ι ⋙ T_E.inverse ⋙ ζ_shriek ⋙ R_p).IsTriangulated
  -- Step 3: Prove conservativity of `orlovBlowupRightAdjoint` via excess triangles and joint
  -- conservativity, then upgrade the adjunction to an equivalence.
  have : (orlovBlowupRightAdjoint R_p ζ_shriek T_E.inverse R_s).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_kernel_le_isZero _ fun Y hY ↦ by
      have hYprop : IsZero (R_s.obj Y.obj) := Y.property
      have hYOri : IsZero (R_p.obj (ζ_shriek.obj (T_E.inverse.obj Y.obj))) := hY
      have hZetaY : IsZero (R_p.obj (ζ_shriek.obj Y.obj)) := by
        rw [IsZero.iff_id_eq_zero]
        let ambUntwist := adj_p.comp adj_ζ
        let F := R_p.obj (ζ_shriek.obj Y.obj)
        obtain ⟨u, v, w, hT⟩ := hExcess F
        have hHomLs : ∀ g : L_s.obj (R_j.obj F) ⟶ Y.obj, g = 0 := fun g ↦
          (adj_s.homEquiv _ _).injective (hYprop.eq_of_tgt _ _)
        have hHomBlow :
            ∀ g : ((orlovBlowupFunctor L_p R_ζ T_E.functor).obj F)⟦(2 : ℤ)⟧ ⟶ Y.obj, g = 0 :=
          fun g ↦ by
            let ambBlow := (adj_p.comp adj_ζ).comp T_E.toAdjunction
            let eShift := ((L_p ⋙ R_ζ ⋙ T_E.functor).commShiftIso (2 : ℤ)).app F
            have hg' : eShift.hom ≫ g = 0 :=
              (ambBlow.homEquiv (F⟦(2 : ℤ)⟧) Y.obj).injective (hYOri.eq_of_tgt _ _)
            exact (cancel_epi eShift.hom).mp (hg'.trans (Limits.comp_zero (X := _)).symm)
        have hv : (ambUntwist.homEquiv F Y.obj).symm (𝟙 F) = 0 := by
          obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ hT
            ((ambUntwist.homEquiv F Y.obj).symm (𝟙 F)) (hHomBlow _)
          dsimp [untwistedBlowupFunctor] at a ha ⊢
          rw [ha, hHomLs a, Limits.comp_zero]
        have hf0 : ambUntwist.homEquiv F Y.obj ((ambUntwist.homEquiv F Y.obj).symm (𝟙 F)) = 0 := by
          rw [hv, homEquiv_unit]
          dsimp
          rw [ζ_shriek.map_zero, R_p.map_zero, Limits.comp_zero]
        exact (ambUntwist.homEquiv F Y.obj).apply_symm_apply (𝟙 F) ▸ hf0
      let eIso := ζ_shriek.mapIso (T_E.counitIso.app Y.obj).symm ≪≫
        zetaShriekTwistIso.app (T_E.inverse.obj Y.obj)
      have hY0 := hExcision Y.obj hYprop
        ((T_EE.map_isZero (hJoint _ hYOri (hZetaY.of_iso (R_p.mapIso eIso.symm)))).of_iso eIso)
      exact (IsZero.iff_id_eq_zero Y).mpr
        (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).mp hY0))
  have : IsIso adj.counit :=
    Adjunction.isIso_counit_of_isIso_unit_of_reflectsIsomorphisms adj
  exact adj.toEquivalence

/-- The forward functor of `orlovBlowupEquiv` is `orlovBlowupToNull`. -/
@[simp, grind =]
lemma orlovBlowupEquiv_functor
    (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (adj_s : L_s ⊣ R_s) (T_E : D_Z' ≌ D_Z')
    (T_EE : D_E ⥤ D_E) (zetaShriekTwistIso : T_E.functor ⋙ ζ_shriek ≅ ζ_shriek ⋙ T_EE)
    (R_j : D_B ⥤ D_Z) [CommShift L_p ℤ] [CommShift R_ζ ℤ] [CommShift T_E.functor ℤ]
    [T_E.functor.IsTriangulated] [CommShift R_s ℤ] [R_s.IsTriangulated] [CommShift ζ_shriek ℤ]
    [ζ_shriek.IsTriangulated] [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    [PreservesZeroMorphisms T_EE] (hKoszul hMem hExcess hJoint hExcision) :
    (orlovBlowupEquiv adj_p adj_ζ adj_s T_E T_EE zetaShriekTwistIso R_j
      hKoszul hMem hExcess hJoint hExcision).functor =
      orlovBlowupToNull L_p R_ζ T_E.functor R_s hMem := rfl

/-- The quasi-inverse functor of `orlovBlowupEquiv` is `orlovBlowupRightAdjoint`. -/
@[simp, grind =]
lemma orlovBlowupEquiv_inverse
    (adj_p : L_p ⊣ R_p) (adj_ζ : R_ζ ⊣ ζ_shriek) (adj_s : L_s ⊣ R_s) (T_E : D_Z' ≌ D_Z')
    (T_EE : D_E ⥤ D_E) (zetaShriekTwistIso : T_E.functor ⋙ ζ_shriek ≅ ζ_shriek ⋙ T_EE)
    (R_j : D_B ⥤ D_Z) [CommShift L_p ℤ] [CommShift R_ζ ℤ] [CommShift T_E.functor ℤ]
    [T_E.functor.IsTriangulated] [CommShift R_s ℤ] [R_s.IsTriangulated] [CommShift ζ_shriek ℤ]
    [ζ_shriek.IsTriangulated] [CommShift R_p ℤ] [R_p.IsTriangulated] [IsIso adj_p.unit]
    [PreservesZeroMorphisms T_EE] (hKoszul hMem hExcess hJoint hExcision) :
    (orlovBlowupEquiv adj_p adj_ζ adj_s T_E T_EE zetaShriekTwistIso R_j
      hKoszul hMem hExcess hJoint hExcision).inverse =
      orlovBlowupRightAdjoint R_p ζ_shriek T_E.inverse R_s := rfl

end Equivalence

end OrlovEquivalence

section OrlovConcreteWitness

private lemma not_isZero_singleFunctor_of_not_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {M : C} (hM : ¬ IsZero M) (n : ℤ) :
    ¬ IsZero ((DerivedCategory.singleFunctor C n).obj M) := fun hZ ↦
  hM <| (IsZero.iff_id_eq_zero M).mpr <| (DerivedCategory.singleFunctor C n).map_injective <|
    ((DerivedCategory.singleFunctor C n).map_id M).trans
      ((hZ.eq_of_src _ _).trans ((DerivedCategory.singleFunctor C n).map_zero M M).symm)

private lemma not_isZero_singleFunctor_rat [HasDerivedCategory (ModuleCat.{0} ℚ)] (n : ℤ) :
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)) :=
  not_isZero_singleFunctor_of_not_isZero
    (fun hZ ↦ one_ne_zero (ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 _) 0) (1 : ℚ))) n

private lemma shiftFunctor_isTriangulated (D : Type*) [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (m : ℤ) :
    let _ : CommShift (shiftFunctor D m) ℤ := TauCeti.shiftFunctorCommShift D m
    (shiftFunctor D m).IsTriangulated :=
  let _ : CommShift (shiftFunctor D m) ℤ := TauCeti.shiftFunctorCommShift D m
  { map_distinguished T hT := isomorphic_distinguished _
      (Triangle.shift_distinguished T hT m) _
      (TauCeti.shiftFunctorMapTriangleIso D m T) }

example :
    let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R_s : D × D ⥤ D := CategoryTheory.Prod.snd D D
    Nonempty (D ≌ R_s.kernel.FullSubcategory) ∧
      (∃ X : D × D, R_s.kernel X ∧ ¬ IsZero X) ∧ (∃ Y : D × D, ¬ R_s.kernel Y) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let R_s : D × D ⥤ D := CategoryTheory.Prod.snd D D
  let L_s : D ⥤ D × D := sectR (0 : D) D
  let adjFst : sectL D (0 : D) ⊣ CategoryTheory.Prod.fst D D :=
    mkOfUnitCounit
      { unit := { app A := 𝟙 A
                  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
        counit := { app X := (𝟙 X.1, 0)
                    naturality _ _ _ := hom_ext
                      ((Category.comp_id _).trans (Category.id_comp _).symm)
                      ((isZero_zero D).eq_of_src _ _) }
        left_triangle := NatTrans.ext (funext fun A ↦ hom_ext
          ((Category.id_comp _).trans (Category.id_comp (𝟙 A))) ((isZero_zero D).eq_of_src _ _))
        right_triangle := NatTrans.ext (funext fun X ↦
          (Category.id_comp _).trans (Category.id_comp (𝟙 X.1))) }
  let adjSnd : L_s ⊣ R_s :=
    mkOfUnitCounit
      { unit := { app B := 𝟙 B
                  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
        counit := { app X := (0, 𝟙 X.2)
                    naturality _ _ _ := hom_ext ((isZero_zero D).eq_of_src _ _)
                      ((Category.comp_id _).trans (Category.id_comp _).symm) }
        left_triangle := NatTrans.ext (funext fun B ↦ hom_ext
          ((isZero_zero D).eq_of_src _ _) ((Category.id_comp _).trans (Category.id_comp (𝟙 B))))
        right_triangle := NatTrans.ext (funext fun X ↦
          (Category.id_comp _).trans (Category.id_comp (𝟙 X.2))) }
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  let shiftNeg2 : D ≌ D := shiftEquiv D (-2 : ℤ)
  let : CommShift shiftNeg2.functor ℤ := TauCeti.shiftFunctorCommShift D (-2 : ℤ)
  have : shiftNeg2.functor.IsTriangulated := shiftFunctor_isTriangulated D (-2 : ℤ)
  let idEq : D ≌ D := .refl
  let T_E' : D × D ≌ D × D := shiftNeg2.prod idEq
  let R_j : D ⥤ D := 0
  have hExcess' : ∀ F : D,
      ∃ (u : ((orlovBlowupFunctor (𝟭 D) (sectL D (0 : D)) T_E'.functor).obj F)⟦(2 : ℤ)⟧ ⟶
          (untwistedBlowupFunctor (𝟭 D) (sectL D (0 : D))).obj F)
        (v : (untwistedBlowupFunctor (𝟭 D) (sectL D (0 : D))).obj F ⟶ L_s.obj (R_j.obj F))
        (w : L_s.obj (R_j.obj F) ⟶
          (((orlovBlowupFunctor (𝟭 D) (sectL D (0 : D))
            T_E'.functor).obj F)⟦(2 : ℤ)⟧)⟦(1 : ℤ)⟧),
        Triangle.mk u v w ∈ distTriang (D × D) := fun F ↦ by
    let e1 : (F⟦(-2 : ℤ)⟧)⟦(2 : ℤ)⟧ ≅ F := (shiftEquiv D (2 : ℤ)).counitIso.app F
    let u : (F⟦(-2 : ℤ)⟧, (0 : D))⟦(2 : ℤ)⟧ ⟶ (F, (0 : D)) := (e1.hom, 0)
    have hu1 : IsIso ((CategoryTheory.Prod.fst D D).map u) := inferInstanceAs (IsIso e1.hom)
    have hu2 : IsIso ((CategoryTheory.Prod.snd D D).map u) :=
      ⟨⟨0, ((shiftFunctor D (2 : ℤ)).map_isZero (isZero_zero D)).eq_of_src _ _,
        (isZero_zero D).eq_of_src _ _⟩⟩
    exact ⟨u, 0, 0, ⟨(Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero D)).mpr hu1,
      (Triangle.distinguished_iff_of_isZero₃ _ (Functor.zero_obj F)).mpr hu2⟩⟩
  let adjId : 𝟭 D ⊣ 𝟭 D := .id
  exact ⟨⟨orlovBlowupEquiv adjId adjFst adjSnd T_E' shiftNeg2.functor (Iso.refl _) R_j
      (fun F ↦ ⟨0, 0, 0, contractible_distinguished F, isZero_zero D⟩)
      (fun _ ↦ isZero_zero D) hExcess' (fun _ hK _ ↦ hK)
      (fun M h2 h1 ↦ (IsZero.iff_id_eq_zero M).mpr
        (hom_ext (h1.eq_of_src _ _) (h2.eq_of_src _ _)))⟩,
    ⟨(Q0, 0), isZero_zero D, fun hZ ↦ not_isZero_singleFunctor_rat 0
      ((CategoryTheory.Prod.fst D D).map_isZero hZ)⟩,
    ⟨(0, Q0), not_isZero_singleFunctor_rat 0⟩⟩

end OrlovConcreteWitness

end Functor

end CategoryTheory

/-! ### 2. Scheme blow-up square, exceptional support, and Cartier triviality -/

namespace AlgebraicGeometry

universe u

namespace Scheme.IdealSheafData

variable {Z Z' : Scheme.{u}} (I : Z.IdealSheafData) (π : Z' ⟶ Z)

/-- Canonical exceptional projection `(I.comap π).subscheme ⟶ I.subscheme`. -/
@[expose]
noncomputable def exceptionalProj : (I.comap π).subscheme ⟶ I.subscheme :=
  (I.comap π).subschemeMap I π (I.le_map_comap π)

/-- Commutativity $\pi \circ \zeta = j \circ p$ of the scheme-theoretic blow-up square. -/
@[simp, grind =, reassoc]
theorem subschemeι_comp_eq_exceptionalProj_subschemeι :
    (I.comap π).subschemeι ≫ π = exceptionalProj I π ≫ I.subschemeι :=
  ((I.comap π).subschemeMap_subschemeι I π (I.le_map_comap π)).symm

/-- Properness of `exceptionalProj I I.blowupToBase` when `[I.sheaf.IsFiniteType]`. -/
theorem isProper_exceptionalProj_blowupToBase [I.sheaf.IsFiniteType] :
    IsProper (exceptionalProj I I.blowupToBase) := by
  have : IsProper I.blowupToBase := I.isProper_blowupToBase I.fg_ideal_of_isFiniteType_sheaf
  have : IsProper (exceptionalProj I I.blowupToBase ≫ I.subschemeι) := by
    rw [← subschemeι_comp_eq_exceptionalProj_subschemeι I I.blowupToBase]
    infer_instance
  exact IsProper.of_comp (exceptionalProj I I.blowupToBase) I.subschemeι

/-- Properness instance for `exceptionalProj I I.blowupToBase` when `[I.sheaf.IsFiniteType]`. -/
instance instIsProperExceptionalProjBlowupToBase [I.sheaf.IsFiniteType] :
    IsProper (exceptionalProj I I.blowupToBase) :=
  isProper_exceptionalProj_blowupToBase I

/-- Canonical isomorphism $\pi_* \circ \zeta_* \cong j_* \circ p_*$ of module pushforwards. -/
@[expose]
noncomputable def exceptionalSquarePushforwardIso :
    Scheme.Modules.pushforward (I.comap π).subschemeι ⋙ Scheme.Modules.pushforward π ≅
      Scheme.Modules.pushforward (exceptionalProj I π) ⋙
        Scheme.Modules.pushforward I.subschemeι :=
  Scheme.Modules.pushforwardComp (I.comap π).subschemeι π ≪≫
    Scheme.Modules.pushforwardCongr (subschemeι_comp_eq_exceptionalProj_subschemeι I π) ≪≫
    (Scheme.Modules.pushforwardComp (exceptionalProj I π) I.subschemeι).symm

end Scheme.IdealSheafData

section ExceptionalSupportAndBlowupNull

section ExceptionalSupport

variable {Z Z' : Scheme.{u}} (π : Z' ⟶ Z) (I : Z.IdealSheafData) [HasDerivedCategory Z'.Modules]
  [HasDerivedCategory (π ⁻¹ᵁ I.support.compl).toScheme.Modules]

/-- The **exceptional-support subcategory** $D_{V(\mathcal{I}')}(\mathcal{O}_{Z'}) :=
\mathcal{C}_{u^*} \subseteq D(\mathcal{O}_{Z'})$ along `(π ⁻¹ᵁ I.support.compl).ι`. -/
@[expose]
noncomputable def exceptionalSupportSubcategory : ObjectProperty (DerivedCategory Z'.Modules) :=
  ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ I.support.compl).ι).mapDerivedCategory).kernel

/-- Membership criterion for `exceptionalSupportSubcategory π I` via vanishing on the complement
open subscheme `(π ⁻¹ᵁ I.support.compl)`. -/
@[simp, grind =]
lemma mem_exceptionalSupportSubcategory_iff (K : DerivedCategory Z'.Modules) :
    exceptionalSupportSubcategory π I K ↔
      IsZero (((Scheme.Modules.restrictFunctor
        (π ⁻¹ᵁ I.support.compl).ι).mapDerivedCategory).obj K) := Iff.rfl

/-- Thick triangulated subcategory instance on `exceptionalSupportSubcategory π I`. -/
instance instIsThickExceptionalSupportSubcategory : (exceptionalSupportSubcategory π I).IsThick :=
  by dsimp only [exceptionalSupportSubcategory]; infer_instance

end ExceptionalSupport

section BlowupNullPlus

variable {Z Z' : Scheme.{u}} (π : Z' ⟶ Z) [HasDerivedCategory Z'.Modules]
  [HasDerivedCategory Z.Modules]

/-- The **bounded-below blow-up null category** $\mathcal{C}_\pi^+ := \mathcal{C}_{\mathbf{R}\pi_*}
\subseteq D^+(\mathcal{O}_{Z'})$, realized as `π.derivedPushforwardPlus.kernel`. -/
@[expose]
noncomputable def blowupNullPlus : ObjectProperty (DerivedCategory.Plus Z'.Modules) :=
  π.derivedPushforwardPlus.kernel

/-- Membership criterion for `blowupNullPlus π` via vanishing under `π.derivedPushforwardPlus`. -/
@[simp, grind =]
lemma mem_blowupNullPlus_iff (K : DerivedCategory.Plus Z'.Modules) :
    blowupNullPlus π K ↔ IsZero (π.derivedPushforwardPlus.obj K) := Iff.rfl

/-- Thick triangulated subcategory instance on `blowupNullPlus π`. -/
instance instIsThickBlowupNullPlus : (blowupNullPlus π).IsThick := by
  dsimp only [blowupNullPlus]; infer_instance

end BlowupNullPlus

private lemma isZero_mapDerivedCategory_singleFunctor {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] (F : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {M : C₁}
    (hM : IsZero (F.obj M)) (n : ℤ) :
    IsZero (F.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C₁ n).obj M)) := by
  let K := (CochainComplex.singleFunctor C₁ n).obj M
  have hFK : IsZero ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [IsZero.iff_id_eq_zero]
    ext m
    by_cases hmn : m = n
    · subst hmn
      exact (hM.of_iso (F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) m M))).eq_of_src _ _
    · exact (F.map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) n M m hmn)).eq_of_src _ _
  exact (DerivedCategory.Q.map_isZero hFK).of_iso
    (F.mapDerivedCategory.mapIso ((DerivedCategory.singleFunctorIsoCompQ C₁ n).app M) ≪≫
      F.mapDerivedCategoryFactors.app K)

private lemma mem_exceptionalSupportSubcategory_single_pushforward {Z Z' : Scheme.{u}} (π : Z' ⟶ Z)
    (I : Z.IdealSheafData) [HasDerivedCategory Z'.Modules]
    [HasDerivedCategory (π ⁻¹ᵁ I.support.compl).toScheme.Modules]
    (G : (I.comap π).subscheme.Modules) :
    exceptionalSupportSubcategory π I ((DerivedCategory.singleFunctor Z'.Modules 0).obj
      ((Scheme.Modules.pushforward (I.comap π).subschemeι).obj G)) := by
  refine isZero_mapDerivedCategory_singleFunctor
    (Scheme.Modules.restrictFunctor (π ⁻¹ᵁ I.support.compl).ι) ?_ 0
  rw [IsZero.iff_id_eq_zero]
  ext W s
  have hbot : (I.comap π).subschemeι ⁻¹ᵁ ((π ⁻¹ᵁ I.support.compl).ι ''ᵁ W) = ⊥ := by
    ext z
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hz
    have hmemE : (I.comap π).subschemeι z ∈ ((I.comap π).support : Set Z') := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.support_comap] at hmemE
    have hle := Scheme.Hom.image_le_opensRange (π ⁻¹ᵁ I.support.compl).ι W
    rw [Scheme.Opens.opensRange_ι] at hle
    exact hle hz hmemE
  have hsubG : Subsingleton Γ(G, (I.comap π).subschemeι ⁻¹ᵁ ((π ⁻¹ᵁ I.support.compl).ι ''ᵁ W)) :=
    by rw [hbot]; exact Module.subsingleton Γ((I.comap π).subscheme, ⊥) _
  have : Subsingleton Γ((Scheme.Modules.pushforward (I.comap π).subschemeι).obj G,
      (π ⁻¹ᵁ I.support.compl).ι ''ᵁ W) := hsubG
  exact (Scheme.Modules.restrictAppIso (π ⁻¹ᵁ I.support.compl).ι
    ((Scheme.Modules.pushforward (I.comap π).subschemeι).obj G)
    W).addCommGroupIsoToAddEquiv.toEquiv.subsingleton.elim _ _

/-- Every shifted pushforward `(ζ_* G)[0]⟦n⟧` lies in `exceptionalSupportSubcategory π I`. -/
theorem shift_singleFunctor_pushforward_mem_exceptionalSupportSubcategory {Z Z' : Scheme.{u}}
    (π : Z' ⟶ Z) (I : Z.IdealSheafData) [HasDerivedCategory Z'.Modules]
    [HasDerivedCategory (π ⁻¹ᵁ I.support.compl).toScheme.Modules]
    (G : (I.comap π).subscheme.Modules) (n : ℤ) :
    exceptionalSupportSubcategory π I (((DerivedCategory.singleFunctor Z'.Modules 0).obj
      ((Scheme.Modules.pushforward (I.comap π).subschemeι).obj G))⟦n⟧) :=
  (exceptionalSupportSubcategory π I).le_shift n _
    (mem_exceptionalSupportSubcategory_single_pushforward π I G)

end ExceptionalSupportAndBlowupNull

section AffinePlaneBlowupWitness

/-- Ideal sheaf of the origin $V(X_0, X_1) \subseteq \mathbb{A}^2_K$ over a field `K`. -/
@[expose]
noncomputable def originAffinePlaneIdealSheaf (K : Type u) [Field K] :
    (Spec (.of (MvPolynomial (Fin 2) K))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K))).map
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) K))).inv.hom)

private lemma nonempty_exceptionalDivisor_and_compl_originAffinePlane (K : Type u) [Field K] :
    Nonempty (((originAffinePlaneIdealSheaf K).comap
        (originAffinePlaneIdealSheaf K).blowupToBase).subscheme) ∧
      Nonempty (((originAffinePlaneIdealSheaf K).blowupToBase ⁻¹ᵁ
        (originAffinePlaneIdealSheaf K).support.compl).toScheme) := by
  let φ : MvPolynomial (Fin 2) K →+* Polynomial K :=
    (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0)).toRingHom
  let f : Spec (.of (Polynomial K)) ⟶ Spec (.of (MvPolynomial (Fin 2) K)) :=
    Spec.map (CommRingCat.ofHom φ)
  have hmap : (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 2) K))).map φ = Ideal.span {Polynomial.X} := by
    rw [Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw1
      · simp [φ]
      · rw [Set.mem_singleton_iff.mp hw1]
        simp [φ]
    · rintro _ hmem
      rw [Set.mem_singleton_iff.mp hmem]
      exact Ideal.subset_span ⟨MvPolynomial.X 0, Set.mem_insert _ _, by simp [φ]⟩
  have hCartier : ((originAffinePlaneIdealSheaf K).comap f).IsEffectiveCartier := by
    rw [originAffinePlaneIdealSheaf, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
      CommRingCat.hom_ofHom, hmap, Ideal.map_span, Set.image_singleton]
    have hReg : IsSMulRegular Γ(Spec (.of (Polynomial K)), ⊤)
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) :=
      (TauCeti.isSMulRegular_map_iff
        (Scheme.ΓSpecIso (.of (Polynomial K))).symm.commRingCatIsoToRingEquiv Polynomial.X).mpr
        (mul_right_injective₀ Polynomial.X_ne_zero)
    have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop
      (𝟙 (Spec (.of (Polynomial K)))) hReg
    rwa [Scheme.Hom.id_appTop] at h
  have hpt_comap : ∀ c : K, (originAffinePlaneIdealSheaf K).comap
      ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫
        (originAffinePlaneIdealSheaf K).blowupLift f hCartier) ≫
        (originAffinePlaneIdealSheaf K).blowupToBase) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {c}).map (Scheme.ΓSpecIso (.of K)).inv.hom) := fun c ↦ by
    rw [Category.assoc, (originAffinePlaneIdealSheaf K).blowupLift_blowupToBase f hCartier,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, originAffinePlaneIdealSheaf,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      ← Ideal.map_map, hmap, Ideal.map_span, Set.image_singleton, Polynomial.coe_evalRingHom,
      Polynomial.eval_X]
  obtain ⟨pt⟩ := (inferInstance : Nonempty (Spec (.of K)))
  let h₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
    (originAffinePlaneIdealSheaf K).blowupLift f hCartier
  let h₁ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : K))) ≫
    (originAffinePlaneIdealSheaf K).blowupLift f hCartier
  refine ⟨?_, ?_⟩
  · have hpt : pt ∈ ((((originAffinePlaneIdealSheaf K).comap
        (originAffinePlaneIdealSheaf K).blowupToBase).comap h₀).support : Set (Spec (.of K))) := by
      rw [← Scheme.IdealSheafData.comap_comp, hpt_comap 0, Ideal.span_singleton_zero, Ideal.map_bot,
        (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff _).mpr rfl,
        Scheme.IdealSheafData.support_bot]
      trivial
    rw [Scheme.IdealSheafData.support_comap] at hpt
    have hmem : h₀ pt ∈ (((originAffinePlaneIdealSheaf K).comap
        (originAffinePlaneIdealSheaf K).blowupToBase).support : Set _) := hpt
    rw [← Scheme.IdealSheafData.range_subschemeι] at hmem
    obtain ⟨z, _⟩ := hmem
    exact ⟨z⟩
  · have hnot : pt ∉ (((originAffinePlaneIdealSheaf K).comap
        (h₁ ≫ (originAffinePlaneIdealSheaf K).blowupToBase)).support : Set (Spec (.of K))) := by
      rw [hpt_comap 1, Ideal.span_singleton_one, Ideal.map_top,
        (Scheme.IdealSheafData.ext_of_isAffine (by simp) :
          Scheme.IdealSheafData.ofIdealTop (⊤ : Ideal Γ(Spec (.of K), ⊤)) = ⊤),
        Scheme.IdealSheafData.support_top]
      exact Set.notMem_empty pt
    rw [Scheme.IdealSheafData.support_comap] at hnot
    exact ⟨⟨h₁ pt, hnot⟩⟩

private lemma not_one_eq_zero_top_of_nonempty (X : Scheme.{u}) [Nonempty X]
    (h10 : (1 : Γ(X, ⊤)) = 0) : False := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact one_ne_zero (by rw [← map_one (X.presheaf.germ ⊤ x trivial).hom, h10, map_zero])

private lemma not_isZero_singleFunctor_of_not_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {M : C} (hM : ¬ IsZero M) (n : ℤ) :
    ¬ IsZero ((DerivedCategory.singleFunctor C n).obj M) := fun hZ ↦
  hM <| (IsZero.iff_id_eq_zero M).mpr <| (DerivedCategory.singleFunctor C n).map_injective <|
    ((DerivedCategory.singleFunctor C n).map_id M).trans
      ((hZ.eq_of_src _ _).trans ((DerivedCategory.singleFunctor C n).map_zero M M).symm)

/-- **Positive theorem on $\mathrm{Bl}_{(X_0, X_1)}(\mathbb{A}^2_K) \to \mathbb{A}^2_K$**: over any
field `K`, $(\zeta_* \mathcal{O}_E)[0] \in D_E(\mathcal{O}_B)$ is non-zero. -/
theorem exceptionalStructureObj_mem_and_not_isZero_originAffinePlane (K : Type u) [Field K]
    [HasDerivedCategory (originAffinePlaneIdealSheaf K).blowup.Modules]
    [HasDerivedCategory (((originAffinePlaneIdealSheaf K).blowupToBase ⁻¹ᵁ
      (originAffinePlaneIdealSheaf K).support.compl).toScheme.Modules)] :
    let I := originAffinePlaneIdealSheaf K
    let E := (I.comap I.blowupToBase).subscheme
    let ζO := ((DerivedCategory.singleFunctor I.blowup.Modules 0).obj
      ((Scheme.Modules.pushforward (I.comap I.blowupToBase).subschemeι).obj
        (SheafOfModules.unit E.ringCatSheaf)))
    exceptionalSupportSubcategory I.blowupToBase I ζO ∧ ¬ IsZero ζO := by
  let I := originAffinePlaneIdealSheaf K
  let E := (I.comap I.blowupToBase).subscheme
  have := (nonempty_exceptionalDivisor_and_compl_originAffinePlane K).1
  refine ⟨mem_exceptionalSupportSubcategory_single_pushforward I.blowupToBase I _,
    not_isZero_singleFunctor_of_not_isZero (fun hZ ↦ ?_) 0⟩
  let M := (Scheme.Modules.pushforward (I.comap I.blowupToBase).subschemeι).obj
    (SheafOfModules.unit E.ringCatSheaf)
  exact not_one_eq_zero_top_of_nonempty E
    (congrArg (fun φ : M ⟶ M ↦ (φ.val.app (Opposite.op ⊤) (1 : Γ(E, ⊤)) : Γ(E, ⊤)))
      (hZ.eq_of_src (𝟙 M) 0))

/-- **Negative theorem on $\mathrm{Bl}_{(X_0, X_1)}(\mathbb{A}^2_K) \to \mathbb{A}^2_K$**: over any
field `K`, $\mathcal{O}_B[0]$ does not belong to `exceptionalSupportSubcategory`. -/
theorem not_structureObj_mem_exceptionalSupportSubcategory_originAffinePlane (K : Type u) [Field K]
    [HasDerivedCategory (originAffinePlaneIdealSheaf K).blowup.Modules]
    [HasDerivedCategory (((originAffinePlaneIdealSheaf K).blowupToBase ⁻¹ᵁ
      (originAffinePlaneIdealSheaf K).support.compl).toScheme.Modules)] :
    ¬ exceptionalSupportSubcategory (originAffinePlaneIdealSheaf K).blowupToBase
      (originAffinePlaneIdealSheaf K)
      ((DerivedCategory.singleFunctor (originAffinePlaneIdealSheaf K).blowup.Modules 0).obj
        (SheafOfModules.unit (originAffinePlaneIdealSheaf K).blowup.ringCatSheaf)) := fun hZ ↦ by
  let I := originAffinePlaneIdealSheaf K
  let U := (I.blowupToBase ⁻¹ᵁ I.support.compl).toScheme
  have := (nonempty_exceptionalDivisor_and_compl_originAffinePlane K).2
  rw [mem_exceptionalSupportSubcategory_iff] at hZ
  let R := Scheme.Modules.restrictFunctor (I.blowupToBase ⁻¹ᵁ I.support.compl).ι
  let K₀ := (CochainComplex.singleFunctor I.blowup.Modules 0).obj
    (SheafOfModules.unit I.blowup.ringCatSheaf)
  have hQ := hZ.of_iso ((R.mapDerivedCategory.mapIso
    ((DerivedCategory.singleFunctorIsoCompQ I.blowup.Modules 0).app
      (SheafOfModules.unit I.blowup.ringCatSheaf)) ≪≫ R.mapDerivedCategoryFactors.app K₀).symm)
  have hSingle : IsZero ((DerivedCategory.singleFunctor U.Modules 0).obj
      (SheafOfModules.unit U.ringCatSheaf)) :=
    (hQ.of_iso (((DerivedCategory.singleFunctorIsoCompQ U.Modules 0).app
        (R.obj (SheafOfModules.unit I.blowup.ringCatSheaf))) ≪≫
      DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex R (.up ℤ) 0).app
        (SheafOfModules.unit I.blowup.ringCatSheaf)).symm)).of_iso
      ((DerivedCategory.singleFunctor U.Modules 0).mapIso
        (Scheme.Modules.restrictUnitIso (I.blowupToBase ⁻¹ᵁ I.support.compl).ι).symm)
  refine not_isZero_singleFunctor_of_not_isZero (C := U.Modules) (fun hU ↦ ?_) 0 hSingle
  let MU : U.Modules := SheafOfModules.unit U.ringCatSheaf
  have hid : (𝟙 MU : MU ⟶ MU) = 0 := hU.eq_of_src _ _
  exact not_one_eq_zero_top_of_nonempty U
    (congrArg (fun φ : MU ⟶ MU ↦ (φ.val.app (Opposite.op ⊤) (1 : Γ(U, ⊤)) : Γ(U, ⊤))) hid)

end AffinePlaneBlowupWitness

section CartierTriviality

/-- When `π : Z' ⟶ Z` is an isomorphism of schemes, `blowupNullPlus π = Limits.IsZero`. -/
theorem blowupNullPlus_eq_isZero_of_isIso {Z' Z : Scheme.{u}}
    [HasDerivedCategory Z'.Modules] [HasDerivedCategory Z.Modules] (π : Z' ⟶ Z) [IsIso π] :
    blowupNullPlus π = IsZero (C := DerivedCategory.Plus Z'.Modules) := by
  let Φ : Z'.Modules ≌ Z.Modules := CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward π)
    (Scheme.Modules.pushforward (inv π))
    ((Scheme.Modules.pushforwardId Z').symm ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id π).symm ≪≫
      (Scheme.Modules.pushforwardComp π (inv π)).symm)
    (Scheme.Modules.pushforwardComp (inv π) π ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id π) ≪≫ Scheme.Modules.pushforwardId Z)
  have : Φ.functor.Additive := inferInstanceAs (Scheme.Modules.pushforward π).Additive
  have : Φ.inverse.Additive := inferInstanceAs (Scheme.Modules.pushforward (inv π)).Additive
  ext E
  rw [mem_blowupNullPlus_iff, Scheme.Hom.derivedPushforwardPlus_def]
  refine ⟨fun hE ↦ ?_, (Scheme.Modules.pushforward π).rightDerivedFunctorPlus.map_isZero⟩
  obtain ⟨n, hn⟩ := E.2
  have : E.IsGE n := (E.isGE_ι_obj_iff n).mp hn
  obtain ⟨L, _, ⟨eL⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso E n
  let IL := (InjectiveObject.ι Z'.Modules).mapCochainComplexPlus.obj L
  have hQFL := (hE.of_iso (Φ.functor.rightDerivedFunctorPlus.mapIso eL)).of_iso
    (asIso (Φ.functor.rightDerivedFunctorPlusUnit.app IL))
  have hMapIL := ((DerivedCategory.Plus.ι.map_isZero hQFL).of_iso
    ((DerivedCategory.Plus.QCompιIso Z.Modules).symm.app
      (Φ.functor.mapCochainComplexPlus.obj IL))).of_iso
    (Φ.functor.mapDerivedCategoryFactors.app IL.obj)
  let eComp : Φ.functor.mapDerivedCategory ⋙ Φ.inverse.mapDerivedCategory ≅
      𝟭 (DerivedCategory Z'.Modules) :=
    Functor.mapDerivedCategoryCompIso Φ.functor Φ.inverse ≪≫
      Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso Z'.Modules (.up ℤ)) _ _ _ _
        (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex Φ.unitIso.symm (.up ℤ))
          DerivedCategory.Q) ≪≫ Functor.mapDerivedCategoryIdIso Z'.Modules
  have hE1 : IsZero (DerivedCategory.Plus.ι.obj E) :=
    ((Φ.inverse.mapDerivedCategory.map_isZero hMapIL).of_iso (eComp.symm.app _)).of_iso
      (((DerivedCategory.Plus.QCompιIso Z'.Modules).symm.app IL) ≪≫
        DerivedCategory.Plus.ι.mapIso eL).symm
  exact (IsZero.iff_id_eq_zero E).mpr
    (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).mp hE1))

/-- **Cartier blow-up null triviality**: when `I : Z.IdealSheafData` is an effective Cartier
divisor, `blowupNullPlus I.blowupToBase` consists strictly of zero objects. -/
theorem blowupNullPlus_blowupToBase_eq_isZero_of_isEffectiveCartier {Z : Scheme.{u}}
    {I : Z.IdealSheafData} [HasDerivedCategory I.blowup.Modules] [HasDerivedCategory Z.Modules]
    (hI : I.IsEffectiveCartier) :
    blowupNullPlus I.blowupToBase = IsZero (C := DerivedCategory.Plus I.blowup.Modules) :=
  have := I.isIso_blowupToBase_iff.mpr hI
  blowupNullPlus_eq_isZero_of_isIso I.blowupToBase

end CartierTriviality

end AlgebraicGeometry

/-! ### 3. Faithful $t$-exactness, discrepancy cone, and Van den Bergh's $0$-perverse single tilt -/

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [CommShift F ℤ] [F.IsTriangulated]
  [F.Faithful] (tC : TStructure C) (tD : TStructure D) [F.TExact tC tD]

/-- A faithful shift-commuting $t$-exact functor `F : C ⥤ D` preserves and reflects $t^{\le n}$. -/
theorem TExact.isLE_iff_of_faithful (X : C) (n : ℤ) : tD.IsLE (F.obj X) n ↔ tC.IsLE X n := by
  refine ⟨fun hFX ↦ ?_, fun _ ↦ F.isLE_obj tC tD X n⟩
  rw [tC.isLE_iff_orthogonal n (n + 1) (by lia)]
  intro Y f _
  exact F.map_injective ((tD.zero_of_isLE_of_isGE (F.map f) n (n + 1) (by lia) hFX
    (F.isGE_obj tC tD Y (n + 1))).trans (F.map_zero _ _).symm)

/-- A faithful shift-commuting $t$-exact functor `F : C ⥤ D` preserves and reflects $t^{\ge n}$. -/
theorem TExact.isGE_iff_of_faithful (X : C) (n : ℤ) : tD.IsGE (F.obj X) n ↔ tC.IsGE X n := by
  refine ⟨fun hFX ↦ ?_, fun _ ↦ F.isGE_obj tC tD X n⟩
  rw [tC.isGE_iff_orthogonal (n - 1) n (by lia)]
  intro Y f _
  exact F.map_injective ((tD.zero_of_isLE_of_isGE (F.map f) (n - 1) n (by lia)
    (F.isLE_obj tC tD Y (n - 1)) hFX).trans (F.map_zero _ _).symm)

/-- A faithful shift-commuting $t$-exact functor `F : C ⥤ D` preserves and reflects the heart. -/
theorem TExact.heart_iff_of_faithful (X : C) : tD.heart (F.obj X) ↔ tC.heart X := by
  rw [tD.mem_heart_iff, tC.mem_heart_iff, TExact.isLE_iff_of_faithful F tC tD X 0,
    TExact.isGE_iff_of_faithful F tC tD X 0]

end Functor

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L R : C ⥤ D} {G : D ⥤ C}

/-- Comparison natural transformation $\tau : L \to R$ in `L ⊣ G ⊣ R` when `IsIso adj₁.unit`. -/
@[expose]
noncomputable def adjointTripleComparison (adj₁ : L ⊣ G) (adj₂ : G ⊣ R) [IsIso adj₁.unit] :
    L ⟶ R where
  app A := adj₂.unit.app (L.obj A) ≫ R.map (inv (adj₁.unit.app A))
  naturality A B f := by
    dsimp
    rw [reassoc_of% adj₂.unit.naturality (L.map f), Category.assoc,
      ← R.map_comp, ← R.map_comp]
    congr 2
    have hnat : f ≫ adj₁.unit.app B = adj₁.unit.app A ≫ G.map (L.map f) := adj₁.unit.naturality f
    rw [← cancel_epi (adj₁.unit.app A), ← Category.assoc, ← hnat,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]

/-- Component formula for `adjointTripleComparison adj₁ adj₂` at an object `A : C`. -/
@[simp, grind =]
lemma adjointTripleComparison_app (adj₁ : L ⊣ G) (adj₂ : G ⊣ R) [IsIso adj₁.unit]
    (A : C) : (adjointTripleComparison adj₁ adj₂).app A =
      adj₂.unit.app (L.obj A) ≫ R.map (inv (adj₁.unit.app A)) := rfl

/-- In `L ⊣ G ⊣ R` with invertible `adj₁.unit` and `adj₂.counit`, `G` inverts `τ_A`. -/
theorem isIso_map_adjointTripleComparison_app (adj₁ : L ⊣ G) (adj₂ : G ⊣ R)
    [IsIso adj₁.unit] [IsIso adj₂.counit] (A : C) :
    IsIso (G.map ((adjointTripleComparison adj₁ adj₂).app A)) := by
  have hcomp : G.map ((adjointTripleComparison adj₁ adj₂).app A) ≫ adj₂.counit.app A =
      inv (adj₁.unit.app A) := by
    rw [adjointTripleComparison_app, G.map_comp, Category.assoc]
    have hnat : G.map (R.map (inv (adj₁.unit.app A))) ≫ adj₂.counit.app A =
        adj₂.counit.app (G.obj (L.obj A)) ≫ inv (adj₁.unit.app A) :=
      adj₂.counit.naturality (inv (adj₁.unit.app A))
    rw [hnat, ← Category.assoc, adj₂.left_triangle_components, Category.id_comp]
  have : IsIso (G.map ((adjointTripleComparison adj₁ adj₂).app A) ≫ adj₂.counit.app A) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (adj₂.counit.app A)

/-- **Discrepancy cone nullity**: in `L ⊣ G ⊣ R` with invertible `adj₁.unit` and `adj₂.counit`,
the cone `Q` of `(adjointTripleComparison adj₁ adj₂).app A` lies in `G.kernel`. -/
theorem mem_kernel_of_adjointTripleComparison_triangle [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (adj₁ : L ⊣ G) (adj₂ : G ⊣ R)
    [IsIso adj₁.unit] [IsIso adj₂.counit] [CommShift G ℤ] [G.IsTriangulated]
    (A : C) {Q : D} (ψ : R.obj A ⟶ Q) (δ : Q ⟶ (L.obj A)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((adjointTripleComparison adj₁ adj₂).app A) ψ δ ∈ distTriang D) :
    G.kernel Q :=
  (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hT)).mpr
    (isIso_map_adjointTripleComparison_app adj₁ adj₂ A)

end Adjunction

namespace Triangulated

section PerverseSingleTilt

variable {D_X D_Z D_C : Type*} [Category* D_X] [Category* D_Z] [Category* D_C]
  [Preadditive D_Z] [Preadditive D_C] [HasZeroObject D_Z] [HasZeroObject D_C]
  [HasShift D_Z ℤ] [HasShift D_C ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [∀ n : ℤ, (shiftFunctor D_C n).Additive]
  [Pretriangulated D_Z] [Pretriangulated D_C]
  (t_C : TStructure D_C) (t_Z : TStructure D_Z) (ι_star : D_X ⥤ D_C) (R_φ : D_X ⥤ D_Z)

/-- **Glued $0$-perverse lower aisle** $t_{\mathrm{Per}}^{\le n} := \{E \in \mathcal{D}_X \mid
\iota^* E \in t_C^{\le n} \text{ and } R_\phi E \in t_Z^{\le n}\}$. -/
@[expose]
def perverseGluedLE (n : ℤ) : ObjectProperty D_X :=
  fun E ↦ t_C.le n (ι_star.obj E) ∧ t_Z.le n (R_φ.obj E)

/-- Membership criterion for `perverseGluedLE t_C t_Z ι_star R_φ n` in terms of `t_C.IsLE` and
`t_Z.IsLE`. -/
@[grind =]
lemma mem_perverseGluedLE_iff (n : ℤ) (E : D_X) :
    perverseGluedLE t_C t_Z ι_star R_φ n E ↔ t_C.IsLE (ι_star.obj E) n ∧ t_Z.IsLE (R_φ.obj E) n :=
  and_congr (t_C.le_iff_isLE _ _) (t_Z.le_iff_isLE _ _)

end PerverseSingleTilt

section PerverseTiltInclusions

variable {D_X D_Z D_C : Type*} [Category* D_X] [Category* D_Z] [Category* D_C]
  [Preadditive D_X] [Preadditive D_Z] [Preadditive D_C]
  [HasZeroObject D_X] [HasZeroObject D_Z] [HasZeroObject D_C]
  [HasShift D_X ℤ] [HasShift D_Z ℤ] [HasShift D_C ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [∀ n : ℤ, (shiftFunctor D_Z n).Additive]
  [∀ n : ℤ, (shiftFunctor D_C n).Additive]
  [Pretriangulated D_X] [Pretriangulated D_Z] [Pretriangulated D_C]
  (t_X : TStructure D_X) (t_C : TStructure D_C) (t_Z : TStructure D_Z) (ι_star : D_X ⥤ D_C)

/-- **First single-tilt inclusion** $t_{\mathrm{Per}}^{\le 0} \subseteq t_X^{\le 0}$. -/
theorem perverseGluedLE_zero_le (ι_push : D_C ⥤ D_X)
    [CommShift ι_push ℤ] [ι_push.IsTriangulated] [ι_push.RightTExact t_C t_X]
    (L_φ : D_Z ⥤ D_X) (R_φ : D_X ⥤ D_Z)
    (hLφ0 : ∀ A : D_Z, t_Z.IsLE A 0 → t_X.IsLE (L_φ.obj A) 0)
    (hLoc : ∀ E : D_X, ∃ (u : L_φ.obj (R_φ.obj E) ⟶ E) (v : E ⟶ ι_push.obj (ι_star.obj E))
      (w : ι_push.obj (ι_star.obj E) ⟶ (L_φ.obj (R_φ.obj E))⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang D_X) :
    perverseGluedLE t_C t_Z ι_star R_φ 0 ≤ t_X.le 0 := by
  intro E hE
  rw [t_X.le_iff_isLE]
  rcases (mem_perverseGluedLE_iff t_C t_Z ι_star R_φ 0 E).mp hE with ⟨hIota, hRφ⟩
  have : t_C.IsLE (ι_star.obj E) 0 := hIota
  rcases hLoc E with ⟨u, v, w, hT⟩
  exact t_X.isLE₂ (Triangle.mk u v w) hT 0
    (hLφ0 (R_φ.obj E) hRφ) (ι_push.isLE_obj t_C t_X (ι_star.obj E) 0)

/-- **Second single-tilt inclusion** $t_X^{\le 0} \subseteq t_{\mathrm{Per}}^{\le 1}$ from explicit
amplitude bounds `R_φ(t_X^{≤ 0}) ⊆ t_Z^{≤ 1}` and `ι^*(t_X^{≤ 0}) ⊆ t_C^{≤ 1}`. -/
theorem le_perverseGluedLE_one (R_φ : D_X ⥤ D_Z)
    (hRφ : ∀ E : D_X, t_X.IsLE E 0 → t_Z.IsLE (R_φ.obj E) 1)
    (hIota : ∀ E : D_X, t_X.IsLE E 0 → t_C.IsLE (ι_star.obj E) 1) :
    t_X.le 0 ≤ perverseGluedLE t_C t_Z ι_star R_φ 1 := fun E hE ↦
  have hE0 := (t_X.le_iff_isLE E 0).mp hE
  (mem_perverseGluedLE_iff t_C t_Z ι_star R_φ 1 E).mpr ⟨hIota E hE0, hRφ E hE0⟩

/-- **Van den Bergh's $0$-perverse single-tilt upper inclusion via faithful $t$-exact $\iota_*$**:
when `ι_push` is faithful and $t$-exact, `R_φ(t_X^{≤ 0}) ⊆ t_Z^{≤ 1}`,
`L_φ(t_Z^{≤ 1}) ⊆ t_X^{≤ 1}`, and the localization triangle holds, `ι^*(t_X^{≤ 0}) ⊆ t_C^{≤ 1}`
follows automatically and `t_X.le 0 ≤ perverseGluedLE ... 1`. -/
theorem le_perverseGluedLE_one_of_tExact (ι_push : D_C ⥤ D_X)
    [CommShift ι_push ℤ] [ι_push.IsTriangulated] [ι_push.Faithful]
    [ι_push.TExact t_C t_X] (L_φ : D_Z ⥤ D_X) (R_φ : D_X ⥤ D_Z)
    (hRφ : ∀ E : D_X, t_X.IsLE E 0 → t_Z.IsLE (R_φ.obj E) 1)
    (hLφ1 : ∀ A : D_Z, t_Z.IsLE A 1 → t_X.IsLE (L_φ.obj A) 1)
    (hLoc : ∀ E : D_X, ∃ (u : L_φ.obj (R_φ.obj E) ⟶ E) (v : E ⟶ ι_push.obj (ι_star.obj E))
      (w : ι_push.obj (ι_star.obj E) ⟶ (L_φ.obj (R_φ.obj E))⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang D_X) :
    t_X.le 0 ≤ perverseGluedLE t_C t_Z ι_star R_φ 1 := by
  refine le_perverseGluedLE_one t_X t_C t_Z ι_star R_φ hRφ fun E hE ↦ ?_
  have : t_X.IsLE E 0 := hE
  rcases hLoc E with ⟨u, v, w, hT⟩
  have hE1 : t_X.IsLE E 1 := t_X.isLE_of_le E 0 1 (by lia)
  have : t_X.IsLE (L_φ.obj (R_φ.obj E)) 1 := hLφ1 (R_φ.obj E) (hRφ E hE)
  have : t_X.IsLE ((L_φ.obj (R_φ.obj E))⟦(1 : ℤ)⟧) 0 :=
    t_X.isLE_shift (L_φ.obj (R_φ.obj E)) 1 1 0 (by lia)
  have hShift1 : t_X.IsLE ((L_φ.obj (R_φ.obj E))⟦(1 : ℤ)⟧) 1 := t_X.isLE_of_le _ 0 1 (by lia)
  exact (Functor.TExact.isLE_iff_of_faithful ι_push t_C t_X (ι_star.obj E) 1).mp
    (t_X.isLE₂ (Triangle.mk u v w).rotate (rot_of_distTriang _ hT) 1 hE1 hShift1)

end PerverseTiltInclusions

section PerverseStrictSeparation

/-- **Strictness of Van den Bergh's $0$-perverse single-tilt inclusions**: on `D × D`
(`D = DerivedCategory (ModuleCat ℚ)`), there exists a $t$-structure `tX` satisfying all
hypotheses of `le_perverseGluedLE_one_of_tExact` for which both single-tilt inclusions
`perverseGluedLE ... 0 < tX.le 0 < perverseGluedLE ... 1` are strict. -/
theorem exists_rat_prod_perverseGluedLE_strict_single_tilt :
    let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let tD : TStructure D := DerivedCategory.TStructure.t
    let R_φ : D × D ⥤ D := CategoryTheory.Prod.fst D D ⋙ shiftFunctor D (-1 : ℤ)
    let ι_star : D × D ⥤ D := CategoryTheory.Prod.snd D D
    ∃ tX : TStructure (D × D),
      perverseGluedLE tD tD ι_star R_φ 0 < tX.le 0 ∧
        tX.le 0 < perverseGluedLE tD tD ι_star R_φ 1 := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let tD : TStructure D := DerivedCategory.TStructure.t
  let R_φ : D × D ⥤ D := CategoryTheory.Prod.fst D D ⋙ shiftFunctor D (-1 : ℤ)
  let ι_star : D × D ⥤ D := CategoryTheory.Prod.snd D D
  let tX : TStructure (D × D) :=
    { le n X := tD.le n X.1 ∧ tD.le n X.2, ge n X := tD.ge n X.1 ∧ tD.ge n X.2
      le_isClosedUnderIsomorphisms n :=
        { of_iso e h :=
            ⟨(tD.le n).prop_of_iso ((CategoryTheory.Prod.fst D D).mapIso e) h.1,
              (tD.le n).prop_of_iso ((CategoryTheory.Prod.snd D D).mapIso e) h.2⟩ }
      ge_isClosedUnderIsomorphisms n :=
        { of_iso e h :=
            ⟨(tD.ge n).prop_of_iso ((CategoryTheory.Prod.fst D D).mapIso e) h.1,
              (tD.ge n).prop_of_iso ((CategoryTheory.Prod.snd D D).mapIso e) h.2⟩ }
      le_shift n a n' h X hX := ⟨tD.le_shift n a n' h X.1 hX.1, tD.le_shift n a n' h X.2 hX.2⟩
      ge_shift n a n' h X hX := ⟨tD.ge_shift n a n' h X.1 hX.1, tD.ge_shift n a n' h X.2 hX.2⟩
      zero' _ _ f hX hY := hom_ext (tD.zero' f.1 hX.1 hY.1) (tD.zero' f.2 hX.2 hY.2)
      le_zero_le _ hX := ⟨tD.le_zero_le _ hX.1, tD.le_zero_le _ hX.2⟩
      ge_one_le _ hX := ⟨tD.ge_one_le _ hX.1, tD.ge_one_le _ hX.2⟩
      exists_triangle_zero_one X := by
        obtain ⟨A₁, B₁, hA₁, hB₁, u₁, v₁, w₁, hT₁⟩ := tD.exists_triangle_zero_one X.1
        obtain ⟨A₂, B₂, hA₂, hB₂, u₂, v₂, w₂, hT₂⟩ := tD.exists_triangle_zero_one X.2
        exact ⟨(A₁, A₂), (B₁, B₂), ⟨hA₁, hA₂⟩, ⟨hB₁, hB₂⟩, (u₁, u₂), (v₁, v₂), (w₁, w₂),
          ⟨isomorphic_distinguished _ hT₁ _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
              (Iso.refl _) (by simp) (by simp) (by simp)),
            isomorphic_distinguished _ hT₂ _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
              (Iso.refl _) (by simp) (by simp) (by simp))⟩⟩ }
  let : CommShift (shiftFunctor D (1 : ℤ)) ℤ := TauCeti.shiftFunctorCommShift D (1 : ℤ)
  have : (shiftFunctor D (1 : ℤ)).IsTriangulated :=
    Functor.shiftFunctor_isTriangulated D (1 : ℤ)
  let L_φ : D ⥤ D × D := shiftFunctor D (1 : ℤ) ⋙ sectL D (0 : D)
  let ι_push : D ⥤ D × D := sectR (0 : D) D
  have : ι_push.Faithful := ⟨fun h ↦ by cases h; rfl⟩
  have : ι_push.RightTExact tD tX := RightTExact.mk ι_push tD tX fun X _ ↦
    (tX.le_iff_isLE _ 0).mp ⟨tD.le_of_isLE 0 0, tD.le_of_isLE X 0⟩
  have : ι_push.LeftTExact tD tX := LeftTExact.mk ι_push tD tX fun X _ ↦
    (tX.ge_iff_isGE _ 0).mp ⟨tD.ge_of_isGE 0 0, tD.ge_of_isGE X 0⟩
  have : ι_push.TExact tD tX := {}
  have hLφ : ∀ (n : ℤ) (A : D), tD.IsLE A n → tX.IsLE (L_φ.obj A) n := fun n A hA ↦ by
    have := hA
    have := tD.isLE_shift A n 1 (n - 1) (by lia)
    have h1 : tD.IsLE (A⟦(1 : ℤ)⟧) n := tD.isLE_of_le _ (n - 1) n (by lia)
    exact (tX.le_iff_isLE (L_φ.obj A) n).mp ⟨(tD.le_iff_isLE _ n).mpr h1, tD.le_of_isLE 0 n⟩
  have hRφ : ∀ E : D × D, tX.IsLE E 0 → tD.IsLE (R_φ.obj E) 1 := fun E hE ↦ by
    have : tD.IsLE E.1 0 := (tD.le_iff_isLE _ 0).mp ((tX.le_iff_isLE E 0).mpr hE).1
    exact tD.isLE_shift E.1 0 (-1) 1 (by lia)
  have hLoc : ∀ E : D × D, ∃ (u : L_φ.obj (R_φ.obj E) ⟶ E) (v : E ⟶ ι_push.obj (ι_star.obj E))
      (w : ι_push.obj (ι_star.obj E) ⟶ (L_φ.obj (R_φ.obj E))⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang (D × D) := fun E ↦ by
    let e1 : (E.1⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ E.1 := (shiftEquiv D (1 : ℤ)).counitIso.app E.1
    let u : L_φ.obj (R_φ.obj E) ⟶ E := (e1.hom, 0)
    let v : E ⟶ ι_push.obj (ι_star.obj E) := (0, 𝟙 E.2)
    have hu1 : IsIso ((CategoryTheory.Prod.fst D D).map u) := inferInstanceAs (IsIso e1.hom)
    have hv2 : IsIso ((CategoryTheory.Prod.snd D D).map v) :=
      inferInstanceAs (IsIso (𝟙 E.2))
    exact ⟨u, v, 0, ⟨(Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero D)).mpr hu1,
      (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D)).mpr hv2⟩⟩
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  let Q1 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)
  refine ⟨tX, lt_of_le_of_ne
      (perverseGluedLE_zero_le tX tD tD ι_star ι_push L_φ R_φ (hLφ 0) hLoc) (fun hEq ↦ ?_),
    lt_of_le_of_ne
      (le_perverseGluedLE_one_of_tExact tX tD tD ι_star ι_push L_φ R_φ hRφ (hLφ 1) hLoc)
      (fun hEq ↦ ?_)⟩
  · have hPer : perverseGluedLE tD tD ι_star R_φ 0 (Q0, (0 : D)) :=
      hEq ▸ ⟨tD.le_of_isLE Q0 0, tD.le_of_isLE 0 0⟩
    have : tD.IsLE (Q0⟦(-1 : ℤ)⟧) 0 :=
      ((mem_perverseGluedLE_iff tD tD ι_star R_φ 0 (Q0, (0 : D))).mp hPer).2
    have := tD.isLE_of_shift Q0 (-1) (-1) 0 (by lia)
    have : tD.IsGE Q0 0 := inferInstanceAs (DerivedCategory.IsGE Q0 0)
    exact Functor.not_isZero_singleFunctor_rat 0 (tD.isZero Q0 (-1) 0 (by lia))
  · have hPer : perverseGluedLE tD tD ι_star R_φ 1 ((0 : D), Q1) :=
      (mem_perverseGluedLE_iff tD tD ι_star R_φ 1 ((0 : D), Q1)).mpr
        ⟨inferInstanceAs (DerivedCategory.IsLE Q1 1),
          tD.isLE_of_isZero ((shiftFunctor D (-1 : ℤ)).map_isZero (isZero_zero D)) 1⟩
    have hIn : tX.le 0 ((0 : D), Q1) := hEq ▸ hPer
    have := (tD.le_iff_isLE Q1 0).mp hIn.2
    have : tD.IsGE Q1 1 := inferInstanceAs (DerivedCategory.IsGE Q1 1)
    exact Functor.not_isZero_singleFunctor_rat 1 (tD.isZero Q1 0 1 (by lia))

end PerverseStrictSeparation

end Triangulated

end CategoryTheory

end PaperLib
