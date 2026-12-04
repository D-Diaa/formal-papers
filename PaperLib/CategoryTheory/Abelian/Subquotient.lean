/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.Data.ZMod.Basic

import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Refinements
import PaperLib.CategoryTheory.Abelian.NoetherianObject
import TauCeti.CategoryTheory.Abelian.ImageSubobject
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Subobject Image–Pullback Calculus and Subquotient Exactness in Abelian Categories

This module develops the general subobject direct/inverse-image calculus and the functorial
and exactness theory of categorical subquotients `U / P := coker(P ↣ U)` in an arbitrary
abelian category `C`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Direct and inverse image identities**: adjunction equivalence
   `CategoryTheory.Subobject.exists_le_iff_le_pullback`, supremum/bottom/zero/identity
   preservation, the exact round-trip formulas
   `CategoryTheory.Subobject.pullback_exists_eq_sup_kernelSubobject`
   ($f^{-1}(f(S)) = S \vee \mathrm{Ker}(f)$) and
   `CategoryTheory.Subobject.exists_pullback_eq_inf_imageSubobject`
   ($f(f^{-1}(T)) = T \wedge \mathrm{Im}(f)$) for arbitrary morphisms `f : X ⟶ Y`, and composite
   identities `CategoryTheory.Subobject.exists_kernelSubobject_comp` and
   `CategoryTheory.Subobject.pullback_imageSubobject_comp`.
2. **Subquotients and canonical morphisms**: `CategoryTheory.Subobject.subquotient`,
   `CategoryTheory.Subobject.subquotientπ`, `CategoryTheory.Subobject.subquotientDesc`,
   `CategoryTheory.Subobject.subobjectLift`, and `CategoryTheory.Subobject.subquotientMap`,
   together with uniqueness, functoriality (`subquotientMap_id`, `subquotientMap_comp`), and
   commuting-square compatibility (`subquotientMap_comm_of_commSq`).
3. **Exactness, epimorphism, monomorphism, and isomorphism criteria**: exact identifications of
   the pullback image and kernel of `CategoryTheory.Subobject.subquotientMap`, yielding
   `CategoryTheory.Subobject.epi_subquotientMap_iff`,
   `CategoryTheory.Subobject.mono_subquotientMap_iff`,
   `CategoryTheory.Subobject.isIso_subquotientMap_iff`,
   `CategoryTheory.Subobject.subquotientMap_comp_eq_zero_iff`, and
   `CategoryTheory.Subobject.shortComplex_subquotientMap_exact_iff`
   ($e(U) \vee Q = f^{-1}(R) \wedge V$).
4. **Concrete separation examples**: nontrivial positive and negative examples in
   `ModuleCat (ZMod 2)` separating exact vs. non-exact subquotient sequences and isomorphic vs.
   non-isomorphic canonical subquotient maps.

## Main definitions

- `CategoryTheory.Subobject.subquotient`, `CategoryTheory.Subobject.subquotientπ`,
  `CategoryTheory.Subobject.subquotientDesc`, `CategoryTheory.Subobject.subquotientIsoOfEq`:
  categorical subquotient `U / P`, canonical quotient epimorphism, universal descent, and
  canonical equality isomorphism.
- `CategoryTheory.Subobject.subobjectLift`, `CategoryTheory.Subobject.subquotientMap`:
  unique subobject lift and canonical induced morphism `U / P ⟶ V / Q` between subquotients.

## Main results

- `CategoryTheory.Subobject.exists_le_iff_le_pullback`,
  `CategoryTheory.Subobject.exists_sup_obj`, `CategoryTheory.Subobject.exists_bot_obj`,
  `CategoryTheory.Subobject.exists_top_eq_imageSubobject`,
  `CategoryTheory.Subobject.exists_zero_obj`, `CategoryTheory.Subobject.pullback_zero_obj`,
  `CategoryTheory.Subobject.exists_id_obj`,
  `CategoryTheory.Subobject.pullback_exists_eq_sup_kernelSubobject`,
  `CategoryTheory.Subobject.exists_pullback_eq_inf_imageSubobject`,
  `CategoryTheory.Subobject.exists_kernelSubobject_comp`,
  `CategoryTheory.Subobject.pullback_imageSubobject_comp`: subobject direct and inverse image
  calculus in abelian categories.
- `CategoryTheory.Subobject.isZero_subquotient_iff`,
  `CategoryTheory.Subobject.exists_arrow_kernelSubobject_subquotientπ`,
  `CategoryTheory.Subobject.subquotientMap_id`,
  `CategoryTheory.Subobject.subquotientMap_comp`,
  `CategoryTheory.Subobject.subquotientMap_comm_of_commSq`,
  `CategoryTheory.Subobject.subquotientMap_zero`: zero criterion, kernel identification,
  functoriality, and commuting-square compatibility.
- `CategoryTheory.Subobject.exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap`,
  `CategoryTheory.Subobject.exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap`,
  `CategoryTheory.Subobject.epi_subquotientMap_iff`,
  `CategoryTheory.Subobject.mono_subquotientMap_iff`,
  `CategoryTheory.Subobject.isIso_subquotientMap_iff`,
  `CategoryTheory.Subobject.subquotientMap_comp_eq_zero_iff`,
  `CategoryTheory.Subobject.shortComplex_subquotientMap_exact_iff`,
  `CategoryTheory.Subobject.shortComplex_subquotientMap_exact_of_eq`: exactness, epimorphism,
  monomorphism, and isomorphism criteria for canonical subquotient maps.
- `CategoryTheory.Subobject.exists_nontrivial_exact_subquotient_sequence`,
  `CategoryTheory.Subobject.exists_nontrivial_not_exact_subquotient_sequence`: concrete positive
  and negative separation examples in `ModuleCat.{0} (ZMod 2)`.

## References

- P. J. Freyd, *Abelian Categories*, Harper & Row, New York, 1964.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics, vol. 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften, vol. 332, Springer-Verlag, Berlin–Heidelberg, 2006,
  doi:10.1007/3-540-27950-4.

## Tags

abelian category, subobject, subquotient, direct image, pullback, exact sequence
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

namespace CategoryTheory.Subobject

universe v u

section DirectInverseImage

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Direct image along `f` is left adjoint to pullback along `f` on `Subobject`. -/
theorem exists_le_iff_le_pullback {X Y : C} (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    (Subobject.exists f).obj S ≤ T ↔ S ≤ (Subobject.pullback f).obj T :=
  (Subobject.existsPullbackAdj f).gc.le_iff_le

/-- Direct image along any morphism `f` preserves binary joins of subobjects. -/
theorem exists_sup_obj {X Y : C} (f : X ⟶ Y) (S₁ S₂ : Subobject X) :
    (Subobject.exists f).obj (S₁ ⊔ S₂) =
      (Subobject.exists f).obj S₁ ⊔ (Subobject.exists f).obj S₂ :=
  (Subobject.existsPullbackAdj f).gc.l_sup

/-- Direct image along any morphism `f` preserves the bottom subobject `⊥`. -/
theorem exists_bot_obj {X Y : C} (f : X ⟶ Y) : (Subobject.exists f).obj ⊥ = ⊥ :=
  (Subobject.existsPullbackAdj f).gc.l_bot

/-- Direct image of `⊤` along `f : X ⟶ Y` is `imageSubobject f`. -/
theorem exists_top_eq_imageSubobject {X Y : C} (f : X ⟶ Y) :
    (Subobject.exists f).obj ⊤ = imageSubobject f := by
  rw [Subobject.exists_eq_imageSubobject]
  exact imageSubobject_comp_eq_of_epi (⊤ : Subobject X).arrow f

/-- Direct image along the zero morphism collapses every subobject to `⊥`. -/
theorem exists_zero_obj {X Y : C} (S : Subobject X) :
    (Subobject.exists (0 : X ⟶ Y)).obj S = ⊥ := by
  rw [Subobject.exists_eq_imageSubobject, comp_zero, imageSubobject_zero]

/-- Pullback along the zero morphism sends every subobject to `⊤`. -/
theorem pullback_zero_obj {X Y : C} (T : Subobject Y) :
    (Subobject.pullback (0 : X ⟶ Y)).obj T = ⊤ :=
  top_unique <| Subobject.le_pullback_of_comm 0 0 (by simp)

/-- Direct image along the identity morphism is the identity on `Subobject X`. -/
theorem exists_id_obj {X : C} (S : Subobject X) : (Subobject.exists (𝟙 X)).obj S = S := by
  rw [Subobject.exists_iso_map, Subobject.map_id]

/-- **Abelian pullback–image round-trip identity**: for every morphism `f : X ⟶ Y` in an abelian
category and every `S : Subobject X`, `f⁻¹(f(S)) = S ⊔ kernelSubobject f`. -/
theorem pullback_exists_eq_sup_kernelSubobject {X Y : C} (f : X ⟶ Y) (S : Subobject X) :
    (Subobject.pullback f).obj ((Subobject.exists f).obj S) = S ⊔ kernelSubobject f := by
  refine le_antisymm ?_ (sup_le (Subobject.le_pullback_exists f S) ?_)
  · let P := (Subobject.pullback f).obj ((Subobject.exists f).obj S)
    have hfac : (imageSubobject (S.arrow ≫ f)).Factors (P.arrow ≫ f) := by
      rw [← Subobject.exists_eq_imageSubobject, ← pullback_factors_iff]
      exact Subobject.factors_self P
    obtain ⟨A', π, hπ, x, hx⟩ := (imageSubobject_factors_iff_up_to_refinements _ _).mp hfac
    have hdiff : (π ≫ P.arrow - x ≫ S.arrow) ≫ f = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hx, sub_self]
    have hker : (S ⊔ kernelSubobject f).Factors (π ≫ P.arrow - x ≫ S.arrow) :=
      Subobject.factors_of_le _ le_sup_right ((kernelSubobject_factors_iff f _).mpr hdiff)
    have hS : (S ⊔ kernelSubobject f).Factors (x ≫ S.arrow) :=
      Subobject.factors_of_le _ le_sup_left (Subobject.factors_comp_arrow x)
    have hsum : (S ⊔ kernelSubobject f).Factors (π ≫ P.arrow) := by
      have hadd := (S ⊔ kernelSubobject f).factors_add _ _ hS hker
      simpa only [add_sub_cancel] using hadd
    have hcok : P.arrow ≫ cokernel.π (S ⊔ kernelSubobject f).arrow = 0 := by
      rw [← cancel_epi π, ← Category.assoc, comp_zero]
      rw [← Subobject.factorThru_arrow _ _ hsum, Category.assoc, cokernel.condition, comp_zero]
    exact (Subobject.arrow_factors_iff_le P _).mp
      (Subobject.factors_of_comp_cokernel_π_eq_zero _ _ hcok)
  · exact le_trans (Subobject.le_pullback_of_comm f (0 : (kernelSubobject f : C) ⟶ _)
      (by simp)) ((Subobject.pullback f).monotone bot_le)

/-- **Abelian image–pullback round-trip identity**: for every morphism `f : X ⟶ Y` in an abelian
category and every `T : Subobject Y`, `f(f⁻¹(T)) = T ⊓ imageSubobject f`. -/
theorem exists_pullback_eq_inf_imageSubobject {X Y : C} (f : X ⟶ Y) (T : Subobject Y) :
    (Subobject.exists f).obj ((Subobject.pullback f).obj T) = T ⊓ imageSubobject f := by
  refine le_antisymm
    (_root_.le_inf (Subobject.exists_pullback_le f T) ?_) ?_
  · rw [← exists_top_eq_imageSubobject]
    exact (Subobject.exists f).monotone le_top
  · let M := T ⊓ imageSubobject f
    have hM_im : (imageSubobject f).Factors M.arrow :=
      (Subobject.arrow_factors_iff_le M (imageSubobject f)).mpr _root_.inf_le_right
    obtain ⟨A', π, hπ, x, hx⟩ := (imageSubobject_factors_iff_up_to_refinements f M.arrow).mp hM_im
    have hx_T : T.Factors (x ≫ f) := by
      rw [← hx]
      exact Subobject.factors_of_factors_right _
        ((Subobject.arrow_factors_iff_le M T).mpr _root_.inf_le_left)
    have hx_pb : ((Subobject.pullback f).obj T).Factors x :=
      (pullback_factors_iff f T x).mpr hx_T
    have hx' : π ≫ M.arrow =
        ((Subobject.pullback f).obj T).factorThru x hx_pb ≫
          ((Subobject.pullback f).obj T).arrow ≫ f := by
      rw [hx, ← Category.assoc, Subobject.factorThru_arrow]
    rw [Subobject.exists_eq_imageSubobject]
    exact (Subobject.arrow_factors_iff_le M _).mp
      ((imageSubobject_factors_iff_up_to_refinements _ M.arrow).mpr ⟨A', π, hπ, _, hx'⟩)

/-- **Direct image of a composite kernel**: for `f : X ⟶ Y` and `g : Y ⟶ Z` in an abelian
category, `f(Ker(g ∘ f)) = Im(f) ⊓ Ker(g)`. -/
theorem exists_kernelSubobject_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Subobject.exists f).obj (kernelSubobject (f ≫ g)) =
      imageSubobject f ⊓ kernelSubobject g := by
  rw [← Subobject.pullback_kernelSubobject, exists_pullback_eq_inf_imageSubobject, inf_comm]

/-- **Pullback of a composite image**: for `g : W ⟶ X` and `f : X ⟶ Y` in an abelian
category, `f⁻¹(Im(f ∘ g)) = Im(g) ⊔ Ker(f)`. -/
theorem pullback_imageSubobject_comp {W X Y : C} (g : W ⟶ X) (f : X ⟶ Y) :
    (Subobject.pullback f).obj (imageSubobject (g ≫ f)) =
      imageSubobject g ⊔ kernelSubobject f := by
  rw [← Subobject.exists_obj_imageSubobject, pullback_exists_eq_sup_kernelSubobject]

end DirectInverseImage

section Subquotient

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The categorical subquotient `U / P` of two subobjects `P ≤ U` of `A`, realized as the
cokernel of the inclusion `Subobject.ofLE P U h : (P : C) ⟶ (U : C)`. -/
@[expose] noncomputable def subquotient {A : C} (U P : Subobject A) (h : P ≤ U) : C :=
  cokernel (Subobject.ofLE P U h)

/-- Definitional unfolding of `CategoryTheory.Subobject.subquotient`. -/
theorem subquotient_def {A : C} (U P : Subobject A) (h : P ≤ U) :
    subquotient U P h = cokernel (Subobject.ofLE P U h) := rfl

/-- The canonical quotient epimorphism `(U : C) ⟶ subquotient U P h`. -/
noncomputable def subquotientπ {A : C} (U P : Subobject A) (h : P ≤ U) :
    (U : C) ⟶ subquotient U P h :=
  cokernel.π (Subobject.ofLE P U h)

/-- Definitional unfolding of `CategoryTheory.Subobject.subquotientπ`. -/
theorem subquotientπ_def {A : C} (U P : Subobject A) (h : P ≤ U) :
    subquotientπ U P h = cokernel.π (Subobject.ofLE P U h) := by rfl

/-- The canonical projection onto a subquotient is an epimorphism. -/
instance epi_subquotientπ {A : C} (U P : Subobject A) (h : P ≤ U) :
    Epi (subquotientπ U P h) := by
  dsimp only [subquotient, subquotientπ]
  infer_instance

/-- Precomposing `subquotientπ U P h` with the inclusion `P ⟶ U` is zero. -/
@[reassoc (attr := simp)]
theorem ofLE_comp_subquotientπ {A : C} (U P : Subobject A) (h : P ≤ U) :
    Subobject.ofLE P U h ≫ subquotientπ U P h = 0 :=
  cokernel.condition _

/-- Universal property of `subquotient U P h`: descending a morphism `(U : C) ⟶ Z` that
annihilates `P ⟶ U`. -/
noncomputable def subquotientDesc {A : C} {U P : Subobject A} (h : P ≤ U) {Z : C}
    (g : (U : C) ⟶ Z) (hg : Subobject.ofLE P U h ≫ g = 0) :
    subquotient U P h ⟶ Z :=
  cokernel.desc (Subobject.ofLE P U h) g hg

/-- Factorization of `subquotientDesc` through `subquotientπ`. -/
@[reassoc (attr := simp)]
theorem subquotientπ_comp_subquotientDesc {A : C} {U P : Subobject A} (h : P ≤ U) {Z : C}
    (g : (U : C) ⟶ Z) (hg : Subobject.ofLE P U h ≫ g = 0) :
    subquotientπ U P h ≫ subquotientDesc h g hg = g :=
  cokernel.π_desc _ _ _

/-- Extensionality for morphisms out of `subquotient U P h`. -/
@[ext]
theorem subquotient_hom_ext {A : C} {U P : Subobject A} (h : P ≤ U) {Z : C}
    {f g : subquotient U P h ⟶ Z} (hfg : subquotientπ U P h ≫ f = subquotientπ U P h ≫ g) :
    f = g :=
  (cancel_epi (subquotientπ U P h)).mp hfg

/-- Canonical isomorphism between subquotients of equal subobject pairs. -/
noncomputable def subquotientIsoOfEq {A : C} {U P U' P' : Subobject A}
    (hU : U = U') (hP : P = P') (h : P ≤ U) (h' : P' ≤ U') :
    subquotient U P h ≅ subquotient U' P' h' :=
  eqToIso (by subst hU hP; rfl)

/-- A subquotient `U / P` is a zero object if and only if `U = P`. -/
theorem isZero_subquotient_iff {A : C} (U P : Subobject A) (h : P ≤ U) :
    IsZero (subquotient U P h) ↔ U = P := by
  constructor
  · intro hz
    have hEpi : Epi (Subobject.ofLE P U h) :=
      ((Abelian.tfae_epi (Subobject.ofLE P U h) (subquotient U P h)).out 1 2).mpr
        (hz.eq_of_tgt _ 0)
    have hIso : IsIso (Subobject.ofLE P U h) := isIso_of_mono_of_epi _
    exact le_antisymm (Subobject.le_of_comm (inv (Subobject.ofLE P U h)) (by simp)) h
  · rintro rfl
    have : IsIso (Subobject.ofLE U U h) := by
      rw [Subobject.ofLE_refl]; infer_instance
    rw [subquotient_def, IsZero.iff_id_eq_zero,
      ← cancel_epi (cokernel.π (Subobject.ofLE U U h)), comp_id, comp_zero,
      ← cancel_epi (Subobject.ofLE U U h), cokernel.condition, comp_zero]

/-- The direct image in `Subobject A` of the kernel of `subquotientπ U P h` is `P`. -/
theorem exists_arrow_kernelSubobject_subquotientπ {A : C} (U P : Subobject A) (h : P ≤ U) :
    (Subobject.exists U.arrow).obj (kernelSubobject (subquotientπ U P h)) = P := by
  have hk : kernelSubobject (subquotientπ U P h) = Subobject.mk (Subobject.ofLE P U h) := by
    refine le_antisymm ?_ (le_kernelSubobject _ _ ?_)
    · exact Subobject.le_mk_of_comm
        (Abelian.monoLift (Subobject.ofLE P U h) _ (kernelSubobject_arrow_comp _))
        (Abelian.monoLift_comp _ _ _)
    · rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, ofLE_comp_subquotientπ,
        comp_zero]
  rw [hk, Subobject.exists_iso_map, Subobject.map_mk]
  exact (Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _)
    (by simp [Subobject.ofLE_arrow])).trans (Subobject.mk_arrow P)

section CanonicalMaps

/-- Given `e : A ⟶ B` and `U ≤ e⁻¹(V)`, `subobjectLift e hUV : (U : C) ⟶ (V : C)` is the unique
lift satisfying `subobjectLift e hUV ≫ V.arrow = U.arrow ≫ e`. -/
noncomputable def subobjectLift {A B : C} (e : A ⟶ B) {U : Subobject A} {V : Subobject B}
    (hUV : U ≤ (Subobject.pullback e).obj V) : (U : C) ⟶ (V : C) :=
  V.factorThru (U.arrow ≫ e)
    ((pullback_factors_iff e V U.arrow).mp ((Subobject.arrow_factors_iff_le U _).mpr hUV))

/-- Compatibility of `subobjectLift` with the subobject inclusions into `A` and `B`. -/
@[reassoc (attr := simp)]
theorem subobjectLift_comp_arrow {A B : C} (e : A ⟶ B) {U : Subobject A} {V : Subobject B}
    (hUV : U ≤ (Subobject.pullback e).obj V) :
    subobjectLift e hUV ≫ V.arrow = U.arrow ≫ e :=
  V.factorThru_arrow _ _

/-- Uniqueness of the lifted morphism `(U : C) ⟶ (V : C)` over `e : A ⟶ B`. -/
theorem subobjectLift_uniq {A B : C} (e : A ⟶ B) {U : Subobject A} {V : Subobject B}
    (hUV : U ≤ (Subobject.pullback e).obj V) (g : (U : C) ⟶ (V : C))
    (hg : g ≫ V.arrow = U.arrow ≫ e) : g = subobjectLift e hUV :=
  (cancel_mono V.arrow).mp (hg.trans (subobjectLift_comp_arrow e hUV).symm)

/-- Lifting along `𝟙 A` yields `𝟙 (U : C)`. -/
@[simp]
theorem subobjectLift_id {A : C} (U : Subobject A) (hU : U ≤ (Subobject.pullback (𝟙 A)).obj U) :
    subobjectLift (𝟙 A) hU = 𝟙 (U : C) := by
  symm
  exact subobjectLift_uniq (𝟙 A) hU (𝟙 _) (by simp)

/-- Lifting is functorial under morphism composition. -/
@[simp]
theorem subobjectLift_comp {A B D : C} (e : A ⟶ B) (f : B ⟶ D)
    {U : Subobject A} {V : Subobject B} {W : Subobject D}
    (hUV : U ≤ (Subobject.pullback e).obj V) (hVW : V ≤ (Subobject.pullback f).obj W)
    (hUW : U ≤ (Subobject.pullback (e ≫ f)).obj W) :
    subobjectLift e hUV ≫ subobjectLift f hVW = subobjectLift (e ≫ f) hUW :=
  subobjectLift_uniq (e ≫ f) hUW (subobjectLift e hUV ≫ subobjectLift f hVW)
    (by simp [Category.assoc])

/-- Commutativity of lifts along a commuting square `e ≫ f = g ≫ h`. -/
theorem subobjectLift_comm_of_commSq {A B D E : C}
    (e : A ⟶ B) (f : B ⟶ D) (g : A ⟶ E) (h : E ⟶ D) (hcomm : e ≫ f = g ≫ h)
    {U : Subobject A} {V : Subobject B} {W : Subobject D} {X : Subobject E}
    (heU : U ≤ (Subobject.pullback e).obj V) (hfV : V ≤ (Subobject.pullback f).obj W)
    (hgU : U ≤ (Subobject.pullback g).obj X) (hhX : X ≤ (Subobject.pullback h).obj W) :
    subobjectLift e heU ≫ subobjectLift f hfV =
      subobjectLift g hgU ≫ subobjectLift h hhX := by
  apply (cancel_mono W.arrow).mp
  rw [Category.assoc, subobjectLift_comp_arrow, subobjectLift_comp_arrow_assoc,
    Category.assoc, subobjectLift_comp_arrow, subobjectLift_comp_arrow_assoc, hcomm]

/-- Given `e : A ⟶ B`, subobjects `P ≤ U` of `A` and `Q ≤ V` of `B` with `e(P) ≤ Q` and
`U ≤ e⁻¹(V)`, `subquotientMap` is the canonical induced morphism `U / P ⟶ V / Q`. -/
noncomputable def subquotientMap {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    subquotient U P hPU ⟶ subquotient V Q hQV :=
  subquotientDesc hPU (subobjectLift e heU ≫ subquotientπ V Q hQV) <| by
    have hPQ : P ≤ (Subobject.pullback e).obj Q :=
      (exists_le_iff_le_pullback e P Q).mp heP
    have hfac : Subobject.ofLE P U hPU ≫ subobjectLift e heU =
        subobjectLift e hPQ ≫ Subobject.ofLE Q V hQV := by
      apply (cancel_mono V.arrow).mp
      rw [Category.assoc, subobjectLift_comp_arrow, ← Category.assoc, Subobject.ofLE_arrow,
        Category.assoc, Subobject.ofLE_arrow, subobjectLift_comp_arrow]
    rw [← Category.assoc, hfac, Category.assoc, ofLE_comp_subquotientπ, comp_zero]

/-- Commutativity of `subquotientMap` with the canonical quotient projections. -/
@[reassoc (attr := simp)]
theorem subquotientπ_comp_subquotientMap {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    subquotientπ U P hPU ≫ subquotientMap e hPU hQV heP heU =
      subobjectLift e heU ≫ subquotientπ V Q hQV :=
  subquotientπ_comp_subquotientDesc _ _ _

/-- Uniqueness of the canonical morphism `U / P ⟶ V / Q` induced by `e : A ⟶ B`. -/
theorem subquotientMap_uniq {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
    (φ : subquotient U P hPU ⟶ subquotient V Q hQV)
    (hφ : subquotientπ U P hPU ≫ φ = subobjectLift e heU ≫ subquotientπ V Q hQV) :
    φ = subquotientMap e hPU hQV heP heU := by
  ext
  rw [hφ, subquotientπ_comp_subquotientMap]

/-- `subquotientMap` along `𝟙 A` is the identity morphism on `U / P`. -/
@[simp]
theorem subquotientMap_id {A : C} (U P : Subobject A) (hPU : P ≤ U)
    (hP : (Subobject.exists (𝟙 A)).obj P ≤ P) (hU : U ≤ (Subobject.pullback (𝟙 A)).obj U) :
    subquotientMap (𝟙 A) hPU hPU hP hU = 𝟙 (subquotient U P hPU) := by
  symm
  exact subquotientMap_uniq (𝟙 A) hPU hPU hP hU (𝟙 _) (by simp)

/-- `subquotientMap` is functorial under morphism composition. -/
@[simp]
theorem subquotientMap_comp {A B D : C} (e : A ⟶ B) (f : B ⟶ D)
    {U P : Subobject A} {V Q : Subobject B} {W R : Subobject D}
    (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
    (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W)
    (hefP : (Subobject.exists (e ≫ f)).obj P ≤ R)
    (hefU : U ≤ (Subobject.pullback (e ≫ f)).obj W) :
    subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV =
      subquotientMap (e ≫ f) hPU hRW hefP hefU := by
  apply subquotientMap_uniq
  rw [← Category.assoc, subquotientπ_comp_subquotientMap, Category.assoc,
    subquotientπ_comp_subquotientMap, ← Category.assoc, subobjectLift_comp]

/-- `subquotientMap` depends only on the underlying morphism `e : A ⟶ B`. -/
theorem subquotientMap_eq_of_eq_base {A B : C} {e₁ e₂ : A ⟶ B} (he : e₁ = e₂)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (hP₁ : (Subobject.exists e₁).obj P ≤ Q) (hU₁ : U ≤ (Subobject.pullback e₁).obj V)
    (hP₂ : (Subobject.exists e₂).obj P ≤ Q) (hU₂ : U ≤ (Subobject.pullback e₂).obj V) :
    subquotientMap e₁ hPU hQV hP₁ hU₁ = subquotientMap e₂ hPU hQV hP₂ hU₂ := by
  subst he
  rfl

/-- Commutativity of induced subquotient morphisms along a commuting square `e ≫ f = g ≫ h`. -/
theorem subquotientMap_comm_of_commSq {A B D E : C}
    (e : A ⟶ B) (f : B ⟶ D) (g : A ⟶ E) (h : E ⟶ D) (hcomm : e ≫ f = g ≫ h)
    {U P : Subobject A} {V Q : Subobject B} {W R : Subobject D} {X S : Subobject E}
    (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W) (hSX : S ≤ X)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
    (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W)
    (hgP : (Subobject.exists g).obj P ≤ S) (hgU : U ≤ (Subobject.pullback g).obj X)
    (hhS : (Subobject.exists h).obj S ≤ R) (hhX : X ≤ (Subobject.pullback h).obj W) :
    subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV =
      subquotientMap g hPU hSX hgP hgU ≫ subquotientMap h hSX hRW hhS hhX := by
  have hefP : (Subobject.exists (e ≫ f)).obj P ≤ R := by
    rw [Subobject.exists_comp]
    exact le_trans ((Subobject.exists f).monotone heP) hfQ
  have hefU : U ≤ (Subobject.pullback (e ≫ f)).obj W := by
    rw [Subobject.pullback_comp]
    exact le_trans heU ((Subobject.pullback e).monotone hfV)
  have hghP : (Subobject.exists (g ≫ h)).obj P ≤ R := hcomm ▸ hefP
  have hghU : U ≤ (Subobject.pullback (g ≫ h)).obj W := hcomm ▸ hefU
  rw [subquotientMap_comp e f hPU hQV hRW heP heU hfQ hfV hefP hefU,
    subquotientMap_comp g h hPU hSX hRW hgP hgU hhS hhX hghP hghU]
  exact subquotientMap_eq_of_eq_base hcomm hPU hRW hefP hefU hghP hghU

/-- `subquotientMap` induced by the zero morphism `0 : A ⟶ B` is zero. -/
@[simp]
theorem subquotientMap_zero {A B : C} {U P : Subobject A} {V Q : Subobject B}
    (hPU : P ≤ U) (hQV : Q ≤ V)
    (hP : (Subobject.exists (0 : A ⟶ B)).obj P ≤ Q)
    (hU : U ≤ (Subobject.pullback (0 : A ⟶ B)).obj V) :
    subquotientMap (0 : A ⟶ B) hPU hQV hP hU = 0 := by
  ext
  have h0 : subobjectLift (0 : A ⟶ B) hU = 0 := by
    apply (cancel_mono V.arrow).mp
    simp
  simp [h0]

end CanonicalMaps

section ExactnessAndIso

private theorem exists_arrow_pullback_subquotientπ_top {A : C} (U P : Subobject A) (h : P ≤ U) :
    (Subobject.exists U.arrow).obj ((Subobject.pullback (subquotientπ U P h)).obj ⊤) = U := by
  rw [Subobject.pullback_top, exists_top_eq_imageSubobject, imageSubobject_mono,
    Subobject.mk_arrow]

private theorem exists_arrow_pullback_subquotientπ_bot {A : C} (U P : Subobject A) (h : P ≤ U) :
    (Subobject.exists U.arrow).obj ((Subobject.pullback (subquotientπ U P h)).obj ⊥) = P := by
  have hpb : (Subobject.pullback (subquotientπ U P h)).obj ⊥ =
      kernelSubobject (subquotientπ U P h) := by
    refine le_antisymm (le_kernelSubobject _ _ ?_) (Subobject.le_pullback_of_comm _ 0 (by simp))
    rw [← (Subobject.isPullback (subquotientπ U P h) ⊥).w]
    simp
  rw [hpb, exists_arrow_kernelSubobject_subquotientπ]

/-- Pullback of the image of `subquotientMap` onto `V` corresponds in `Subobject B` to
`e(U) ⊔ Q`. -/
theorem exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    (Subobject.exists V.arrow).obj
      ((Subobject.pullback (subquotientπ V Q hQV)).obj
        (imageSubobject (subquotientMap e hPU hQV heP heU))) =
      (Subobject.exists e).obj U ⊔ Q := by
  have him_eq :
      imageSubobject (subquotientMap e hPU hQV heP heU) =
        imageSubobject (subobjectLift e heU ≫ subquotientπ V Q hQV) := by
    rw [← imageSubobject_comp_eq_of_epi (subquotientπ U P hPU),
      subquotientπ_comp_subquotientMap]
  rw [him_eq, pullback_imageSubobject_comp, exists_sup_obj]
  congr 1
  · rw [Subobject.exists_obj_imageSubobject, subobjectLift_comp_arrow,
      ← Subobject.exists_eq_imageSubobject]
  · exact exists_arrow_kernelSubobject_subquotientπ V Q hQV

/-- Pullback of the kernel of `subquotientMap` onto `U` corresponds in `Subobject A` to
`e⁻¹(Q) ⊓ U`. -/
theorem exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    (Subobject.exists U.arrow).obj
      ((Subobject.pullback (subquotientπ U P hPU)).obj
        (kernelSubobject (subquotientMap e hPU hQV heP heU))) =
      (Subobject.pullback e).obj Q ⊓ U := by
  rw [Subobject.pullback_kernelSubobject, subquotientπ_comp_subquotientMap]
  have hker_sub :
      kernelSubobject (subobjectLift e heU ≫ subquotientπ V Q hQV) =
        (Subobject.pullback U.arrow).obj ((Subobject.pullback e).obj Q) := by
    refine le_antisymm ?_ ?_
    · have hV := exists_arrow_kernelSubobject_subquotientπ V Q hQV
      have hpb :
          kernelSubobject (subobjectLift e heU ≫ subquotientπ V Q hQV) ≤
            (Subobject.pullback (subobjectLift e heU)).obj
              (kernelSubobject (subquotientπ V Q hQV)) := by
        rw [Subobject.pullback_kernelSubobject]
      have hle_im :
          kernelSubobject (subquotientπ V Q hQV) ≤
            (Subobject.pullback V.arrow).obj
              ((Subobject.exists V.arrow).obj (kernelSubobject (subquotientπ V Q hQV))) :=
        Subobject.le_pullback_exists V.arrow _
      have hmono := (Subobject.pullback (subobjectLift e heU)).monotone hle_im
      rw [hV, ← Subobject.pullback_comp, subobjectLift_comp_arrow, Subobject.pullback_comp] at hmono
      exact le_trans hpb hmono
    · apply le_kernelSubobject
      have hfac_Q :
          Q.Factors (((Subobject.pullback U.arrow).obj ((Subobject.pullback e).obj Q)).arrow ≫
            subobjectLift e heU ≫ V.arrow) := by
        rw [subobjectLift_comp_arrow, ← Category.assoc, ← pullback_factors_iff,
          ← pullback_factors_iff]
        exact Subobject.factors_self _
      let k := Q.factorThru
        (((Subobject.pullback U.arrow).obj ((Subobject.pullback e).obj Q)).arrow ≫
          subobjectLift e heU ≫ V.arrow) hfac_Q
      have hk : k ≫ Subobject.ofLE Q V hQV =
          ((Subobject.pullback U.arrow).obj ((Subobject.pullback e).obj Q)).arrow ≫
            subobjectLift e heU := by
        apply (cancel_mono V.arrow).mp
        rw [Category.assoc, Subobject.ofLE_arrow, Category.assoc]
        exact Q.factorThru_arrow _ hfac_Q
      rw [← Category.assoc, ← hk, Category.assoc, ofLE_comp_subquotientπ, comp_zero]
  rw [hker_sub, exists_pullback_eq_inf_imageSubobject, imageSubobject_mono, Subobject.mk_arrow]

private theorem exists_arrow_obj_injective {A : C} (U : Subobject A) :
    Function.Injective (Subobject.exists U.arrow).obj := by
  rw [Subobject.exists_iso_map]
  exact Subobject.map_obj_injective U.arrow

private theorem epi_iff_imageSubobject_eq_top {X Y : C} (f : X ⟶ Y) :
    Epi f ↔ imageSubobject f = ⊤ := by
  rw [← Subobject.isIso_arrow_iff_eq_top]
  constructor
  · intro _
    have : Epi (factorThruImageSubobject f ≫ (imageSubobject f).arrow) := by
      rw [imageSubobject_arrow_comp]; infer_instance
    have : Epi (imageSubobject f).arrow := epi_of_epi (factorThruImageSubobject f) _
    exact isIso_of_mono_of_epi _
  · intro _
    rw [← imageSubobject_arrow_comp f]
    exact epi_comp _ _

private theorem mono_iff_kernelSubobject_eq_bot {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ kernelSubobject f = ⊥ := by
  rw [Subobject.mk_eq_bot_iff_zero]
  exact ⟨fun _ ↦ kernel.ι_of_mono f, Abelian.mono_of_kernel_ι_eq_zero f⟩

/-- A canonical subquotient morphism `U / P ⟶ V / Q` induced by `e : A ⟶ B` is an epimorphism
if and only if `e(U) ⊔ Q = V`. -/
theorem epi_subquotientMap_iff {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    Epi (subquotientMap e hPU hQV heP heU) ↔ (Subobject.exists e).obj U ⊔ Q = V := by
  rw [epi_iff_imageSubobject_eq_top]
  constructor
  · intro him
    rw [← exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap e hPU hQV heP heU,
      him, exists_arrow_pullback_subquotientπ_top]
  · intro hUV
    apply Subobject.pullback_obj_injective_of_epi (subquotientπ V Q hQV)
    apply exists_arrow_obj_injective V
    rw [exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap,
      exists_arrow_pullback_subquotientπ_top, hUV]

/-- A canonical subquotient morphism `U / P ⟶ V / Q` induced by `e : A ⟶ B` is a monomorphism
if and only if `e⁻¹(Q) ⊓ U = P`. -/
theorem mono_subquotientMap_iff {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    Mono (subquotientMap e hPU hQV heP heU) ↔ (Subobject.pullback e).obj Q ⊓ U = P := by
  rw [mono_iff_kernelSubobject_eq_bot]
  constructor
  · intro hker
    rw [← exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap e hPU hQV heP heU,
      hker, exists_arrow_pullback_subquotientπ_bot]
  · intro hPQ
    apply Subobject.pullback_obj_injective_of_epi (subquotientπ U P hPU)
    apply exists_arrow_obj_injective U
    rw [exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap,
      exists_arrow_pullback_subquotientπ_bot, hPQ]

/-- A canonical subquotient morphism `U / P ⟶ V / Q` induced by `e : A ⟶ B` is an isomorphism
if and only if `e(U) ⊔ Q = V` and `e⁻¹(Q) ⊓ U = P`. -/
theorem isIso_subquotientMap_iff {A B : C} (e : A ⟶ B)
    {U P : Subobject A} {V Q : Subobject B} (hPU : P ≤ U) (hQV : Q ≤ V)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V) :
    IsIso (subquotientMap e hPU hQV heP heU) ↔
      (Subobject.exists e).obj U ⊔ Q = V ∧ (Subobject.pullback e).obj Q ⊓ U = P := by
  rw [isIso_iff_mono_and_epi, mono_subquotientMap_iff, epi_subquotientMap_iff, and_comm]

private theorem pullback_le_pullback_iff_of_epi {X Y : C} (π : X ⟶ Y) [Epi π]
    (S₁ S₂ : Subobject Y) :
    (Subobject.pullback π).obj S₁ ≤ (Subobject.pullback π).obj S₂ ↔ S₁ ≤ S₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Subobject.pullback π).monotone h⟩
  have hmono := (Subobject.exists π).monotone h
  rw [exists_pullback_eq_inf_imageSubobject, exists_pullback_eq_inf_imageSubobject,
    (epi_iff_imageSubobject_eq_top π).mp inferInstance, inf_top_eq, inf_top_eq] at hmono
  exact hmono

/-- Composite vanishing criterion: the composite `U / P ⟶ V / Q ⟶ W / R` vanishes if and only
if `e(U) ⊔ Q ≤ f⁻¹(R) ⊓ V`. -/
theorem subquotientMap_comp_eq_zero_iff {A B D : C} (e : A ⟶ B) (f : B ⟶ D)
    {U P : Subobject A} {V Q : Subobject B} {W R : Subobject D}
    (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
    (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W) :
    subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV = 0 ↔
      (Subobject.exists e).obj U ⊔ Q ≤ (Subobject.pullback f).obj R ⊓ V := by
  let α := subquotientMap e hPU hQV heP heU
  let β := subquotientMap f hQV hRW hfQ hfV
  have him_le :
      (Subobject.exists e).obj U ⊔ Q ≤ (Subobject.pullback f).obj R ⊓ V ↔
        imageSubobject α ≤ kernelSubobject β := by
    rw [← pullback_le_pullback_iff_of_epi (subquotientπ V Q hQV),
      ← Subobject.exists_le_exists_iff_of_mono V.arrow,
      exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap e hPU hQV heP heU,
      exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap f hQV hRW hfQ hfV]
  constructor
  · intro w
    exact him_le.mpr (image_le_kernel α β w)
  · intro hle
    have him : imageSubobject α ≤ kernelSubobject β := him_le.mp hle
    change α ≫ β = 0
    rw [← imageSubobject_arrow_comp α, Category.assoc, ← Subobject.ofLE_arrow him,
      Category.assoc, kernelSubobject_arrow_comp, comp_zero, comp_zero]

/-- **Exactness criterion for sequences of subquotients**: given a vanishing composite
`U / P ⟶ V / Q ⟶ W / R`, the short complex is exact if and only if
`e(U) ⊔ Q = f⁻¹(R) ⊓ V`. -/
theorem shortComplex_subquotientMap_exact_iff {A B D : C} (e : A ⟶ B) (f : B ⟶ D)
    {U P : Subobject A} {V Q : Subobject B} {W R : Subobject D}
    (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
    (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W)
    (w : subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV = 0) :
    (ShortComplex.mk (subquotientMap e hPU hQV heP heU)
      (subquotientMap f hQV hRW hfQ hfV) w).Exact ↔
      (Subobject.exists e).obj U ⊔ Q = (Subobject.pullback f).obj R ⊓ V := by
  rw [ShortComplex.exact_iff_image_eq_kernel]
  constructor
  · intro heq
    rw [← exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap e hPU hQV heP heU,
      ← exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap f hQV hRW hfQ hfV,
      heq]
  · intro heq
    apply Subobject.pullback_obj_injective_of_epi (subquotientπ V Q hQV)
    apply exists_arrow_obj_injective V
    rw [exists_arrow_pullback_subquotientπ_imageSubobject_subquotientMap,
      exists_arrow_pullback_subquotientπ_kernelSubobject_subquotientMap, heq]

/-- **Sufficient condition for exactness of canonical subquotient sequences**: if
`e(U) ⊔ Q = f⁻¹(R) ⊓ V`, then the canonical composite `U / P ⟶ V / Q ⟶ W / R` vanishes and
is exact at `V / Q`. -/
theorem shortComplex_subquotientMap_exact_of_eq {A B D : C} (e : A ⟶ B) (f : B ⟶ D)
    {U P : Subobject A} {V Q : Subobject B} {W R : Subobject D}
    (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W)
    (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
    (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W)
    (heq : (Subobject.exists e).obj U ⊔ Q = (Subobject.pullback f).obj R ⊓ V) :
    ∃ w : subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV = 0,
      (ShortComplex.mk (subquotientMap e hPU hQV heP heU)
        (subquotientMap f hQV hRW hfQ hfV) w).Exact := by
  have w : subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV = 0 :=
    (subquotientMap_comp_eq_zero_iff e f hPU hQV hRW heP heU hfQ hfV).mpr heq.le
  exact ⟨w, (shortComplex_subquotientMap_exact_iff e f hPU hQV hRW heP heU hfQ hfV w).mpr heq⟩

end ExactnessAndIso

section Witnesses

private theorem zmodTwo_top_ne_bot :
    (⊤ : Subobject (ModuleCat.of (ZMod 2) (ZMod 2))) ≠ ⊥ := by
  have hnot : ¬ IsZero (ModuleCat.of (ZMod 2) (ZMod 2)) := fun hz ↦
    one_ne_zero (ConcreteCategory.congr_hom (hz.eq_of_tgt (𝟙 _) 0) 1)
  have := Subobject.nontrivial_of_not_isZero hnot
  exact top_ne_bot

/-- Positive non-vacuity witness: in `ModuleCat.{0} (ZMod 2)`, the nontrivial subquotients
`(⊤ / ⊥) ⟶ (⊤ / ⊥) ⟶ (⊤ / ⊤)` along `𝟙` and `0` form a nontrivial exact sequence. -/
theorem exists_nontrivial_exact_subquotient_sequence :
    ∃ (A : ModuleCat.{0} (ZMod 2)) (_ : Nontrivial A)
      (e : A ⟶ A) (f : A ⟶ A) (U P V Q W R : Subobject A)
      (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W)
      (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
      (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W)
      (w : subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV = 0),
      (ShortComplex.mk (subquotientMap e hPU hQV heP heU)
        (subquotientMap f hQV hRW hfQ hfV) w).Exact ∧
      ¬ IsZero (subquotient U P hPU) ∧ ¬ IsZero (subquotient V Q hQV) := by
  let A : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  have hne : (⊤ : Subobject A) ≠ ⊥ := zmodTwo_top_ne_bot
  have hPU : (⊥ : Subobject A) ≤ ⊤ := bot_le
  have hQV : (⊥ : Subobject A) ≤ ⊤ := bot_le
  have hRW : (⊤ : Subobject A) ≤ ⊤ := le_rfl
  have heP : (Subobject.exists (𝟙 A)).obj ⊥ ≤ (⊥ : Subobject A) := by rw [exists_bot_obj]
  have heU : (⊤ : Subobject A) ≤ (Subobject.pullback (𝟙 A)).obj ⊤ := by
    rw [Subobject.pullback_id]
  have hfQ : (Subobject.exists (0 : A ⟶ A)).obj ⊥ ≤ (⊤ : Subobject A) := le_top
  have hfV : (⊤ : Subobject A) ≤ (Subobject.pullback (0 : A ⟶ A)).obj ⊤ := by
    rw [pullback_zero_obj]
  have heq : (Subobject.exists (𝟙 A)).obj ⊤ ⊔ (⊥ : Subobject A) =
      (Subobject.pullback (0 : A ⟶ A)).obj ⊤ ⊓ ⊤ := by
    rw [exists_id_obj, pullback_zero_obj, sup_bot_eq, inf_top_eq]
  obtain ⟨w, hex⟩ := shortComplex_subquotientMap_exact_of_eq (𝟙 A) (0 : A ⟶ A)
    hPU hQV hRW heP heU hfQ hfV heq
  refine ⟨A, inferInstanceAs (Nontrivial (ZMod 2)), 𝟙 A, 0, ⊤, ⊥, ⊤, ⊥, ⊤, ⊤, hPU, hQV, hRW,
    heP, heU, hfQ, hfV, w, hex, ?_, ?_⟩
  · rw [isZero_subquotient_iff]; exact hne
  · rw [isZero_subquotient_iff]; exact hne

/-- Negative sharpness witness: in `ModuleCat.{0} (ZMod 2)`, `⊥ / ⊥ ⟶ ⊤ / ⊥ ⟶ ⊤ / ⊤` along
`(𝟙, 𝟙)` has vanishing composite but fails exactness (`e(U) ⊔ Q = ⊥ ≠ ⊤ = f⁻¹(R) ⊓ V`) and its
first map is not an epimorphism. -/
theorem exists_nontrivial_not_exact_subquotient_sequence :
    ∃ (A : ModuleCat.{0} (ZMod 2)) (_ : Nontrivial A)
      (e f : A ⟶ A) (U P V Q W R : Subobject A)
      (hPU : P ≤ U) (hQV : Q ≤ V) (hRW : R ≤ W)
      (heP : (Subobject.exists e).obj P ≤ Q) (heU : U ≤ (Subobject.pullback e).obj V)
      (hfQ : (Subobject.exists f).obj Q ≤ R) (hfV : V ≤ (Subobject.pullback f).obj W)
      (w : subquotientMap e hPU hQV heP heU ≫ subquotientMap f hQV hRW hfQ hfV = 0),
      ¬ (ShortComplex.mk (subquotientMap e hPU hQV heP heU)
          (subquotientMap f hQV hRW hfQ hfV) w).Exact ∧
        ¬ Epi (subquotientMap e hPU hQV heP heU) := by
  let A : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  have hne : (⊥ : Subobject A) ≠ ⊤ := zmodTwo_top_ne_bot.symm
  have hPU : (⊥ : Subobject A) ≤ ⊥ := le_rfl
  have hQV : (⊥ : Subobject A) ≤ ⊤ := bot_le
  have hRW : (⊤ : Subobject A) ≤ ⊤ := le_rfl
  have heP : (Subobject.exists (𝟙 A)).obj ⊥ ≤ (⊥ : Subobject A) := by rw [exists_bot_obj]
  have heU : (⊥ : Subobject A) ≤ (Subobject.pullback (𝟙 A)).obj ⊤ := bot_le
  have hfQ : (Subobject.exists (𝟙 A)).obj ⊥ ≤ (⊤ : Subobject A) := le_top
  have hfV : (⊤ : Subobject A) ≤ (Subobject.pullback (𝟙 A)).obj ⊤ := by
    rw [Subobject.pullback_id]
  have w : subquotientMap (𝟙 A) hPU hQV heP heU ≫ subquotientMap (𝟙 A) hQV hRW hfQ hfV = 0 := by
    rw [subquotientMap_comp_eq_zero_iff]
    simp [exists_bot_obj, Subobject.pullback_id]
  refine ⟨A, inferInstanceAs (Nontrivial (ZMod 2)), 𝟙 A, 𝟙 A, ⊥, ⊥, ⊤, ⊥, ⊤, ⊤, hPU, hQV, hRW,
    heP, heU, hfQ, hfV, w, ?_, ?_⟩
  · rw [shortComplex_subquotientMap_exact_iff]
    simp [exists_bot_obj, Subobject.pullback_id, hne]
  · rw [epi_subquotientMap_iff]
    simp [exists_bot_obj, hne]

end Witnesses

end Subquotient

end CategoryTheory.Subobject
