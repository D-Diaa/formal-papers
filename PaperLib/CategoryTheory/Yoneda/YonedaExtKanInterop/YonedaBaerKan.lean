/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.KanExtension.OppositePresheafLan
public import PaperLib.CategoryTheory.Exact.ConflationK0Interop.ExactExtriangulatedBridge
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.Ext.BaerSum

/-!
# Yoneda `Ext¹`, Baer Sums, Derived `Ext`, and Pointwise Left Kan Extensions

This module bridges Quillen exact-category Yoneda `Ext¹` (`TauCeti.ExactStructure.Ext1`) with
Mathlib's derived `Ext¹` (building on
`PaperLib.CategoryTheory.Exact.ConflationK0Interop.ExactExtriangulatedBridge`) and the
pointwise left Kan extension framework
(`PaperLib.CategoryTheory.KanExtension.OppositePresheafLan`).
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.YonedaExtKanInterop.splittingOfRelTrivial`: explicit splitting of the
  underlying short complex induced by a Yoneda equivalence with the trivial extension.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1Presheaf`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1Copresheaf`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1PresheafPushout`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1Bifunctor`: Yoneda `Ext¹` presheaves,
  copresheaves, pushout natural transformations, and the `Ext¹` bifunctor.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1PresheafMapOfConflationExact`: natural
  transformation on `Ext¹` presheaves induced by an additive conflation-exact functor.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.derivedExt1Presheaf`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.derivedExt1PresheafPushout`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.toExtPresheafHom`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.abelianExt1PresheafIso`: derived `Ext¹` presheaf,
  comparison morphism, and natural isomorphism in an abelian category with enough projectives.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1PresheafIsPointwiseLeftKanExtension`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1LanOpDescOfConflationExact`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.yonedaOfExt1`: pointwise left Kan extension,
  universal conflation-exact comparison morphism, and Yoneda classification of `Ext¹` classes.

## Main results

* `PaperLib.CategoryTheory.YonedaExtKanInterop.splitExtension_eq_zero_in_ext1_iff`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.splitExtension_tfae`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.splitExtension_pullback_iff`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.splitExtension_pushout_iff`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.splitExtension_of_splitExactStructure`:
  splitting characterizations of zero in Yoneda `Ext¹`.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.baerSum_pushoutPullback_comm_bifunctor`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1_biprod_pushout_map`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1_biprod_pullback_map`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.pullbackLinearMap_comp_pushoutLinearMap`:
  Baer-sum bifunctoriality, external biproduct functoriality, and linear-map compatibility.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.toExt_biprod`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.abelianEquiv_preserves_baerAdd_simp`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.abelianEquiv_symm_add`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.abelianExt1PresheafIso_naturality`:
  additive compatibility with derived `Ext¹` and naturality of the presheaf isomorphism.
* `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1_presheaf_lanOp_compatibility`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.ext1LanOpDescOfConflationExact_colimit_iota`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.yonedaEquiv_compYonedaIsoYonedaCompLan_ext1`,
  `PaperLib.CategoryTheory.YonedaExtKanInterop.yonedaEquiv_compYonedaIsoYonedaCompLan_ext1_desc`:
  pointwise left Kan extension compatibility and Yoneda representability bridge.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956.
* S. Mac Lane, *Homology*, Classics in Mathematics, Springer-Verlag, Berlin, 1963,
  doi:10.1007/978-3-642-62029-4.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, doi:10.1007/978-1-4612-9839-7.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer-Verlag, Berlin, 2006, doi:10.1007/3-540-27950-4.
* T. Bühler, *Exact categories*, Expo. Math. **28** (2010), no. 1, 1--69,
  doi:10.1016/j.exmath.2009.04.004.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.ExactStructure

namespace PaperLib.CategoryTheory.YonedaExtKanInterop

universe u u₁ u₂ v v₁ v₂ w t

/-! ### Section 1: Splitting characterizations in Yoneda `Ext¹` -/

section Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-- A Yoneda equivalence with the trivial extension induces an explicit splitting of the underlying
short complex. -/
noncomputable def splittingOfRelTrivial {Z X : C} {e : E.Extension Z X}
    (h : e.Rel (Extension.trivial E Z X)) : e.shortComplex.Splitting := by
  have h' : ∃ φ : e.obj ≅ X ⊞ Z, e.f ≫ φ.hom = biprod.inl ∧ φ.hom ≫ biprod.snd = e.g :=
    (Extension.rel_iff e (Extension.trivial E Z X)).mp h
  let φ : e.obj ≅ X ⊞ Z := Classical.choose h'
  have hφ : e.f ≫ φ.hom = biprod.inl ∧ φ.hom ≫ biprod.snd = e.g := Classical.choose_spec h'
  have h1 : biprod.inl ≫ φ.inv = e.f := by
    rw [← hφ.1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : φ.inv ≫ e.g = biprod.snd := by rw [← hφ.2, Iso.inv_hom_id_assoc]
  exact
    { r := φ.hom ≫ biprod.fst
      s := biprod.inr ≫ φ.inv
      f_r := by change e.f ≫ φ.hom ≫ biprod.fst = 𝟙 X; rw [← Category.assoc, hφ.1, biprod.inl_fst]
      s_g := by change (biprod.inr ≫ φ.inv) ≫ e.g = 𝟙 Z; rw [Category.assoc, h2, biprod.inr_snd]
      id := by
        change (φ.hom ≫ biprod.fst) ≫ e.f + e.g ≫ (biprod.inr ≫ φ.inv) = 𝟙 e.obj
        rw [← h1, ← hφ.2, Category.assoc, Category.assoc, ← Category.assoc biprod.fst,
          ← Category.assoc biprod.snd, ← Preadditive.comp_add, ← Preadditive.add_comp,
          biprod.total, Category.id_comp, Iso.hom_inv_id] }

/-- A Yoneda extension vanishes in `Ext¹` if and only if its underlying short complex splits. -/
theorem splitExtension_eq_zero_in_ext1_iff {Z X : C} (e : E.Extension Z X) :
    Ext1.mk e = 0 ↔ Nonempty e.shortComplex.Splitting := by
  refine ⟨fun h ↦ ?_, fun ⟨s⟩ ↦ ?_⟩
  · rw [Ext1.zero_def, Ext1.mk_eq_mk_iff] at h
    exact ⟨splittingOfRelTrivial h⟩
  · have : IsSplitEpi e.g := s.isSplitEpi_g
    exact (Ext1.mk_eq_zero_iff_isSplitEpi e).mpr this

/-- Five equivalent characterizations of triviality of a Yoneda extension in `Ext¹`. -/
theorem splitExtension_tfae {Z X : C} (e : E.Extension Z X) :
    List.TFAE
      [Ext1.mk e = 0, Nonempty e.shortComplex.Splitting, IsSplitEpi e.g,
       IsSplitMono e.f, e.Rel (Extension.trivial E Z X)] := by
  tfae_have 1 ↔ 2 := splitExtension_eq_zero_in_ext1_iff e
  tfae_have 1 ↔ 3 := Ext1.mk_eq_zero_iff_isSplitEpi e
  tfae_have 1 ↔ 4 := Ext1.mk_eq_zero_iff_isSplitMono e
  tfae_have 1 ↔ 5 := by rw [Ext1.zero_def, Ext1.mk_eq_mk_iff]
  tfae_finish

/-- A Yoneda extension vanishes in `Ext¹` if and only if its deflation admits a section. -/
theorem splitExtension_iff_exists_section {Z X : C} (e : E.Extension Z X) :
    Ext1.mk e = 0 ↔ ∃ s : Z ⟶ e.obj, s ≫ e.g = 𝟙 Z := by
  rw [Ext1.mk_eq_zero_iff_isSplitEpi]
  exact ⟨fun _ ↦ ⟨section_ e.g, IsSplitEpi.id e.g⟩, fun ⟨s, hs⟩ ↦ IsSplitEpi.mk' ⟨s, hs⟩⟩

/-- A Yoneda extension vanishes in `Ext¹` if and only if its inflation admits a retraction. -/
theorem splitExtension_iff_exists_retraction {Z X : C} (e : E.Extension Z X) :
    Ext1.mk e = 0 ↔ ∃ r : e.obj ⟶ X, e.f ≫ r = 𝟙 X := by
  rw [Ext1.mk_eq_zero_iff_isSplitMono]
  exact ⟨fun _ ↦ ⟨retraction e.f, IsSplitMono.id e.f⟩, fun ⟨r, hr⟩ ↦ IsSplitMono.mk' ⟨r, hr⟩⟩

/-- The pullback extension `e.pullback u` splits if and only if `u` lifts through `e.g`. -/
theorem splitExtension_pullback_iff {W Z X : C} (e : E.Extension Z X) (u : W ⟶ Z) :
    Nonempty (e.pullback u).shortComplex.Splitting ↔ ∃ t : W ⟶ e.obj, t ≫ e.g = u := by
  rw [← splitExtension_eq_zero_in_ext1_iff, ← Ext1.pullback_mk, Ext1.mk_pullback_eq_zero_iff]

/-- The pushout extension `e.pushout v` splits if and only if `v` extends along `e.f`. -/
theorem splitExtension_pushout_iff {W Z X : C} (e : E.Extension Z X) (v : X ⟶ W) :
    Nonempty (e.pushout v).shortComplex.Splitting ↔ ∃ t : e.obj ⟶ W, e.f ≫ t = v := by
  rw [← splitExtension_eq_zero_in_ext1_iff, ← Ext1.pushout_mk, Ext1.mk_pushout_eq_zero_iff]

/-- Every extension in the split exact structure vanishes in `Ext¹` and admits a splitting. -/
theorem splitExtension_of_splitExactStructure {Z X : C}
    (e : (ExactStructure.split C).Extension Z X) :
    Ext1.mk e = 0 ∧ Nonempty e.shortComplex.Splitting := by
  have hsplit : Nonempty e.shortComplex.Splitting :=
    (ExactStructure.split_conflation e.shortComplex).mp e.conflation
  exact ⟨(splitExtension_eq_zero_in_ext1_iff e).mpr hsplit, hsplit⟩

end Splitting

/-! ### Section 2: Baer-sum bifunctoriality, linear maps, presheaves, and conflation-exact maps -/

section BaerSumBifunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-- Baer addition is bifunctorially compatible with simultaneous pushout and pullback, and pushout
and pullback commute on Baer sums. -/
theorem baerSum_pushoutPullback_comm_bifunctor {Z Z' X X' : C}
    (ξ₁ ξ₂ : E.Ext1 Z X) (v : X ⟶ X') (u : Z' ⟶ Z) :
    ((ξ₁ + ξ₂).pushout v).pullback u =
      (ξ₁.pullback u).pushout v + (ξ₂.pullback u).pushout v := by
  rw [Ext1.add_pushout, Ext1.add_pullback, Ext1.pushout_pullback, Ext1.pushout_pullback]

/-- External biproduct of Yoneda extensions is covariant under `biprod.map`. -/
theorem ext1_biprod_pushout_map {Z₁ Z₂ X₁ X₂ X₁' X₂' : C}
    (ξ₁ : E.Ext1 Z₁ X₁) (ξ₂ : E.Ext1 Z₂ X₂) (v₁ : X₁ ⟶ X₁') (v₂ : X₂ ⟶ X₂') :
    (ξ₁.biprod ξ₂).pushout (biprod.map v₁ v₂) = (ξ₁.pushout v₁).biprod (ξ₂.pushout v₂) := by
  induction ξ₁ using Ext1.induction with
  | h e₁ =>
    induction ξ₂ using Ext1.induction with
    | h e₂ =>
      rw [Ext1.biprod_mk, Ext1.pushout_mk, Ext1.pushout_mk, Ext1.pushout_mk, Ext1.biprod_mk,
        Ext1.mk_eq_mk_iff]
      refine Extension.pushout_rel (biprod.map (e₁.pushoutInl v₁) (e₂.pushoutInl v₂)) ?_ ?_
      · change biprod.map e₁.f e₂.f ≫ biprod.map (e₁.pushoutInl v₁) (e₂.pushoutInl v₂) =
          biprod.map v₁ v₂ ≫ biprod.map (e₁.pushout v₁).f (e₂.pushout v₂).f
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, e₁.f_pushoutInl v₁]
        · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, e₂.f_pushoutInl v₂]
      · change biprod.map (e₁.pushoutInl v₁) (e₂.pushoutInl v₂) ≫
            biprod.map (e₁.pushout v₁).g (e₂.pushout v₂).g =
          biprod.map e₁.g e₂.g
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc,
            e₁.pushoutInl_pushout_g v₁]
        · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc,
            e₂.pushoutInl_pushout_g v₂]

/-- External biproduct of Yoneda extensions is contravariant under `biprod.map`. -/
theorem ext1_biprod_pullback_map {Z₁ Z₂ Z₁' Z₂' X₁ X₂ : C}
    (ξ₁ : E.Ext1 Z₁ X₁) (ξ₂ : E.Ext1 Z₂ X₂) (u₁ : Z₁' ⟶ Z₁) (u₂ : Z₂' ⟶ Z₂) :
    (ξ₁.biprod ξ₂).pullback (biprod.map u₁ u₂) = (ξ₁.pullback u₁).biprod (ξ₂.pullback u₂) := by
  induction ξ₁ using Ext1.induction with
  | h e₁ =>
    induction ξ₂ using Ext1.induction with
    | h e₂ =>
      rw [Ext1.biprod_mk, Ext1.pullback_mk, Ext1.pullback_mk, Ext1.pullback_mk, Ext1.biprod_mk,
        Ext1.mk_eq_mk_iff]
      refine (Extension.rel_pullback (biprod.map (e₁.pullbackFst u₁) (e₂.pullbackFst u₂))
        ?_ ?_).symm
      · change biprod.map (e₁.pullback u₁).f (e₂.pullback u₂).f ≫
            biprod.map (e₁.pullbackFst u₁) (e₂.pullbackFst u₂) =
          biprod.map e₁.f e₂.f
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc,
            e₁.pullback_f_pullbackFst u₁]
        · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc,
            e₂.pullback_f_pullbackFst u₂]
      · change biprod.map (e₁.pullbackFst u₁) (e₂.pullbackFst u₂) ≫ biprod.map e₁.g e₂.g =
          biprod.map (e₁.pullback u₁).g (e₂.pullback u₂).g ≫ biprod.map u₁ u₂
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, e₁.pullbackFst_g u₁]
        · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, e₂.pullbackFst_g u₂]

/-- The external biproduct of two split extension classes is split. -/
@[scoped simp]
theorem ext1_biprod_zero {Z₁ Z₂ X₁ X₂ : C} :
    (0 : E.Ext1 Z₁ X₁).biprod (0 : E.Ext1 Z₂ X₂) = 0 := by
  rw [Ext1.zero_def, Ext1.zero_def, Ext1.biprod_mk, Ext1.mk_eq_zero_iff_isSplitEpi]
  change IsSplitEpi (biprod.map (biprod.snd : X₁ ⊞ Z₁ ⟶ Z₁) (biprod.snd : X₂ ⊞ Z₂ ⟶ Z₂))
  refine IsSplitEpi.mk' ⟨biprod.map biprod.inr biprod.inr, ?_⟩
  apply biprod.hom_ext <;> simp

section LinearMaps

variable (R : Type t) [Ring R] [Linear R C]

/-- Pushout along the identity morphism is the identity linear map on `Ext¹`. -/
@[scoped simp]
theorem pushoutLinearMap_id {Z X : C} :
    Ext1.pushoutLinearMap (E := E) (Z := Z) R (𝟙 X) = LinearMap.id := by ext ξ; simp

/-- Pushout linear maps compose covariantly. -/
@[scoped simp]
theorem pushoutLinearMap_comp {Z X X' X'' : C} (v : X ⟶ X') (v' : X' ⟶ X'') :
    (Ext1.pushoutLinearMap (E := E) (Z := Z) R v').comp (Ext1.pushoutLinearMap R v) =
      Ext1.pushoutLinearMap R (v ≫ v') := by ext ξ; simp [Ext1.pushout_pushout]

/-- Pushout along the zero morphism is the zero linear map. -/
@[scoped simp]
theorem pushoutLinearMap_zero {Z X X' : C} :
    Ext1.pushoutLinearMap (E := E) (Z := Z) R (0 : X ⟶ X') = 0 := by ext ξ; simp

/-- Pushout linear maps are additive in the morphism argument. -/
@[scoped simp]
theorem pushoutLinearMap_add {Z X X' : C} (v₁ v₂ : X ⟶ X') :
    Ext1.pushoutLinearMap (E := E) (Z := Z) R (v₁ + v₂) =
      Ext1.pushoutLinearMap R v₁ + Ext1.pushoutLinearMap R v₂ := by ext ξ; simp [Ext1.pushout_add]

/-- Pullback along the identity morphism is the identity linear map on `Ext¹`. -/
@[scoped simp]
theorem pullbackLinearMap_id {Z X : C} :
    Ext1.pullbackLinearMap (E := E) (X := X) R (𝟙 Z) = LinearMap.id := by ext ξ; simp

/-- Pullback linear maps compose contravariantly. -/
@[scoped simp]
theorem pullbackLinearMap_comp {Z Z' Z'' X : C} (u : Z' ⟶ Z) (u' : Z'' ⟶ Z') :
    (Ext1.pullbackLinearMap (E := E) (X := X) R u').comp (Ext1.pullbackLinearMap R u) =
      Ext1.pullbackLinearMap R (u' ≫ u) := by ext ξ; simp [Ext1.pullback_pullback]

/-- Pullback along the zero morphism is the zero linear map. -/
@[scoped simp]
theorem pullbackLinearMap_zero {Z Z' X : C} :
    Ext1.pullbackLinearMap (E := E) (X := X) R (0 : Z' ⟶ Z) = 0 := by ext ξ; simp

/-- Pullback linear maps are additive in the morphism argument. -/
@[scoped simp]
theorem pullbackLinearMap_add {Z Z' X : C} (u₁ u₂ : Z' ⟶ Z) :
    Ext1.pullbackLinearMap (E := E) (X := X) R (u₁ + u₂) =
      Ext1.pullbackLinearMap R u₁ + Ext1.pullbackLinearMap R u₂ := by
  ext ξ; simp [Ext1.pullback_add]

/-- Pushout and pullback linear maps commute. -/
theorem pullbackLinearMap_comp_pushoutLinearMap {Z Z' X X' : C} (u : Z' ⟶ Z) (v : X ⟶ X') :
    (Ext1.pullbackLinearMap (E := E) R u).comp (Ext1.pushoutLinearMap R v) =
      (Ext1.pushoutLinearMap R v).comp (Ext1.pullbackLinearMap R u) := by
  ext ξ; simp [Ext1.pushout_pullback]

end LinearMaps

variable (E)

/-- The contravariant presheaf `Z ↦ E.Ext1 Z X` induced by pullback of Yoneda extensions. -/
@[expose]
noncomputable def ext1Presheaf (X : C) : Cᵒᵖ ⥤ Type (max u v) where
  obj Z := E.Ext1 Z.unop X
  map u := TypeCat.ofHom fun ξ ↦ ξ.pullback u.unop
  map_id _ := by ext ξ; exact Ext1.pullback_id ξ
  map_comp u₁ u₂ := by ext ξ; exact (Ext1.pullback_pullback ξ u₁.unop u₂.unop).symm

/-- Object evaluation of `ext1Presheaf`. -/
theorem ext1Presheaf_obj (X : C) (Z : Cᵒᵖ) : (ext1Presheaf E X).obj Z = E.Ext1 Z.unop X := rfl

/-- Morphism action of `ext1Presheaf`. -/
@[simp]
theorem ext1Presheaf_map_apply (X : C) {Z Z' : Cᵒᵖ} (u : Z ⟶ Z') (ξ : E.Ext1 Z.unop X) :
    (ext1Presheaf E X).map u ξ = ξ.pullback u.unop := rfl

/-- The covariant copresheaf `X ↦ E.Ext1 Z X` induced by pushout of Yoneda extensions. -/
@[expose]
noncomputable def ext1Copresheaf (Z : C) : C ⥤ Type (max u v) where
  obj X := E.Ext1 Z X
  map v := TypeCat.ofHom fun ξ ↦ ξ.pushout v
  map_id _ := by ext ξ; exact Ext1.pushout_id ξ
  map_comp v₁ v₂ := by ext ξ; exact (Ext1.pushout_pushout ξ v₁ v₂).symm

/-- Object evaluation of `ext1Copresheaf`. -/
theorem ext1Copresheaf_obj (Z X : C) : (ext1Copresheaf E Z).obj X = E.Ext1 Z X := rfl

/-- Morphism action of `ext1Copresheaf`. -/
@[simp]
theorem ext1Copresheaf_map_apply (Z : C) {X X' : C} (v : X ⟶ X') (ξ : E.Ext1 Z X) :
    (ext1Copresheaf E Z).map v ξ = ξ.pushout v := rfl

/-- Pushout along `v : X ⟶ X'` as a natural transformation between `ext1Presheaf` functors. -/
noncomputable def ext1PresheafPushout {X X' : C} (v : X ⟶ X') :
    ext1Presheaf E X ⟶ ext1Presheaf E X' where
  app _ := TypeCat.ofHom fun ξ ↦ ξ.pushout v
  naturality _ _ u := by ext ξ; exact (Ext1.pushout_pullback ξ v u.unop).symm

/-- Componentwise evaluation of `ext1PresheafPushout`. -/
@[simp]
theorem ext1PresheafPushout_app_apply {X X' : C} (v : X ⟶ X') (Z : Cᵒᵖ) (ξ : E.Ext1 Z.unop X) :
    (ext1PresheafPushout E v).app Z ξ = ξ.pushout v := by rfl

/-- Pushout natural transformation along the identity is the identity natural transformation. -/
@[simp]
theorem ext1PresheafPushout_id (X : C) :
    ext1PresheafPushout E (𝟙 X) = 𝟙 (ext1Presheaf E X) := by
  ext Z ξ; exact Ext1.pushout_id ξ

/-- Pushout natural transformations compose covariantly. -/
@[simp]
theorem ext1PresheafPushout_comp {X X' X'' : C} (v : X ⟶ X') (v' : X' ⟶ X'') :
    ext1PresheafPushout E (v ≫ v') = ext1PresheafPushout E v ≫ ext1PresheafPushout E v' := by
  ext Z ξ; exact (Ext1.pushout_pushout ξ v v').symm

/-- The Yoneda `Ext¹` presheaf bifunctor `C ⥤ Cᵒᵖ ⥤ Type (max u v)`. -/
@[expose]
noncomputable def ext1Bifunctor : C ⥤ Cᵒᵖ ⥤ Type (max u v) where
  obj X := ext1Presheaf E X
  map v := ext1PresheafPushout E v
  map_id X := ext1PresheafPushout_id E X
  map_comp v v' := ext1PresheafPushout_comp E v v'

/-- Object evaluation of `ext1Bifunctor`. -/
@[simp]
theorem ext1Bifunctor_obj (X : C) : (ext1Bifunctor E).obj X = ext1Presheaf E X := rfl

/-- Morphism evaluation of `ext1Bifunctor`. -/
@[simp]
theorem ext1Bifunctor_map {X X' : C} (v : X ⟶ X') :
    (ext1Bifunctor E).map v = ext1PresheafPushout E v := rfl

end BaerSumBifunctor

/-! #### Conflation-exact functor transport on Yoneda `Ext¹` presheaves -/

section ConflationExactPresheafMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D}

/-- Natural transformation `ext1Presheaf E X ⟶ F.op ⋙ ext1Presheaf E' (F.obj X)` induced by an
additive conflation-exact functor `F : C ⥤ D` between exact categories in the same universe pair. -/
noncomputable def ext1PresheafMapOfConflationExact {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) (X : C) :
    ext1Presheaf E X ⟶ F.op ⋙ ext1Presheaf E' (F.obj X) where
  app Z := TypeCat.ofHom fun ξ ↦ ConflationK0Interop.ext1MapOfConflationExact hF Z.unop X ξ
  naturality _ _ u := by
    ext ξ; exact ConflationK0Interop.ext1MapOfConflationExact_pullback hF u.unop ξ

/-- Componentwise evaluation of `ext1PresheafMapOfConflationExact`. -/
theorem ext1PresheafMapOfConflationExact_app_apply {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) (X : C) (Z : Cᵒᵖ) (ξ : E.Ext1 Z.unop X) :
    (ext1PresheafMapOfConflationExact hF X).app Z ξ =
      ConflationK0Interop.ext1MapOfConflationExact hF Z.unop X ξ := by rfl

/-- Naturality of `ext1PresheafMapOfConflationExact` in the covariant variable `X`. -/
theorem ext1PresheafMapOfConflationExact_naturality {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) {X X' : C} (v : X ⟶ X') :
    ext1PresheafPushout E v ≫ ext1PresheafMapOfConflationExact hF X' =
      ext1PresheafMapOfConflationExact hF X ≫
        Functor.whiskerLeft F.op (ext1PresheafPushout E' (F.map v)) := by
  ext Z ξ; exact ConflationK0Interop.ext1MapOfConflationExact_pushout hF v ξ

end ConflationExactPresheafMap

/-! ### Section 3: Abelian comparison, additive equivalence, and derived `Ext¹` presheaf -/

section AbelianDerivedExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The comparison map `Ext1.toExt` sends the external biproduct of two Yoneda extensions to the
block-diagonal sum in derived `Ext¹`. -/
theorem toExt_biprod {E : ExactStructure C} {Z₁ Z₂ X₁ X₂ : C}
    (ξ₁ : E.Ext1 Z₁ X₁) (ξ₂ : E.Ext1 Z₂ X₂) :
    (ξ₁.biprod ξ₂).toExt =
      (Abelian.Ext.mk₀ biprod.fst).comp
          (ξ₁.toExt.comp (Abelian.Ext.mk₀ biprod.inl) (add_zero 1)) (zero_add 1) +
        (Abelian.Ext.mk₀ biprod.snd).comp
          (ξ₂.toExt.comp (Abelian.Ext.mk₀ biprod.inr) (add_zero 1)) (zero_add 1) := by
  induction ξ₁ using Ext1.induction with
  | h e₁ =>
    induction ξ₂ using Ext1.induction with
    | h e₂ =>
      rw [Ext1.biprod_mk, Ext1.toExt_mk, Ext1.toExt_mk, Ext1.toExt_mk]
      exact e₁.isKernelCokernelPair.shortExact.extClass_biprod e₂.isKernelCokernelPair.shortExact

private theorem toExt_add_aux {E : ExactStructure C} {Z X : C} (ξ₁ ξ₂ : E.Ext1 Z X) :
    (ξ₁ + ξ₂).toExt = ξ₁.toExt + ξ₂.toExt := by
  rw [Ext1.add_def, Ext1.toExt_pullback, Ext1.toExt_pushout, toExt_biprod]
  simp only [Abelian.Ext.add_comp, Abelian.Ext.comp_add,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
    Abelian.Ext.mk₀_comp_mk₀, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc, biprod.inr_desc,
    Abelian.Ext.mk₀_id_comp, Abelian.Ext.comp_mk₀_id]

/-- In an abelian category with enough projectives, `Ext1.abelianEquiv` preserves Baer addition. -/
theorem abelianEquiv_preserves_baerAdd_simp [EnoughProjectives C] {Z X : C}
    (ξ₁ ξ₂ : (ExactStructure.abelian C).Ext1 Z X) :
    Ext1.abelianEquiv.{u, v, w} Z X (ξ₁ + ξ₂) =
      Ext1.abelianEquiv.{u, v, w} Z X ξ₁ + Ext1.abelianEquiv.{u, v, w} Z X ξ₂ := by
  rw [Ext1.abelianEquiv_apply, Ext1.abelianEquiv_apply, Ext1.abelianEquiv_apply, toExt_add_aux]

/-- The inverse of `Ext1.abelianEquiv` preserves addition. -/
@[scoped simp]
theorem abelianEquiv_symm_add [EnoughProjectives C] {Z X : C}
    (α β : Abelian.Ext.{w} Z X 1) :
    (Ext1.abelianEquiv.{u, v, w} Z X).symm (α + β) =
      (Ext1.abelianEquiv.{u, v, w} Z X).symm α + (Ext1.abelianEquiv.{u, v, w} Z X).symm β := by
  apply Ext1.toExt_injective
  rw [toExt_add_aux, ← Ext1.abelianEquiv_apply, ← Ext1.abelianEquiv_apply,
    ← Ext1.abelianEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

variable (C) in
/-- The contravariant presheaf `Z ↦ Ext.{w} Z X 1` in an abelian category. -/
@[expose]
noncomputable def derivedExt1Presheaf (X : C) : Cᵒᵖ ⥤ Type w where
  obj Z := Abelian.Ext.{w} Z.unop X 1
  map u := TypeCat.ofHom fun α ↦ (Abelian.Ext.mk₀ u.unop).comp α (zero_add 1)
  map_id _ := by ext α; exact Abelian.Ext.mk₀_id_comp α
  map_comp u₁ u₂ := by ext α; exact (Abelian.Ext.mk₀_comp_mk₀_assoc u₂.unop u₁.unop α).symm

/-- Object evaluation of `derivedExt1Presheaf`. -/
theorem derivedExt1Presheaf_obj (X : C) (Z : Cᵒᵖ) :
    (derivedExt1Presheaf.{u, v, w} C X).obj Z = Abelian.Ext.{w} Z.unop X 1 := rfl

/-- Morphism action of `derivedExt1Presheaf`. -/
@[simp]
theorem derivedExt1Presheaf_map_apply (X : C) {Z Z' : Cᵒᵖ} (u : Z ⟶ Z')
    (α : Abelian.Ext.{w} Z.unop X 1) :
    (derivedExt1Presheaf.{u, v, w} C X).map u α =
      (Abelian.Ext.mk₀ u.unop).comp α (zero_add 1) := rfl

/-- Postcomposition along `v : X ⟶ X'` as a natural transformation of `derivedExt1Presheaf`. -/
noncomputable def derivedExt1PresheafPushout {X X' : C} (v : X ⟶ X') :
    derivedExt1Presheaf.{u, v, w} C X ⟶ derivedExt1Presheaf.{u, v, w} C X' where
  app _ := TypeCat.ofHom fun α ↦ α.comp (Abelian.Ext.mk₀ v) (add_zero 1)
  naturality _ _ u := by
    ext α
    change ((Abelian.Ext.mk₀ u.unop).comp α (zero_add 1)).comp (Abelian.Ext.mk₀ v) (add_zero 1) =
      (Abelian.Ext.mk₀ u.unop).comp (α.comp (Abelian.Ext.mk₀ v) (add_zero 1)) (zero_add 1)
    exact Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ u.unop) α
      (Abelian.Ext.mk₀ v) (zero_add 1)

/-- Componentwise evaluation of `derivedExt1PresheafPushout`. -/
@[simp]
theorem derivedExt1PresheafPushout_app_apply {X X' : C} (v : X ⟶ X') (Z : Cᵒᵖ)
    (α : Abelian.Ext.{w} Z.unop X 1) :
    (derivedExt1PresheafPushout.{u, v, w} v).app Z α =
      α.comp (Abelian.Ext.mk₀ v) (add_zero 1) := by rfl

end AbelianDerivedExt

section AbelianPresheafIso

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{max u v} C]

/-- Natural comparison morphism from `ext1Presheaf E X` to `derivedExt1Presheaf C X` for any
exact structure `E` on an abelian category `C`. -/
noncomputable def toExtPresheafHom (E : ExactStructure C) (X : C) :
    ext1Presheaf E X ⟶ derivedExt1Presheaf.{u, v, max u v} C X where
  app _ := TypeCat.ofHom fun ξ ↦ ξ.toExt
  naturality _ _ u := by ext ξ; exact Ext1.toExt_pullback ξ u.unop

/-- Componentwise evaluation of `toExtPresheafHom`. -/
@[simp]
theorem toExtPresheafHom_app_apply (E : ExactStructure C) (X : C) (Z : Cᵒᵖ)
    (ξ : E.Ext1 Z.unop X) : (toExtPresheafHom E X).app Z ξ = ξ.toExt := by rfl

variable (C) in
/-- Natural isomorphism identifying the Yoneda `Ext¹` presheaf with the derived `Ext¹` presheaf
in an abelian category with enough projectives. -/
noncomputable def abelianExt1PresheafIso [EnoughProjectives C] (X : C) :
    ext1Presheaf (ExactStructure.abelian C) X ≅ derivedExt1Presheaf.{u, v, max u v} C X :=
  NatIso.ofComponents
    (fun Z ↦ (Ext1.abelianEquiv.{u, v, max u v} Z.unop X).toIso)
    (fun {Z Z'} u ↦ by
      ext ξ
      let ξ' : (ExactStructure.abelian C).Ext1 Z.unop X := ξ
      change Ext1.abelianEquiv Z'.unop X (ξ'.pullback u.unop) =
        (Abelian.Ext.mk₀ u.unop).comp (Ext1.abelianEquiv Z.unop X ξ') (zero_add 1)
      rw [Ext1.abelianEquiv_apply, Ext1.abelianEquiv_apply, Ext1.toExt_pullback])

/-- Forward component evaluation of `abelianExt1PresheafIso`. -/
@[simp]
theorem abelianExt1PresheafIso_hom_app_apply [EnoughProjectives C] (X : C) (Z : Cᵒᵖ)
    (ξ : (ExactStructure.abelian C).Ext1 Z.unop X) :
    (abelianExt1PresheafIso C X).hom.app Z ξ = ξ.toExt := by
  change Ext1.abelianEquiv Z.unop X ξ = ξ.toExt
  exact Ext1.abelianEquiv_apply ξ

/-- Inverse component evaluation of `abelianExt1PresheafIso`. -/
@[simp]
theorem abelianExt1PresheafIso_inv_app_apply [EnoughProjectives C] (X : C) (Z : Cᵒᵖ)
    (α : Abelian.Ext.{max u v} Z.unop X 1) :
    (abelianExt1PresheafIso C X).inv.app Z α =
      (Ext1.abelianEquiv.{u, v, max u v} Z.unop X).symm α := by rfl

/-- `abelianExt1PresheafIso` is natural in the covariant variable `X`. -/
theorem abelianExt1PresheafIso_naturality [EnoughProjectives C] {X X' : C} (v : X ⟶ X') :
    ext1PresheafPushout (ExactStructure.abelian C) v ≫ (abelianExt1PresheafIso C X').hom =
      (abelianExt1PresheafIso C X).hom ≫ derivedExt1PresheafPushout.{u, v, max u v} v := by
  ext Z ξ
  let ξ' : (ExactStructure.abelian C).Ext1 Z.unop X := ξ
  change (abelianExt1PresheafIso C X').hom.app Z ((ext1PresheafPushout _ v).app Z ξ') =
    (derivedExt1PresheafPushout.{u, v, max u v} v).app Z
      ((abelianExt1PresheafIso C X).hom.app Z ξ')
  rw [ext1PresheafPushout_app_apply, abelianExt1PresheafIso_hom_app_apply,
    abelianExt1PresheafIso_hom_app_apply, derivedExt1PresheafPushout_app_apply,
    Ext1.toExt_pushout]

end AbelianPresheafIso

/-! ### Section 4: Pointwise left Kan extension and Yoneda representability bridge -/

section PointwiseKanBridge

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u₂} [Category.{v₂} D]
  (E : ExactStructure C) (F : C ⥤ D)
  [∀ d : D, Small.{max u₁ v₁} (StructuredArrow d F)]

/-- The chosen left Kan extension of `ext1Presheaf E X` along `F.op` is a pointwise left Kan
extension whenever every coslice `StructuredArrow d F` is `(max u₁ v₁)`-small. -/
noncomputable def ext1PresheafIsPointwiseLeftKanExtension (X : C) :
    Functor.LeftExtension.IsPointwiseLeftKanExtension
      (Functor.LeftExtension.mk
        ((@Functor.lan _ _ _ _ F.op (Type (max u₁ v₁)) _
          (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).obj (ext1Presheaf E X))
        ((@Functor.lanUnit _ _ _ _ F.op (Type (max u₁ v₁)) _
          (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).app (ext1Presheaf E X))) :=
  isPointwiseLeftKanExtensionLanOp.{max u₁ v₁} F (ext1Presheaf E X)

/-- Pointwise left Kan extension compatibility of `ext1Presheaf` pushouts with evaluation at `op d`
via `lanOpCompEvaluationIso`. -/
theorem ext1_presheaf_lanOp_compatibility {X X' : C} (v : X ⟶ X') (d : D) :
    ((@Functor.lan _ _ _ _ F.op (Type (max u₁ v₁)) _
        (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).map
        (ext1PresheafPushout E v)).app (op d) ≫
      (lanOpCompEvaluationIso.{max u₁ v₁} F d).hom.app (ext1Presheaf E X') =
    (lanOpCompEvaluationIso.{max u₁ v₁} F d).hom.app (ext1Presheaf E X) ≫
      (@Limits.colim _ _ (Type (max u₁ v₁)) _
        (@Limits.Types.hasColimitsOfShape _ _
          (small_costructuredArrow_op_of_structuredArrow.{max u₁ v₁} F d))).map
        (Functor.whiskerLeft (CostructuredArrow.proj F.op (op d))
          (ext1PresheafPushout E v)) :=
  (lanOpCompEvaluationIso.{max u₁ v₁} F d).hom.naturality (ext1PresheafPushout E v)

/-- Colimit inclusion into `(lanOpCompEvaluationIso F d).inv.app (ext1Presheaf E X)` equals the
corresponding Kan-extension unit leg on `ext1Presheaf E X`. -/
theorem ext1_presheaf_iota_lanOpCompEvaluationIso_inv_app (X : C) (d : D)
    (g : CostructuredArrow F.op (op d)) :
    (@Limits.colimit.ι _ _ (Type (max u₁ v₁)) _
        (CostructuredArrow.proj F.op (op d) ⋙ ext1Presheaf E X)
        ((@Limits.Types.hasColimitsOfShape _ _
          (small_costructuredArrow_op_of_structuredArrow.{max u₁ v₁} F d)).has_colimit _) g) ≫
      (lanOpCompEvaluationIso.{max u₁ v₁} F d).inv.app (ext1Presheaf E X) =
    ((@Functor.lanUnit _ _ _ _ F.op (Type (max u₁ v₁)) _
        (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).app (ext1Presheaf E X)).app g.left ≫
      ((@Functor.lan _ _ _ _ F.op (Type (max u₁ v₁)) _
        (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).obj (ext1Presheaf E X)).map g.hom :=
  ι_lanOpCompEvaluationIso_inv_app.{max u₁ v₁} F d (ext1Presheaf E X) g

/-- Composing a Kan-extension unit leg on `ext1Presheaf E X` with
`(lanOpCompEvaluationIso F d).hom.app (ext1Presheaf E X)` recovers the colimit inclusion. -/
theorem ext1_presheaf_lanUnit_map_lanOpCompEvaluationIso_hom_app (X : C) (d : D)
    (g : CostructuredArrow F.op (op d)) :
    ((@Functor.lanUnit _ _ _ _ F.op (Type (max u₁ v₁)) _
        (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).app (ext1Presheaf E X)).app g.left ≫
      ((@Functor.lan _ _ _ _ F.op (Type (max u₁ v₁)) _
        (hasLeftKanExtension_op_of_small.{max u₁ v₁} F)).obj (ext1Presheaf E X)).map g.hom ≫
      (lanOpCompEvaluationIso.{max u₁ v₁} F d).hom.app (ext1Presheaf E X) =
    (@Limits.colimit.ι _ _ (Type (max u₁ v₁)) _
      (CostructuredArrow.proj F.op (op d) ⋙ ext1Presheaf E X)
      ((@Limits.Types.hasColimitsOfShape _ _
        (small_costructuredArrow_op_of_structuredArrow.{max u₁ v₁} F d)).has_colimit _) g) :=
  lanUnit_map_lanOpCompEvaluationIso_hom_app.{max u₁ v₁} F d (ext1Presheaf E X) g

end PointwiseKanBridge

section ConflationExactKanDesc

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D}
  {F : C ⥤ D} [F.Additive]
  [∀ d : D, Small.{max u v} (StructuredArrow d F)]

/-- Universal comparison natural transformation from `F.op.lan.obj (ext1Presheaf E X)` to
`ext1Presheaf E' (F.obj X)` induced by an additive conflation-exact functor `F : C ⥤ D`. -/
noncomputable def ext1LanOpDescOfConflationExact
    (hF : E.IsConflationExact E' F) (X : C) :
    (@Functor.lan _ _ _ _ F.op (Type (max u v)) _
      (hasLeftKanExtension_op_of_small.{max u v} F)).obj (ext1Presheaf E X) ⟶
        ext1Presheaf E' (F.obj X) :=
  have : ∀ P : Cᵒᵖ ⥤ Type (max u v), F.op.HasLeftKanExtension P :=
    hasLeftKanExtension_op_of_small.{max u v} F
  Functor.descOfIsLeftKanExtension
    (F.op.lan.obj (ext1Presheaf E X))
    (F.op.lanUnit.app (ext1Presheaf E X))
    (ext1Presheaf E' (F.obj X))
    (ext1PresheafMapOfConflationExact hF X)

/-- Factorization of `ext1PresheafMapOfConflationExact` through the Kan-extension unit and
`ext1LanOpDescOfConflationExact`. -/
theorem ext1LanOpDescOfConflationExact_fac
    (hF : E.IsConflationExact E' F) (X : C) :
    (@Functor.lanUnit _ _ _ _ F.op (Type (max u v)) _
      (hasLeftKanExtension_op_of_small.{max u v} F)).app (ext1Presheaf E X) ≫
      Functor.whiskerLeft F.op (ext1LanOpDescOfConflationExact hF X) =
    ext1PresheafMapOfConflationExact hF X := by
  have : ∀ P : Cᵒᵖ ⥤ Type (max u v), F.op.HasLeftKanExtension P :=
    hasLeftKanExtension_op_of_small.{max u v} F
  exact Functor.descOfIsLeftKanExtension_fac
    (F.op.lan.obj (ext1Presheaf E X))
    (F.op.lanUnit.app (ext1Presheaf E X))
    (ext1Presheaf E' (F.obj X))
    (ext1PresheafMapOfConflationExact hF X)

/-- Elementwise factorization of `ext1LanOpDescOfConflationExact` on a Yoneda class `ξ`. -/
theorem ext1LanOpDescOfConflationExact_fac_apply
    (hF : E.IsConflationExact E' F) (Z X : C) (ξ : E.Ext1 Z X) :
    (ext1LanOpDescOfConflationExact hF X).app (op (F.obj Z))
      ((((@Functor.lanUnit _ _ _ _ F.op (Type (max u v)) _
        (hasLeftKanExtension_op_of_small.{max u v} F)).app (ext1Presheaf E X)).app (op Z)) ξ) =
    ConflationK0Interop.ext1MapOfConflationExact hF Z X ξ := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ext1LanOpDescOfConflationExact_fac hF X) (op Z)) ξ
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj,
    ConcreteCategory.comp_apply, ext1PresheafMapOfConflationExact_app_apply,
    Opposite.unop_op] at h
  exact h

/-- Uniqueness of the universal comparison morphism `ext1LanOpDescOfConflationExact`. -/
theorem ext1LanOpDescOfConflationExact_unique
    (hF : E.IsConflationExact E' F) (X : C)
    (γ : (@Functor.lan _ _ _ _ F.op (Type (max u v)) _
      (hasLeftKanExtension_op_of_small.{max u v} F)).obj (ext1Presheaf E X) ⟶
        ext1Presheaf E' (F.obj X))
    (hγ : (@Functor.lanUnit _ _ _ _ F.op (Type (max u v)) _
        (hasLeftKanExtension_op_of_small.{max u v} F)).app (ext1Presheaf E X) ≫
          Functor.whiskerLeft F.op γ =
        ext1PresheafMapOfConflationExact hF X) :
    γ = ext1LanOpDescOfConflationExact hF X := by
  have : ∀ P : Cᵒᵖ ⥤ Type (max u v), F.op.HasLeftKanExtension P :=
    hasLeftKanExtension_op_of_small.{max u v} F
  apply Functor.hom_ext_of_isLeftKanExtension
    (F.op.lan.obj (ext1Presheaf E X)) (F.op.lanUnit.app (ext1Presheaf E X))
  rw [hγ, ext1LanOpDescOfConflationExact_fac]

/-- Naturality of `ext1LanOpDescOfConflationExact` with respect to pushouts in `X`. -/
theorem ext1LanOpDescOfConflationExact_naturality
    (hF : E.IsConflationExact E' F) {X X' : C} (v : X ⟶ X') :
    (@Functor.lan _ _ _ _ F.op (Type (max u v)) _
      (hasLeftKanExtension_op_of_small.{max u v} F)).map (ext1PresheafPushout E v) ≫
        ext1LanOpDescOfConflationExact hF X' =
    ext1LanOpDescOfConflationExact hF X ≫ ext1PresheafPushout E' (F.map v) := by
  have : ∀ P : Cᵒᵖ ⥤ Type (max u v), F.op.HasLeftKanExtension P :=
    hasLeftKanExtension_op_of_small.{max u v} F
  apply Functor.hom_ext_of_isLeftKanExtension
    (F.op.lan.obj (ext1Presheaf E X)) (F.op.lanUnit.app (ext1Presheaf E X))
  have hnat : ext1PresheafPushout E v ≫ F.op.lanUnit.app (ext1Presheaf E X') =
      F.op.lanUnit.app (ext1Presheaf E X) ≫
        Functor.whiskerLeft F.op (F.op.lan.map (ext1PresheafPushout E v)) :=
    F.op.lanUnit.naturality (ext1PresheafPushout E v)
  rw [Functor.whiskerLeft_comp, ← Category.assoc, ← hnat, Category.assoc,
    ext1LanOpDescOfConflationExact_fac, ext1PresheafMapOfConflationExact_naturality,
    Functor.whiskerLeft_comp, ← Category.assoc, ext1LanOpDescOfConflationExact_fac]

/-- Compatibility of `ext1LanOpDescOfConflationExact` with `lanOpCompEvaluationIso` on every
`g : CostructuredArrow F.op (op d)`. -/
theorem ext1LanOpDescOfConflationExact_colimit_iota
    (hF : E.IsConflationExact E' F) (X : C) (d : D)
    (g : CostructuredArrow F.op (op d)) (ξ : E.Ext1 g.left.unop X) :
    (ext1LanOpDescOfConflationExact hF X).app (op d)
      (((lanOpCompEvaluationIso.{max u v} F d).inv.app (ext1Presheaf E X))
        ((@Limits.colimit.ι _ _ (Type (max u v)) _
          (CostructuredArrow.proj F.op (op d) ⋙ ext1Presheaf E X)
          ((@Limits.Types.hasColimitsOfShape _ _
            (small_costructuredArrow_op_of_structuredArrow.{max u v} F d)).has_colimit _) g) ξ)) =
    (ConflationK0Interop.ext1MapOfConflationExact hF g.left.unop X ξ).pullback g.hom.unop := by
  have hι :
      ((lanOpCompEvaluationIso.{max u v} F d).inv.app (ext1Presheaf E X))
        ((@Limits.colimit.ι _ _ (Type (max u v)) _
          (CostructuredArrow.proj F.op (op d) ⋙ ext1Presheaf E X)
          ((@Limits.Types.hasColimitsOfShape _ _
            (small_costructuredArrow_op_of_structuredArrow.{max u v} F d)).has_colimit _) g) ξ) =
      ((@Functor.lan _ _ _ _ F.op (Type (max u v)) _
          (hasLeftKanExtension_op_of_small.{max u v} F)).obj (ext1Presheaf E X)).map g.hom
        ((((@Functor.lanUnit _ _ _ _ F.op (Type (max u v)) _
          (hasLeftKanExtension_op_of_small.{max u v} F)).app (ext1Presheaf E X)).app g.left) ξ) :=
    ConcreteCategory.congr_hom (ext1_presheaf_iota_lanOpCompEvaluationIso_inv_app E F X d g) ξ
  have hnat := ConcreteCategory.congr_hom
    ((ext1LanOpDescOfConflationExact hF X).naturality g.hom)
    ((((@Functor.lanUnit _ _ _ _ F.op (Type (max u v)) _
      (hasLeftKanExtension_op_of_small.{max u v} F)).app (ext1Presheaf E X)).app g.left) ξ)
  have hfac :
      (ext1LanOpDescOfConflationExact hF X).app (op (F.obj g.left.unop))
        ((((@Functor.lanUnit _ _ _ _ F.op (Type (max u v)) _
          (hasLeftKanExtension_op_of_small.{max u v} F)).app (ext1Presheaf E X)).app g.left) ξ) =
      ConflationK0Interop.ext1MapOfConflationExact hF g.left.unop X ξ :=
    ext1LanOpDescOfConflationExact_fac_apply hF g.left.unop X ξ
  rw [hι]
  exact hnat.trans (congr_arg (fun η ↦ η.pullback g.hom.unop) hfac)

end ConflationExactKanDesc

section YonedaBridge

variable {C : Type v} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- The presheaf morphism `yoneda.obj Z ⟶ ext1Presheaf E X` classifying a Yoneda extension class
`ξ : E.Ext1 Z X` via the Yoneda lemma. -/
noncomputable def yonedaOfExt1 {Z X : C} (ξ : E.Ext1 Z X) :
    yoneda.obj Z ⟶ ext1Presheaf E X :=
  yonedaEquiv.symm ξ

/-- Evaluation of `yonedaOfExt1 E ξ` on a morphism `u : W.unop ⟶ Z` is `ξ.pullback u`. -/
@[simp]
theorem yonedaOfExt1_app_apply {Z X : C} (ξ : E.Ext1 Z X) (W : Cᵒᵖ) (u : W.unop ⟶ Z) :
    (yonedaOfExt1 E ξ).app W u = ξ.pullback u := by
  change ((yonedaEquiv (F := ext1Presheaf E X)).symm ξ).app W u = ξ.pullback u
  rfl

/-- Applying `yonedaEquiv` to `yonedaOfExt1 E ξ` recovers `ξ`. -/
@[simp]
theorem yonedaEquiv_yonedaOfExt1 {Z X : C} (ξ : E.Ext1 Z X) :
    yonedaEquiv (yonedaOfExt1 E ξ) = ξ := by
  rw [yonedaEquiv_apply, yonedaOfExt1_app_apply, Ext1.pullback_id]

/-- Transporting `yonedaOfExt1 E ξ` along `F.op.lan` and precomposing with
`PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan F` corresponds under `yonedaEquiv` to
the Kan-extension unit leg on `ξ`. -/
theorem yonedaEquiv_compYonedaIsoYonedaCompLan_ext1
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D)
    [∀ P : Cᵒᵖ ⥤ Type v, F.op.HasLeftKanExtension P]
    {Z X : C} (ξ : E.Ext1 Z X) :
    yonedaEquiv
      ((PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan F).hom.app Z ≫
        F.op.lan.map (yonedaOfExt1 E ξ)) =
    (F.op.lanUnit.app (ext1Presheaf E X)).app (op Z) ξ := by
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (PaperLib.CategoryTheory.Presheaf.comp_whiskerLeft_compYonedaIsoYonedaCompLan_hom_app F Z)
      (op Z))
    (𝟙 Z)
  have hunit :
      ((PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan F).hom.app Z).app
          (op (F.obj Z)) (𝟙 (F.obj Z)) =
        (F.op.lanUnit.app (yoneda.obj Z)).app (op Z) (𝟙 Z) := by
    have h1 : (yonedaMap F Z).app (op Z) (𝟙 Z) = 𝟙 (F.obj Z) := F.map_id Z
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj,
      ConcreteCategory.comp_apply, h1] using hcomp
  have hnat : yonedaOfExt1 E ξ ≫ F.op.lanUnit.app (ext1Presheaf E X) =
      F.op.lanUnit.app (yoneda.obj Z) ≫
        Functor.whiskerLeft F.op (F.op.lan.map (yonedaOfExt1 E ξ)) :=
    F.op.lanUnit.naturality (yonedaOfExt1 E ξ)
  have hnatApp := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op Z)) (𝟙 Z)
  change (F.op.lan.map (yonedaOfExt1 E ξ)).app (op (F.obj Z))
      (((PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan F).hom.app Z).app
        (op (F.obj Z)) (𝟙 (F.obj Z))) =
    (F.op.lanUnit.app (ext1Presheaf E X)).app (op Z) ξ
  rw [hunit]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj,
    ConcreteCategory.comp_apply] at hnatApp
  rw [← hnatApp, yonedaOfExt1_app_apply, Ext1.pullback_id]

/-- Combining the Yoneda–Kan bridge with `ext1LanOpDescOfConflationExact` recovers
`ConflationK0Interop.ext1MapOfConflationExact hF Z X ξ`. -/
theorem yonedaEquiv_compYonedaIsoYonedaCompLan_ext1_desc
    {D : Type v} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
    [∀ d : D, Small.{v} (StructuredArrow d F)]
    (hF : E.IsConflationExact E' F) {Z X : C} (ξ : E.Ext1 Z X) :
    yonedaEquiv
      ((@PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan _ _ _ _ F
          (hasLeftKanExtension_op_of_small.{v} F)).hom.app Z ≫
        (@Functor.lan _ _ _ _ F.op (Type v) _
          (hasLeftKanExtension_op_of_small.{v} F)).map (yonedaOfExt1 E ξ) ≫
        ext1LanOpDescOfConflationExact hF X) =
    ConflationK0Interop.ext1MapOfConflationExact hF Z X ξ := by
  have : ∀ P : Cᵒᵖ ⥤ Type v, F.op.HasLeftKanExtension P :=
    hasLeftKanExtension_op_of_small.{v} F
  have h1 := yonedaEquiv_compYonedaIsoYonedaCompLan_ext1 E F ξ
  have h2 := ext1LanOpDescOfConflationExact_fac_apply hF Z X ξ
  change (ext1LanOpDescOfConflationExact hF X).app (op (F.obj Z))
      ((F.op.lan.map (yonedaOfExt1 E ξ)).app (op (F.obj Z))
        (((PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan F).hom.app Z).app
          (op (F.obj Z)) (𝟙 (F.obj Z)))) =
    ConflationK0Interop.ext1MapOfConflationExact hF Z X ξ
  change (F.op.lan.map (yonedaOfExt1 E ξ)).app (op (F.obj Z))
      (((PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan F).hom.app Z).app
        (op (F.obj Z)) (𝟙 (F.obj Z))) =
    (F.op.lanUnit.app (ext1Presheaf E X)).app (op Z) ξ at h1
  rw [h1, h2]

end YonedaBridge

/-! ### Section 5: Concrete non-degenerate witnesses -/

section Witnesses

private abbrev zmod2Obj : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

private abbrev zmod4Obj : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)

private def zmod2ToZMod4Lin : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ 2 * (x.val : ZMod 4)
      map_zero' := by decide
      map_add' := fun x y ↦ by fin_cases x <;> fin_cases y <;> decide }

private def zmod2ToZMod4Hom : zmod2Obj ⟶ zmod4Obj := ModuleCat.ofHom zmod2ToZMod4Lin

private def zmod4ToZMod2Lin : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  AddMonoidHom.toIntLinearMap (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def zmod4ToZMod2Hom : zmod4Obj ⟶ zmod2Obj := ModuleCat.ofHom zmod4ToZMod2Lin

private theorem zmod2Four_comp_zero : zmod2ToZMod4Hom ≫ zmod4ToZMod2Hom = 0 := by
  ext x; change zmod4ToZMod2Lin (zmod2ToZMod4Lin x) = 0; fin_cases x <;> decide

private theorem zmod2Four_shortExact :
    (ShortComplex.mk zmod2ToZMod4Hom zmod4ToZMod2Hom zmod2Four_comp_zero).ShortExact := by
  have hmono : Mono zmod2ToZMod4Hom := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    change zmod2ToZMod4Lin x = zmod2ToZMod4Lin y at hxy
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)
  have hepi : Epi zmod4ToZMod2Hom := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    fin_cases y
    · exact ⟨0, by change zmod4ToZMod2Lin 0 = 0; decide⟩
    · exact ⟨1, by change zmod4ToZMod2Lin 1 = 1; decide⟩
  have hexact : (ShortComplex.mk zmod2ToZMod4Hom zmod4ToZMod2Hom zmod2Four_comp_zero).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    change zmod4ToZMod2Lin y = 0 at hy
    fin_cases y
    · exact ⟨0, by change zmod2ToZMod4Lin 0 = 0; decide⟩
    · exact absurd hy (by decide)
    · exact ⟨1, by change zmod2ToZMod4Lin 1 = 2; decide⟩
    · exact absurd hy (by decide)
  exact ⟨hexact⟩

private def zmod2FourExtension :
    (ExactStructure.abelian (ModuleCat.{0} ℤ)).Extension zmod2Obj zmod2Obj where
  obj := zmod4Obj
  f := zmod2ToZMod4Hom
  g := zmod4ToZMod2Hom
  zero := zmod2Four_comp_zero
  conflation := (ExactStructure.abelian_conflation _).mpr zmod2Four_shortExact

private theorem zmod2FourExtension_mk_ne_zero : Ext1.mk zmod2FourExtension ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := (splitExtension_iff_exists_section zmod2FourExtension).mp h0
  have hy1 : zmod4ToZMod2Lin (s.hom 1 : ZMod 4) = 1 :=
    congr_arg (fun f : zmod2Obj ⟶ zmod2Obj ↦ f.hom 1) hs
  have hy2 : (s.hom 1 : ZMod 4) + (s.hom 1 : ZMod 4) = 0 := by
    have h := map_add s.hom (1 : ZMod 2) (1 : ZMod 2)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero] at h
    exact h.symm
  have hno : ∀ y : ZMod 4, zmod4ToZMod2Lin y = 1 → y + y = 0 → False := by
    intro y h1 h2
    fin_cases y
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  exact hno (s.hom 1) hy1 hy2

private theorem zmod2FourExtension_add_self :
    Ext1.mk zmod2FourExtension + Ext1.mk zmod2FourExtension = 0 := by
  have h2 : (𝟙 zmod2Obj : zmod2Obj ⟶ zmod2Obj) + 𝟙 zmod2Obj = 0 := by
    ext x; change x + x = 0; fin_cases x <;> decide
  calc
    Ext1.mk zmod2FourExtension + Ext1.mk zmod2FourExtension
        = (Ext1.mk zmod2FourExtension).pushout (𝟙 zmod2Obj) +
            (Ext1.mk zmod2FourExtension).pushout (𝟙 zmod2Obj) := by rw [Ext1.pushout_id]
    _ = (Ext1.mk zmod2FourExtension).pushout (𝟙 zmod2Obj + 𝟙 zmod2Obj) :=
          (Ext1.pushout_add _ _ _).symm
    _ = (Ext1.mk zmod2FourExtension).pushout 0 := by rw [h2]
    _ = 0 := Ext1.pushout_zero _

/-- Concrete non-degenerate witness via `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` in `ModuleCat.{0} ℤ`:
there exists an abelian category with enough projectives and `HasExt.{1}` together with a
non-split extension `e` of order `2` in `Ext¹`, witnessing non-triviality of `Ext¹`,
`splitExtension_eq_zero_in_ext1_iff`, `Ext1.abelianEquiv`, `abelianExt1PresheafIso`, and
`baerSum_pushoutPullback_comm_bifunctor`. -/
private theorem witness_nonsplit_ext1_order_two :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : EnoughProjectives C)
      (_ : HasExt.{1} C) (X : C) (e : (ExactStructure.abelian C).Extension X X),
      Ext1.mk e ≠ 0 ∧
      Ext1.mk e + Ext1.mk e = 0 ∧
      ¬ Nonempty e.shortComplex.Splitting ∧
      Ext1.abelianEquiv.{1, 0, 1} X X (Ext1.mk e) ≠ 0 ∧
      ((Ext1.mk e + Ext1.mk e).pushout (𝟙 X)).pullback (𝟙 X) =
        ((Ext1.mk e).pullback (𝟙 X)).pushout (𝟙 X) +
          ((Ext1.mk e).pullback (𝟙 X)).pushout (𝟙 X) := by
  have : HasExt.{1} (ModuleCat.{0} ℤ) := hasExt_of_enoughProjectives.{1} (ModuleCat.{0} ℤ)
  refine ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    zmod2Obj, zmod2FourExtension, zmod2FourExtension_mk_ne_zero, zmod2FourExtension_add_self,
    ?_, ?_, baerSum_pushoutPullback_comm_bifunctor _ _ (𝟙 zmod2Obj) (𝟙 zmod2Obj)⟩
  · intro hsplit
    exact zmod2FourExtension_mk_ne_zero ((splitExtension_eq_zero_in_ext1_iff _).mpr hsplit)
  · intro h0
    apply zmod2FourExtension_mk_ne_zero
    rw [Ext1.abelianEquiv_apply, Ext1.toExt_eq_zero_iff] at h0
    exact h0

/-- Concrete split-extension witness: for any exact category `E` and objects `Z, X`, the trivial
extension `Extension.trivial E Z X` vanishes in `Ext¹` and admits an explicit splitting. -/
private theorem witness_split_ext1_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C) (Z X : C) :
    Ext1.mk (Extension.trivial E Z X) = 0 ∧
      Nonempty (Extension.trivial E Z X).shortComplex.Splitting := by
  have h0 : Ext1.mk (Extension.trivial E Z X) = 0 := by rw [Ext1.zero_def]
  exact ⟨h0, (splitExtension_eq_zero_in_ext1_iff _).mp h0⟩

/-- Concrete pointwise left Kan extension witness on the identity functor of `ModuleCat.{0} ℤ`
instantiated with the non-zero extension `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
private theorem witness_pointwise_lanOp_ext1_compatibility :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasBinaryBiproducts C) (E : ExactStructure C) (X : C) (ξ : E.Ext1 X X),
      ξ ≠ 0 ∧
      ((@Functor.lan _ _ _ _ (𝟭 C).op (Type 1) _
          (hasLeftKanExtension_op_of_small.{1} (𝟭 C))).map
          (ext1PresheafPushout E (𝟙 X))).app (op X) ≫
        (lanOpCompEvaluationIso.{1} (𝟭 C) X).hom.app (ext1Presheaf E X) =
      (lanOpCompEvaluationIso.{1} (𝟭 C) X).hom.app (ext1Presheaf E X) ≫
        (@Limits.colim _ _ (Type 1) _
          (@Limits.Types.hasColimitsOfShape _ _
            (small_costructuredArrow_op_of_structuredArrow.{1} (𝟭 C) X))).map
          (Functor.whiskerLeft (CostructuredArrow.proj (𝟭 C).op (op X))
            (ext1PresheafPushout E (𝟙 X))) ∧
      (ext1LanOpDescOfConflationExact
        (ExactStructure.IsConflationExact.id (E := E)) X).app (op X)
        ((((@Functor.lanUnit _ _ _ _ (𝟭 C).op (Type 1) _
          (hasLeftKanExtension_op_of_small.{1} (𝟭 C))).app (ext1Presheaf E X)).app (op X)) ξ) =
      ξ := by
  refine ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    ExactStructure.abelian (ModuleCat.{0} ℤ), zmod2Obj, Ext1.mk zmod2FourExtension,
    zmod2FourExtension_mk_ne_zero,
    ext1_presheaf_lanOp_compatibility (ExactStructure.abelian (ModuleCat.{0} ℤ))
      (𝟭 (ModuleCat.{0} ℤ)) (𝟙 zmod2Obj) zmod2Obj, ?_⟩
  have h := ext1LanOpDescOfConflationExact_fac_apply
    (ExactStructure.IsConflationExact.id (E := ExactStructure.abelian (ModuleCat.{0} ℤ)))
    zmod2Obj zmod2Obj (Ext1.mk zmod2FourExtension)
  exact h.trans (ConflationK0Interop.ext1MapOfConflationExact_id _ _ _ _)

end Witnesses

end PaperLib.CategoryTheory.YonedaExtKanInterop
