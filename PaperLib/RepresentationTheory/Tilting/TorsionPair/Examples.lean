module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.Bongartz
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.Reflection
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

import PaperLib.RepresentationTheory.SiltingMutation.Defs

/-!
# Examples and Separation Results for Tilting Torsion Pairs and Adjoint Reflection

This module constructs concrete positive and negative examples on `ModuleCat ℤ` for the tilting
torsion-theoretic and adjoint-reflection predicates defined in
`PaperLib.RepresentationTheory.Tilting.TorsionPair.Generated`,
`PaperLib.RepresentationTheory.Tilting.TorsionPair.Bongartz`, and
`PaperLib.RepresentationTheory.Tilting.TorsionPair.Reflection`:

1. **Object generation and cogeneration**: `ZMod 2` and `ℤ` witness nontrivial positive and
   negative examples for `isGeneratedByObj` / `isFinitelyGeneratedByObj` and for
   `isCogeneratedByObj` / `isFinitelyCogeneratedByObj`.
2. **Degree-`1` `Ext`-orthogonal and coresolution**: `Ext¹_ℤ(ZMod 2, ℤ) ≠ 0` and `Ext¹_ℤ(ℤ, ℤ) = 0`
   give nontrivial positive and negative examples for `kerExtOne`, while `ℤ` and `ZMod 2` do the
   same for `isCoresolvedOneBy (TauCeti.additiveClosure (ModuleCat.of ℤ ℤ))`.
3. **Adjoint reflection (`ratLocalizationAdj`)**: the composite change-of-scalars adjunction on
   `ModuleCat.{v} ℤ` through `ModuleCat.{v} ℚ` has every restricted `ℚ`-vector space in both
   `counitIsoObj` and `unitIsoObj`, and `ZMod 2` in neither.

## Main definitions

Inside `PaperLib.CategoryTheory.Adjunction`:

* `ratLocalizationAdj`: composite change-of-scalars adjunction on `ModuleCat.{v} ℤ` factoring
  through `ModuleCat.{v} ℚ`.

## Main results

Inside `PaperLib.CategoryTheory.ObjectProperty`:

* `not_isGeneratedByObj_zmod_two_int`, `exists_nontrivial_isGeneratedByObj_and_not`,
  `not_isCogeneratedByObj_int_zmod_two`, `exists_nontrivial_isCogeneratedByObj_and_not`:
  nontrivial positive and negative examples on `ModuleCat.{0} ℤ` for object generation and
  cogeneration.
* `exists_ext_zmod2_int_ne_zero`, `not_kerExtOne_zmod_two_int`,
  `exists_nontrivial_kerExtOne_and_not`, `not_isCoresolvedOneBy_additiveClosure_int_zmod_two`,
  `exists_nontrivial_isCoresolvedOneBy_and_not`: nonvanishing of `Ext¹_ℤ(ZMod 2, ℤ)` and
  nontrivial examples on `ModuleCat.{0} ℤ` for `kerExtOne` and `isCoresolvedOneBy`.

Inside `PaperLib.CategoryTheory.Adjunction`:

* `instFullRestrictScalarsRat`, `ratLocalizationAdj_unit_app`, `ratLocalizationAdj_counit_app`,
  `counitIsoObj_ratLocalizationAdj_restrictScalars`,
  `unitIsoObj_ratLocalizationAdj_restrictScalars`,
  `not_counitIsoObj_ratLocalizationAdj_zmod_two`,
  `not_unitIsoObj_ratLocalizationAdj_zmod_two`,
  `exists_nontrivial_counitIsoObj_unitIsoObj_and_not`: fullness of restriction of scalars along
  `ℤ → ℚ`, unit/counit component identities, and nontrivial reflection examples for
  `ratLocalizationAdj`.

## References

* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory* (2006), London Mathematical Society
  Student Texts 65, Cambridge University Press, Chapter VI, ISBN 978-0-521-58423-4.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, Chapter 3, doi:10.1017/CBO9781139644136,
  ISBN 0-521-43500-5, MR1269324.

## Tags

tilting theory, torsion pair, Ext-orthogonal, coresolution, adjoint reflection, abelian groups
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ObjectProperty CategoryTheory.Adjunction
open scoped ZeroObject

namespace PaperLib.CategoryTheory.ObjectProperty

section IntModuleWitnesses

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma not_isZero_zmod_two : ¬ IsZero (ModuleCat.of ℤ (ZMod 2)) :=
  mt ModuleCat.isZero_iff_subsingleton.mp (not_subsingleton _)

/-- There exists a nonzero element of `Ext¹_ℤ(ZMod 2, ℤ)` in `ModuleCat.{0} ℤ`. -/
theorem exists_ext_zmod2_int_ne_zero :
    ∃ e : Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1, e ≠ 0 := by
  let mul2 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (2 : ℤ))
  let proj : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap
  have hzero : mul2 ≫ proj = 0 := by ext; change ((2 * (1 : ℤ) : ℤ) : ZMod 2) = 0; decide
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk mul2 proj hzero
  have hmono : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr fun (a : ℤ) (b : ℤ) hab ↦
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
  have hepi : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr fun (y : ZMod 2) ↦
    ⟨y.val, ZMod.natCast_zmod_val y⟩
  have hexact : S.Exact := (ShortComplex.moduleCat_exact_iff S).mpr fun (x : ℤ) hx ↦ by
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx; exact ⟨k, rfl⟩
  have hS : S.ShortExact := { exact := hexact, mono_f := hmono, epi_g := hepi }
  refine ⟨hS.extClass, fun h0 ↦ ?_⟩
  obtain ⟨x, hx⟩ :=
    Ext.contravariant_sequence_exact₁ hS (ModuleCat.of ℤ ℤ) (Ext.mk₀ (𝟙 _)) rfl
      (by rw [h0, Ext.zero_comp])
  have hfr : S.f ≫ Ext.addEquiv₀ x = 𝟙 _ := Ext.homEquiv₀.symm.injective (by
    rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
    exact hx)
  let r : ℤ →ₗ[ℤ] ℤ := (Ext.addEquiv₀ x).hom
  have h1 : r (1 + 1) = 1 :=
    congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom 1) hfr
  have h2 : r (1 + 1) = r 1 + r 1 := r.map_add 1 1
  exact absurd (h2.symm.trans h1) (by omega)

/-- In `ModuleCat.{0} ℤ`, `ℤ` is not generated by `ZMod 2`. -/
theorem not_isGeneratedByObj_zmod_two_int :
    ¬ isGeneratedByObj (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) := fun hGen ↦ by
  obtain ⟨f, hf⟩ := hGen (𝟙 _) fun h0 ↦
    ModuleCat.not_isZero_int ((IsZero.iff_id_eq_zero _).mpr h0)
  exact hf (by rw [ModuleCat.hom_zmod_two_int_eq_zero f, Category.comp_id])

/-- Nontrivial positive and negative separation on `ModuleCat.{0} ℤ` for `isGeneratedByObj` and
`isFinitelyGeneratedByObj`. -/
theorem exists_nontrivial_isGeneratedByObj_and_not :
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      isFinitelyGeneratedByObj (ModuleCat.of ℤ (ZMod 2)) M ∧
      isGeneratedByObj (ModuleCat.of ℤ (ZMod 2)) M) ∧
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      ¬ isGeneratedByObj (ModuleCat.of ℤ (ZMod 2)) M ∧
      ¬ isFinitelyGeneratedByObj (ModuleCat.of ℤ (ZMod 2)) M) :=
  ⟨⟨ModuleCat.of ℤ (ZMod 2), inferInstance, isFinitelyGeneratedByObj_self _,
      isGeneratedByObj_self _⟩,
   ⟨ModuleCat.of ℤ ℤ, inferInstance, not_isGeneratedByObj_zmod_two_int,
      fun hFG ↦ not_isGeneratedByObj_zmod_two_int
        (isFinitelyGeneratedByObj_le_isGeneratedByObj _ _ hFG)⟩⟩

/-- In `ModuleCat.{0} ℤ`, `ZMod 2` is not cogenerated by `ℤ`. -/
theorem not_isCogeneratedByObj_int_zmod_two :
    ¬ isCogeneratedByObj (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ (ZMod 2)) := fun hCogen ↦ by
  obtain ⟨f, hf⟩ := hCogen (𝟙 _) fun h0 ↦
    not_isZero_zmod_two ((IsZero.iff_id_eq_zero _).mpr h0)
  exact hf (by rw [ModuleCat.hom_zmod_two_int_eq_zero f, Category.id_comp])

/-- Nontrivial positive and negative separation on `ModuleCat.{0} ℤ` for `isCogeneratedByObj` and
`isFinitelyCogeneratedByObj`. -/
theorem exists_nontrivial_isCogeneratedByObj_and_not :
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      isFinitelyCogeneratedByObj (ModuleCat.of ℤ ℤ) M ∧
      isCogeneratedByObj (ModuleCat.of ℤ ℤ) M) ∧
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      ¬ isCogeneratedByObj (ModuleCat.of ℤ ℤ) M ∧
      ¬ isFinitelyCogeneratedByObj (ModuleCat.of ℤ ℤ) M) :=
  ⟨⟨ModuleCat.of ℤ ℤ, inferInstance, isFinitelyCogeneratedByObj_self _,
      isCogeneratedByObj_self _⟩,
   ⟨ModuleCat.of ℤ (ZMod 2), inferInstance, not_isCogeneratedByObj_int_zmod_two,
      fun hFC ↦ not_isCogeneratedByObj_int_zmod_two
        (isFinitelyCogeneratedByObj_le_isCogeneratedByObj _ _ hFC)⟩⟩

/-- In `ModuleCat.{0} ℤ`, `ℤ` does not lie in `kerExtOne.{0} (ZMod 2)`. -/
theorem not_kerExtOne_zmod_two_int :
    ¬ kerExtOne.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) := fun h ↦ by
  obtain ⟨e, he⟩ := exists_ext_zmod2_int_ne_zero
  exact he (h e)

/-- Nontrivial positive and negative separation on `ModuleCat.{0} ℤ` for `kerExtOne`. -/
theorem exists_nontrivial_kerExtOne_and_not :
    (∃ T M : ModuleCat.{0} ℤ, Nontrivial T ∧ Nontrivial M ∧ kerExtOne.{0} T M) ∧
    (∃ T M : ModuleCat.{0} ℤ, Nontrivial T ∧ Nontrivial M ∧ ¬ kerExtOne.{0} T M) :=
  ⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, inferInstance, inferInstance, fun e ↦ by
      have : Projective (ModuleCat.of ℤ ℤ) := inferInstance
      exact Ext.eq_zero_of_projective e⟩,
   ⟨ModuleCat.of ℤ (ZMod 2), ModuleCat.of ℤ ℤ, inferInstance, inferInstance,
      not_kerExtOne_zmod_two_int⟩⟩

/-- In `ModuleCat.{0} ℤ`, `ZMod 2` does not admit a length-`1` coresolution in
`TauCeti.additiveClosure (ModuleCat.of ℤ ℤ)`. -/
theorem not_isCoresolvedOneBy_additiveClosure_int_zmod_two :
    ¬ isCoresolvedOneBy (TauCeti.additiveClosure (ModuleCat.of ℤ ℤ))
      (ModuleCat.of ℤ (ZMod 2)) := by
  rintro ⟨S, hS, ⟨eIso⟩, h₂, _⟩
  obtain ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp h₂
  have : Mono S.f := hS.mono_f
  have hr_zero : eIso.hom ≫ S.f ≫ r.i = 0 := biproduct.hom_ext _ _ fun j ↦ by
    rw [zero_comp, Category.assoc, Category.assoc]
    exact ModuleCat.hom_zmod_two_int_eq_zero
      (eIso.hom ≫ S.f ≫ r.i ≫ biproduct.π (fun _ : Fin m ↦ ModuleCat.of ℤ ℤ) j)
  have hf_zero : eIso.hom ≫ S.f = 0 := by simpa [reassoc_of% r.retract] using hr_zero =≫ r.r
  have heIso_zero : eIso.hom = 0 := (cancel_mono S.f).mp (hf_zero.trans zero_comp.symm)
  exact not_isZero_zmod_two
    ((IsZero.iff_id_eq_zero _).mpr (by rw [← eIso.hom_inv_id, heIso_zero, zero_comp]))

/-- Nontrivial positive and negative separation on `ModuleCat.{0} ℤ` for `isCoresolvedOneBy`. -/
theorem exists_nontrivial_isCoresolvedOneBy_and_not :
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      isCoresolvedOneBy (TauCeti.additiveClosure (ModuleCat.of ℤ ℤ)) M) ∧
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      ¬ isCoresolvedOneBy (TauCeti.additiveClosure (ModuleCat.of ℤ ℤ)) M) :=
  ⟨⟨ModuleCat.of ℤ ℤ, inferInstance,
      le_isCoresolvedOneBy _ _ (TauCeti.additiveClosure_self _)⟩,
   ⟨ModuleCat.of ℤ (ZMod 2), inferInstance,
      not_isCoresolvedOneBy_additiveClosure_int_zmod_two⟩⟩

end IntModuleWitnesses

end PaperLib.CategoryTheory.ObjectProperty

namespace PaperLib.CategoryTheory.Adjunction

section IntModuleAdjunctionWitnesses

universe v

/-- Restriction of scalars along `algebraMap ℤ ℚ` is a full functor. -/
instance instFullRestrictScalarsRat :
    (ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)).Full where
  map_surjective f := ⟨ModuleCat.ofHom f.hom.toAddMonoidHom.toRatLinearMap, rfl⟩

/-- The composite change-of-scalars adjunction on `ModuleCat.{v} ℤ` through `ModuleCat.{v} ℚ`. -/
@[expose] noncomputable def ratLocalizationAdj :
    (ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ ℚ) ⋙
      ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)) ⊣
    (ModuleCat.coextendScalars.{0, 0, v} (algebraMap ℤ ℚ) ⋙
      ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)) :=
  (ModuleCat.extendRestrictScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)).comp
    (ModuleCat.restrictCoextendScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ))

/-- Unit component formula for `ratLocalizationAdj`. -/
theorem ratLocalizationAdj_unit_app (M : ModuleCat.{v} ℤ) :
    ratLocalizationAdj.{v}.unit.app M =
      (ModuleCat.extendRestrictScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)).unit.app M ≫
        (ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)).map
          ((ModuleCat.restrictCoextendScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)).unit.app
            ((ModuleCat.extendScalars.{0, 0, v} (algebraMap ℤ ℚ)).obj M)) :=
  rfl

/-- Counit component formula for `ratLocalizationAdj`. -/
theorem ratLocalizationAdj_counit_app (M : ModuleCat.{v} ℤ) :
    ratLocalizationAdj.{v}.counit.app M =
      (ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)).map
          ((ModuleCat.extendRestrictScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)).counit.app
            ((ModuleCat.coextendScalars.{0, 0, v} (algebraMap ℤ ℚ)).obj M)) ≫
        (ModuleCat.restrictCoextendScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)).counit.app M :=
  rfl

/-- Every `ℚ`-vector space viewed as a `ℤ`-module via `ModuleCat.restrictScalars` belongs to
`ratLocalizationAdj.counitIsoObj`. -/
theorem counitIsoObj_ratLocalizationAdj_restrictScalars (V : ModuleCat.{v} ℚ) :
    ratLocalizationAdj.{v}.counitIsoObj
      ((ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)).obj V) := by
  let adj₁ := ModuleCat.extendRestrictScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)
  let adj₂ := ModuleCat.restrictCoextendScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)
  let R := ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)
  have : IsIso adj₂.unit := Adjunction.unit_isIso_of_L_fully_faithful adj₂
  have : IsIso adj₁.counit := Adjunction.counit_isIso_of_R_fully_faithful adj₁
  have : IsIso (adj₂.counit.app (R.obj V)) :=
    adj₂.counitIsoObj_leftAdjoint_obj ((adj₂.unitIsoObj_iff V).mpr inferInstance)
  rw [counitIsoObj_iff, ratLocalizationAdj_counit_app]
  exact IsIso.comp_isIso

/-- Every `ℚ`-vector space viewed as a `ℤ`-module via `ModuleCat.restrictScalars` belongs to
`ratLocalizationAdj.unitIsoObj`. -/
theorem unitIsoObj_ratLocalizationAdj_restrictScalars (V : ModuleCat.{v} ℚ) :
    ratLocalizationAdj.{v}.unitIsoObj
      ((ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)).obj V) := by
  let adj₁ := ModuleCat.extendRestrictScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)
  let adj₂ := ModuleCat.restrictCoextendScalarsAdj.{v, 0, 0} (algebraMap ℤ ℚ)
  let R := ModuleCat.restrictScalars.{v, 0, 0} (algebraMap ℤ ℚ)
  have : IsIso adj₁.counit := Adjunction.counit_isIso_of_R_fully_faithful adj₁
  have : IsIso adj₂.unit := Adjunction.unit_isIso_of_L_fully_faithful adj₂
  have : IsIso (adj₁.unit.app (R.obj V)) :=
    adj₁.unitIsoObj_functor_obj ((adj₁.counitIsoObj_iff V).mpr inferInstance)
  rw [unitIsoObj_iff, ratLocalizationAdj_unit_app]
  exact IsIso.comp_isIso

private lemma not_iso_restrictScalars_rat_zmod2 (V : ModuleCat.{0} ℚ)
    (e : (ModuleCat.restrictScalars.{0, 0, 0} (algebraMap ℤ ℚ)).obj V ≅
      ModuleCat.of ℤ (ZMod 2)) :
    False := by
  let x : V := e.inv.hom (1 : ZMod 2)
  have hx_add : x = ((2⁻¹ : ℚ) • x) + ((2⁻¹ : ℚ) • x) := by
    have hx : x = (2 : ℚ) • ((2⁻¹ : ℚ) • x) := by
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
    rwa [two_smul] at hx
  have h1 : (1 : ZMod 2) = e.hom.hom x :=
    (congrArg (fun h : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) ↦
      h.hom (1 : ZMod 2)) e.inv_hom_id).symm
  have h2 : e.hom.hom x = e.hom.hom ((2⁻¹ : ℚ) • x) + e.hom.hom ((2⁻¹ : ℚ) • x) :=
    (congrArg e.hom.hom hx_add).trans (e.hom.hom.map_add _ _)
  have hy2 : e.hom.hom ((2⁻¹ : ℚ) • x) + e.hom.hom ((2⁻¹ : ℚ) • x) = 0 :=
    CharTwo.add_self_eq_zero _
  exact one_ne_zero (h1.trans (h2.trans hy2))

/-- `ModuleCat.of ℤ (ZMod 2)` does not belong to `ratLocalizationAdj.counitIsoObj`. -/
theorem not_counitIsoObj_ratLocalizationAdj_zmod_two :
    ¬ ratLocalizationAdj.{0}.counitIsoObj (ModuleCat.of ℤ (ZMod 2)) := by
  intro hC
  rw [counitIsoObj_iff] at hC
  exact not_iso_restrictScalars_rat_zmod2 _ (asIso (ratLocalizationAdj.{0}.counit.app _))

/-- `ModuleCat.of ℤ (ZMod 2)` does not belong to `ratLocalizationAdj.unitIsoObj`. -/
theorem not_unitIsoObj_ratLocalizationAdj_zmod_two :
    ¬ ratLocalizationAdj.{0}.unitIsoObj (ModuleCat.of ℤ (ZMod 2)) := by
  intro hU
  rw [unitIsoObj_iff] at hU
  exact not_iso_restrictScalars_rat_zmod2 _ (asIso (ratLocalizationAdj.{0}.unit.app _)).symm

/-- Nontrivial positive and negative separation on `ModuleCat.{0} ℤ` for `counitIsoObj` and
`unitIsoObj`. -/
theorem exists_nontrivial_counitIsoObj_unitIsoObj_and_not :
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      ratLocalizationAdj.{0}.counitIsoObj M ∧ ratLocalizationAdj.{0}.unitIsoObj M) ∧
    (∃ M : ModuleCat.{0} ℤ, Nontrivial M ∧
      ¬ ratLocalizationAdj.{0}.counitIsoObj M ∧ ¬ ratLocalizationAdj.{0}.unitIsoObj M) := by
  let Q0 := (ModuleCat.restrictScalars.{0, 0, 0} (algebraMap ℤ ℚ)).obj (ModuleCat.of ℚ ℚ)
  have hNontrivQ : Nontrivial Q0 := by change Nontrivial ℚ; infer_instance
  refine ⟨⟨Q0, hNontrivQ, counitIsoObj_ratLocalizationAdj_restrictScalars _,
      unitIsoObj_ratLocalizationAdj_restrictScalars _⟩,
    ⟨ModuleCat.of ℤ (ZMod 2), inferInstance,
      not_counitIsoObj_ratLocalizationAdj_zmod_two,
      not_unitIsoObj_ratLocalizationAdj_zmod_two⟩⟩

end IntModuleAdjunctionWitnesses

end PaperLib.CategoryTheory.Adjunction
