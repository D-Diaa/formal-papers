module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.AuslanderFormula.Defect
public import Mathlib.RingTheory.Ideal.Span

import PaperLib.CategoryTheory.FinitelyPresentedFunctor.InjectiveObjects.Frobenius
import PaperLib.RingTheory.QuasiFrobenius.Annihilator
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.Grp.Projective
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension

/-!
# Concrete Models, Non-Vacuity, and Separation Witnesses for `mod C`

This module instantiates the predicates, functors, equivalences, and homological invariants of
`PaperLib.CategoryTheory.FinitelyPresentedFunctor` on `AddCommGrpCat.{0}`,
`ModuleCat.{0} (ZMod 4)`, and `ModuleCat.{u} K` over any field `K`:

1. **Effaceable defect vs. representable functors in `AddCommGrpCat.{0}`**: Auslander's defect
   `w_{S_2}` of `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` satisfies `w_{S_2}(ℤ/2ℤ) ≇ 0`, `w_{S_2}(ℤ) ≅ 0`,
   vanishing of all morphisms into representables, failure of representable embedding,
   non-projectivity, and exact projective dimension `projectiveDimension w_{S_2} = 2`. By
   contrast, `h_ℤ` is nonzero, projective, `eff`-torsionfree, and reflects to `ℤ ≇ 0`, while `h_ℚ`
   is both projective and injective.
2. **Right-exact non-exact cokernel extension on `AddCommGrpCat.{0}`**: extending
   `X ↦ cokernel (2 • 𝟙 X)` maps the monomorphism `h_{·2} : h_ℤ ⟶ h_ℤ` to `0` on a nonzero object,
   failing to preserve monomorphisms and kernels.
3. **Self-injective `ZMod 4` vs. fields**: over `ZMod 4`, the regular module and `h_{ZMod 4}` are
   projective and injective, yet `0 ⟶ (2) ⟶ ℤ/4ℤ ⟶ (ℤ/4ℤ)/(2) ⟶ 0` does not split, so
   `eff (ModuleCat (ZMod 4))` is nonzero and `mod (ModuleCat (ZMod 4))` is not Frobenius; over any
   field `K`, every short exact sequence splits, `eff (ModuleCat K)` vanishes, and `modYoneda` is
   an equivalence.

## Main declarations

- `FinitelyPresentedFunctor.not_isZero_contravariantDefect_mulTwoAddCommGrp_eval_X₃`,
  `FinitelyPresentedFunctor.not_isZero_contravariantDefect_mulTwoAddCommGrp_eval_zmodTwo`,
  `FinitelyPresentedFunctor.isZero_contravariantDefect_mulTwoAddCommGrp_eval_int`,
  `FinitelyPresentedFunctor.hom_contravariantDefect_mulTwoAddCommGrp_modYoneda_eq_zero`,
  `FinitelyPresentedFunctor.not_exists_mono_contravariantDefect_mulTwoAddCommGrp_modYoneda`,
  `FinitelyPresentedFunctor.not_projective_contravariantDefect_mulTwoAddCommGrp`,
  `FinitelyPresentedFunctor.not_hasProjectiveDimensionLE_one_contravariantDefect_mulTwoAddCommGrp`,
  `FinitelyPresentedFunctor.projectiveDimension_contravariantDefect_mulTwoAddCommGrp`: pointwise
  evaluation, torsion vanishing, non-embedding, non-projectivity, and exact projective dimension `2`
  for `w_{S_2}`.
- `FinitelyPresentedFunctor.not_isZero_modYoneda_obj_addCommGrpCat_int`,
  `FinitelyPresentedFunctor.projective_modYoneda_obj_addCommGrpCat_int`,
  `FinitelyPresentedFunctor.effaceable_hom_modYoneda_obj_addCommGrpCat_int_eq_zero`,
  `FinitelyPresentedFunctor.exists_mono_modYoneda_obj_addCommGrpCat_int`,
  `FinitelyPresentedFunctor.modCokernelReflectionObjModYonedaIntIso`,
  `FinitelyPresentedFunctor.not_isZero_modCokernelReflection_obj_modYoneda_int`,
  `FinitelyPresentedFunctor.projective_and_injective_modYoneda_obj_addCommGrpCat_rat`: properties
  of `h_ℤ` and `h_ℚ` in `mod AddCommGrpCat.{0}`.
- `FinitelyPresentedFunctor.mono_modYoneda_map_two_nsmul_id_int`,
  `FinitelyPresentedFunctor.modExtend_modTwoAddCommGrpFunctor_map_two_nsmul_id_int`,
  `FinitelyPresentedFunctor.not_isZero_modExtend_modTwoAddCommGrpFunctor_obj_int`,
  `FinitelyPresentedFunctor.not_mono_modExtend_modTwoAddCommGrpFunctor_map_two_nsmul_id_int`,
  `FinitelyPresentedFunctor.not_preservesLimit_parallelPair_modExtend_modTwoAddCommGrpFunctor`:
  explicit monomorphism and kernel-preservation failure of `modExtend modTwoAddCommGrpFunctor`.
- `FinitelyPresentedFunctor.projective_and_injective_moduleCat_zmod_four`,
  `FinitelyPresentedFunctor.projective_and_injective_modYoneda_obj_moduleCat_zmod_four`,
  `FinitelyPresentedFunctor.zmodFourModuleShortComplex`,
  `FinitelyPresentedFunctor.shortExact_zmodFourModuleShortComplex`,
  `FinitelyPresentedFunctor.not_nonempty_splitting_zmodFourModuleShortComplex`,
  `FinitelyPresentedFunctor.instNontrivialFinitelyPresentedFunctorModuleCatZModFour`,
  `FinitelyPresentedFunctor.exists_not_isZero_isEffaceableMod_moduleCat_zmod_four`,
  `FinitelyPresentedFunctor.not_isFrobenius_abelian_isFinitelyPresentedFunctor_moduleCat_zmod_four`,
  `FinitelyPresentedFunctor.nonempty_splitting_of_shortExact_moduleCat_field`,
  `FinitelyPresentedFunctor.isZero_of_isEffaceableMod_moduleCat_field`,
  `FinitelyPresentedFunctor.isEquivalence_modYoneda_moduleCat_field`: separation between `ZMod 4`
  and fields `K`.
-/

public section

universe u

namespace FinitelyPresentedFunctor

open CategoryTheory Limits Opposite ZeroObject TauCeti

/-! ### Nontrivial effaceable defect on `AddCommGrpCat.{0}` -/

section AddCommGrpDefect

private lemma projective_addCommGrpCat_int : Projective (AddCommGrpCat.of ℤ) :=
  Projective.of_iso AddEquiv.ulift.toAddCommGrpIso (AddCommGrpCat.projective_of_uliftInt.{0})

/-- Evaluating the contravariant defect of `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` at its quotient term
`mulTwoAddCommGrpShortComplex.X₃` yields a nonzero abelian group. -/
theorem not_isZero_contravariantDefect_mulTwoAddCommGrp_eval_X₃ :
    ¬ IsZero ((contravariantDefect mulTwoAddCommGrpShortComplex).obj.obj
      (op mulTwoAddCommGrpShortComplex.X₃)) := by
  intro hZ
  have h0 : IsZero (cokernel ((preadditiveYoneda.map mulTwoAddCommGrpShortComplex.g).app
      (op mulTwoAddCommGrpShortComplex.X₃))) :=
    IsZero.of_iso hZ
      (contravariantDefectEvalIso mulTwoAddCommGrpShortComplex
        mulTwoAddCommGrpShortComplex.X₃).symm
  let g_app := (preadditiveYoneda.map mulTwoAddCommGrpShortComplex.g).app
    (op mulTwoAddCommGrpShortComplex.X₃)
  have hepi : Epi g_app := Preadditive.epi_of_isZero_cokernel g_app h0
  obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective g_app).1 hepi
    (𝟙 mulTwoAddCommGrpShortComplex.X₃)
  exact not_isZero_contravariantDefect_mulTwoAddCommGrp
    (isZero_contravariantDefect_iff_isSplitEpi.2 (IsSplitEpi.mk' ⟨s, hs⟩))

/-- Evaluating the contravariant defect of `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` at `AddCommGrpCat.of (ZMod 2)`
yields a nonzero abelian group (`w_{S_2}(ℤ/2ℤ) ≇ 0`). -/
theorem not_isZero_contravariantDefect_mulTwoAddCommGrp_eval_zmodTwo :
    ¬ IsZero ((contravariantDefect mulTwoAddCommGrpShortComplex).obj.obj
      (op (AddCommGrpCat.of (ZMod 2)))) := by
  have heq : (Int.castAddHom (ZMod 2)).ker = AddSubgroup.zmultiples (2 : ℤ) := by
    ext x
    rw [AddMonoidHom.mem_ker, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.mem_zmultiples_iff]
    rfl
  let e : mulTwoAddCommGrpShortComplex.X₃ ≅ AddCommGrpCat.of (ZMod 2) :=
    ((QuotientAddGroup.quotientAddEquivOfEq heq.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (Int.castAddHom (ZMod 2))
        ZMod.intCast_surjective)).toAddCommGrpIso
  intro hZ
  exact not_isZero_contravariantDefect_mulTwoAddCommGrp_eval_X₃
    (IsZero.of_iso hZ
      (((contravariantDefect mulTwoAddCommGrpShortComplex).obj.mapIso e.op).symm))

/-- Evaluating the contravariant defect of `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` at the projective group `ℤ`
yields a zero abelian group (`w_{S_2}(ℤ) ≅ 0`). -/
theorem isZero_contravariantDefect_mulTwoAddCommGrp_eval_int :
    IsZero ((contravariantDefect mulTwoAddCommGrpShortComplex).obj.obj
      (op (AddCommGrpCat.of ℤ))) :=
  (projective_iff_forall_shortExact_isZero_contravariantDefect (AddCommGrpCat.of ℤ)).1
    projective_addCommGrpCat_int mulTwoAddCommGrpShortComplex
    shortExact_mulTwoAddCommGrpShortComplex

/-- Every morphism in `mod AddCommGrpCat.{0}` out of `contravariantDefect
mulTwoAddCommGrpShortComplex` into a representable functor `modYoneda.obj Z` vanishes. -/
theorem hom_contravariantDefect_mulTwoAddCommGrp_modYoneda_eq_zero (Z : AddCommGrpCat.{0})
    (φ : contravariantDefect mulTwoAddCommGrpShortComplex ⟶ modYoneda.obj Z) : φ = 0 :=
  (isEffaceableMod_iff_forall_hom_modYoneda_eq_zero _).1
    isEffaceableMod_contravariantDefect_mulTwoAddCommGrp Z φ

/-- The nonzero effaceable defect `contravariantDefect mulTwoAddCommGrpShortComplex` does not embed
as a subobject of any representable functor in `mod AddCommGrpCat.{0}`. -/
theorem not_exists_mono_contravariantDefect_mulTwoAddCommGrp_modYoneda :
    ¬ ∃ (Z : AddCommGrpCat.{0})
      (μ : contravariantDefect mulTwoAddCommGrpShortComplex ⟶ modYoneda.obj Z), Mono μ := by
  rintro ⟨Z, μ, hμ⟩
  have h0 : μ = 0 := hom_contravariantDefect_mulTwoAddCommGrp_modYoneda_eq_zero Z μ
  have hid : 𝟙 (contravariantDefect mulTwoAddCommGrpShortComplex) = 0 :=
    (cancel_mono μ).1 (by rw [Category.id_comp, zero_comp, h0])
  exact not_isZero_contravariantDefect_mulTwoAddCommGrp ((IsZero.iff_id_eq_zero _).2 hid)

/-- The contravariant defect `contravariantDefect mulTwoAddCommGrpShortComplex` is not projective in
`mod AddCommGrpCat.{0}`. -/
theorem not_projective_contravariantDefect_mulTwoAddCommGrp :
    ¬ Projective (contravariantDefect mulTwoAddCommGrpShortComplex) := by
  intro hproj
  obtain ⟨Z, ⟨e⟩⟩ := projective_iff_mem_essImage_modYoneda.1 hproj
  exact not_exists_mono_contravariantDefect_mulTwoAddCommGrp_modYoneda ⟨Z, e.inv, inferInstance⟩

private lemma not_hasProjectiveDimensionLE_one_contravariantDefect
    {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C}
    (hS : S.ShortExact) (hns : ¬ IsZero (contravariantDefect S)) :
    ¬ HasProjectiveDimensionLE (contravariantDefect S) 1 := by
  intro hpd
  let π := contravariantDefectπ S
  let T₂ : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
    ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hT₂ : T₂.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π) inferInstance inferInstance
  have hKlt : HasProjectiveDimensionLT (kernel π) 1 :=
    (hT₂.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1 hpd
  have hKproj : Projective (kernel π) := projective_iff_hasProjectiveDimensionLT_one.2 hKlt
  let q : modYoneda.obj S.X₂ ⟶ kernel π :=
    kernel.lift π (modYoneda.map S.g) (modYoneda_map_g_comp_contravariantDefectπ S)
  have hfq : modYoneda.map S.f ≫ q = 0 := by
    rw [← cancel_mono (kernel.ι π), Category.assoc, kernel.lift_ι, zero_comp,
      ← Functor.map_comp, S.zero, Functor.map_zero]
  let T₁ : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
    ShortComplex.mk (modYoneda.map S.f) q hfq
  have hepi_q : Epi q := (exact_modYoneda_contravariantDefectπ S).epi_kernelLift
  have hex_T₁ : T₁.Exact := by
    let φ : T₁ ⟶ ShortComplex.mk (modYoneda.map S.f) (modYoneda.map S.g)
        (by rw [← Functor.map_comp, S.zero, Functor.map_zero]) :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι π,
        comm₁₂ := by simp only [T₁, Category.comp_id, Category.id_comp],
        comm₂₃ := by simp only [T₁, q, kernel.lift_ι, Category.id_comp] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
      (exact_modYoneda_map_of_shortExact hS)
  have : Mono T₁.f := mono_modYoneda_map_f_of_shortExact hS
  have hT₁ : T₁.ShortExact := ShortComplex.ShortExact.mk' hex_T₁ inferInstance hepi_q
  let sp := hT₁.splittingOfProjective
  obtain ⟨r₀, hr₀⟩ := modYoneda.map_surjective sp.r
  have hsplit : IsSplitMono S.f := IsSplitMono.mk' ⟨r₀, modYoneda.map_injective (by
    rw [Functor.map_comp, hr₀, CategoryTheory.Functor.map_id]
    exact sp.f_r)⟩
  exact hns ((isZero_contravariantDefect_iff_isSplitMono hS).2 hsplit)

/-- The contravariant defect `contravariantDefect mulTwoAddCommGrpShortComplex` does not have
projective dimension at most `1` in `mod AddCommGrpCat.{0}`. -/
theorem not_hasProjectiveDimensionLE_one_contravariantDefect_mulTwoAddCommGrp :
    ¬ HasProjectiveDimensionLE (contravariantDefect mulTwoAddCommGrpShortComplex) 1 :=
  not_hasProjectiveDimensionLE_one_contravariantDefect
    shortExact_mulTwoAddCommGrpShortComplex not_isZero_contravariantDefect_mulTwoAddCommGrp

/-- The contravariant defect `contravariantDefect mulTwoAddCommGrpShortComplex` has exact projective
dimension `2` in `mod AddCommGrpCat.{0}`. -/
theorem projectiveDimension_contravariantDefect_mulTwoAddCommGrp :
    projectiveDimension (contravariantDefect mulTwoAddCommGrpShortComplex) = 2 :=
  le_antisymm
    ((projectiveDimension_le_iff _ 2).2
      (hasProjectiveDimensionLE_contravariantDefect mulTwoAddCommGrpShortComplex))
    ((projectiveDimension_ge_iff _ 2).2
      not_hasProjectiveDimensionLE_one_contravariantDefect_mulTwoAddCommGrp)

end AddCommGrpDefect

/-! ### Representable functors `h_ℤ` and `h_ℚ` on `AddCommGrpCat.{0}` -/

section AddCommGrpRepresentables

/-- The representable functor `modYoneda.obj (AddCommGrpCat.of ℤ)` is nonzero in
`mod AddCommGrpCat.{0}`. -/
theorem not_isZero_modYoneda_obj_addCommGrpCat_int :
    ¬ IsZero (modYoneda.obj (AddCommGrpCat.of ℤ)) := by
  rw [isZero_modYoneda_obj_iff]
  intro hid; exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : ℤ))

/-- The representable functor `modYoneda.obj (AddCommGrpCat.of ℤ)` is projective in
`mod AddCommGrpCat.{0}`. -/
theorem projective_modYoneda_obj_addCommGrpCat_int :
    Projective (modYoneda.obj (AddCommGrpCat.of ℤ)) := inferInstance

/-- `modYoneda.obj (AddCommGrpCat.of ℤ)` is `isEffaceableMod AddCommGrpCat.{0}`-torsionfree: every
morphism into it from an effaceable functor vanishes. -/
theorem effaceable_hom_modYoneda_obj_addCommGrpCat_int_eq_zero
    ⦃E : (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory⦄
    (hE : isEffaceableMod AddCommGrpCat.{0} E)
    (φ : E ⟶ modYoneda.obj (AddCommGrpCat.of ℤ)) : φ = 0 :=
  (isEffaceableMod_iff_forall_hom_modYoneda_eq_zero E).1 hE (AddCommGrpCat.of ℤ) φ

/-- `modYoneda.obj (AddCommGrpCat.of ℤ)` embeds by a monomorphism into a representable functor in
`mod AddCommGrpCat.{0}`. -/
theorem exists_mono_modYoneda_obj_addCommGrpCat_int :
    ∃ (Z : AddCommGrpCat.{0})
      (μ : modYoneda.obj (AddCommGrpCat.of ℤ) ⟶ modYoneda.obj Z), Mono μ :=
  ⟨AddCommGrpCat.of ℤ, 𝟙 _, inferInstance⟩

/-- Canonical isomorphism identifying `(modCokernelReflection AddCommGrpCat.{0}).obj` on
`modYoneda.obj (AddCommGrpCat.of ℤ)` with `AddCommGrpCat.of ℤ`. -/
noncomputable def modCokernelReflectionObjModYonedaIntIso :
    (modCokernelReflection AddCommGrpCat.{0}).obj (modYoneda.obj (AddCommGrpCat.of ℤ)) ≅
      AddCommGrpCat.of ℤ :=
  (modYonedaCompReflectionIso AddCommGrpCat.{0}).app (AddCommGrpCat.of ℤ)

/-- Defining equation for `FinitelyPresentedFunctor.modCokernelReflectionObjModYonedaIntIso`. -/
theorem modCokernelReflectionObjModYonedaIntIso_def :
    modCokernelReflectionObjModYonedaIntIso =
      (modYonedaCompReflectionIso AddCommGrpCat.{0}).app (AddCommGrpCat.of ℤ) := by rfl

/-- The cokernel reflection `(modCokernelReflection AddCommGrpCat.{0}).obj (modYoneda.obj ℤ)` is
nonzero in `AddCommGrpCat.{0}`. -/
theorem not_isZero_modCokernelReflection_obj_modYoneda_int :
    ¬ IsZero ((modCokernelReflection AddCommGrpCat.{0}).obj
      (modYoneda.obj (AddCommGrpCat.of ℤ))) := by
  intro h0
  have hZ : IsZero (AddCommGrpCat.of ℤ) :=
    IsZero.of_iso h0 modCokernelReflectionObjModYonedaIntIso.symm
  exact one_ne_zero (ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1 hZ) (1 : ℤ))

/-- In `mod AddCommGrpCat.{0}`, the representable functor `modYoneda.obj (AddCommGrpCat.of ℚ)` is
both projective and injective. -/
theorem projective_and_injective_modYoneda_obj_addCommGrpCat_rat :
    Projective (modYoneda.obj (AddCommGrpCat.of ℚ)) ∧
      Injective (modYoneda.obj (AddCommGrpCat.of ℚ)) :=
  ⟨inferInstance, injective_modYoneda_obj_addCommGrpCat_rat.2⟩

end AddCommGrpRepresentables

/-! ### Right-exact non-exact cokernel extension on `AddCommGrpCat.{0}` -/

section ModTwoExtension

/-- Multiplication by `2` on `ℤ` induces a monomorphism `h_{·2} : h_ℤ ⟶ h_ℤ` in
`mod AddCommGrpCat.{0}`. -/
theorem mono_modYoneda_map_two_nsmul_id_int :
    Mono (modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))) :=
  mono_modYoneda_map_f_of_shortExact shortExact_mulTwoAddCommGrpShortComplex

/-- The cokernel extension `modExtend modTwoAddCommGrpFunctor` maps the monomorphism
`modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))` to the zero endomorphism. -/
theorem modExtend_modTwoAddCommGrpFunctor_map_two_nsmul_id_int :
    (modExtend modTwoAddCommGrpFunctor).map
      (modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))) = 0 := by
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ := (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)
  let η := modYonedaCompModExtendIso modTwoAddCommGrpFunctor
  have hnat := η.hom.naturality f
  have hΦf : modTwoAddCommGrpFunctor.map f = 0 := by
    rw [show f = (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ) from rfl, Functor.map_nsmul,
      CategoryTheory.Functor.map_id, modTwoAddCommGrpFunctor_obj]
    refine (cancel_epi (cokernel.π ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)))).1 ?_
    rw [comp_zero, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp (cokernel.π ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))),
      ← Preadditive.nsmul_comp]
    exact cokernel.condition _
  rw [hΦf, comp_zero] at hnat
  exact (cancel_mono (η.hom.app (AddCommGrpCat.of ℤ))).1 (hnat.trans zero_comp.symm)

/-- Evaluating `modExtend modTwoAddCommGrpFunctor` on `modYoneda.obj (AddCommGrpCat.of ℤ)` produces
a nonzero object in `AddCommGrpCat.{0}`. -/
theorem not_isZero_modExtend_modTwoAddCommGrpFunctor_obj_int :
    ¬ IsZero ((modExtend modTwoAddCommGrpFunctor).obj (modYoneda.obj (AddCommGrpCat.of ℤ))) := by
  intro hZ
  have h0 : IsZero (modTwoAddCommGrpFunctor.obj (AddCommGrpCat.of ℤ)) :=
    IsZero.of_iso hZ
      ((modYonedaCompModExtendIso modTwoAddCommGrpFunctor).app (AddCommGrpCat.of ℤ)).symm
  rw [modTwoAddCommGrpFunctor_obj] at h0
  let S2 : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
  let q : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ℤ ⧸ S2) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' S2)
  have h2q : ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) ≫ q = 0 := mulTwoAddCommGrpShortComplex.zero
  let d := cokernel.desc ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) q h2q
  have hdesc : cokernel.π ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) ≫ d = q :=
    cokernel.π_desc ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) q h2q
  rw [h0.eq_of_src d 0, comp_zero] at hdesc
  have h1 : q (1 : ℤ) = 0 := by rw [← hdesc]; rfl
  rw [show q (1 : ℤ) = QuotientAddGroup.mk' S2 1 from rfl, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h1
  obtain ⟨k, hk⟩ := h1
  rw [zsmul_eq_mul] at hk; omega

/-- `modExtend modTwoAddCommGrpFunctor` does not preserve monomorphicity of
`modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))`. -/
theorem not_mono_modExtend_modTwoAddCommGrpFunctor_map_two_nsmul_id_int :
    ¬ Mono ((modExtend modTwoAddCommGrpFunctor).map
      (modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)))) := by
  rw [modExtend_modTwoAddCommGrpFunctor_map_two_nsmul_id_int]
  intro hm
  let X := (modExtend modTwoAddCommGrpFunctor).obj (modYoneda.obj (AddCommGrpCat.of ℤ))
  have hid : 𝟙 X = 0 := (cancel_mono (0 : X ⟶ X)).1 (by rw [comp_zero, zero_comp])
  exact not_isZero_modExtend_modTwoAddCommGrpFunctor_obj_int ((IsZero.iff_id_eq_zero X).2 hid)

/-- `modExtend modTwoAddCommGrpFunctor` fails to preserve the kernel of
`modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))`. -/
theorem not_preservesLimit_parallelPair_modExtend_modTwoAddCommGrpFunctor :
    ¬ PreservesLimit
      (parallelPair (modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))) 0)
      (modExtend modTwoAddCommGrpFunctor) := by
  intro hp
  let g := modYoneda.map ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))
  let G := modExtend modTwoAddCommGrpFunctor
  have hg : Mono g := mono_modYoneda_map_two_nsmul_id_int
  have h0k : IsZero (kernel g) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (kernel.ι g)).1
    rw [Category.id_comp, zero_comp, ← cancel_mono g, kernel.condition, zero_comp]
  have h0Gk : IsZero (G.obj (kernel g)) := G.map_isZero h0k
  let hkG : IsLimit (KernelFork.ofι (G.map (kernel.ι g))
      (by rw [← G.map_comp, kernel.condition, G.map_zero])) :=
    KernelFork.mapIsLimit _ (kernelIsKernel g) G
  have hmap0 : G.map g = 0 := modExtend_modTwoAddCommGrpFunctor_map_two_nsmul_id_int
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hkG (𝟙 _) (by rw [Category.id_comp, hmap0])
  have hid0 : 𝟙 (G.obj (modYoneda.obj (AddCommGrpCat.of ℤ))) = 0 := by
    rw [← hu, h0Gk.eq_of_tgt u 0, zero_comp]
  exact not_isZero_modExtend_modTwoAddCommGrpFunctor_obj_int ((IsZero.iff_id_eq_zero _).2 hid0)

end ModTwoExtension

/-! ### Self-injective non-semisimple ring `ZMod 4` -/

section ZMod4Module

/-- In `ModuleCat.{0} (ZMod 4)`, the regular module `ZMod 4` is both projective and injective. -/
theorem projective_and_injective_moduleCat_zmod_four :
    Projective (ModuleCat.of (ZMod 4) (ZMod 4)) ∧
      Injective (ModuleCat.of (ZMod 4) (ZMod 4)) := by
  have : Module.Injective (ZMod 4) (ZMod 4) := Ring.moduleInjective_zmod_four
  exact ⟨ModuleCat.projective_of_free (Module.Basis.singleton Unit (ZMod 4)),
    Module.injective_object_of_injective_module (ZMod 4) (ZMod 4)⟩

/-- In `mod (ModuleCat.{0} (ZMod 4))`, the representable functor of the regular module `ZMod 4` is
both projective and injective. -/
theorem projective_and_injective_modYoneda_obj_moduleCat_zmod_four :
    Projective (modYoneda.obj (ModuleCat.of (ZMod 4) (ZMod 4))) ∧
      Injective (modYoneda.obj (ModuleCat.of (ZMod 4) (ZMod 4))) :=
  ⟨inferInstance,
    (injective_modYoneda_obj_iff_injective _).2 projective_and_injective_moduleCat_zmod_four.2⟩

/-- The residue short exact sequence `0 ⟶ 2(ℤ/4ℤ) ⟶ ℤ/4ℤ ⟶ (ℤ/4ℤ)/2(ℤ/4ℤ) ⟶ 0` in
`ModuleCat.{0} (ZMod 4)`. -/
@[expose] noncomputable def zmodFourModuleShortComplex : ShortComplex (ModuleCat.{0} (ZMod 4)) :=
  ShortComplex.mk
    (X₁ := ModuleCat.of (ZMod 4) (Ideal.span {(2 : ZMod 4)}))
    (X₂ := ModuleCat.of (ZMod 4) (ZMod 4))
    (X₃ := ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))
    (ModuleCat.ofHom (Ideal.span {(2 : ZMod 4)}).subtype)
    (ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(2 : ZMod 4)})))
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2 x.2))

/-- Defining equation for `FinitelyPresentedFunctor.zmodFourModuleShortComplex`. -/
theorem zmodFourModuleShortComplex_def :
    zmodFourModuleShortComplex = ShortComplex.mk
      (X₁ := ModuleCat.of (ZMod 4) (Ideal.span {(2 : ZMod 4)}))
      (X₂ := ModuleCat.of (ZMod 4) (ZMod 4))
      (X₃ := ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))
      (ModuleCat.ofHom (Ideal.span {(2 : ZMod 4)}).subtype)
      (ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(2 : ZMod 4)})))
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (Submodule.Quotient.mk_eq_zero _).2 x.2)) := by rfl

/-- The first map of `zmodFourModuleShortComplex` is the inclusion of `(2)` into `ZMod 4`. -/
@[simp, grind =]
theorem zmodFourModuleShortComplex_f :
    zmodFourModuleShortComplex.f = ModuleCat.ofHom (Ideal.span {(2 : ZMod 4)}).subtype := by rfl

/-- The second map of `zmodFourModuleShortComplex` is the quotient projection
`ZMod 4 ⟶ ZMod 4 ⧸ (2)`. -/
@[simp, grind =]
theorem zmodFourModuleShortComplex_g :
    zmodFourModuleShortComplex.g = ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(2 : ZMod 4)})) := by
  rfl

/-- `zmodFourModuleShortComplex` is a short exact sequence in `ModuleCat.{0} (ZMod 4)`. -/
theorem shortExact_zmodFourModuleShortComplex :
    zmodFourModuleShortComplex.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro (x : ZMod 4)
    change Submodule.mkQ (Ideal.span {(2 : ZMod 4)}) x = 0 ↔
      ∃ y : Ideal.span {(2 : ZMod 4)}, y.1 = x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  · exact (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- The residue short exact sequence `zmodFourModuleShortComplex` does not split in
`ModuleCat.{0} (ZMod 4)`. -/
theorem not_nonempty_splitting_zmodFourModuleShortComplex :
    ¬ Nonempty zmodFourModuleShortComplex.Splitting := by
  rintro ⟨sp⟩
  let J : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  let s : (ZMod 4 ⧸ J) →ₗ[ZMod 4] ZMod 4 := sp.s.hom
  let bar1 : ZMod 4 ⧸ J := Submodule.Quotient.mk 1
  have h2bar1 : (2 : ZMod 4) • bar1 = 0 := by
    change Submodule.Quotient.mk ((2 : ZMod 4) * 1) = (0 : ZMod 4 ⧸ J)
    rw [mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self (2 : ZMod 4)
  have hs2 : (2 : ZMod 4) * s bar1 = 0 := by
    simpa only [smul_eq_mul] using
      (s.map_smul (2 : ZMod 4) bar1).symm.trans (by rw [h2bar1, map_zero])
  have hsg : Submodule.Quotient.mk (p := J) (s bar1) = bar1 :=
    ConcreteCategory.congr_hom sp.s_g bar1
  have hmem : 1 - s bar1 ∈ J := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    exact sub_eq_zero.2 hsg.symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmem
  generalize s bar1 = y at hs2 hc; revert y c hs2 hc; decide

/-- The coherent functor category `mod (ModuleCat.{0} (ZMod 4))` is nontrivial. -/
scoped instance instNontrivialFinitelyPresentedFunctorModuleCatZModFour :
    Nontrivial (isFinitelyPresentedFunctor (ModuleCat.{0} (ZMod 4))).FullSubcategory := by
  refine ⟨modYoneda.obj (ModuleCat.of (ZMod 4) (ZMod 4)), 0, fun h ↦ ?_⟩
  have hz : IsZero (modYoneda.obj (ModuleCat.of (ZMod 4) (ZMod 4))) :=
    IsZero.of_iso (isZero_zero _) (eqToIso h)
  have hid : 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)) = 0 :=
    (isZero_modYoneda_obj_iff (ModuleCat.of (ZMod 4) (ZMod 4))).1 hz
  have h10 : (1 : ZMod 4) = 0 := ConcreteCategory.congr_hom hid (1 : ZMod 4)
  exact absurd h10 (by decide)

/-- Over `ZMod 4`, `isEffaceableMod (ModuleCat.{0} (ZMod 4))` contains a nonzero finitely presented
functor. -/
theorem exists_not_isZero_isEffaceableMod_moduleCat_zmod_four :
    ∃ E : (isFinitelyPresentedFunctor (ModuleCat.{0} (ZMod 4))).FullSubcategory,
      ¬ IsZero E ∧ isEffaceableMod (ModuleCat.{0} (ZMod 4)) E := by
  refine ⟨contravariantDefect zmodFourModuleShortComplex, ?_,
    isEffaceableMod_contravariantDefect shortExact_zmodFourModuleShortComplex⟩
  rw [isZero_contravariantDefect_iff_nonempty_splitting shortExact_zmodFourModuleShortComplex]
  exact not_nonempty_splitting_zmodFourModuleShortComplex

/-- Although `ZMod 4` is self-injective, the canonical abelian exact structure on
`mod (ModuleCat.{0} (ZMod 4))` is not Frobenius. -/
theorem not_isFrobenius_abelian_isFinitelyPresentedFunctor_moduleCat_zmod_four :
    ¬ (ExactStructure.abelian
      (isFinitelyPresentedFunctor (ModuleCat.{0} (ZMod 4))).FullSubcategory).IsFrobenius := by
  rw [abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting]
  exact fun hall ↦ not_nonempty_splitting_zmodFourModuleShortComplex
    (hall zmodFourModuleShortComplex shortExact_zmodFourModuleShortComplex)

end ZMod4Module

/-! ### Semisimplicity and Frobenius equivalence over a field `K` -/

section FieldModule

variable (K : Type u) [Field K]

/-- Over any field `K`, every short exact sequence in `ModuleCat.{u} K` splits. -/
theorem nonempty_splitting_of_shortExact_moduleCat_field
    (S : ShortComplex (ModuleCat.{u} K)) (hS : S.ShortExact) :
    Nonempty S.Splitting :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting (ModuleCat.{u} K)).1
    (abelian_isFinitelyPresentedFunctor_moduleCat_field_isFrobenius K) S hS

/-- Over any field `K`, every effaceable finitely presented functor in `mod (ModuleCat.{u} K)` is a
zero object. -/
theorem isZero_of_isEffaceableMod_moduleCat_field
    (E : (isFinitelyPresentedFunctor (ModuleCat.{u} K)).FullSubcategory)
    (hE : isEffaceableMod (ModuleCat.{u} K) E) : IsZero E :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_isEffaceableMod_isZero
    (ModuleCat.{u} K)).1
    (abelian_isFinitelyPresentedFunctor_moduleCat_field_isFrobenius K) E hE

/-- Over any field `K`, the Yoneda embedding `modYoneda : ModuleCat.{u} K ⥤ mod (ModuleCat.{u} K)`
is an equivalence of categories. -/
theorem isEquivalence_modYoneda_moduleCat_field :
    (modYoneda : ModuleCat.{u} K ⥤
      (isFinitelyPresentedFunctor (ModuleCat.{u} K)).FullSubcategory).IsEquivalence :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_isEquivalence_modYoneda
    (ModuleCat.{u} K)).1
    (abelian_isFinitelyPresentedFunctor_moduleCat_field_isFrobenius K)

end FieldModule

end FinitelyPresentedFunctor
