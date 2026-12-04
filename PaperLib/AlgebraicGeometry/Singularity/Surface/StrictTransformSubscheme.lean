module

public import PaperLib.AlgebraicGeometry.Singularity.Surface.ExceptionalEuler
public import PaperLib.AlgebraicGeometry.Singularity.Surface.ModificationCohomology
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Strict Transform Closed Subscheme of a Cartier Curve on a Surface Resolution

Given a good surface resolution `R : AlgebraicGeometry.GoodSurfaceResolution ι` and a nonzero
global regular function `f : Γ(R.base, ⊤)`, this module constructs the effective Cartier divisor
and closed subscheme `\widetilde{C} \hookrightarrow \widetilde{X}` of the strict transform
`R.strictTransform f hf`, proves:
* the canonical isomorphism `R.cycleSheaf (R.exceptionalPart f hf) ≅ I_{\widetilde{C}}`
  compatible with multiplication by `\phi^* f`;
* finiteness of the induced morphism `\pi_C : \widetilde{C} \to X` (so `\widetilde{C}` is affine
  and `\Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}})` is module-finite over
  `\Gamma(X, \mathcal{O}_X)`);
* exactness `\ker(\pi_C^\#) = (f)` via algebraic Hartogs;
* local nilpotency of the maximal ideal `\mathfrak{m}_{X, o}` on the cokernel
  `\Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}}) / \pi_C^\#(\Gamma(X, \mathcal{O}_X))`,
  yielding a `ℂ`-linear isomorphism between this cokernel and its localization at `o`.

## Main declarations

* `PaperLib.AlgebraicGeometry.strictTransformCartierDivisor`
* `PaperLib.AlgebraicGeometry.strictTransformIdealSheaf`
* `PaperLib.AlgebraicGeometry.strictTransformSubscheme`
* `PaperLib.AlgebraicGeometry.strictTransformMorphism`
* `PaperLib.AlgebraicGeometry.cycleSheafIsoStrictTransformIdeal`
* `PaperLib.AlgebraicGeometry.isFinite_strictTransformMorphism`
* `PaperLib.AlgebraicGeometry.ker_strictTransformMorphism_appTop`
* `PaperLib.AlgebraicGeometry.exists_pow_smul_mem_range_strictTransformMorphism_appTop`
* `PaperLib.AlgebraicGeometry.strictTransformCokerEquivLoc`

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Propositions II.6.11 and III.11.4.
* A. Némethi, *Normal Surface Singularities*, Springer, Cham, 2022, §6.3.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace PaperLib.AlgebraicGeometry

noncomputable section

section CartierAndIdealSheaf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : AlgebraicGeometry.GoodSurfaceResolution ι) {f : Γ(R.base, ⊤)} (hf : f ≠ 0)

/-- The Cartier divisor on `R.resolution` corresponding to the strict transform Weil divisor
`R.strictTransform f hf` via local factoriality of the smooth surface `R.resolution`. -/
def strictTransformCartierDivisor : Scheme.CartierDivisor R.resolution :=
  let _ : ∀ x : R.resolution, UniqueFactorizationMonoid (R.resolution.presheaf.stalk x) :=
    uniqueFactorizationMonoid_stalk_resolution R
  (Scheme.CartierDivisor.toWeilDivisorAddEquiv R.resolution).symm (R.strictTransform f hf)

@[simp]
theorem toWeilDivisor_strictTransformCartierDivisor :
    (strictTransformCartierDivisor R hf).toWeilDivisor = R.strictTransform f hf := by
  let _ : ∀ x : R.resolution, UniqueFactorizationMonoid (R.resolution.presheaf.stalk x) :=
    uniqueFactorizationMonoid_stalk_resolution R
  dsimp only [strictTransformCartierDivisor]
  rw [← Scheme.CartierDivisor.toWeilDivisorAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- Effectivity of the strict transform Cartier divisor `strictTransformCartierDivisor R hf`. -/
theorem isEffective_strictTransformCartierDivisor :
    (strictTransformCartierDivisor R hf).IsEffective := by
  rw [Scheme.CartierDivisor.isEffective_iff_one_mem_sections,
    cartierSections_eq_toWeilDivisor, toWeilDivisor_strictTransformCartierDivisor,
    SchemeWeilDivisor.mem_sections_iff]
  right
  intro x _
  have h1 : Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤
      (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
        (1 : Γ(R.resolution, ⊤))) = 1 := by
    rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app, map_one]
  rw [h1, R.resolution.ord_one]
  simp only [Pi.zero_apply, neg_nonpos]
  exact R.strictTransform_nonneg f hf x

/-- The effective Cartier ideal sheaf `I_{\widetilde{C}}` of the strict transform of `f`. -/
def strictTransformIdealSheaf : R.resolution.IdealSheafData :=
  (isEffective_strictTransformCartierDivisor R hf).idealSheaf

/-- The closed subscheme `\widetilde{C} = V(I_{\widetilde{C}}) \hookrightarrow \widetilde{X}` of
the strict transform of `f`. -/
def strictTransformSubscheme : Scheme.{0} :=
  (strictTransformIdealSheaf R hf).subscheme

/-- The closed immersion `\iota_{\widetilde{C}} : \widetilde{C} \hookrightarrow \widetilde{X}`. -/
def strictTransformSubschemeι : strictTransformSubscheme R hf ⟶ R.resolution :=
  (strictTransformIdealSheaf R hf).subschemeι

instance : IsClosedImmersion (strictTransformSubschemeι R hf) := by
  dsimp only [strictTransformSubschemeι, strictTransformSubscheme]; infer_instance

/-- The composite `I_{\widetilde{C}} ⟶ \mathcal{O}_{\widetilde{X}} ⟶
(\iota_{\widetilde{C}})_* \mathcal{O}_{\widetilde{C}}` vanishes. -/
theorem strictTransformIdealSheaf_sheafι_toPushforwardSubscheme :
    ((strictTransformIdealSheaf R hf).sheafι ≫
        SheafOfModules.unitToPushforwardObjUnit
          (strictTransformSubschemeι R hf).toRingCatSheafHom :
      (strictTransformIdealSheaf R hf).sheaf ⟶
        (Scheme.Modules.pushforward (strictTransformSubschemeι R hf)).obj
          (SheafOfModules.unit (strictTransformSubscheme R hf).ringCatSheaf)) = 0 :=
  (strictTransformIdealSheaf R hf).sheafι_toPushforwardSubscheme

/-- The ideal-sheaf short exact sequence `0 ⟶ I_{\widetilde{C}} ⟶ \mathcal{O}_{\widetilde{X}} ⟶
(\iota_{\widetilde{C}})_* \mathcal{O}_{\widetilde{C}} ⟶ 0`. -/
theorem strictTransformIdealSheaf_shortExact_toPushforwardSubscheme :
    (ShortComplex.mk _ _
      (strictTransformIdealSheaf_sheafι_toPushforwardSubscheme R hf)).ShortExact :=
  (strictTransformIdealSheaf R hf).shortExact_toPushforwardSubscheme

/-- The strict-transform ideal sheaf `I_{\widetilde{C}}` is an effective Cartier ideal sheaf. -/
theorem strictTransformIdealSheaf_isEffectiveCartier :
    (strictTransformIdealSheaf R hf).IsEffectiveCartier :=
  (isEffective_strictTransformCartierDivisor R hf).isEffectiveCartier_idealSheaf

/-- Reconstructing the Cartier divisor from `strictTransformIdealSheaf_isEffectiveCartier` recovers
`strictTransformCartierDivisor R hf`. -/
theorem ofEffectiveCartier_strictTransformIdealSheaf :
    Scheme.CartierDivisor.ofEffectiveCartier (strictTransformIdealSheaf_isEffectiveCartier R hf) =
      strictTransformCartierDivisor R hf :=
  Scheme.CartierDivisor.ofEffectiveCartier_isEffectiveCartier_idealSheaf
    (isEffective_strictTransformCartierDivisor R hf)

/-- The kernel of the stalk map of `\iota_{\widetilde{C}}` at `x` is the stalk ideal of
`I_{\widetilde{C}}` at `\iota_{\widetilde{C}}(x)`. -/
theorem ker_strictTransformSubschemeι_stalkMap (x : strictTransformSubscheme R hf) :
    RingHom.ker ((strictTransformSubschemeι R hf).stalkMap x).hom =
      (strictTransformIdealSheaf R hf).stalkIdeal (strictTransformSubschemeι R hf x) := by
  let x' : (strictTransformIdealSheaf R hf).subscheme := x
  exact (Scheme.Hom.ker_stalkMap_of_isClosedImmersion
    (strictTransformIdealSheaf R hf).subschemeι x').trans
      (by rw [Scheme.IdealSheafData.ker_subschemeι]; rfl)

/-- Every point of `\widetilde{C}` maps into the support of `I_{\widetilde{C}}`. -/
theorem strictTransformSubschemeι_mem_support (x : strictTransformSubscheme R hf) :
    strictTransformSubschemeι R hf x ∈ (strictTransformIdealSheaf R hf).support := by
  let x' : (strictTransformIdealSheaf R hf).subscheme := x
  change (strictTransformIdealSheaf R hf).subschemeι x' ∈
    ((strictTransformIdealSheaf R hf).support : Set R.resolution)
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨x', rfl⟩

/-- The `ℂ`-scheme structure on `\widetilde{C}` inherited from `R.resolution`. -/
instance strictTransformSubschemeOverC :
    (strictTransformSubscheme R hf).Over (Spec (.of ℂ)) :=
  ⟨strictTransformSubschemeι R hf ≫ (R.resolution ↘ Spec (.of ℂ))⟩

instance strictTransformSubschemeιIsOverC :
    (strictTransformSubschemeι R hf).IsOver (Spec (.of ℂ)) :=
  ⟨rfl⟩

/-- The induced morphism `\pi_C = \phi \circ \iota_{\widetilde{C}} : \widetilde{C} \to X`. -/
def strictTransformMorphism : strictTransformSubscheme R hf ⟶ R.base :=
  strictTransformSubschemeι R hf ≫ R.morphism

/-- The morphism `\pi_C` factors as `\iota_{\widetilde{C}} \gg \phi`. -/
theorem strictTransformMorphism_eq :
    strictTransformMorphism R hf = strictTransformSubschemeι R hf ≫ R.morphism := by rfl

instance strictTransformMorphismIsOverC :
    (strictTransformMorphism R hf).IsOver (Spec (.of ℂ)) := by
  dsimp only [strictTransformMorphism]; infer_instance

/-- Canonical isomorphism `R.cycleSheaf F ≅ I_{\widetilde{C}}` (where
`F = R.exceptionalPart f hf`) induced by multiplication by `\phi^* f`. -/
def cycleSheafIsoStrictTransformIdeal :
    R.cycleSheaf (R.exceptionalPart f hf) ≅ (strictTransformIdealSheaf R hf).sheaf :=
  let g : Additive R.resolution.functionFieldˣ :=
    Additive.ofMul (Units.mk0 (R.toFuncField f) (R.toFuncField_ne_zero hf))
  have hdiv :
      R.exceptionalWeilDivisor (R.exceptionalPart f hf) -
          (WeilDivisor.OrderSystem.ofScheme R.resolution).principalDivisor g =
        (-strictTransformCartierDivisor R hf).toWeilDivisor := by
    change R.exceptionalWeilDivisor (R.exceptionalPart f hf) - R.pullbackDivisor f hf = _
    have hneg : (-strictTransformCartierDivisor R hf).toWeilDivisor =
        -(strictTransformCartierDivisor R hf).toWeilDivisor := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
        Scheme.CartierDivisor.toWeilDivisorHom_apply]
    rw [hneg, toWeilDivisor_strictTransformCartierDivisor, R.pullbackDivisor_eq_add f hf]
    abel
  SchemeWeilDivisor.sheafMulIso g (R.exceptionalWeilDivisor (R.exceptionalPart f hf)) ≪≫
    eqToIso (congrArg SchemeWeilDivisor.sheaf hdiv) ≪≫
    (cartierSheafIsoToWeilDivisor (-strictTransformCartierDivisor R hf)).symm ≪≫
    (isEffective_strictTransformCartierDivisor R hf).idealSheafIso

/-- The composite
`\mathcal{O}_{\widetilde{X}} \xrightarrow{\sim} \mathcal{O}_{\widetilde{X}}(0) \hookrightarrow
\mathcal{O}_{\widetilde{X}}(F) \xrightarrow{\sim} I_{\widetilde{C}} \hookrightarrow
\mathcal{O}_{\widetilde{X}}` is multiplication by the global section `\phi^* f`. -/
theorem unitIso_comp_sheafHomOfLE_comp_cycleSheafIso_comp_sheafι :
    SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
      SchemeWeilDivisor.sheafHomOfLE
        (R.exceptionalWeilDivisor_nonneg_iff.mpr (R.exceptionalPart_nonneg f hf)) ≫
      (cycleSheafIsoStrictTransformIdeal R hf).hom ≫
      (strictTransformIdealSheaf R hf).sheafι =
    globalSectionsSmul (𝟙_ R.resolution.Modules) (R.morphism.appTop f) := by
  let g : Additive R.resolution.functionFieldˣ :=
    Additive.ofMul (Units.mk0 (R.toFuncField f) (R.toFuncField_ne_zero hf))
  have hdiv :
      R.exceptionalWeilDivisor (R.exceptionalPart f hf) -
          (WeilDivisor.OrderSystem.ofScheme R.resolution).principalDivisor g =
        (-strictTransformCartierDivisor R hf).toWeilDivisor := by
    change R.exceptionalWeilDivisor (R.exceptionalPart f hf) - R.pullbackDivisor f hf = _
    have hneg : (-strictTransformCartierDivisor R hf).toWeilDivisor =
        -(strictTransformCartierDivisor R hf).toWeilDivisor := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
        Scheme.CartierDivisor.toWeilDivisorHom_apply]
    rw [hneg, toWeilDivisor_strictTransformCartierDivisor, R.pullbackDivisor_eq_add f hf]
    abel
  apply (cancel_mono (Scheme.toRationalFunctions R.resolution)).mp
  let toRat : (𝟙_ R.resolution.Modules) ⟶ Scheme.rationalFunctions R.resolution :=
    Scheme.toRationalFunctions R.resolution
  let ιI : (strictTransformIdealSheaf R hf).sheaf ⟶ (𝟙_ R.resolution.Modules) :=
    (strictTransformIdealSheaf R hf).sheafι
  let eHom : (R.exceptionalWeilDivisor (R.exceptionalPart f hf)).sheaf ⟶
      (strictTransformIdealSheaf R hf).sheaf :=
    (cycleSheafIsoStrictTransformIdeal R hf).hom
  have h1 : eHom ≫ ιI ≫ toRat =
      SchemeWeilDivisor.sheafι (R.exceptionalWeilDivisor (R.exceptionalPart f hf)) ≫
        Scheme.rationalFunctionsMul R.resolution (R.toFuncField f) := by
    change ((SchemeWeilDivisor.sheafMulIso g
          (R.exceptionalWeilDivisor (R.exceptionalPart f hf))).hom ≫
        (eqToIso (congrArg SchemeWeilDivisor.sheaf hdiv)).hom ≫
        (cartierSheafIsoToWeilDivisor (-strictTransformCartierDivisor R hf)).inv ≫
        (isEffective_strictTransformCartierDivisor R hf).idealSheafIso.hom) ≫
        (isEffective_strictTransformCartierDivisor R hf).idealSheaf.sheafι ≫
        Scheme.toRationalFunctions R.resolution = _
    simp only [Category.assoc]
    rw [(isEffective_strictTransformCartierDivisor R hf).idealSheafIso_hom_ι,
      cartierSheafIsoToWeilDivisor_inv_ι, eqToIso.hom, SchemeWeilDivisor.eqToHom_sheafι hdiv,
      SchemeWeilDivisor.sheafMulIso_hom, SchemeWeilDivisor.sheafMul_ι]
    rfl
  rw [SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme_hom]
  let u0 : (𝟙_ R.resolution.Modules) ⟶ (0 : SchemeWeilDivisor R.resolution).sheaf :=
    SchemeWeilDivisor.unitToSheaf (D := (0 : SchemeWeilDivisor R.resolution)) le_rfl
  have hu0 : u0 ≫ SchemeWeilDivisor.sheafι (0 : SchemeWeilDivisor R.resolution) = toRat :=
    SchemeWeilDivisor.unitToSheaf_ι _
  have hLHS :
      (u0 ≫
        SchemeWeilDivisor.sheafHomOfLE
          (R.exceptionalWeilDivisor_nonneg_iff.mpr (R.exceptionalPart_nonneg f hf)) ≫
        eHom ≫ ιI) ≫
      toRat =
      toRat ≫ Scheme.rationalFunctionsMul R.resolution (R.toFuncField f) := by
    rw [Category.assoc, Category.assoc, Category.assoc, h1,
      SchemeWeilDivisor.sheafHomOfLE_ι_assoc, ← Category.assoc, hu0]
  change (u0 ≫
      SchemeWeilDivisor.sheafHomOfLE
        (R.exceptionalWeilDivisor_nonneg_iff.mpr (R.exceptionalPart_nonneg f hf)) ≫
      eHom ≫ ιI) ≫ toRat = _
  rw [hLHS]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  by_cases hU : Nonempty U
  · apply (Scheme.rationalFunctionsEquiv (X := R.resolution) U).injective
    let s' : Γ(R.resolution, U) := s
    change Scheme.rationalFunctionsEquiv U
        (Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul R.resolution (R.toFuncField f)) U
          (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) U s')) =
      Scheme.rationalFunctionsEquiv U
        (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) U
          (Scheme.Modules.Hom.app
            (globalSectionsSmul (𝟙_ R.resolution.Modules) (R.morphism.appTop f)) U s))
    rw [globalSectionsSmul_app, Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]
    change R.toFuncField f *
        Scheme.rationalFunctionsEquiv U
          (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) U s') =
      Scheme.rationalFunctionsEquiv U
        (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) U
          (R.resolution.presheaf.map U.leTop.op (R.morphism.appTop f) * s'))
    rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app,
      Scheme.rationalFunctionsEquiv_toRationalFunctions_app, map_mul]
    congr 1
    exact (R.resolution.presheaf.germ_res_apply U.leTop
      (genericPoint R.resolution) (Scheme.genericPoint_mem U) (R.morphism.appTop f)).symm
  · have hUbot : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ False.elim (hU ⟨⟨x, hx⟩⟩)
    have : Subsingleton Γ(Scheme.rationalFunctions R.resolution, U) :=
      Scheme.subsingleton_rationalFunctions U hUbot
    exact Subsingleton.elim _ _

end CartierAndIdealSheaf

section FinitenessAndAffineness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : AlgebraicGeometry.GoodSurfaceResolution ι) {f : Γ(R.base, ⊤)} (hf : f ≠ 0)

/-- No exceptional prime divisor generic point `R.exceptionalPoint i` lies in the support of
`strictTransformIdealSheaf R hf`. -/
theorem exceptionalPoint_notMem_support_strictTransform (i : ι) :
    (R.exceptionalPoint i).1 ∉ (strictTransformIdealSheaf R hf).support := by
  intro hmem
  let η : CodimensionOnePoint R.resolution := R.exceptionalPoint i
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (X := R.resolution)
    (Opens.mem_top η.1)
  have hne : (strictTransformIdealSheaf R hf).stalkIdeal η.1 ≠ ⊤ :=
    ((strictTransformIdealSheaf R hf).mem_support_iff_stalkIdeal_ne_top η.1).mp hmem
  have h1 : (1 : R.resolution.presheaf.stalk η.1) ∈
      (strictTransformIdealSheaf R hf).stalkIdeal η.1 := by
    rw [(strictTransformIdealSheaf R hf).stalkIdeal_eq_map ⟨U, hU⟩ η.1 hηU]
    have hD := isEffective_strictTransformCartierDivisor R hf
    obtain ⟨g, hg, g0, hg0⟩ := Scheme.CartierDivisor.isEffective_iff_exists.mp hD η.1
    obtain ⟨V, hηV, hVg⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
    have : Nonempty V := ⟨⟨η.1, hηV⟩⟩
    have hord0 : R.resolution.ord (g : R.resolution.functionField) η = 0 := by
      have h := Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
        (strictTransformCartierDivisor R hf) η hηV g hVg
      rw [toWeilDivisor_strictTransformCartierDivisor,
        R.coeff_strictTransform_exceptionalPoint f hf i] at h
      exact h.symm
    have hg0_unit : IsUnit g0 := by
      have hg0_ne : g0 ≠ 0 := fun h0 ↦
        g.ne_zero (by rw [← hg0, h0, map_zero])
      have hnotmem := (Scheme.ord_algebraMap_stalk_eq_zero_iff η.2 specializes_rfl hg0_ne).mp
        (by rw [hg0]; exact hord0)
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnotmem
      have hsr : R.resolution.presheaf.stalkSpecializes (specializes_rfl (x := η.1)) g0 = g0 := by
        rw [TopCat.Presheaf.stalkSpecializes_refl]
        rfl
      rwa [hsr] at hnotmem
    obtain ⟨U0, hηU0, a0, ha0⟩ := R.resolution.presheaf.exists_germ_eq g0
    obtain ⟨W, hW, hηW, hWle⟩ := Opens.isBasis_iff_nbhd.mp R.resolution.isBasis_affineOpens
      (Opens.mem_inf.mpr ⟨Opens.mem_inf.mpr ⟨hηU, hηV⟩, hηU0⟩)
    have hWV : W ≤ V := hWle.trans (inf_le_left.trans inf_le_right)
    have hWU0 : W ≤ U0 := hWle.trans inf_le_right
    let a : Γ(R.resolution, W) := R.resolution.presheaf.map (homOfLE hWU0).op a0
    have ha : R.resolution.presheaf.germ W η.1 hηW a = g0 := by
      rw [R.resolution.presheaf.germ_res_apply (homOfLE hWU0) η.1 hηW a0, ha0]
    let Wa : R.resolution.affineOpens := ⟨W, hW⟩
    have : Nonempty Wa.1 := ⟨⟨η.1, hηW⟩⟩
    have ha_eq : R.resolution.germToFunctionField Wa.1 a = g := by
      rw [← R.resolution.algebraMap_germ_eq_germToFunctionField hηW, ha, hg0]
    have hWg :
        Scheme.rationalUnitClass R.resolution Wa.1 (Additive.ofMul g) =
          strictTransformCartierDivisor R hf |_ Wa.1 := by
      rw [← Scheme.rationalUnitClass_restrict R.resolution hWV (Additive.ofMul g), hVg]
      change (Scheme.cartierDivisorSheaf R.resolution).obj.map (homOfLE hWV).op
          ((Scheme.cartierDivisorSheaf R.resolution).obj.map (homOfLE le_top).op
            (strictTransformCartierDivisor R hf)) =
        (Scheme.cartierDivisorSheaf R.resolution).obj.map (homOfLE le_top).op
          (strictTransformCartierDivisor R hf)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hspan : (strictTransformIdealSheaf R hf).ideal Wa = Ideal.span {a} :=
      hD.idealSheaf_ideal_eq_span Wa hWg ha_eq
    have hmapW : (strictTransformIdealSheaf R hf).stalkIdeal η.1 = ⊤ := by
      rw [(strictTransformIdealSheaf R hf).stalkIdeal_eq_map Wa η.1 hηW, hspan,
        Ideal.map_span, Set.image_singleton, ha, Ideal.span_singleton_eq_top]
      exact hg0_unit
    rw [← (strictTransformIdealSheaf R hf).stalkIdeal_eq_map ⟨U, hU⟩ η.1 hηU, hmapW]
    trivial
  exact hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Every point of the strict transform lying over `R.singularity` has coheight `2` in
`R.resolution` and is therefore a closed point of `R.resolution`. -/
theorem coheight_eq_two_of_mem_strictTransform_fiber {y : R.resolution}
    (hy_supp : y ∈ (strictTransformIdealSheaf R hf).support)
    (hy_sing : R.morphism y = R.singularity) :
    Order.coheight y = 2 ∧ IsClosed ({y} : Set R.resolution) := by
  have hle : Order.coheight y ≤ 2 := coheight_le_two_resolution R y
  have hne0 : Order.coheight y ≠ 0 := by
    intro h0
    have hy_gen : y = genericPoint R.resolution :=
      Scheme.isMax_iff_eq_genericPoint.mp (Order.coheight_eq_zero.mp h0)
    have hgen := R.morphism.genericPoint_eq_of_isDominant
    rw [← hy_gen, hy_sing] at hgen
    exact R.genericPoint_mem_puncturedOpen hgen.symm
  have hne1 : Order.coheight y ≠ 1 := by
    intro h1
    let y1 : CodimensionOnePoint R.resolution := ⟨y, h1⟩
    obtain ⟨i, hi⟩ := (R.mem_range_exceptionalPoint_iff y1).mp hy_sing
    exact exceptionalPoint_notMem_support_strictTransform R hf i (by rwa [hi])
  have heq2 : Order.coheight y = 2 := by
    cases hco : Order.coheight y with
    | top =>
        rw [hco] at hle
        exact absurd hle (by decide)
    | coe n =>
        rw [hco] at hle hne0 hne1
        have hn : n ≤ 2 := Nat.cast_le.mp hle
        have hn0 : n ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hn1 : n ≠ 1 := fun h ↦ hne1 (by simp [h])
        have : n = 2 := by omega
        simp [this]
  refine ⟨heq2, ?_⟩
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun z hz ↦ ?_) subset_closure
  have hsp : y ⤳ z := specializes_iff_mem_closure.mpr hz
  by_contra hne
  have hzy : z < y := ⟨hsp, fun h ↦ hne (Set.mem_singleton_iff.mpr (hsp.antisymm h).eq.symm)⟩
  have hlt : Order.coheight y < Order.coheight z :=
    Order.coheight_strictAnti hzy (by rw [heq2]; exact ENat.natCast_lt_top 2)
  have hz_le : Order.coheight z ≤ 2 := coheight_le_two_resolution R z
  rw [heq2] at hlt
  exact not_lt_of_ge hz_le hlt

/-- The fiber of `strictTransformMorphism R hf` over `R.singularity` is finite. -/
theorem finite_preimage_singularity_strictTransformMorphism :
    (strictTransformMorphism R hf ⁻¹' {R.singularity}).Finite := by
  let Z : Set R.resolution :=
    (strictTransformIdealSheaf R hf).support ∩ (R.morphism ⁻¹' {R.singularity})
  have hZ_cl : IsClosed Z :=
    (strictTransformIdealSheaf R hf).support.isClosed.inter
      (R.singularity_isClosed.preimage R.morphism.continuous)
  have hZ_fin : Z.Finite := by
    have hnoeth : NoetherianSpace Z := inferInstance
    have hcomp_fin : (irreducibleComponents Z).Finite :=
      NoetherianSpace.finite_irreducibleComponents
    have hsub_sing : ∀ K ∈ irreducibleComponents Z, K.Subsingleton := by
      intro K hK
      have hKirr : IsIrreducible K := hK.1
      have hKcl_Z : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
      have hK_img_irr : IsIrreducible (Subtype.val '' K : Set R.resolution) :=
        hKirr.image Subtype.val continuous_subtype_val.continuousOn
      have hK_img_cl : IsClosed (Subtype.val '' K : Set R.resolution) :=
        hZ_cl.isClosedEmbedding_subtypeVal.isClosedMap K hKcl_Z
      obtain ⟨η, hη⟩ := QuasiSober.sober hK_img_irr hK_img_cl
      have hη_mem : η ∈ Subtype.val '' K := hη.mem
      rcases hη_mem with ⟨⟨y0, hy0Z⟩, hy0K, rfl⟩
      have hy0_cl : IsClosed ({y0} : Set R.resolution) :=
        (coheight_eq_two_of_mem_strictTransform_fiber R hf hy0Z.1 hy0Z.2).2
      have hK_eq : (Subtype.val '' K : Set R.resolution) = {y0} := by
        rw [← hη, hy0_cl.closure_eq]
      intro a ha b hb
      apply Subtype.ext
      have ha' : a.1 = y0 := by simpa [hK_eq] using Set.mem_image_of_mem Subtype.val ha
      have hb' : b.1 = y0 := by simpa [hK_eq] using Set.mem_image_of_mem Subtype.val hb
      exact ha'.trans hb'.symm
    have huniv : (Set.univ : Set Z).Finite := by
      rw [← sUnion_irreducibleComponents]
      exact hcomp_fin.sUnion fun K hK ↦ (hsub_sing K hK).finite
    have : Set.Finite (Subtype.val '' (Set.univ : Set Z)) := huniv.image Subtype.val
    simpa [Set.image_univ, Subtype.range_coe] using this
  have hsub :
      strictTransformSubschemeι R hf '' (strictTransformMorphism R hf ⁻¹' {R.singularity}) ⊆ Z := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨?_, hx⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  exact (hZ_fin.subset hsub).of_finite_image
    ((Scheme.Hom.isClosedEmbedding (strictTransformSubschemeι R hf)).injective.injOn)

/-- The morphism `\pi_C : \widetilde{C} \to X` is finite, hence `\widetilde{C}` is affine and
`\Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}})` is module-finite over
`\Gamma(X, \mathcal{O}_X)`. -/
instance isFinite_strictTransformMorphism : IsFinite (strictTransformMorphism R hf) := by
  have hprop : IsProper (strictTransformMorphism R hf) := by
    dsimp only [strictTransformMorphism]; infer_instance
  have hlft : LocallyOfFiniteType (strictTransformMorphism R hf) := inferInstance
  have hlqf : LocallyQuasiFinite (strictTransformMorphism R hf) := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro b
    by_cases hb : b = R.singularity
    · subst hb
      exact finite_preimage_singularity_strictTransformMorphism R hf
    · refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ ?_
      apply (Scheme.Hom.isClosedEmbedding (strictTransformSubschemeι R hf)).injective
      have h1 : R.morphism (strictTransformSubschemeι R hf x₁) = b := hx₁
      have h2 : R.morphism (strictTransformSubschemeι R hf x₂) = b := hx₂
      have hb_mem : b ∈ R.puncturedOpen := hb
      have h1_mem :
          strictTransformSubschemeι R hf x₁ ∈ R.morphism ⁻¹ᵁ R.puncturedOpen := by
        change R.morphism (strictTransformSubschemeι R hf x₁) ∈ R.puncturedOpen
        rw [h1]; exact hb_mem
      have h2_mem :
          strictTransformSubschemeι R hf x₂ ∈ R.morphism ⁻¹ᵁ R.puncturedOpen := by
        change R.morphism (strictTransformSubschemeι R hf x₂) ∈ R.puncturedOpen
        rw [h2]; exact hb_mem
      have : IsIso (R.morphism ∣_ R.puncturedOpen) := R.isIso_away_from_singularity
      have hinj := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
        (asIso (R.morphism ∣_ R.puncturedOpen)))).injective
      have heq :
          (⟨strictTransformSubschemeι R hf x₁, h1_mem⟩ :
              (R.morphism ⁻¹ᵁ R.puncturedOpen).toScheme) =
            ⟨strictTransformSubschemeι R hf x₂, h2_mem⟩ := by
        apply hinj
        apply Subtype.ext
        have hm1 := congrArg (fun φ : (R.morphism ⁻¹ᵁ R.puncturedOpen).toScheme ⟶ R.base ↦
          φ ⟨strictTransformSubschemeι R hf x₁, h1_mem⟩) (morphismRestrict_ι R.morphism _)
        have hm2 := congrArg (fun φ : (R.morphism ⁻¹ᵁ R.puncturedOpen).toScheme ⟶ R.base ↦
          φ ⟨strictTransformSubschemeι R hf x₂, h2_mem⟩) (morphismRestrict_ι R.morphism _)
        exact hm1.trans (h1.trans (h2.symm.trans hm2.symm))
      exact congrArg (fun p : (R.morphism ⁻¹ᵁ R.puncturedOpen).toScheme ↦ p.1) heq
  exact IsFinite.of_isProper_of_locallyQuasiFinite (strictTransformMorphism R hf)

instance isAffine_strictTransformSubscheme : IsAffine (strictTransformSubscheme R hf) :=
  isAffine_of_isAffineHom (strictTransformMorphism R hf)

/-- Global sections of the strict transform are module-finite over `Γ(R.base, ⊤)`. -/
theorem moduleFinite_strictTransformGlobalSections :
    let : Algebra Γ(R.base, ⊤) Γ(strictTransformSubscheme R hf, ⊤) :=
      (strictTransformMorphism R hf).appTop.hom.toAlgebra
    Module.Finite Γ(R.base, ⊤) Γ(strictTransformSubscheme R hf, ⊤) :=
  (strictTransformMorphism R hf).finite_appTop

end FinitenessAndAffineness

section KernelAndLocalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : AlgebraicGeometry.GoodSurfaceResolution ι) {f : Γ(R.base, ⊤)} (hf : f ≠ 0)

/-- The kernel of `\pi_C^\# : \Gamma(X, \mathcal{O}_X) \to \Gamma(\widetilde{C},
\mathcal{O}_{\widetilde{C}})` is precisely the principal ideal `(f)`. -/
theorem ker_strictTransformMorphism_appTop :
    RingHom.ker (strictTransformMorphism R hf).appTop.hom = Ideal.span {f} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  have hmem_iff :
      (strictTransformMorphism R hf).appTop a = 0 ↔
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
            (R.morphism.appTop a) ∈
          SchemeWeilDivisor.sections (-R.strictTransform f hf) ⊤ := by
    have h1 : (strictTransformMorphism R hf).appTop a = 0 ↔
        (strictTransformIdealSheaf R hf).subschemeι.appTop (R.morphism.appTop a) = 0 := Iff.rfl
    rw [h1]
    have h2 : (strictTransformIdealSheaf R hf).subschemeι.appTop (R.morphism.appTop a) = 0 ↔
        R.morphism.appTop a ∈ (strictTransformIdealSheaf R hf).sections ⊤ :=
      ((strictTransformIdealSheaf R hf).mem_sections_iff (U := ⊤)).symm
    have hneg : (-strictTransformCartierDivisor R hf).toWeilDivisor =
        -(strictTransformCartierDivisor R hf).toWeilDivisor := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
        Scheme.CartierDivisor.toWeilDivisorHom_apply]
    rw [h2, strictTransformIdealSheaf,
      (isEffective_strictTransformCartierDivisor R hf).mem_idealSheaf_sections_iff,
      cartierSections_eq_toWeilDivisor, hneg,
      toWeilDivisor_strictTransformCartierDivisor]
  rw [hmem_iff, SchemeWeilDivisor.mem_sections_iff]
  simp only [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
  constructor
  · intro h
    rcases h with ha0 | hord
    · rw [R.toFuncField_eq_zero_iff.mp ha0]; exact dvd_zero f
    · by_cases ha0 : R.toFuncField a = 0
      · rw [R.toFuncField_eq_zero_iff.mp ha0]; exact dvd_zero f
      · let qK : R.resolution.functionField := R.toFuncField a / R.toFuncField f
        let qS : Γ(Scheme.rationalFunctions R.resolution, ⊤) :=
          (Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤).symm qK
        have hqS : qS ∈ SchemeWeilDivisor.sections
            (-R.exceptionalWeilDivisor (-R.exceptionalPart f hf)) ⊤ := by
          rw [SchemeWeilDivisor.mem_sections_iff]
          right
          intro x _
          have hqS_eq : Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤ qS = qK :=
            (Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤).apply_symm_apply qK
          rw [hqS_eq, R.resolution.ord_div ↑x ha0 (R.toFuncField_ne_zero hf),
            R.exceptionalWeilDivisor_neg, neg_neg]
          have hx := hord x trivial
          rw [WeilDivisor.coeff_neg, neg_neg] at hx
          rw [neg_le_sub_iff_le_add]
          have hsum : WeilDivisor.coeff (R.pullbackDivisor f hf) x =
              WeilDivisor.coeff (R.exceptionalWeilDivisor (R.exceptionalPart f hf)) x +
                WeilDivisor.coeff (R.strictTransform f hf) x := by
            rw [R.pullbackDivisor_eq_add f hf, WeilDivisor.coeff_add]
          rw [R.coeff_pullbackDivisor f hf x] at hsum
          change WeilDivisor.coeff (R.strictTransform f hf) x ≤
            Scheme.ord (R.toFuncField a) ↑x at hx
          linarith
        obtain ⟨q, ⟨_, hq_eq⟩, -⟩ :=
          R.existsUnique_mem_excIdeal_of_mem_sections (-R.exceptionalPart f hf) hqS
        refine ⟨q, R.toFuncField_injective ?_⟩
        have hq' := congrArg (Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤) hq_eq
        rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app,
          (Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤).apply_symm_apply] at hq'
        change R.toFuncField q = R.toFuncField a / R.toFuncField f at hq'
        rw [map_mul, hq', mul_div_cancel₀ _ (R.toFuncField_ne_zero hf)]
  · rintro ⟨q, rfl⟩
    by_cases hq : q = 0
    · left; simp [hq]
    · right
      intro x _
      rw [WeilDivisor.coeff_neg, neg_neg]
      change _ ≤ R.resolution.ord (R.toFuncField (f * q)) x
      rw [map_mul, R.resolution.ord_mul (R.toFuncField_ne_zero hf) (R.toFuncField_ne_zero hq)]
      have hqnn : 0 ≤ R.resolution.ord (R.toFuncField q) x :=
        Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop q) trivial
      have hFnn : 0 ≤ WeilDivisor.coeff
          (R.exceptionalWeilDivisor (R.exceptionalPart f hf)) x :=
        (R.exceptionalWeilDivisor_nonneg_iff.mpr (R.exceptionalPart_nonneg f hf)) x
      have hsum : R.resolution.ord (R.toFuncField f) x =
          WeilDivisor.coeff (R.exceptionalWeilDivisor (R.exceptionalPart f hf)) x +
            WeilDivisor.coeff (R.strictTransform f hf) x := by
        rw [← R.coeff_pullbackDivisor f hf x, R.pullbackDivisor_eq_add f hf,
          WeilDivisor.coeff_add]
      linarith

/-- Every function `a` vanishing at `R.singularity` acts locally nilpotently on the cokernel of
`\pi_C^\# : \Gamma(X, \mathcal{O}_X) \to \Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}})`. -/
theorem exists_pow_smul_mem_range_strictTransformMorphism_appTop
    {a : Γ(R.base, ⊤)} (ha : a ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (b : Γ(strictTransformSubscheme R hf, ⊤)) :
    ∃ k : ℕ, (strictTransformMorphism R hf).appTop a ^ k * b ∈
      Set.range (strictTransformMorphism R hf).appTop.hom := by
  let Ua : R.base.Opens := R.base.basicOpen a
  have hUa_le : Ua ≤ R.puncturedOpen := by
    intro y hy
    change y ≠ R.singularity
    intro heq; subst heq
    have hmem : R.base.isoSpec.hom R.singularity ∈ PrimeSpectrum.basicOpen a := by
      have hpre := Scheme.map_PrimeSpectrum_basicOpen_of_affine R.base a
      change R.singularity ∈ R.base.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a
      rw [hpre]; exact hy
    exact hmem ha
  have hiso_a : IsIso (R.morphism ∣_ Ua) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
      R.isIso_away_from_singularity hUa_le
  have hUa_aff : IsAffineOpen Ua := (isAffineOpen_top R.base).basicOpen a
  have hVa_aff : IsAffineOpen (R.morphism ⁻¹ᵁ Ua) := by
    have : IsAffine Ua.toScheme := hUa_aff
    exact IsAffine.of_isIso (R.morphism ∣_ Ua)
  have hsurj_ι : Function.Surjective
      ((strictTransformSubschemeι R hf).app (R.morphism ⁻¹ᵁ Ua)) :=
    (strictTransformIdealSheaf R hf).subschemeι_app_surjective
      ⟨R.morphism ⁻¹ᵁ Ua, hVa_aff⟩
  have hbij_φ : Function.Bijective (R.morphism.app Ua) := by
    have : IsIso (R.morphism.app Ua) :=
      isIso_app_of_isIso_morphismRestrict R.morphism hiso_a
    exact ConcreteCategory.bijective_of_isIso (R.morphism.app Ua)
  have hsurj_π : Function.Surjective ((strictTransformMorphism R hf).app Ua) := by
    change Function.Surjective (R.morphism.app Ua ≫
      (strictTransformSubschemeι R hf).app (R.morphism ⁻¹ᵁ Ua))
    exact hsurj_ι.comp hbij_φ.2
  have hpre_eq : strictTransformMorphism R hf ⁻¹ᵁ Ua =
      (strictTransformSubscheme R hf).basicOpen ((strictTransformMorphism R hf).appTop a) :=
    Scheme.Hom.preimage_basicOpen (strictTransformMorphism R hf) a
  have hlocA : IsLocalization.Away a Γ(R.base, Ua) :=
    (isAffineOpen_top R.base).isLocalization_basicOpen a
  have hlocB : IsLocalization.Away ((strictTransformMorphism R hf).appTop a)
      Γ(strictTransformSubscheme R hf,
        (strictTransformSubscheme R hf).basicOpen ((strictTransformMorphism R hf).appTop a)) :=
    (isAffineOpen_top (strictTransformSubscheme R hf)).isLocalization_basicOpen _
  let b_res : Γ(strictTransformSubscheme R hf, strictTransformMorphism R hf ⁻¹ᵁ Ua) :=
    (strictTransformSubscheme R hf).presheaf.map (homOfLE le_top).op b
  obtain ⟨u, hu⟩ := hsurj_π b_res
  obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (.powers a) u
  let πa := (strictTransformMorphism R hf).appTop a
  let x0 : Γ(strictTransformSubscheme R hf, ⊤) :=
    πa ^ m * b - (strictTransformMorphism R hf).appTop r
  have hx0_res :
      (strictTransformSubscheme R hf).presheaf.map (homOfLE le_top).op x0 =
        (0 : Γ(strictTransformSubscheme R hf, strictTransformMorphism R hf ⁻¹ᵁ Ua)) := by
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    have h1 : (strictTransformSubscheme R hf).presheaf.map (homOfLE le_top).op πa =
        (strictTransformMorphism R hf).app Ua (R.base.presheaf.map (homOfLE le_top).op a) :=
      (ConcreteCategory.congr_hom
        ((strictTransformMorphism R hf).naturality (homOfLE (le_top : Ua ≤ ⊤)).op) a).symm
    have h2 : (strictTransformSubscheme R hf).presheaf.map (homOfLE le_top).op
          ((strictTransformMorphism R hf).appTop r) =
        (strictTransformMorphism R hf).app Ua (R.base.presheaf.map (homOfLE le_top).op r) :=
      (ConcreteCategory.congr_hom
        ((strictTransformMorphism R hf).naturality (homOfLE (le_top : Ua ≤ ⊤)).op) r).symm
    rw [h1, h2]
    change (strictTransformMorphism R hf).app Ua
      (R.base.presheaf.map (homOfLE le_top).op a) ^ m * b_res = _
    rw [← hu, ← map_pow, ← map_mul]
    congr 1
    change (algebraMap Γ(R.base, ⊤) Γ(R.base, Ua)) a ^ m * u =
      algebraMap Γ(R.base, ⊤) Γ(R.base, Ua) r
    simpa [mul_comm] using hr
  have hx0_basic :
      (strictTransformSubscheme R hf).presheaf.map
          (homOfLE (le_top : (strictTransformSubscheme R hf).basicOpen πa ≤ ⊤)).op x0 = 0 := by
    have hcast : ∀ (V₁ V₂ : (strictTransformSubscheme R hf).Opens) (hV : V₁ = V₂)
        (z : Γ(strictTransformSubscheme R hf, ⊤)),
        (strictTransformSubscheme R hf).presheaf.map (homOfLE le_top : V₁ ⟶ ⊤).op z = 0 →
        (strictTransformSubscheme R hf).presheaf.map (homOfLE le_top : V₂ ⟶ ⊤).op z = 0 := by
      rintro V₁ _ rfl z hz; exact hz
    exact hcast _ _ hpre_eq x0 hx0_res
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (.powers πa)
    Γ(strictTransformSubscheme R hf,
      (strictTransformSubscheme R hf).basicOpen πa) x0).mp hx0_basic
  refine ⟨k + m, a ^ k * r, ?_⟩
  change (strictTransformMorphism R hf).appTop (a ^ k * r) = πa ^ (k + m) * b
  rw [map_mul, map_pow, pow_add, mul_assoc]
  exact (sub_eq_zero.mp (by simpa [x0, mul_sub] using hk)).symm

/-- Localization of a module at a maximal ideal is an isomorphism whenever every element of the
maximal ideal acts locally nilpotently. -/
theorem bijective_localizedModule_mkLinearMap_of_pow_smul_eq_zero {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (m : Ideal A) [m.IsMaximal]
    (hkill : ∀ a ∈ m, ∀ x : M, ∃ k : ℕ, a ^ k • x = 0) :
    Function.Bijective (LocalizedModule.mkLinearMap m.primeCompl M) := by
  have hunit_act : ∀ s ∈ m.primeCompl, Function.Bijective (fun x : M ↦ s • x) := by
    intro s hs
    have hsup : Ideal.span {s} ⊔ m = ⊤ := by
      by_contra hne
      exact hs ((Ideal.IsMaximal.eq_of_le inferInstance hne le_sup_right) ▸
        Ideal.mem_sup_left (Ideal.subset_span rfl))
    have h1 : (1 : A) ∈ Ideal.span {s} ⊔ m := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨_, hus, a, ha, hua⟩ := h1
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hus
    have hgeom :
        ∀ x : M, ∃ y : M, (1 - a) • y = x ∧ ∀ z : M, (1 - a) • z = 0 → z = 0 := by
      intro x
      obtain ⟨k, hk⟩ := hkill a ha x
      refine ⟨∑ j ∈ Finset.range k, a ^ j • x, ?_, fun z hz ↦ ?_⟩
      · rw [Finset.smul_sum]
        have htele : ∀ j : ℕ, (1 - a) • (a ^ j • x) = a ^ j • x - a ^ (j + 1) • x :=
          fun j ↦ by
            rw [sub_smul, one_smul, smul_smul, pow_succ']
        simp_rw [htele]
        rw [Finset.sum_range_sub' (fun j ↦ a ^ j • x) k, pow_zero, one_smul, hk, sub_zero]
      · obtain ⟨l, hl⟩ := hkill a ha z
        have hstep : ∀ j : ℕ, z = a ^ j • z := fun j ↦ by
          induction j with
          | zero => simp
          | succ j ih =>
              have haz : a • z = z := (sub_eq_zero.mp (by rwa [sub_smul, one_smul] at hz)).symm
              rw [pow_succ', mul_smul, ← ih, haz]
        rw [hstep l, hl]
    have hus_eq : u * s = 1 - a := eq_sub_of_add_eq hua
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · dsimp at hxy
      apply sub_eq_zero.mp
      obtain ⟨_, _, hinj⟩ := hgeom (x - y)
      apply hinj
      rw [← hus_eq, mul_smul, smul_sub, hxy, sub_self, smul_zero]
    · obtain ⟨y, hy, _⟩ := hgeom x
      exact ⟨u • y, by dsimp; rw [smul_smul, mul_comm, hus_eq, hy]⟩
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨⟨s, hs⟩, hseq⟩ := LocalizedModule.mk_eq.mp hxy
    exact (hunit_act s hs).1 (by simpa [Submonoid.smul_def] using hseq)
  · induction z using LocalizedModule.induction_on with
    | h x s =>
        obtain ⟨y, hy⟩ := (hunit_act s.1 s.2).2 x
        refine ⟨y, ?_⟩
        change LocalizedModule.mk y 1 = LocalizedModule.mk x s
        rw [LocalizedModule.mk_eq]
        exact ⟨1, by simpa [Submonoid.smul_def] using hy⟩

/-- The canonical ring homomorphism from `Localization.AtPrime m` to the localized global sections
`Bo` of the strict transform subscheme. -/
noncomputable def strictTransformLocMap :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    Localization.AtPrime m →+* Bo :=
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  let Bo := Localization S
  IsLocalization.lift (M := m.primeCompl)
    (g := (algebraMap B Bo).comp (strictTransformMorphism R hf).appTop.hom) (by
      rintro ⟨s, hs⟩
      exact IsLocalization.map_units (M := S) Bo
        ⟨(strictTransformMorphism R hf).appTop s, s, hs, rfl⟩)

/-- Evaluating `strictTransformLocMap` on an element coming from `Γ(R.base, ⊤)`. -/
theorem strictTransformLocMap_algebraMap (r : Γ(R.base, ⊤)) :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let B := Γ(strictTransformSubscheme R hf, ⊤)
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    strictTransformLocMap R hf (algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) r) =
      algebraMap B Bo ((strictTransformMorphism R hf).appTop r) :=
  IsLocalization.lift_eq _ r

/-- Clearing denominators for `strictTransformLocMap` applied to a fraction `r / s`. -/
theorem strictTransformLocMap_mk_mul
    (r s : Γ(R.base, ⊤)) (hs : s ∉ (R.base.isoSpec.hom R.singularity).asIdeal) :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let B := Γ(strictTransformSubscheme R hf, ⊤)
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    strictTransformLocMap R hf (Localization.mk r ⟨s, hs⟩) *
      algebraMap B Bo ((strictTransformMorphism R hf).appTop s) =
      algebraMap B Bo ((strictTransformMorphism R hf).appTop r) := by
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
  let s' : m.primeCompl := ⟨s, hs⟩
  have hmk : Localization.mk r s' *
      algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) s =
      algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) r := by
    rw [Localization.mk_eq_mk', mul_comm]
    exact IsLocalization.mk'_spec' (Localization.AtPrime m) r s'
  have h1 := congrArg (strictTransformLocMap R hf) hmk
  rw [map_mul] at h1
  have hl : ∀ x : Γ(R.base, ⊤),
      strictTransformLocMap R hf (algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) x) =
        algebraMap B Bo ((strictTransformMorphism R hf).appTop x) :=
    fun x ↦ IsLocalization.lift_eq _ x
  rw [hl s, hl r] at h1
  exact h1

/-- The `ℂ`-linear map from `Localization.AtPrime m` to the localized global sections `Bo`
of the strict transform subscheme. -/
noncomputable def strictTransformLocLinearMap :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    Localization.AtPrime m →ₗ[ℂ] Bo :=
  let _ : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  let _ : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
    (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  let Bo := Localization S
  { toFun := strictTransformLocMap R hf
    map_add' := (strictTransformLocMap R hf).map_add
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      induction x using Localization.induction_on with
      | H a =>
          rcases a with ⟨r, ⟨s, hs⟩⟩
          have hπC := appTop_baseRingToGlobalSections (strictTransformMorphism R hf) c
          have h1 := strictTransformLocMap_mk_mul R hf r s hs
          have hu : IsUnit
              (algebraMap B Bo ((strictTransformMorphism R hf).appTop s)) :=
            IsLocalization.map_units (M := S) Bo
              ⟨(strictTransformMorphism R hf).appTop s, s, hs, rfl⟩
          apply hu.mul_left_cancel
          calc
            _ = strictTransformLocMap R hf (c • Localization.mk r ⟨s, hs⟩) *
                  algebraMap B Bo ((strictTransformMorphism R hf).appTop s) :=
                mul_comm _ _
            _ = strictTransformLocMap R hf
                  (Localization.mk (baseRingToGlobalSections ℂ R.base c * r) ⟨s, hs⟩) *
                  algebraMap B Bo ((strictTransformMorphism R hf).appTop s) := by
                congr 1
                rw [Algebra.smul_def,
                  IsScalarTower.algebraMap_apply ℂ Γ(R.base, ⊤) (Localization.AtPrime m),
                  Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
                rfl
            _ = algebraMap B Bo
                  ((strictTransformMorphism R hf).appTop
                    (baseRingToGlobalSections ℂ R.base c * r)) :=
                strictTransformLocMap_mk_mul R hf (baseRingToGlobalSections ℂ R.base c * r) s hs
            _ = _ := by
                rw [map_mul, map_mul, hπC, ← h1, Algebra.smul_def,
                  IsScalarTower.algebraMap_apply ℂ B Bo]
                change algebraMap B Bo (baseRingToGlobalSections ℂ _ c) * _ =
                  _ * (algebraMap B Bo (baseRingToGlobalSections ℂ _ c) * _)
                ring }

theorem strictTransformLocLinearMap_apply :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    ∀ x : Localization.AtPrime m,
      strictTransformLocLinearMap R hf x = strictTransformLocMap R hf x := by
  intro _ _ m hm x
  rfl

/-- The `ℂ`-linear equivalence between the global cokernel
`\Gamma(\widetilde{C}, \mathcal{O}_{\widetilde{C}}) / \pi_C^\#(\Gamma(X, \mathcal{O}_X))`
and the localized cokernel `B_o / C_o` at `R.singularity`. -/
def strictTransformCokerEquivLoc :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let B := Γ(strictTransformSubscheme R hf, ⊤)
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    let : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
    have : IsScalarTower ℂ Γ(R.base, ⊤) B := IsScalarTower.of_algebraMap_smul fun c b ↦ by
      change (strictTransformMorphism R hf).appTop (baseRingToGlobalSections ℂ R.base c) * b =
        baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * b
      rw [appTop_baseRingToGlobalSections]
    (B ⧸ (LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)).restrictScalars ℂ) ≃ₗ[ℂ]
      (Bo ⧸ LinearMap.range (strictTransformLocLinearMap R hf)) := by
  let _ : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  let _ : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
    (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
  let m : Ideal Γ(R.base, ⊤) := (R.base.isoSpec.hom R.singularity).asIdeal
  have hm_prime : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  have hm_max : m.IsMaximal := by
    let p : PrimeSpectrum Γ(R.base, ⊤) := R.base.isoSpec.hom R.singularity
    change p.asIdeal.IsMaximal
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have himg : ({p} : Set (PrimeSpectrum Γ(R.base, ⊤))) =
        R.base.isoSpec.hom.homeomorph '' {R.singularity} := by
      simp only [Set.image_singleton, Scheme.Hom.homeomorph_apply]; rfl
    rw [himg]; exact R.base.isoSpec.hom.homeomorph.isClosedMap _ R.singularity_isClosed
  let B := Γ(strictTransformSubscheme R hf, ⊤)
  let S := m.primeCompl.map (strictTransformMorphism R hf).appTop.hom
  let Bo := Localization S
  let _ : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
  have hπC : ∀ c : ℂ,
      (strictTransformMorphism R hf).appTop (baseRingToGlobalSections ℂ R.base c) =
        baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c :=
    appTop_baseRingToGlobalSections (strictTransformMorphism R hf)
  have : IsScalarTower ℂ Γ(R.base, ⊤) B := IsScalarTower.of_algebraMap_smul fun c b ↦ by
    change (strictTransformMorphism R hf).appTop (baseRingToGlobalSections ℂ R.base c) * b =
      baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * b
    rw [hπC]
  let RngB : Submodule Γ(R.base, ⊤) B := LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)
  have hkill : ∀ a ∈ m, ∀ q : B ⧸ RngB, ∃ k : ℕ, a ^ k • q = 0 := by
    intro a ha q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective RngB q
    obtain ⟨k, r, hr⟩ := exists_pow_smul_mem_range_strictTransformMorphism_appTop R hf ha b
    refine ⟨k, ?_⟩
    change Submodule.Quotient.mk (a ^ k • b) = (0 : B ⧸ RngB)
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨r, ?_⟩
    change (strictTransformMorphism R hf).appTop r =
      (strictTransformMorphism R hf).appTop (a ^ k) * b
    rw [map_pow]
    exact hr
  let ψC : Localization.AtPrime m →ₗ[ℂ] Bo := strictTransformLocLinearMap R hf
  let toBo : B →ₗ[ℂ] Bo := (IsScalarTower.toAlgHom ℂ B Bo).toLinearMap
  let target : Submodule ℂ Bo := LinearMap.range ψC
  have hmap_sub : ∀ b ∈ RngB.restrictScalars ℂ, toBo b ∈ target := by
    rintro _ ⟨r, rfl⟩
    refine ⟨algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) r, ?_⟩
    change strictTransformLocMap R hf (algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) r) =
      algebraMap B Bo ((strictTransformMorphism R hf).appTop r)
    exact IsLocalization.lift_eq _ r
  let fQ : (B ⧸ RngB.restrictScalars ℂ) →ₗ[ℂ] (Bo ⧸ target) :=
    Submodule.liftQ (RngB.restrictScalars ℂ) (target.mkQ ∘ₗ toBo) (by
      intro b hb
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hmap_sub b hb)
  have hbij : Function.Bijective fQ := by
    have hbij_loc := bijective_localizedModule_mkLinearMap_of_pow_smul_eq_zero m hkill
    constructor
    · intro q1 q2 hq
      obtain ⟨b1, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
      obtain ⟨b2, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
      change Submodule.Quotient.mk (algebraMap B Bo b1) =
        Submodule.Quotient.mk (algebraMap B Bo b2) at hq
      rw [Submodule.Quotient.eq, ← map_sub] at hq
      rcases hq with ⟨x, hx⟩
      induction x using Localization.induction_on with
      | H p =>
          rcases p with ⟨r, ⟨s, hs⟩⟩
          have hmul : algebraMap B Bo ((strictTransformMorphism R hf).appTop s * (b1 - b2)) =
              algebraMap B Bo ((strictTransformMorphism R hf).appTop r) := by
            rw [map_mul, ← hx, mul_comm]
            exact strictTransformLocMap_mk_mul R hf r s hs
          obtain ⟨⟨_, t, ht, rfl⟩, hteq⟩ := (IsLocalization.eq_iff_exists S Bo).mp hmul
          have hmem : (t * s) • Submodule.Quotient.mk (p := RngB) (b1 - b2) = 0 := by
            change Submodule.Quotient.mk
              ((strictTransformMorphism R hf).appTop (t * s) * (b1 - b2)) = (0 : B ⧸ RngB)
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨t * r, ?_⟩
            change (strictTransformMorphism R hf).appTop (t * r) = _
            rw [map_mul, map_mul, mul_assoc]
            exact hteq.symm
          have hts : t * s ∈ m.primeCompl := m.primeCompl.mul_mem ht hs
          have h0 : LocalizedModule.mkLinearMap m.primeCompl (B ⧸ RngB)
              (Submodule.Quotient.mk (p := RngB) (b1 - b2)) = 0 := by
            rw [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk 1,
              LocalizedModule.mk_eq]
            exact ⟨⟨t * s, hts⟩, by simpa [Submonoid.smul_def] using hmem⟩
          have hb12 : Submodule.Quotient.mk (p := RngB) (b1 - b2) = 0 :=
            hbij_loc.1 (h0.trans (map_zero _).symm)
          exact (Submodule.Quotient.eq _).mpr ((Submodule.Quotient.mk_eq_zero RngB).mp hb12)
    · intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨⟨b, ⟨_, s, hs, rfl⟩⟩, hy⟩ := IsLocalization.surj S y
      obtain ⟨q0, hq0⟩ := hbij_loc.2
        (LocalizedModule.mk (Submodule.Quotient.mk (p := RngB) b) ⟨s, hs⟩)
      obtain ⟨b0, rfl⟩ := Submodule.Quotient.mk_surjective RngB q0
      obtain ⟨⟨t, ht⟩, hteq⟩ := LocalizedModule.mk_eq.mp hq0
      have hsub : Submodule.Quotient.mk (p := RngB)
          ((strictTransformMorphism R hf).appTop (t * s) * b0 -
            (strictTransformMorphism R hf).appTop t * b) = 0 := by
        have h1 : (t * s) • Submodule.Quotient.mk (p := RngB) b0 =
            t • Submodule.Quotient.mk (p := RngB) b := by
          simpa [Submonoid.smul_def, mul_smul] using hteq
        change Submodule.Quotient.mk ((t * s) • b0 - t • b) = 0
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact h1
      obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero RngB).mp hsub
      refine ⟨Submodule.Quotient.mk b0, ?_⟩
      change Submodule.Quotient.mk (algebraMap B Bo b0) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      refine ⟨Localization.mk r ⟨t * s, m.primeCompl.mul_mem ht hs⟩, ?_⟩
      have hu : IsUnit (algebraMap B Bo ((strictTransformMorphism R hf).appTop (t * s))) :=
        IsLocalization.map_units (M := S) Bo
          ⟨(strictTransformMorphism R hf).appTop (t * s), t * s,
            m.primeCompl.mul_mem ht hs, rfl⟩
      apply hu.mul_right_cancel
      have hl : ψC (Localization.mk r ⟨t * s, m.primeCompl.mul_mem ht hs⟩) *
          algebraMap B Bo ((strictTransformMorphism R hf).appTop (t * s)) =
          algebraMap B Bo ((strictTransformMorphism R hf).appTop r) :=
        strictTransformLocMap_mk_mul R hf r (t * s) (m.primeCompl.mul_mem ht hs)
      rw [hl]
      change algebraMap B Bo ((strictTransformMorphism R hf).appTop r) =
        (algebraMap B Bo b0 - y) *
          algebraMap B Bo ((strictTransformMorphism R hf).appTop (t * s))
      have hr' : (strictTransformMorphism R hf).appTop r =
          (strictTransformMorphism R hf).appTop (t * s) * b0 -
            (strictTransformMorphism R hf).appTop t * b := hr
      rw [hr', map_sub, map_mul, map_mul, sub_mul, map_mul, map_mul]
      have hy' : y * algebraMap B Bo ((strictTransformMorphism R hf).appTop s) =
          algebraMap B Bo b := hy
      calc
        _ = algebraMap B Bo b0 * (algebraMap B Bo ((strictTransformMorphism R hf).appTop t) *
              algebraMap B Bo ((strictTransformMorphism R hf).appTop s)) -
            algebraMap B Bo ((strictTransformMorphism R hf).appTop t) *
              (y * algebraMap B Bo ((strictTransformMorphism R hf).appTop s)) := by
            rw [hy']; ring
        _ = _ := by ring
  exact LinearEquiv.ofBijective fQ hbij

end KernelAndLocalization

end

end PaperLib.AlgebraicGeometry
