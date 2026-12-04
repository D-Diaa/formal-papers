/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.RingTheory.RegularLocalRing.Flat

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Base Change, Divisor Enlargement, and Picard Descent for Kollár Injectivity

This module establishes the foundational descent and base-change ingredients for the Lefschetz
principle for Kollár's injectivity theorem (`KollarLefschetz`):

## Main declarations

* `AlgebraicGeometry.Kollar.injective_cohomologyMap_effectiveCartierTensorComplex_of_mul`:
  replacing an effective Cartier divisor `I` by a larger effective Cartier divisor `I * J`.
* `AlgebraicGeometry.Kollar.baseChangeRelativeDifferentialsIso` and
  `AlgebraicGeometry.Kollar.baseChangeCanonicalSheafIso`: Cartesian base-change isomorphisms
  `g^* Ω_{X/R} ≅ Ω_{Y/S}` and `g^* ω_{X/R} ≅ ω_{Y/S}`.
* `AlgebraicGeometry.Kollar.kollar_injectivity_of_fieldEmbedding`: invariance of Kollár
  injectivity (in both directions) under arbitrary field extensions `K₁ →+* K₂`.
* `AlgebraicGeometry.Kollar.exists_ringHom_complex_of_countable`: embedding any countable
  characteristic-zero field into `ℂ`.
* `AlgebraicGeometry.Kollar.exists_effectiveCartier_pair_of_isProjectiveOver` and
  `AlgebraicGeometry.Kollar.lineBundleClass_eq_one_of_pullback_isPullback`: representing line
  bundles as ratios of effective Cartier divisors and injectivity of `Pic(X) → Pic(Y)` under
  field extensions.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor cohomologyMap
  cohomologyZeroEquiv)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Divisor Enlargement `I → I * J` and Isomorphism Invariance -/

section DivisorEnlargement

variable {X : Scheme.{u}}

/-- The ideal sheaf inclusion `I.sheaf ⟶ 𝟙_ X.Modules` typed explicitly in `X.Modules`. -/
private def idealUnitHom (I : X.IdealSheafData) : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι

/-- The inclusion morphism `(I.effectiveCartierTensorComplex F).f` expressed directly via
`F ◁ idealUnitHom I ≫ (ρ_ F).hom`. -/
private lemma effectiveCartierTensorComplex_f_eq (I : X.IdealSheafData) (F : X.Modules) :
    (I.effectiveCartierTensorComplex F).f =
      eqToHom (I.effectiveCartierTensorComplex_X₁ F) ≫
        (F ◁ idealUnitHom I) ≫ (ρ_ F).hom ≫
        eqToHom (I.effectiveCartierTensorComplex_X₂ F).symm := by
  have haux : ∀ (T S : ShortComplex X.Modules) (h : T = S),
      T.f = eqToHom (congrArg ShortComplex.X₁ h) ≫ S.f ≫
        eqToHom (congrArg ShortComplex.X₂ h).symm := by
    rintro T _ rfl
    simp
  have h := haux (I.effectiveCartierTensorComplex F) _ (I.effectiveCartierTensorComplex_def F)
  exact h.trans (by simp [idealUnitHom, Category.assoc]; rfl)

/-- Naturality of the effective Cartier inclusion `(I.effectiveCartierTensorComplex F).f` in the
module `F : X.Modules`. -/
lemma effectiveCartierTensorComplex_f_naturality (I : X.IdealSheafData)
    {F G : X.Modules} (φ : F ⟶ G) :
    eqToHom (I.effectiveCartierTensorComplex_X₁ F) ≫ (φ ▷ I.sheaf) ≫
        eqToHom (I.effectiveCartierTensorComplex_X₁ G).symm ≫
        (I.effectiveCartierTensorComplex G).f =
      (I.effectiveCartierTensorComplex F).f ≫
        eqToHom (I.effectiveCartierTensorComplex_X₂ F) ≫ φ ≫
        eqToHom (I.effectiveCartierTensorComplex_X₂ G).symm := by
  rw [effectiveCartierTensorComplex_f_eq, effectiveCartierTensorComplex_f_eq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hmid : (φ ▷ I.sheaf) ≫ (G ◁ idealUnitHom I) ≫ (ρ_ G).hom =
      (F ◁ idealUnitHom I) ≫ (ρ_ F).hom ≫ φ := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, rightUnitor_naturality]
  rw [← Category.assoc _ _ (eqToHom _), ← Category.assoc _ _ (eqToHom _), hmid, Category.assoc,
    Category.assoc]

/-- Canonical isomorphism `J.sheaf ⊗ I.sheaf ≅ (J * I).sheaf` in the monoidal category
`X.Modules` when `I` is an effective Cartier divisor. -/
private def idealTensorMulIso (J I : X.IdealSheafData) (hI : I.IsEffectiveCartier) :
    J.sheaf ⊗ I.sheaf ≅ (J * I).sheaf :=
  J.sheaf.tensorUnderlyingIso I.sheaf ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf J.sheaf I.sheaf).symm ≪≫
    J.tensorProductSheafIso hI

/-- On `J.sheaf ⊗ I.sheaf`, multiplying sections into `(J * I).sheaf ⟶ 𝒪_X` agrees with applying
`I.sheafι` on the right and then `J.sheafι`. -/
private lemma idealTensorMulIso_hom_comp_sheafι (J I : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) :
    (idealTensorMulIso J I hI).hom ≫ idealUnitHom (J * I) =
      (J.sheaf ◁ idealUnitHom I) ≫ (ρ_ J.sheaf).hom ≫ idealUnitHom J := by
  have hmul : (idealTensorMulIso J I hI).hom ≫ idealUnitHom (J * I) =
      (idealUnitHom J ⊗ₘ idealUnitHom I) ≫ (λ_ (𝟙_ X.Modules)).hom := by
    refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
    let R := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
    have hμ : Functor.LaxMonoidal.μ (SheafOfModules.forget R) J.sheaf I.sheaf ≫
        (SheafOfModules.forget R).map (idealTensorMulIso J I hI).hom =
        Scheme.IdealSheafData.tensorPresheafHom J I := by
      refine (TauCeti.SheafOfModules.forget_μ_comp_map (R := X.sheaf) _).trans ?_
      rw [show (J.sheaf.tensorUnderlyingIso I.sheaf).inv ≫ (idealTensorMulIso J I hI).hom =
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf J.sheaf I.sheaf).inv ≫
            (J.tensorProductSheafIso hI).hom from Iso.inv_hom_id_assoc _ _]
      have hheq : (TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).homEquiv
          (J.sheaf.val ⊗ I.sheaf.val) (J * I).sheaf =
          (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _ :=
        Equiv.symm_bijective.1 <| Equiv.ext fun f ↦
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).homEquiv_counit
            _ _ f).trans <|
          (congrArg (_ ≫ ·)
            ((TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app X.sheaf _).trans
              (TauCeti.SheafOfModules.sheafificationIso_hom R _))).trans
            ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_counit _ _ f).symm
      rw [hheq]
      refine PresheafOfModules.hom_ext fun U ↦ ?_
      ext z; induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
      | tmul t s =>
        exact (J.tensorProductSheafIso_hom_tmul hI U.unop t s).trans
          (Scheme.IdealSheafData.tensorPresheafHom_app_tmul J I U.unop t s).symm
    erw [Functor.map_comp, reassoc_of% hμ, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
    have h := Functor.LaxMonoidal.left_unitality (F := SheafOfModules.forget R) (𝟙_ _)
    rw [TauCeti.SheafOfModules.forget_ε X.sheaf] at h
    erw [id_whiskerRight, Category.id_comp] at h
    erw [← h]
    refine PresheafOfModules.hom_ext fun U ↦ ?_
    ext z; induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | tmul t s =>
      exact (congrArg ((J * I).sheafι.app U.unop)
        (Scheme.IdealSheafData.tensorPresheafHom_app_tmul J I U.unop t s)).trans
        (Scheme.IdealSheafData.sheafι_app_sectionsMul J I U.unop t s)
  rw [hmul, tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]

/-- Invariance of cohomology injectivity of `(I.effectiveCartierTensorComplex F).f` under an
isomorphism `F ≅ G` of `𝒪_X`-modules. -/
theorem injective_cohomologyMap_effectiveCartierTensorComplex_of_iso (I : X.IdealSheafData)
    {F G : X.Modules} (e : F ≅ G) (q : ℕ)
    (hG : Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex G).f)) :
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex F).f) := by
  let e₁ : (I.effectiveCartierTensorComplex F).X₁ ≅ (I.effectiveCartierTensorComplex G).X₁ :=
    eqToIso (I.effectiveCartierTensorComplex_X₁ F) ≪≫ whiskerRightIso e I.sheaf ≪≫
      eqToIso (I.effectiveCartierTensorComplex_X₁ G).symm
  let e₂ : (I.effectiveCartierTensorComplex F).X₂ ≅ (I.effectiveCartierTensorComplex G).X₂ :=
    eqToIso (I.effectiveCartierTensorComplex_X₂ F) ≪≫ e ≪≫
      eqToIso (I.effectiveCartierTensorComplex_X₂ G).symm
  have hsq : (I.effectiveCartierTensorComplex F).f ≫ e₂.hom =
      e₁.hom ≫ (I.effectiveCartierTensorComplex G).f := by
    simpa [e₁, e₂, Category.assoc] using (effectiveCartierTensorComplex_f_naturality I e.hom).symm
  have hL : Function.Injective
      ((cohomologyFunctor X q).map (e₁.hom ≫ (I.effectiveCartierTensorComplex G).f)) := by
    rw [Functor.map_comp]
    have happly1 (x) : ((cohomologyFunctor X q).map e₁.hom ≫
        (cohomologyFunctor X q).map (I.effectiveCartierTensorComplex G).f) x =
        (cohomologyFunctor X q).map (I.effectiveCartierTensorComplex G).f
          ((cohomologyFunctor X q).map e₁.hom x) := rfl
    intro a b hab
    exact (ConcreteCategory.bijective_of_isIso ((cohomologyFunctor X q).map e₁.hom)).1
      (hG (by rw [← happly1, ← happly1]; exact hab))
  rw [← hsq, Functor.map_comp] at hL
  have happly2 (x) : ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex F).f ≫
      (cohomologyFunctor X q).map e₂.hom) x =
      (cohomologyFunctor X q).map e₂.hom
        ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex F).f x) := rfl
  intro a b hab
  exact hL (by rw [happly2, happly2, hab])

/-- Invariance of cohomology injectivity of `(I.effectiveCartierTensorComplex F).f` under an
equality `I = I'` of ideal sheaves. -/
theorem injective_cohomologyMap_effectiveCartierTensorComplex_congr {I I' : X.IdealSheafData}
    (h : I = I') (F : X.Modules) (q : ℕ)
    (hI' : Function.Injective ((cohomologyFunctor X q).map
      (I'.effectiveCartierTensorComplex F).f)) :
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex F).f) := by
  subst h
  exact hI'

/-- **Divisor enlargement for Kollár injectivity**: if the inclusion map induced by the product
effective Cartier divisor `I * J` is injective on `H^q(X, M ⊗ L) → H^q(X, M ⊗ L(D + E))`, then
the inclusion map induced by `I` is injective on `H^q(X, M ⊗ L) → H^q(X, M ⊗ L(D))`. -/
theorem injective_cohomologyMap_effectiveCartierTensorComplex_of_mul
    (M : X.Modules) (L : InvertibleSheaf X)
    (I J : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (q : ℕ)
    (hIJ : Function.Injective ((cohomologyFunctor X q).map
      ((I * J).effectiveCartierTensorComplex
        (M ⊗ (L.tensorProduct
          (TauCeti.isEffectiveCartier_mul hI hJ).toInvertibleSheaf.dual).obj)).f)) :
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex
        (M ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  let hJI := TauCeti.isEffectiveCartier_mul hJ hI
  let hIJ_ec := TauCeti.isEffectiveCartier_mul hI hJ
  let F₁ : X.Modules := M ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  let F₂ : X.Modules := M ⊗ (L.tensorProduct hJI.toInvertibleSheaf.dual).obj
  let F₂' : X.Modules := M ⊗ (L.tensorProduct hIJ_ec.toInvertibleSheaf.dual).obj
  have hmk_eq : LineBundleClass.mk (L.tensorProduct hJI.toInvertibleSheaf.dual) =
      LineBundleClass.mk (L.tensorProduct hIJ_ec.toInvertibleSheaf.dual) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_toInvertibleSheaf_congr hJI hIJ_ec (mul_comm J I)]
  obtain ⟨eF2⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_eq
  have hJI_inj : Function.Injective ((cohomologyFunctor X q).map
      ((J * I).effectiveCartierTensorComplex F₂).f) :=
    injective_cohomologyMap_effectiveCartierTensorComplex_of_iso (J * I)
      (whiskerLeftIso M eF2) q
      (injective_cohomologyMap_effectiveCartierTensorComplex_congr (mul_comm J I) F₂' q hIJ)
  have hmk1 : LineBundleClass.mk ((L.tensorProduct hJI.toInvertibleSheaf.dual).tensorProduct
      hJ.toInvertibleSheaf) = LineBundleClass.mk (L.tensorProduct hI.toInvertibleSheaf.dual) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_toInvertibleSheaf_mul hJ hI]; group
  obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk1
  have heqL : ((L.tensorProduct hJI.toInvertibleSheaf.dual).tensorProduct
      hJ.toInvertibleSheaf).obj =
      TauCeti.SheafOfModules.tensorProduct X.sheaf
        (L.tensorProduct hJI.toInvertibleSheaf.dual).obj J.sheaf := by
    rw [InvertibleSheaf.tensorProduct_obj, hJ.toInvertibleSheaf_obj]
  let e : F₂ ⊗ J.sheaf ≅ F₁ :=
    α_ M (L.tensorProduct hJI.toInvertibleSheaf.dual).obj J.sheaf ≪≫ whiskerLeftIso M
      ((L.tensorProduct hJI.toInvertibleSheaf.dual).obj.tensorUnderlyingIso J.sheaf ≪≫
        (TauCeti.SheafOfModules.tensorProductIso X.sheaf _ _).symm ≪≫ eqToIso heqL.symm ≪≫ eL)
  let μIso : (I.effectiveCartierTensorComplex (F₂ ⊗ J.sheaf)).X₁ ≅
      ((J * I).effectiveCartierTensorComplex F₂).X₁ :=
    eqToIso (I.effectiveCartierTensorComplex_X₁ (F₂ ⊗ J.sheaf)) ≪≫ α_ F₂ J.sheaf I.sheaf ≪≫
      whiskerLeftIso F₂ (idealTensorMulIso J I hI) ≪≫
      eqToIso ((J * I).effectiveCartierTensorComplex_X₁ F₂).symm
  let tail : F₂ ⊗ J.sheaf ⟶ ((J * I).effectiveCartierTensorComplex F₂).X₂ :=
    eqToHom (J.effectiveCartierTensorComplex_X₁ F₂).symm ≫ (J.effectiveCartierTensorComplex F₂).f ≫
      eqToHom (J.effectiveCartierTensorComplex_X₂ F₂) ≫
      eqToHom ((J * I).effectiveCartierTensorComplex_X₂ F₂).symm
  have hfac : μIso.hom ≫ ((J * I).effectiveCartierTensorComplex F₂).f =
      (I.effectiveCartierTensorComplex (F₂ ⊗ J.sheaf)).f ≫
        eqToHom (I.effectiveCartierTensorComplex_X₂ (F₂ ⊗ J.sheaf)) ≫ tail := by
    dsimp only [tail]
    rw [effectiveCartierTensorComplex_f_eq, effectiveCartierTensorComplex_f_eq,
      effectiveCartierTensorComplex_f_eq]
    simp only [μIso, Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (eqToHom _ ≫ ·) ?_
    have hcore : (α_ F₂ J.sheaf I.sheaf).hom ≫ (F₂ ◁ (idealTensorMulIso J I hI).hom) ≫
        (F₂ ◁ idealUnitHom (J * I)) ≫ (ρ_ F₂).hom =
        ((F₂ ⊗ J.sheaf) ◁ idealUnitHom I) ≫ (ρ_ (F₂ ⊗ J.sheaf)).hom ≫
        (F₂ ◁ idealUnitHom J) ≫ (ρ_ F₂).hom := by
      rw [← Category.assoc (F₂ ◁ (idealTensorMulIso J I hI).hom), ← whiskerLeft_comp,
        idealTensorMulIso_hom_comp_sheafι J I hI, whiskerLeft_comp, whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← associator_naturality_right_assoc]; congr 1
      rw [← Category.assoc, ← rightUnitor_tensor_hom]
    simpa only [Category.assoc] using congrArg (· ≫ eqToHom _) hcore
  let e1 := eqToIso (I.effectiveCartierTensorComplex_X₁ F₁) ≪≫ whiskerRightIso e.symm I.sheaf ≪≫
    eqToIso (I.effectiveCartierTensorComplex_X₁ (F₂ ⊗ J.sheaf)).symm
  let gMap := eqToHom (I.effectiveCartierTensorComplex_X₂ F₁) ≫ e.inv ≫ tail
  have hcomp : (I.effectiveCartierTensorComplex F₁).f ≫ gMap =
      (e1.hom ≫ μIso.hom) ≫ ((J * I).effectiveCartierTensorComplex F₂).f := by
    rw [Category.assoc, hfac]
    simp only [e1, gMap, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, eqToIso.hom,
      Category.assoc]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using
      (congrArg (· ≫ (eqToHom (I.effectiveCartierTensorComplex_X₂ (F₂ ⊗ J.sheaf)) ≫ tail))
        (effectiveCartierTensorComplex_f_naturality I e.inv)).symm
  have hRHS : Function.Injective ((cohomologyFunctor X q).map
      ((e1.hom ≫ μIso.hom) ≫ ((J * I).effectiveCartierTensorComplex F₂).f)) := by
    rw [Functor.map_comp]
    exact hJI_inj.comp (ConcreteCategory.bijective_of_isIso
      ((cohomologyFunctor X q).map (e1.hom ≫ μIso.hom))).1
  rw [← hcomp, Functor.map_comp] at hRHS
  exact Function.Injective.of_comp (f := (cohomologyFunctor X q).map gMap) hRHS

end DivisorEnlargement

/-! ### Section 2: Flat Base Change of Differentials, Canonical Sheaf, and Kollár Injectivity -/

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of S))]
  {g : Y ⟶ X}

/-- The pullback of the base-ring map `R ⟶ Γ(X, U)` along `g` equals the base-ring map
`S ⟶ Γ(Y, g ⁻¹ᵁ U)` composed with `algebraMap R S`, for any base-change square. -/
lemma baseRingToStructurePresheaf_comp_app
    (hcomm : g ≫ X ↘ Spec (.of R) =
      Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (U : X.Opens) (r : R) :
    g.app U ((X.baseRingToStructurePresheaf R).app (op U) r) =
      (Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U)) (algebraMap R S r) := by
  let _ : Scheme.Over Y (Spec (.of R)) :=
    ⟨(Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))⟩
  have _ : g.IsOver (Spec (.of R)) := ⟨hcomm⟩
  exact (Scheme.Modules.app_baseRingToStructurePresheaf R g U r).trans
    (Y.baseRingToStructurePresheaf_app_algebraMap (R := R) (S := S) rfl (g ⁻¹ᵁ U) r).symm

/-- The `R`-derivation `𝒪_X ⟶ g_* Ω_{Y/S}` obtained by composing `g^♯` with the universal
`S`-derivation on `Y`. -/
private def baseChangePushforwardDerivation
    (hcomm : g ≫ X ↘ Spec (.of R) =
      Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) :
    ((Scheme.Modules.pushforward g).obj (Y.relativeDifferentials S)).Derivation R where
  d {U} := (Y.universalDerivation S).d.comp (g.app U.unop).hom.toAddMonoidHom
  d_mul {U} a b := by
    change (Y.universalDerivation S).d (g.app U.unop (a * b)) = _
    rw [map_mul, (Y.universalDerivation S).d_mul]
    rfl
  d_map {U V} i a := by
    change (Y.universalDerivation S).d (g.app V.unop (X.presheaf.map i a)) = _
    have hnat : g.app V.unop (X.presheaf.map i a) =
        Y.presheaf.map ((Opens.map g.base).op.map i) (g.app U.unop a) :=
      ConcreteCategory.congr_hom (g.c.naturality i) a
    rw [hnat, (Y.universalDerivation S).d_map]
    rfl
  d_app {U} r := by
    change (Y.universalDerivation S).d
      (g.app U.unop ((X.baseRingToStructurePresheaf R).app U r)) = 0
    rw [baseRingToStructurePresheaf_comp_app hcomm U.unop r]
    exact (Y.universalDerivation S).d_app (algebraMap R S r)

/-- Canonical base-change comparison morphism `g^* Ω_{X/R} ⟶ Ω_{Y/S}` for any commuting square
over `Spec S ⟶ Spec R`. -/
def baseChangeRelativeDifferentialsHom
    (hcomm : g ≫ X ↘ Spec (.of R) =
      Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) :
    (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ⟶ Y.relativeDifferentials S :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    ((X.relativeDifferentialsHomEquiv R _).symm (baseChangePushforwardDerivation hcomm))

/-- On pullback sections of `d a`, `baseChangeRelativeDifferentialsHom` sends `g^*(d a)` to
`d(g^♯ a)`. -/
@[simp]
lemma baseChangeRelativeDifferentialsHom_app_pullbackSections
    (hcomm : g ≫ X ↘ Spec (.of R) =
      Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (U : X.Opens) (a : Γ(X, U)) :
    (baseChangeRelativeDifferentialsHom hcomm).app (g ⁻¹ᵁ U)
      (g.pullbackSections (X.relativeDifferentials R) U ((X.universalDerivation R).d a)) =
      (Y.universalDerivation S).d (g.app U a) := by
  have hunit : (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      (X.relativeDifferentials R) ≫
      (Scheme.Modules.pushforward g).map (baseChangeRelativeDifferentialsHom hcomm) =
      (X.relativeDifferentialsHomEquiv R _).symm (baseChangePushforwardDerivation hcomm) := by
    rw [baseChangeRelativeDifferentialsHom]
    exact ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h0 : (baseChangeRelativeDifferentialsHom hcomm).app (g ⁻¹ᵁ U)
      (g.pullbackSections (X.relativeDifferentials R) U ((X.universalDerivation R).d a)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (X.relativeDifferentials R) ≫
        (Scheme.Modules.pushforward g).map (baseChangeRelativeDifferentialsHom hcomm)).app U)
      ((X.universalDerivation R).d a) := by
    exact congrArg ((baseChangeRelativeDifferentialsHom hcomm).app (g ⁻¹ᵁ U))
      (g.pullbackSections_apply (X.relativeDifferentials R) U ((X.universalDerivation R).d a))
  have h1 := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U ((X.universalDerivation R).d a)) hunit
  have h2 := congrArg (fun D ↦ D.d (X := op U) a)
    (X.relativeDifferentialsHomEquiv_symm_fac R (baseChangePushforwardDerivation hcomm))
  exact h0.trans (h1.trans h2)

/-- **Cartesian base change for sheaves of relative differentials**: for any pullback square
`IsPullback g (Y ↘ Spec S) (X ↘ Spec R) (Spec.map (algebraMap R S))`, the comparison morphism
`g^* Ω_{X/R} ⟶ Ω_{Y/S}` is an isomorphism. -/
theorem isIso_baseChangeRelativeDifferentialsHom
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    IsIso (baseChangeRelativeDifferentialsHom H.w) := by
  have haff : IsAffineHom g :=
    MorphismProperty.of_isPullback H.flip inferInstance
  have hcov : ⨆ U : X.affineOpens, g ⁻¹ᵁ U.1 = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top X, Scheme.Hom.preimage_top]
  refine Scheme.Modules.Hom.isIso_of_bijective_app (baseChangeRelativeDifferentialsHom H.w)
    (fun U : X.affineOpens ↦ U.2.preimage g) hcov fun U ↦ ?_
  let A := Γ(X, U.1)
  let B := Γ(Y, g ⁻¹ᵁ U.1)
  let _ : Algebra R A := ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
  let _ : Algebra S B := ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U.1))).hom.toAlgebra
  let _ : Algebra A B := (g.app U.1).hom.toAlgebra
  let _ : Algebra R B := ((g.app U.1).hom.comp (algebraMap R A)).toAlgebra
  have _ : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R S B :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U.1 H.toCommSq
  have _ : Algebra.IsPushout R S A B :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H U.2)
  let eK : B ⊗[A] Ω[A⁄R] ≃ₗ[B] Ω[B⁄S] := KaehlerDifferential.tensorKaehlerEquiv R S A B
  let eX : Ω[A⁄R] ≃ₗ[A] Γ(X.relativeDifferentials R, U.1) :=
    relativeDifferentialsSectionsEquiv R X U
  let eY : Ω[B⁄S] ≃ₗ[B] Γ(Y.relativeDifferentials S, g ⁻¹ᵁ U.1) :=
    relativeDifferentialsSectionsEquiv S Y ⟨g ⁻¹ᵁ U.1, U.2.preimage g⟩
  let ePull : B ⊗[A] Γ(X.relativeDifferentials R, U.1) ≃ₗ[B]
      Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), g ⁻¹ᵁ U.1) :=
    g.pullbackSectionsEquiv (X.relativeDifferentials R) U.2 (U.2.preimage g)
  let eSrc := (eX.baseChange A B).trans ePull
  let eTgt := eK.trans eY
  let β : Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), g ⁻¹ᵁ U.1) →ₗ[B]
      Γ(Y.relativeDifferentials S, g ⁻¹ᵁ U.1) :=
    { toFun := (baseChangeRelativeDifferentialsHom H.w).app (g ⁻¹ᵁ U.1)
      map_add' := map_add _
      map_smul' := fun b m ↦ (baseChangeRelativeDifferentialsHom H.w).app_smul b m }
  suffices ∀ t : B ⊗[A] Ω[A⁄R], β (eSrc t) = eTgt t by
    have hcomp : (β : _ → _) ∘ eSrc = eTgt := funext this
    exact (Function.Bijective.of_comp_iff (β : _ → _) eSrc.bijective).mp
      (hcomp.symm ▸ eTgt.bijective)
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul b ω =>
    have hω : ω ∈ (⊤ : Submodule A Ω[A⁄R]) := Submodule.mem_top
    rw [← KaehlerDifferential.span_range_derivation] at hω
    refine Submodule.span_induction (fun w hw ↦ ?_) (fun b ↦ by simp)
      (fun w₁ w₂ _ _ hw₁ hw₂ b ↦ by simp [TensorProduct.tmul_add, hw₁ b, hw₂ b])
      (fun a w _ hw b ↦ by
        have hsm : b ⊗ₜ[A] (a • w) = (algebraMap A B a * b) ⊗ₜ[A] w := by
          rw [← TensorProduct.smul_tmul]; rfl
        rw [hsm]; exact hw (algebraMap A B a * b))
      hω b
    rcases hw with ⟨a, rfl⟩
    intro b
    have hL : β (eSrc (b ⊗ₜ[A] KaehlerDifferential.D R A a)) =
        b • (Y.universalDerivation S).d (g.app U.1 a) := by
      have h1 : β (eSrc (b ⊗ₜ[A] KaehlerDifferential.D R A a)) =
          β (ePull (b ⊗ₜ[A] (X.universalDerivation R).d a)) :=
        congrArg (fun x ↦ β (ePull (b ⊗ₜ[A] x))) (relativeDifferentialsSectionsEquiv_D R X U a)
      have h2 : β (ePull (b ⊗ₜ[A] (X.universalDerivation R).d a)) =
          b • β (ePull ((1 : B) ⊗ₜ[A] (X.universalDerivation R).d a)) :=
        (congrArg (fun x ↦ β (ePull x))
          ((congrArg (· ⊗ₜ[A] _) (mul_one b).symm).trans
            (TensorProduct.smul_tmul' b (1 : B) _).symm)).trans
          ((congrArg β (ePull.map_smul b _)).trans (β.map_smul b _))
      exact h1.trans (h2.trans (congrArg (b • ·)
        ((congrArg β (g.pullbackSectionsEquiv_one_tmul (X.relativeDifferentials R) U.2
          (U.2.preimage g) ((X.universalDerivation R).d a))).trans
          (baseChangeRelativeDifferentialsHom_app_pullbackSections H.w U.1 a))))
    have hR : eTgt (b ⊗ₜ[A] KaehlerDifferential.D R A a) =
        b • (Y.universalDerivation S).d (g.app U.1 a) := by
      change eY (eK (b ⊗ₜ[A] KaehlerDifferential.D R A a)) = _
      rw [show b ⊗ₜ[A] KaehlerDifferential.D R A a =
          b • ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a) by simp [TensorProduct.smul_tmul'],
        eK.map_smul, eY.map_smul, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul,
        relativeDifferentialsSectionsEquiv_D S Y ⟨g ⁻¹ᵁ U.1, U.2.preimage g⟩]; rfl
    exact hL.trans hR.symm

/-- Cartesian base-change isomorphism `g^* Ω_{X/R} ≅ Ω_{Y/S}` of sheaves of relative Kähler
differentials. -/
def baseChangeRelativeDifferentialsIso
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ≅ Y.relativeDifferentials S :=
  @asIso _ _ _ _ (baseChangeRelativeDifferentialsHom H.w)
    (isIso_baseChangeRelativeDifferentialsHom H)

/-- The forward morphism of `baseChangeRelativeDifferentialsIso` is
`baseChangeRelativeDifferentialsHom`. -/
@[simp]
lemma baseChangeRelativeDifferentialsIso_hom
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (baseChangeRelativeDifferentialsIso H).hom = baseChangeRelativeDifferentialsHom H.w := by
  rw [baseChangeRelativeDifferentialsIso]; rfl

/-- Cartesian base-change isomorphism `g^* ω_{X/R} ≅ ω_{Y/S}` of canonical sheaves for smooth
schemes over affine bases. -/
def baseChangeCanonicalSheafIso
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of S))] :
    (InvertibleSheaf.pullback g).obj (canonicalSheaf R X) ≅ canonicalSheaf S Y :=
  let eFLF : (FiniteLocallyFreeSheaf.pullback g).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials S Y :=
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Y)
      (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj g _).trans
          (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))) ≪≫
        baseChangeRelativeDifferentialsIso H ≪≫
        eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S Y).symm)
  FiniteLocallyFreeSheaf.pullbackDetIso g (FiniteLocallyFreeSheaf.relativeDifferentials R X) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore Y).mapIso (Core.isoMk eFLF) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)

/-- The Picard class of the pullback of the canonical sheaf equals that of the target canonical
sheaf. -/
lemma lineBundleClass_pullback_canonicalSheaf
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of S))] :
    LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (canonicalSheaf R X)) =
      LineBundleClass.mk (canonicalSheaf S Y) :=
  LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    (baseChangeCanonicalSheafIso H)⟩

end BaseChange

section PullbackCompatibility

variable {X Y : Scheme.{u}}

/-- Pullback compatibility of the effective Cartier divisor inclusion: for a morphism `g : Y ⟶ X`,
a quasi-coherent `𝒪_X`-module `F`, and an effective Cartier divisor `I` whose inverse image
`I.comap g` is again effective Cartier, pulling back `(I.effectiveCartierTensorComplex F).f`
agrees (up to canonical isomorphism on the source) with
`((I.comap g).effectiveCartierTensorComplex (g^* F)).f`. -/
lemma pullback_map_effectiveCartierTensorComplex_f (g : Y ⟶ X) (I : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) (hI' : (I.comap g).IsEffectiveCartier)
    (F : X.Modules) :
    (Scheme.Modules.pullback g).map (I.effectiveCartierTensorComplex F).f =
      (Scheme.Modules.pullback g).map (eqToHom (I.effectiveCartierTensorComplex_X₁ F)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) F I.sheaf ≫
        ((Scheme.Modules.pullback g).obj F ◁ I.pullbackSheafHom g) ≫
        eqToHom ((I.comap g).effectiveCartierTensorComplex_X₁
          ((Scheme.Modules.pullback g).obj F)).symm ≫
        ((I.comap g).effectiveCartierTensorComplex ((Scheme.Modules.pullback g).obj F)).f ≫
        eqToHom ((I.comap g).effectiveCartierTensorComplex_X₂
          ((Scheme.Modules.pullback g).obj F)) ≫
        (Scheme.Modules.pullback g).map (eqToHom (I.effectiveCartierTensorComplex_X₂ F).symm) := by
  have _ : IsIso (I.pullbackSheafHom g) := I.isIso_pullbackSheafHom g hI hI'
  rw [effectiveCartierTensorComplex_f_eq I F,
    effectiveCartierTensorComplex_f_eq (I.comap g) ((Scheme.Modules.pullback g).obj F)]
  simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  refine congrArg ((Scheme.Modules.pullback g).map (eqToHom _) ≫ ·) ?_
  have hcore : (Scheme.Modules.pullback g).map (F ◁ idealUnitHom I) ≫
      (Scheme.Modules.pullback g).map (ρ_ F).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) F I.sheaf ≫
        ((Scheme.Modules.pullback g).obj F ◁ I.pullbackSheafHom g) ≫
        ((Scheme.Modules.pullback g).obj F ◁ idealUnitHom (I.comap g)) ≫
        (ρ_ ((Scheme.Modules.pullback g).obj F)).hom := by
    have hpb : I.pullbackSheafHom g ≫ idealUnitHom (I.comap g) =
        (Scheme.Modules.pullback g).map (idealUnitHom I) ≫
          Functor.OplaxMonoidal.η (Scheme.Modules.pullback g) := by
      rw [Scheme.Modules.pullback_η g]
      exact I.pullbackSheafHom_sheafι g
    have hru : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) F (𝟙_ X.Modules) ≫
        ((Scheme.Modules.pullback g).obj F ◁ Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)) ≫
        (ρ_ ((Scheme.Modules.pullback g).obj F)).hom =
        (Scheme.Modules.pullback g).map (ρ_ F).hom := by
      have h1 := congrArg (fun φ ↦ (Scheme.Modules.pullback g).map (ρ_ F).hom ≫ φ ≫
        (ρ_ ((Scheme.Modules.pullback g).obj F)).hom)
        (Functor.OplaxMonoidal.right_unitality (Scheme.Modules.pullback g) F)
      simpa only [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h1.symm
    rw [← Category.assoc ((Scheme.Modules.pullback g).obj F ◁ I.pullbackSheafHom g),
      ← whiskerLeft_comp, hpb, whiskerLeft_comp, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_right_assoc (Scheme.Modules.pullback g), hru]
  simpa only [Category.assoc] using congrArg (· ≫ (Scheme.Modules.pullback g).map (eqToHom _)) hcore

/-- Global generation of invertible sheaves is preserved by arbitrary pullback. -/
theorem isGloballyGenerated_pullback (g : Y ⟶ X) {L : InvertibleSheaf X}
    (hL : L.IsGloballyGenerated) : ((InvertibleSheaf.pullback g).obj L).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff] at hL ⊢
  intro y
  obtain ⟨s, hs⟩ := hL (g y)
  refine ⟨g.pullbackSectionsLE L.obj ⊤ ⊤ (Scheme.Hom.preimage_top g).ge s, ?_⟩
  rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE]
  exact ⟨Opens.mem_top y, hs⟩

end PullbackCompatibility

section FieldBaseChange

variable {K₁ K₂ : Type u} [Field K₁] [Field K₂] [Algebra K₁ K₂]
  {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K₁))] [Scheme.Over Y (Spec (.of K₂))]
  {g : Y ⟶ X}

/-- **Flat base change preserves and reflects cohomology injectivity**: for a field extension
`K₁ → K₂`, a quasi-compact `K₁`-scheme `X` with affine diagonal, and a morphism `α : M ⟶ N`
between quasi-coherent `𝒪_X`-modules, `H^q(g^* α)` is injective if and only if `H^q(α)` is
injective. -/
theorem injective_cohomologyMap_pullback_iff_of_isPullback
    (H : IsPullback g (Y ↘ Spec (.of K₂)) (X ↘ Spec (.of K₁))
      (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))))
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (α : M ⟶ N) (q : ℕ) :
    Function.Injective ((cohomologyFunctor Y q).map ((Scheme.Modules.pullback g).map α)) ↔
      Function.Injective ((cohomologyFunctor X q).map α) := by
  have _ : QuasiSeparatedSpace X := (quasiSeparatedSpace_iff_quasiSeparated X).mpr ⟨inferInstance⟩
  have hbijM := bijective_cohomologyBaseChange H M q
  have hbijN := bijective_cohomologyBaseChange H N q
  have hfn : ((Scheme.Modules.cohomologyMapBaseLinear K₂ Y ((Scheme.Modules.pullback g).map α) q :
        _ → _) ∘ cohomologyBaseChange H M q) =
      (cohomologyBaseChange H N q ∘
        (Scheme.Modules.cohomologyMapBaseLinear K₁ X α q).baseChange K₂) :=
    congrArg DFunLike.coe (cohomologyMapBaseLinear_comp_cohomologyBaseChange H α q)
  have hinj_iff : Function.Injective
      (Scheme.Modules.cohomologyMapBaseLinear K₂ Y ((Scheme.Modules.pullback g).map α) q) ↔
      Function.Injective ((Scheme.Modules.cohomologyMapBaseLinear K₁ X α q).baseChange K₂) := by
    constructor
    · intro h
      exact Function.Injective.of_comp (f := cohomologyBaseChange H N q) (hfn ▸ h.comp hbijM.1)
    · intro h a b hab
      obtain ⟨a', rfl⟩ := hbijM.2 a; obtain ⟨b', rfl⟩ := hbijM.2 b
      exact congrArg (cohomologyBaseChange H M q) ((hbijN.1.comp h) (by rw [← hfn]; exact hab))
  have hff : Function.Injective ((Scheme.Modules.cohomologyMapBaseLinear K₁ X α q).baseChange K₂) ↔
      Function.Injective (Scheme.Modules.cohomologyMapBaseLinear K₁ X α q) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      Module.FaithfullyFlat.lTensor_injective_iff_injective (R := K₁) K₂
        (Scheme.Modules.cohomologyMapBaseLinear K₁ X α q)
  have hL : (Scheme.Modules.cohomologyMapBaseLinear K₂ Y ((Scheme.Modules.pullback g).map α) q :
      _ → _) = (cohomologyFunctor Y q).map ((Scheme.Modules.pullback g).map α) :=
    funext (Scheme.Modules.cohomologyMapBaseLinear_apply K₂ Y ((Scheme.Modules.pullback g).map α) q)
  have hR : (Scheme.Modules.cohomologyMapBaseLinear K₁ X α q : _ → _) =
      (cohomologyFunctor X q).map α :=
    funext (Scheme.Modules.cohomologyMapBaseLinear_apply K₁ X α q)
  rw [← hL, ← hR]; exact hinj_iff.trans hff

/-- Over a trivializing open `V` containing `y`, nonvanishing of a global section `u` at `y` is
equivalent to `y` lying in the basic open of its trivialization coordinate. -/
private lemma mem_nonvanishingLocus_iff_basicOpen {Y : Scheme.{u}} (M : InvertibleSheaf Y)
    {V : Y.Opens} (t : SheafOfModules.free PUnit.{u + 1} ≅ SheafOfModules.over M.obj V)
    {y : Y} (hyV : y ∈ V) (u : Γ(M.obj, ⊤)) :
    y ∈ M.obj.nonvanishingLocus u ↔
      y ∈ Y.basicOpen (Scheme.Modules.trivializationCoordinate M.obj t (𝟙 V)
        (M.obj.presheaf.map V.leTop.op u)) := by
  have h3 : V ⊓ M.obj.nonvanishingLocus u = Y.basicOpen _ :=
    (Scheme.Modules.nonvanishingLocus_map (M := M.obj) V.leTop u).symm.trans
      (Scheme.Modules.nonvanishingLocus_eq_basicOpen t (𝟙 V) _)
  simpa [Opens.mem_inf, hyV] using SetLike.ext_iff.mp h3 y

/-- For a point `y : Y` and an invertible sheaf `M` on a `k`-scheme `Y`, the global sections of
`M` vanishing at `y` form a `k`-submodule of `Γ(M.obj, ⊤)`. -/
private def vanishingSubmodule (k : Type u) [Field k] {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] (M : InvertibleSheaf Y) (y : Y) :
    Submodule k Γ(M.obj, ⊤) where
  carrier := {u : Γ(M.obj, ⊤) | y ∉ M.obj.nonvanishingLocus u}
  zero_mem' := by
    obtain ⟨V, t, hyV⟩ := Scheme.Modules.exists_mem_trivialization M.obj y
    change y ∉ M.obj.nonvanishingLocus 0
    rw [mem_nonvanishingLocus_iff_basicOpen M t hyV, map_zero, map_zero, Scheme.basicOpen_zero]
    exact id
  add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
    obtain ⟨V, t, hyV⟩ := Scheme.Modules.exists_mem_trivialization M.obj y
    change y ∉ M.obj.nonvanishingLocus u₁ at h₁; change y ∉ M.obj.nonvanishingLocus u₂ at h₂
    change y ∉ M.obj.nonvanishingLocus (u₁ + u₂)
    rw [mem_nonvanishingLocus_iff_basicOpen M t hyV] at h₁ h₂ ⊢
    rw [map_add, map_add]
    exact fun h ↦ (Y.basicOpen_add_le _ _ h).elim h₁ h₂
  smul_mem' := fun c {u} hu ↦ by
    obtain ⟨V, t, hyV⟩ := Scheme.Modules.exists_mem_trivialization M.obj y
    change y ∉ M.obj.nonvanishingLocus u at hu; change y ∉ M.obj.nonvanishingLocus (c • u)
    rw [mem_nonvanishingLocus_iff_basicOpen M t hyV] at hu ⊢
    have hm : M.obj.presheaf.map V.leTop.op (c • u) =
        Y.presheaf.map V.leTop.op (Scheme.Modules.baseRingToGlobalSections k Y c) •
          M.obj.presheaf.map V.leTop.op u := by
      rw [Scheme.Modules.base_smul_globalSections]
      exact M.obj.val.map_smul V.leTop.op _ u
    rw [hm, map_smul, smul_eq_mul, Y.basicOpen_mul]
    exact fun h ↦ hu h.2

/-- **Faithfully flat descent of global generation along a field extension**: if `g^* L` is
globally generated on `Y = X ×_{K₁} K₂`, then `L` is globally generated on `X`. -/
theorem isGloballyGenerated_of_pullback_isPullback
    (H : IsPullback g (Y ↘ Spec (.of K₂)) (X ↘ Spec (.of K₁))
      (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))))
    [CompactSpace X] [QuasiSeparatedSpace X]
    {L : InvertibleSheaf X}
    (hL : ((InvertibleSheaf.pullback g).obj L).IsGloballyGenerated) :
    L.IsGloballyGenerated := by
  obtain ⟨_, hsurj_spec⟩ :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K₁ K₂))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hsurj : Surjective g := MorphismProperty.of_isPullback H.flip hsurj_spec
  rw [InvertibleSheaf.isGloballyGenerated_iff] at hL ⊢
  intro x
  obtain ⟨y, rfl⟩ := hsurj.1 x
  obtain ⟨s, hs⟩ := hL y
  let M : InvertibleSheaf Y := (InvertibleSheaf.pullback g).obj L
  let M' : Y.Modules := (Scheme.Modules.pullback g).obj L.obj
  let W : Submodule K₂ Γ(M', ⊤) := vanishingSubmodule K₂ M y
  by_contra hall
  push Not at hall
  have hbij := bijective_cohomologyBaseChange_zero H L.obj
  obtain ⟨z, hz⟩ := hbij.2 ((cohomologyZeroEquiv M').symm s)
  have hz_van : ∀ z' : K₂ ⊗[K₁] Cohomology L.obj 0,
      cohomologyZeroEquiv M' (cohomologyBaseChange H L.obj 0 z') ∈ W := by
    intro z'
    induction z' using TensorProduct.inductionOn with
    | add a b ha hb =>
      have hadd : cohomologyZeroEquiv M' (cohomologyBaseChange H L.obj 0 (a + b)) =
          cohomologyZeroEquiv M' (cohomologyBaseChange H L.obj 0 a) +
            cohomologyZeroEquiv M' (cohomologyBaseChange H L.obj 0 b) :=
        ((congrArg (cohomologyZeroEquiv M') (map_add _ a b)).trans
          ((cohomologyZeroEquiv M').map_add _ _))
      exact hadd ▸ W.add_mem ha hb
    | tmul c w =>
      rw [cohomologyBaseChange_tmul]
      have hlin := (Scheme.Modules.cohomologyZeroBaseLinearEquiv K₂ Y M').map_smul c
        (g.cohomologyPullback L.obj 0 w)
      simp only [Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply] at hlin
      have hmem_smul : c • cohomologyZeroEquiv M' (g.cohomologyPullback L.obj 0 w) ∈ W := by
        refine W.smul_mem c ?_
        change y ∉ M'.nonvanishingLocus _
        rw [g.cohomologyZeroEquiv_cohomologyPullback L.obj w]
        have hnv := Scheme.Modules.nonvanishingLocus_pullbackSections g L.obj ⊤
          (cohomologyZeroEquiv L.obj w)
        exact fun hy ↦ hall (cohomologyZeroEquiv L.obj w) (hnv.le hy)
      exact hlin.symm ▸ hmem_smul
  have hs_eq : cohomologyZeroEquiv M' (cohomologyBaseChange H L.obj 0 z) = s := by
    rw [hz]
    exact (cohomologyZeroEquiv M').apply_symm_apply s
  exact (hs_eq ▸ hz_van z : y ∉ M'.nonvanishingLocus s) hs

/-- Bridge isomorphism between the monoidal tensor product `M ⊗ N` in `X.Modules` and
`TauCeti.SheafOfModules.tensorProduct X.sheaf M N`. -/
private def tensorIsoTensorProduct {Z : Scheme.{u}} (M N : Z.Modules) :
    M ⊗ N ≅ TauCeti.SheafOfModules.tensorProduct Z.sheaf M N :=
  M.tensorUnderlyingIso N ≪≫ (TauCeti.SheafOfModules.tensorProductIso Z.sheaf M N).symm

/-- **Invariance of Kollár injectivity under field extensions**: given a field extension `K₁ → K₂`
and a Cartesian base-change square `Y ≅ X ×_{Spec K₁} Spec K₂` with `X` smooth of relative
dimension `d` and projective over `K₁`, Kollár injectivity for `(X, L, I)` over `K₁` holds if and
only if it holds for `(Y, g^* L, I.comap g)` over `K₂`. -/
theorem kollar_injectivity_of_fieldEmbedding
    (H : IsPullback g (Y ↘ Spec (.of K₂)) (X ↘ Spec (.of K₁))
      (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))))
    {d : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of K₁))]
    [X.IsProjectiveOver K₁]
    (L : InvertibleSheaf X) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (q : ℕ) :
    let +zeta _ : SmoothOfRelativeDimension d (Y ↘ Spec (.of K₂)) :=
      MorphismProperty.of_isPullback H inferInstance
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K₁))
    let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of K₂))
    let +zeta hI' : (I.comap g).IsEffectiveCartier := by
      have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))) := by
        rw [Flat.SpecMap_iff]
        exact RingHom.flat_algebraMap_iff.mpr inferInstance
      have _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
      exact hI.comap g
    Function.Injective
      ((cohomologyFunctor X q).map
        (I.effectiveCartierTensorComplex
          ((canonicalSheaf K₁ X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) ↔
    Function.Injective
      ((cohomologyFunctor Y q).map
        ((I.comap g).effectiveCartierTensorComplex
          ((canonicalSheaf K₂ Y).obj ⊗
            (((InvertibleSheaf.pullback g).obj L).tensorProduct
              hI'.toInvertibleSheaf.dual).obj)).f) := by
  have _ : SmoothOfRelativeDimension d (Y ↘ Spec (.of K₂)) :=
    MorphismProperty.of_isPullback H inferInstance
  have _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K₁))
  have _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of K₂))
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  have hI' : (I.comap g).IsEffectiveCartier := hI.comap g
  let F : X.Modules := (canonicalSheaf K₁ X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  let G : Y.Modules := (canonicalSheaf K₂ Y).obj ⊗
    (((InvertibleSheaf.pullback g).obj L).tensorProduct hI'.toInvertibleSheaf.dual).obj
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K₁))
  have _ : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of K₁))]; infer_instance
  have _ : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  have _ : F.IsQuasicoherent := inferInstance
  have _ : (I.effectiveCartierTensorComplex F).X₁.IsQuasicoherent := by
    rw [I.effectiveCartierTensorComplex_X₁]; infer_instance
  have _ : (I.effectiveCartierTensorComplex F).X₂.IsQuasicoherent := by
    rw [I.effectiveCartierTensorComplex_X₂]; infer_instance
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj
      ((canonicalSheaf K₁ X).tensorProduct (L.tensorProduct hI.toInvertibleSheaf.dual))) =
      LineBundleClass.mk ((canonicalSheaf K₂ Y).tensorProduct
        (((InvertibleSheaf.pullback g).obj L).tensorProduct hI'.toInvertibleSheaf.dual)) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hI.pullback_mk_toInvertibleSheaf hI',
      LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
      lineBundleClass_pullback_canonicalSheaf H]
  obtain ⟨eFG⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eFG' : (Scheme.Modules.pullback g).obj F ≅ G :=
    (Scheme.Modules.pullback g).mapIso
        (tensorIsoTensorProduct (canonicalSheaf K₁ X).obj
          (L.tensorProduct hI.toInvertibleSheaf.dual).obj ≪≫
          eqToIso (InvertibleSheaf.tensorProduct_obj _ _).symm) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj g _).symm ≪≫ eFG ≪≫
      eqToIso (InvertibleSheaf.tensorProduct_obj _ _) ≪≫
      (tensorIsoTensorProduct (canonicalSheaf K₂ Y).obj
        (((InvertibleSheaf.pullback g).obj L).tensorProduct hI'.toInvertibleSheaf.dual).obj).symm
  have _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) F I.sheaf) :=
    Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent g F I.sheaf
  have _ : IsIso (I.pullbackSheafHom g) := I.isIso_pullbackSheafHom g hI hI'
  let lhsIso := (Scheme.Modules.pullback g).map (eqToHom (I.effectiveCartierTensorComplex_X₁ F)) ≫
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) F I.sheaf ≫
    ((Scheme.Modules.pullback g).obj F ◁ I.pullbackSheafHom g) ≫
    eqToHom ((I.comap g).effectiveCartierTensorComplex_X₁ ((Scheme.Modules.pullback g).obj F)).symm
  let rhsIso := eqToHom ((I.comap g).effectiveCartierTensorComplex_X₂
      ((Scheme.Modules.pullback g).obj F)) ≫
    (Scheme.Modules.pullback g).map (eqToHom (I.effectiveCartierTensorComplex_X₂ F).symm)
  have _ : IsIso lhsIso := inferInstance
  have _ : IsIso rhsIso := inferInstance
  have hre : (Scheme.Modules.pullback g).map (I.effectiveCartierTensorComplex F).f =
      lhsIso ≫ ((I.comap g).effectiveCartierTensorComplex ((Scheme.Modules.pullback g).obj F)).f ≫
        rhsIso := by
    rw [pullback_map_effectiveCartierTensorComplex_f g I hI hI' F]
    simp only [lhsIso, rhsIso, Category.assoc]
  rw [← injective_cohomologyMap_pullback_iff_of_isPullback H
      (I.effectiveCartierTensorComplex F).f q,
    hre, (cohomologyFunctor Y q).map_comp lhsIso _, (cohomologyFunctor Y q).map_comp _ rhsIso]
  have hbijL := ConcreteCategory.bijective_of_isIso ((cohomologyFunctor Y q).map lhsIso)
  have hbijR := ConcreteCategory.bijective_of_isIso ((cohomologyFunctor Y q).map rhsIso)
  have hcomp_iff : Function.Injective ((cohomologyFunctor Y q).map lhsIso ≫
        (cohomologyFunctor Y q).map
          ((I.comap g).effectiveCartierTensorComplex ((Scheme.Modules.pullback g).obj F)).f ≫
        (cohomologyFunctor Y q).map rhsIso) ↔
      Function.Injective ((cohomologyFunctor Y q).map
        ((I.comap g).effectiveCartierTensorComplex ((Scheme.Modules.pullback g).obj F)).f) := by
    constructor
    · intro h a b hab
      obtain ⟨a₀, rfl⟩ := hbijL.2 a; obtain ⟨b₀, rfl⟩ := hbijL.2 b
      exact congrArg ((cohomologyFunctor Y q).map lhsIso)
        (h (congrArg ((cohomologyFunctor Y q).map rhsIso) hab))
    · intro h; exact (hbijR.1.comp h).comp hbijL.1
  exact hcomp_iff.trans
    ⟨injective_cohomologyMap_effectiveCartierTensorComplex_of_iso (I.comap g) eFG'.symm q,
      injective_cohomologyMap_effectiveCartierTensorComplex_of_iso (I.comap g) eFG' q⟩

end FieldBaseChange

/-! ### Section 3: Countable Subfield Embedding into `ℂ` -/

section ComplexEmbedding

private lemma exists_ringHom_complex_of_isAlgebraic {F K : Type 0} [Field F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (ιC : F →+* ℂ) : Nonempty (K →+* ℂ) := by
  let _ : Algebra F ℂ := ιC.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom⟩

/-- Every countable field `K : Type 0` of characteristic zero embeds into `ℂ`. -/
theorem exists_ringHom_complex_of_countable (K : Type 0) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  classical
  obtain ⟨s, vs, hs⟩ := exists_isTranscendenceBasis' ℚ K
  obtain ⟨t, vt, ht⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have _ : Countable s := Function.Injective.countable hs.1.injective
  have hle : Cardinal.mk s ≤ Cardinal.mk t := by
    have hs_le : Cardinal.mk s ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hC : Cardinal.aleph0 < Cardinal.mk ℂ := by
      rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
    have ht_eq : Cardinal.mk ℂ = Cardinal.mk t :=
      IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' (R := ℚ) (K' := ℂ)
        vt ht (by rw [Cardinal.mk_eq_aleph0 ℚ]) hC
    exact hs_le.trans (le_of_lt (ht_eq ▸ hC))
  obtain ⟨e⟩ := Cardinal.lift_mk_le.{0, 0, 0}.mp (by simpa using hle)
  let F := FractionRing (MvPolynomial s ℚ)
  let ιK : F →+* K :=
    IsFractionRing.lift ((algebraicIndependent_iff_injective_aeval (R := ℚ)).mp hs.1)
  let ιC : F →+* ℂ := IsFractionRing.lift
    ((algebraicIndependent_iff_injective_aeval (R := ℚ)).mp (ht.1.comp e e.injective))
  let _ : Algebra F K := ιK.toAlgebra
  have hAlg : Algebra.IsAlgebraic F K := ⟨fun x ↦ by
    obtain ⟨p, hp0, hp⟩ := hs.isAlgebraic.isAlgebraic x
    let φ := (algebraMap (MvPolynomial s ℚ) F).comp hs.1.aevalEquiv.symm.toRingHom
    have hφ : Function.Injective φ :=
      (IsFractionRing.injective (MvPolynomial s ℚ) F).comp hs.1.aevalEquiv.symm.injective
    refine ⟨p.map φ, fun h0 ↦
      hp0 (Polynomial.map_injective φ hφ (h0.trans (Polynomial.map_zero φ).symm)), ?_⟩
    have hcomm : (algebraMap F K).comp φ = algebraMap (Algebra.adjoin ℚ (Set.range vs)) K := by
      ext a
      change ιK (algebraMap (MvPolynomial s ℚ) F (hs.1.aevalEquiv.symm a)) = a.1
      rw [IsFractionRing.lift_algebraMap]
      exact congrArg Subtype.val (hs.1.aevalEquiv.apply_symm_apply a)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm]; exact hp⟩
  exact exists_ringHom_complex_of_isAlgebraic ιC

end ComplexEmbedding

/-! ### Section 4A: Regular Sections, Divisor Representation, and Descent of `Pic` -/

section SmoothDescentAndDivisors

/-- Over an infinite field `k`, a vector space is never covered by finitely many proper
subspaces. -/
private lemma exists_notMem_biUnion_proper_subspace {k V : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] {ι : Type*} (s : Finset ι) (W : ι → Submodule k V)
    (hW : ∀ i ∈ s, W i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ W a := by
      by_contra hall; push Not at hall
      exact hW a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun v _ ↦ hall v)
    by_cases hxa : x ∉ W a
    · exact ⟨x, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hxa) (hx i)⟩
    · push Not at hxa
      have hfin : (⋃ i ∈ insert a s, {c : k | x + c • y ∈ W i}).Finite :=
        (Finset.finite_toSet (insert a s)).biUnion fun i hi ↦
          Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ by
            by_contra hne
            have hyi : y ∈ W i := by
              have hsub : (c₁ - c₂) • y ∈ W i := by
                have := (W i).sub_mem hc₁ hc₂
                rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
              have := (W i).smul_mem (c₁ - c₂)⁻¹ hsub
              rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
            have hxi : x ∈ W i := by
              have := (W i).sub_mem hc₁ ((W i).smul_mem c₁ hyi)
              rwa [add_sub_cancel_right] at this
            exact (Finset.mem_insert.mp hi).elim (fun h ↦ by subst h; exact hy hyi)
              (fun his ↦ hx i his hxi)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hfin.toFinset
      exact ⟨x + c • y, fun i hi hmem ↦ hc (hfin.mem_toFinset.mpr (Set.mem_biUnion hi hmem))⟩

/-- A smooth scheme over a field `k` is reduced. -/
private lemma isReduced_of_smooth_over_field (k : Type u) [Field k] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] : IsReduced X := by
  have hstalk : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x ↦ by
    let idx := X.affineCover.idx x
    have _ : Smooth (X.affineCover.f idx) := SmoothOfRelativeDimension.smooth 0 _
    have _ : Smooth (X.affineCover.f idx ≫ (X ↘ Spec (.of k))) := inferInstance
    let _ : Algebra k Γ(X.affineCover.X idx, ⊤) :=
      ((X.affineCover.f idx ≫ (X ↘ Spec (.of k))).appTop.hom.comp
        (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
    have hSm : Algebra.Smooth k Γ(X.affineCover.X idx, ⊤) := RingHom.smooth_algebraMap.mp (by
      exact RingHom.Smooth.respectsIso.2
        (X.affineCover.f idx ≫ (X ↘ Spec (.of k))).appTop.hom
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
        (HasRingHomProperty.appTop (P := @Smooth) (X.affineCover.f idx ≫ (X ↘ Spec (.of k)))
          inferInstance))
    have _ : _root_.IsReduced Γ(X.affineCover.X idx, ⊤) := TauCeti.isReduced_of_smooth k _
    have _ : IsReduced (X.affineCover.X idx) := isReduced_of_isAffine_isReduced _
    obtain ⟨y, hy⟩ := X.affineCover.covers x
    have hbij := (ConcreteCategory.bijective_of_isIso ((X.affineCover.f idx).stalkMap y)).1
    exact hy ▸ isReduced_of_injective ((X.affineCover.f idx).stalkMap y).hom hbij
  exact isReduced_of_isReduced_stalk X

/-- Every globally generated invertible sheaf on a smooth quasi-compact scheme over an infinite
field `k` admits a regular global section. -/
theorem exists_isRegularSection_of_isGloballyGenerated (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] [CompactSpace X]
    (M : InvertibleSheaf X) (hM : M.IsGloballyGenerated) :
    ∃ s : Γ(M.obj, ⊤), M.IsRegularSection s := by
  classical
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have _ : IsNoetherian X := ⟨⟩
  have _ : IsReduced X := isReduced_of_smooth_over_field k X
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let comps := hfin.toFinset
  have hgen (Z : comps) : ∃ η : X, IsGenericPoint η Z.1 :=
    QuasiSober.sober (hfin.mem_toFinset.mp Z.2).1
      (isClosed_of_mem_irreducibleComponents Z.1 (hfin.mem_toFinset.mp Z.2))
  choose η hη using hgen
  obtain ⟨s, hs⟩ := exists_notMem_biUnion_proper_subspace (Finset.univ : Finset comps)
    (fun Z ↦ vanishingSubmodule k M (η Z)) fun Z _ htop ↦ by
      obtain ⟨u, hu⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp hM) (η Z)
      exact (eq_top_iff.mp htop trivial : η Z ∉ M.obj.nonvanishingLocus u) hu
  refine ⟨s, (M.isRegularSection_iff_affineOpens_isSMulRegular s).mpr fun x₀ ↦ ?_⟩
  obtain ⟨V, t, hx₀V⟩ := Scheme.Modules.exists_mem_trivialization M.obj x₀
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hx₀U, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx₀V V.isOpen
  let U : X.affineOpens := ⟨U₀, hU₀⟩
  refine ⟨V, t, U, hUV, hx₀U, ?_⟩
  let f : Γ(X, U) := Scheme.Modules.trivializationCoordinate M.obj t (homOfLE hUV)
    (M.obj.presheaf.map U.1.leTop.op s)
  have _ : _root_.IsReduced Γ(X, U) := inferInstance
  have hnotmem (p : PrimeSpectrum Γ(X, U)) (hp : p.asIdeal ∈ minimalPrimes Γ(X, U)) :
      f ∉ p.asIdeal := by
    let xU : U.1.toScheme := U.2.isoSpec.inv p
    let Zc : comps := ⟨irreducibleComponent xU.1,
      hfin.mem_toFinset.mpr (irreducibleComponent_mem_irreducibleComponents xU.1)⟩
    have hcl : xU.1 ∈ closure {η Zc} := (hη Zc).symm ▸ mem_irreducibleComponent
    have hηU : η Zc ∈ U.1 := by
      obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hcl U.1 U.1.isOpen xU.2
      rwa [Set.mem_singleton_iff.mp hy] at hyU
    let ηU : U.1.toScheme := ⟨η Zc, hηU⟩
    let q : PrimeSpectrum Γ(X, U) := U.2.isoSpec.hom ηU
    let hhomeo : Homeomorph U.1.toScheme (PrimeSpectrum Γ(X, U)) :=
      TopCat.homeoOfIso (Scheme.forgetToTop.mapIso U.2.isoSpec)
    have hp_eq : p = hhomeo xU := (hhomeo.apply_symm_apply p).symm
    have hqp : q.asIdeal ≤ p.asIdeal := by
      have hclU : xU ∈ closure ({ηU} : Set U.1.toScheme) := by
        rw [mem_closure_iff]; intro W hW hxW
        obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
        obtain ⟨y, hyW', hy⟩ := mem_closure_iff.mp hcl W' hW' hxW
        exact ⟨⟨y, by rwa [Set.mem_singleton_iff.mp hy]⟩, hyW',
          Subtype.ext (Set.mem_singleton_iff.mp hy)⟩
      have hclSpec : p ∈ closure {q} := by
        rw [hp_eq]
        have hq' : hhomeo ηU = q := rfl
        have hmem := image_closure_subset_closure_image hhomeo.continuous
          (Set.mem_image_of_mem hhomeo hclU)
        rwa [Set.image_singleton, hq'] at hmem
      exact (PrimeSpectrum.le_iff_mem_closure q p).mpr hclSpec
    have hp' : Minimal (fun J : Ideal Γ(X, U) ↦ J.IsPrime ∧ ⊥ ≤ J) p.asIdeal := hp
    have hη_eq_x : η Zc = xU.1 := congrArg Subtype.val <| hhomeo.injective <|
      (PrimeSpectrum.ext (hp'.eq_of_le ⟨q.isPrime, bot_le⟩ hqp)).trans hp_eq
    have hxnv : xU.1 ∈ X.basicOpen f := by
      have h3 : U.1 ⊓ M.obj.nonvanishingLocus s = X.basicOpen f :=
        (Scheme.Modules.nonvanishingLocus_map (M := M.obj) U.1.leTop s).symm.trans
          (Scheme.Modules.nonvanishingLocus_eq_basicOpen t (homOfLE hUV) _)
      exact (SetLike.ext_iff.mp h3 xU.1).mp
        ⟨xU.2, hη_eq_x ▸ by by_contra hvan; exact hs Zc (Finset.mem_univ Zc) hvan⟩
    intro hfp
    rw [hp_eq.trans (U.2.isoSpec_hom_apply xU)] at hfp
    exact IsLocalRing.notMem_maximalIdeal.mpr ((X.mem_basicOpen f xU.1 xU.2).mp hxnv) hfp
  intro a b hab
  have hsub : f * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact hab
  have hnil : a - b ∈ nilradical Γ(X, U) := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]; intro p hp_prime
    have _ : p.IsPrime := hp_prime
    obtain ⟨q, hq_min, hqp⟩ := Ideal.exists_minimalPrimes_le (J := p) bot_le
    exact (hq_min.1.1.mem_or_mem (hsub.symm ▸ q.zero_mem)).elim
      (fun hf ↦ (hnotmem ⟨q, hq_min.1.1⟩ hq_min hf).elim) (fun h ↦ hqp h)
  rw [nilradical_eq_zero] at hnil; exact sub_eq_zero.mp hnil

/-- Every regular global section of the trivial invertible sheaf on a smooth proper `k`-scheme
cuts out the unit ideal sheaf `⊤`. -/
private lemma zeroLocusIdealSheaf_eq_top_of_isRegularSection_trivial (k : Type u) [Field k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] {s : Γ((InvertibleSheaf.trivial X).obj, ⊤)}
    (hs : (InvertibleSheaf.trivial X).IsRegularSection s) :
    (InvertibleSheaf.trivial X).zeroLocusIdealSheaf s = ⊤ := by
  classical
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : IsNoetherian X := ⟨⟩
  have _ : IsReduced X := isReduced_of_smooth_over_field k X
  rw [InvertibleSheaf.zeroLocusIdealSheaf_eq_top_iff, Scheme.Modules.isNowhereVanishing_iff]
  ext x
  simp only [Opens.coe_top, Set.mem_univ, iff_true]
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let C : Set X := connectedComponent x
  have hC_open : IsOpen C := by
    rw [← isClosed_compl_iff]
    have hcompl : Cᶜ = ⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z C}, Z := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hy
        let Z := irreducibleComponent y
        have hZ : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents y
        refine ⟨Z, ⟨hZ, Set.disjoint_left.mpr fun z hzZ hzC ↦ hy ?_⟩, mem_irreducibleComponent⟩
        have hsub : Z ⊆ connectedComponent z :=
          hZ.1.isConnected.isPreconnected.subset_connectedComponent hzZ
        have hcz : connectedComponent x = connectedComponent z := connectedComponent_eq hzC
        change y ∈ connectedComponent x
        rw [hcz]
        exact hsub mem_irreducibleComponent
      · rintro ⟨Z, ⟨-, hdisj⟩, hyZ⟩ hyC
        exact Set.disjoint_left.mp hdisj hyZ hyC
    rw [hcompl]
    have hsubFin : {Z ∈ irreducibleComponents X | Disjoint Z C} ⊆ irreducibleComponents X :=
      fun _ h ↦ h.1
    exact (hfin.subset hsubFin).isClosed_biUnion fun Z hZ ↦
      isClosed_of_mem_irreducibleComponents Z hZ.1
  let U : X.Opens := ⟨C, hC_open⟩
  have hxU : x ∈ U := mem_connectedComponent
  have _ : ConnectedSpace U := Subtype.connectedSpace (isConnected_connectedComponent (x := x))
  have _ : IsReduced U := isReduced_of_isOpenImmersion U.ι
  have _ : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion U.ι (by simpa [U] using isClosed_connectedComponent)
  have _ : IsProper (U.toScheme ↘ Spec (.of k)) := by
    change IsProper (U.ι ≫ (X ↘ Spec (.of k))); infer_instance
  have hField : IsField Γ(X, U) :=
    U.topIso.commRingCatIsoToRingEquiv.toMulEquiv.isField_congr.mp
      (U.toScheme.isField_globalSections_of_isReduced_of_connectedSpace k)
  let eU := InvertibleSheaf.trivialObjIsoUnit X
  let r : Γ(X, ⊤) := eU.hom.app ⊤ s
  have hsmul (V : X.Opens) : IsSMulRegular Γ(X, V) (X.presheaf.map V.leTop.op r) := by
    have hreg := ((InvertibleSheaf.trivial X).isRegularSection_iff_forall_injective_smul s).mp hs V
    intro a b hab
    exact hreg (by
      have hnat := ConcreteCategory.congr_hom (eU.hom.val.naturality V.leTop.op) s
      have _ : IsIso (eU.hom.val.app (op V)) :=
        ((SheafOfModules.evaluation X.ringCatSheaf (op V)).mapIso eU).isIso_hom
      apply (ConcreteCategory.bijective_of_isIso (eU.hom.val.app (op V))).1
      let a' : X.ringCatSheaf.obj.obj (op V) := a
      let b' : X.ringCatSheaf.obj.obj (op V) := b
      have h1 := (eU.hom.val.app (op V)).hom.map_smul a'
        ((InvertibleSheaf.trivial X).obj.presheaf.map V.leTop.op s)
      have h2 := (eU.hom.val.app (op V)).hom.map_smul b'
        ((InvertibleSheaf.trivial X).obj.presheaf.map V.leTop.op s)
      have hmid : a' • ((eU.hom.val.app (op V))
          ((InvertibleSheaf.trivial X).obj.presheaf.map V.leTop.op s)) =
          b' • ((eU.hom.val.app (op V))
          ((InvertibleSheaf.trivial X).obj.presheaf.map V.leTop.op s)) := by
        have hnat' : (eU.hom.val.app (op V))
            ((InvertibleSheaf.trivial X).obj.presheaf.map V.leTop.op s) =
            (X.presheaf.map V.leTop.op r : X.ringCatSheaf.obj.obj (op V)) := hnat
        rw [hnat']
        change a * X.presheaf.map V.leTop.op r = b * X.presheaf.map V.leTop.op r
        rw [mul_comm a, mul_comm b]; exact hab
      exact h1.trans (hmid.trans h2.symm))
  have hrU_ne : X.presheaf.map U.leTop.op r ≠ 0 := by
    intro h0
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.2
    let V : X.affineOpens := ⟨V₀, hV₀⟩
    have hVU' : V.1 ≤ U := hVU
    have hV0 : X.presheaf.map V.1.leTop.op r = 0 := by
      have hfac := ConcreteCategory.congr_hom (X.presheaf.map_comp U.leTop.op (homOfLE hVU').op) r
      exact hfac.trans (by rw [CommRingCat.comp_apply, h0, map_zero])
    have _ : Nontrivial Γ(X, V) :=
      PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨V.2.isoSpec.hom ⟨x, hxV⟩⟩
    exact one_ne_zero (hsmul V.1 (by simp [hV0]))
  have hx_basic : x ∈ X.basicOpen r := by
    refine (X.mem_basicOpen r x (Opens.mem_top x)).mpr ?_
    have hgerm := X.presheaf.germ_res_apply U.leTop x hxU r
    rw [← hgerm]
    exact (isUnit_iff_exists_inv.mpr (hField.mul_inv_cancel hrU_ne)).map
      (X.presheaf.germ U x hxU).hom
  rw [← Scheme.Modules.nonvanishingLocus_hom_app eU s]
  exact (Scheme.Modules.nonvanishingLocus_unit (X := X) (U := ⊤) r).symm ▸ hx_basic

/-- The zero-locus ideal sheaf of a regular global section is an effective Cartier divisor. -/
private lemma isEffectiveCartier_zeroLocusIdealSheaf {X : Scheme.{u}} {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) :
    (L.zeroLocusIdealSheaf s).IsEffectiveCartier := by
  refine (Scheme.IdealSheafData.isEffectiveCartier_iff _).mpr fun x ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let U : X.affineOpens := ⟨U₀, hU₀⟩
  refine ⟨U, hxU, Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
    (L.obj.presheaf.map U.1.leTop.op s),
    hs.isSMulRegular_trivializationCoordinate t (homOfLE hUV),
    L.zeroLocusIdealSheaf_ideal_eq_span t U hUV s⟩

/-- The Picard class of the zero-locus ideal sheaf of a regular global section `s` of `L` is
`[L]⁻¹`. -/
private lemma mk_toInvertibleSheaf_zeroLocusIdealSheaf {X : Scheme.{u}} {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) :
    LineBundleClass.mk (isEffectiveCartier_zeroLocusIdealSheaf hs).toInvertibleSheaf =
      (LineBundleClass.mk L)⁻¹ := by
  have _ : Mono (L.dualEvaluationHom s) := L.isRegularSection_iff.mp hs
  rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨?_⟩
  rw [(isEffectiveCartier_zeroLocusIdealSheaf hs).toInvertibleSheaf_obj,
    L.zeroLocusIdealSheaf_def s]
  exact ((L.dualEvaluationHom s).imageIdealSheafIso).symm

/-- On a smooth projective `k`-scheme over a characteristic-zero field, every invertible sheaf is
the ratio of two effective Cartier divisors: `[L] = [I₁]⁻¹ * [I₂]`. -/
theorem exists_effectiveCartier_pair_of_isProjectiveOver (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    {n : ℕ} (ι : X ⟶ projectiveSpace k n) [IsClosedImmersion ι]
    (L : InvertibleSheaf X) :
    ∃ (I₁ I₂ : X.IdealSheafData) (hI₁ : I₁.IsEffectiveCartier) (hI₂ : I₂.IsEffectiveCartier),
      LineBundleClass.mk L =
        (LineBundleClass.mk hI₁.toInvertibleSheaf)⁻¹ *
          LineBundleClass.mk hI₂.toInvertibleSheaf := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  let e := (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (n + 1)))).symm
  let H_S : InvertibleSheaf (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Fin (n + 1) → k))) := ⟨Proj.twistingSheaf _ (1 : ℤ), inferInstance⟩
  have hH_S : (LineBundleClass.mk H_S).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k (Fin (n + 1) → k) Nat.one_pos
  let H_P : InvertibleSheaf (projectiveSpace k n) := (InvertibleSheaf.pullback e.hom).obj H_S
  have hH_P : (LineBundleClass.mk H_P).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact LineBundleClass.IsAmple.pullback_of_isClosedImmersion e.hom hH_S
  let H : InvertibleSheaf X := (InvertibleSheaf.pullback ι).obj H_P
  have hH : (LineBundleClass.mk H).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact LineBundleClass.IsAmple.pullback_of_isClosedImmersion ι hH_P
  obtain ⟨N₁, -, hN₁⟩ := hH.exists_forall_ge_isGloballyGenerated L
  obtain ⟨N₂, -, hN₂⟩ := hH.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
  let N := max N₁ N₂
  let M₁ := (InvertibleSheaf.npow H N).tensorProduct L
  let M₂ := (InvertibleSheaf.npow H N).tensorProduct (InvertibleSheaf.trivial X)
  have hM₁_gg : M₁.IsGloballyGenerated :=
    (hN₁ N (le_max_left _ _) M₁ (by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow])).1
  have hM₂_gg : M₂.IsGloballyGenerated :=
    (hN₂ N (le_max_right _ _) M₂ (by
      rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow])).1
  obtain ⟨s₁, hs₁⟩ := exists_isRegularSection_of_isGloballyGenerated k M₁ hM₁_gg
  obtain ⟨s₂, hs₂⟩ := exists_isRegularSection_of_isGloballyGenerated k M₂ hM₂_gg
  refine ⟨M₁.zeroLocusIdealSheaf s₁, M₂.zeroLocusIdealSheaf s₂,
    isEffectiveCartier_zeroLocusIdealSheaf hs₁, isEffectiveCartier_zeroLocusIdealSheaf hs₂, ?_⟩
  rw [mk_toInvertibleSheaf_zeroLocusIdealSheaf hs₁, mk_toInvertibleSheaf_zeroLocusIdealSheaf hs₂,
    inv_inv, LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_trivial, mul_one, mul_comm (LineBundleClass.mk (InvertibleSheaf.npow H N)),
    mul_inv_cancel_right]

/-- For a field extension `K₁ →+* K₂` with `CharZero K₁` and a smooth proper `K₁`-scheme `X`,
pullback on the Picard group `Pic(X) → Pic(Y)` is injective. -/
theorem lineBundleClass_eq_one_of_pullback_isPullback {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [CharZero K₁] [Algebra K₁ K₂] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K₁))] [Scheme.Over Y (Spec (.of K₂))]
    [Smooth (X ↘ Spec (.of K₁))] [IsProper (X ↘ Spec (.of K₁))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of K₂)) (X ↘ Spec (.of K₁))
      (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))))
    (M : InvertibleSheaf X) (hM : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M) = 1) :
    LineBundleClass.mk M = 1 := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K₁))
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K₁))
  have htriv_gg : (InvertibleSheaf.trivial Y).IsGloballyGenerated :=
    InvertibleSheaf.isGloballyGenerated_iff.mpr fun y ↦ by
      let one : Γ(𝟙_ Y.Modules, ⊤) := (1 : Γ(Y, ⊤))
      refine ⟨(InvertibleSheaf.trivialObjIsoUnit Y).inv.app ⊤ one, ?_⟩
      have hnv := Scheme.Modules.nonvanishingLocus_hom_app
        (InvertibleSheaf.trivialObjIsoUnit Y).symm one
      change (InvertibleSheaf.trivial Y).obj.nonvanishingLocus
        ((InvertibleSheaf.trivialObjIsoUnit Y).inv.app ⊤ one) = _ at hnv
      rw [hnv]
      have hunit := Scheme.Modules.nonvanishingLocus_unit (X := Y) (U := ⊤) (1 : Γ(Y, ⊤))
      rw [Scheme.basicOpen_one] at hunit
      exact hunit.symm ▸ Opens.mem_top y
  have hgg_pull : ((InvertibleSheaf.pullback g).obj M).IsGloballyGenerated := by
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hM.trans LineBundleClass.mk_trivial.symm)
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mpr htriv_gg
  have hgg_dual_pull : ((InvertibleSheaf.pullback g).obj M.dual).IsGloballyGenerated := by
    have hdual : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M.dual) = 1 := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
        ← LineBundleClass.pullbackHom_apply, map_inv, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_mk, hM, inv_one]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hdual.trans LineBundleClass.mk_trivial.symm)
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mpr htriv_gg
  obtain ⟨s, hs⟩ := exists_isRegularSection_of_isGloballyGenerated K₁ M
    (isGloballyGenerated_of_pullback_isPullback H hgg_pull)
  obtain ⟨t, ht⟩ := exists_isRegularSection_of_isGloballyGenerated K₁ M.dual
    (isGloballyGenerated_of_pullback_isPullback H hgg_dual_pull)
  let Is := M.zeroLocusIdealSheaf s
  let It := M.dual.zeroLocusIdealSheaf t
  have hIs : Is.IsEffectiveCartier := isEffectiveCartier_zeroLocusIdealSheaf hs
  have hIt : It.IsEffectiveCartier := isEffectiveCartier_zeroLocusIdealSheaf ht
  have hProd : (Is * It).IsEffectiveCartier := TauCeti.isEffectiveCartier_mul hIs hIt
  have htriv : LineBundleClass.mk hProd.divisorLineBundle = 1 := by
    rw [hProd.mk_divisorLineBundle, LineBundleClass.mk_toInvertibleSheaf_mul hIs hIt,
      mk_toInvertibleSheaf_zeroLocusIdealSheaf hs, mk_toInvertibleSheaf_zeroLocusIdealSheaf ht,
      ← LineBundleClass.inv_mk, inv_inv, inv_mul_cancel, inv_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (htriv.trans LineBundleClass.mk_trivial.symm)
  have hs₀ : (InvertibleSheaf.trivial X).IsRegularSection (e.hom.app ⊤ hProd.canonicalSection) :=
    (InvertibleSheaf.isRegularSection_iso_app_iff e hProd.canonicalSection).mpr
      hProd.isRegularSection_canonicalSection
  have htop : Is * It = ⊤ := by
    rw [← hProd.zeroLocusIdealSheaf_canonicalSection,
      ← InvertibleSheaf.zeroLocusIdealSheaf_iso_app e]
    exact zeroLocusIdealSheaf_eq_top_of_isRegularSection_trivial K₁ hs₀
  have hIs_top : Is = ⊤ := top_unique fun U ↦ by
    have hU : (Is * It).ideal U = ⊤ := by rw [htop]; rfl
    change ⊤ ≤ Is.ideal U
    rw [← hU, Is.ideal_mul It, Pi.mul_apply]
    exact Ideal.mul_le_left (I := Is.ideal U) (J := It.ideal U)
  have hmk : (LineBundleClass.mk M)⁻¹ = 1 := by
    rw [← mk_toInvertibleSheaf_zeroLocusIdealSheaf hs,
      LineBundleClass.mk_toInvertibleSheaf_congr hIs
        (Scheme.IdealSheafData.isEffectiveCartier_top X) hIs_top,
      LineBundleClass.mk_toInvertibleSheaf_top]
  exact inv_eq_one.mp hmk


end SmoothDescentAndDivisors

end AlgebraicGeometry.Kollar
