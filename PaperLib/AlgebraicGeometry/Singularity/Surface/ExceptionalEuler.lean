/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GoodResolution
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.CartierDivisor.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.CartierDivisor.Picard
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Cohomology and Euler Characteristics of Restricted Exceptional Sheaves

For a good resolution `R : GoodSurfaceResolution ι` of a normal complex surface singularity
`(X, o)`, this module establishes cohomology vanishing (`H^q = 0` for `q ≥ 2`),
finite-dimensionality over `ℂ`, and the Riemann–Roch Euler characteristic formula

$$\chi(\mathcal{O}_D(L)) = \chi(D) + (D \cdot L)$$

for every effective exceptional cycle `D ≥ 0` and every exceptional Weil divisor `L = E(l)` on
`R.resolution`. In particular, for `L = E(D)`,

$$\chi(\mathcal{O}_D(D)) = -\chi(-D).$$

## Main declarations

* `PaperLib.AlgebraicGeometry.cartierSheafIsoToWeilDivisor`: the Cartier-to-Weil divisor sheaf
  isomorphism `D.sheaf ≅ SchemeWeilDivisor.sheaf D.toWeilDivisor` on any normal Noetherian
  integral scheme, proved via algebraic Hartogs' principle (`IsNormalScheme`).
* `PaperLib.AlgebraicGeometry.isRegular_resolution`,
  `PaperLib.AlgebraicGeometry.topologicalKrullDim_resolution_eq_two`,
  `PaperLib.AlgebraicGeometry.uniqueFactorizationMonoid_stalk_resolution`: regularity, Krull
  dimension `2`, and local factoriality of `R.resolution`.
* `PaperLib.AlgebraicGeometry.subsingleton_cohomology_restrictedSheaf_of_two_le`,
  `PaperLib.AlgebraicGeometry.finiteDimensional_cohomology_restrictedSheaf`: vanishing in degrees
  `q ≥ 2` and finite-dimensionality over `ℂ` of `H^q(\widetilde{X}, \mathcal{O}_D(L))` for every
  effective exceptional cycle `D ≥ 0` and Weil divisor `L`.
* `PaperLib.AlgebraicGeometry.eulerChar_restrictedSheaf_eq_cycleEuler_add_inter`,
  `PaperLib.AlgebraicGeometry.eulerChar_restrictedSheaf_self_eq_neg_cycleEuler_neg`: exact
  Euler characteristic formulas `\chi(\mathcal{O}_D(E(l))) = \chi(D) + (D \cdot l)` and
  `\chi(\mathcal{O}_D(D)) = -\chi(-D)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, Chapter II, Proposition 6.11
  (Cartier and Weil divisors on locally factorial schemes) and Chapter V, Section 1.
* A. Némethi, *Normal Surface Singularities*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Vol. 74, Springer, 2022, Chapter 6 (Riemann–Roch on effective exceptional cycles).
-/

public section

open CategoryTheory Limits ZeroObject MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace PaperLib.AlgebraicGeometry

noncomputable section

section NormalCartierWeil

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

private lemma cartierSections_subset_toWeilDivisor (D : Scheme.CartierDivisor X) (U : X.Opens) :
    D.sections U ≤ SchemeWeilDivisor.sections D.toWeilDivisor U := by
  intro s hs
  apply SchemeWeilDivisor.mem_sections.mpr
  intro y hy
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  by_cases hq : Scheme.rationalFunctionsEquiv U s = 0
  · exact Or.inl hq
  right
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt (y : X)
  obtain ⟨V, hyV, hV⟩ := isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  let W : X.Opens := U ⊓ V
  have : Nonempty W := ⟨⟨y, hy, hyV⟩⟩
  let t := (Scheme.rationalFunctions X).presheaf.map
    (homOfLE inf_le_left : W ⟶ U).op s
  have ht : t ∈ D.sections W := sections_map (homOfLE inf_le_left) hs
  obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq
    (W := W) inf_le_right hV).mp ht
  have hqW : Scheme.rationalFunctionsEquiv W t = Scheme.rationalFunctionsEquiv U s :=
    Scheme.rationalFunctionsEquiv_map (homOfLE inf_le_left) s
  rw [hqW] at ha
  have hreg : 0 ≤ X.ord ((f : X.functionField) * Scheme.rationalFunctionsEquiv U s) y := by
    rw [← ha]
    exact Scheme.ord_germToFunctionField_nonneg a ⟨hy, hyV⟩
  have hcoeff := coeff_toWeilDivisor_eq_ord D y hyV f hV
  rw [X.ord_mul (Units.ne_zero f) hq, ← hcoeff] at hreg
  omega

private lemma toWeilDivisor_sections_subset (D : Scheme.CartierDivisor X) (U : X.Opens) :
    SchemeWeilDivisor.sections D.toWeilDivisor U ≤ D.sections U := by
  intro s hs
  apply mem_sections_iff_exists.mpr
  intro x hx
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
  let W : X.Opens := U ⊓ V
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty W := ⟨⟨x, hx, hxV⟩⟩
  have hord : ∀ y : CodimensionOnePoint X, (y : X) ∈ W →
      0 ≤ X.ord ((f : X.functionField) * Scheme.rationalFunctionsEquiv U s) y := by
    intro y hyW
    have hyU : (y : X) ∈ U := hyW.1
    have hyV : (y : X) ∈ V := hyW.2
    have : Nonempty V := ⟨⟨y, hyV⟩⟩
    by_cases hq : Scheme.rationalFunctionsEquiv U s = 0
    · simp [hq]
    have hbound := (SchemeWeilDivisor.mem_sections.mp hs y hyU).resolve_left hq
    have hcoeff := coeff_toWeilDivisor_eq_ord D y hyV f hV
    rw [hcoeff] at hbound
    rw [X.ord_mul (Units.ne_zero f) hq]
    omega
  obtain ⟨a, ha⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme
    (U := W) hord
  have hxW : x ∈ W := ⟨hx, hxV⟩
  refine ⟨f, hf, ⟨X.presheaf.germ W x hxW a, ?_⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hxW, ha]

/-- On any normal Noetherian integral scheme, a Cartier divisor and its associated Weil divisor
define the same subsheaf of rational functions. -/
theorem cartierSections_eq_toWeilDivisor (D : Scheme.CartierDivisor X) (U : X.Opens) :
    D.sections U = SchemeWeilDivisor.sections D.toWeilDivisor U :=
  le_antisymm (cartierSections_subset_toWeilDivisor D U) (toWeilDivisor_sections_subset D U)

/-- **Cartier–Weil sheaf comparison on a normal Noetherian integral scheme**: the Cartier divisor
sheaf `𝒪_X(D)` is canonically isomorphic to the Weil divisor sheaf `𝒪_X(D_Weil)`. -/
def cartierSheafIsoToWeilDivisor (D : Scheme.CartierDivisor X) :
    D.sheaf ≅ SchemeWeilDivisor.sheaf D.toWeilDivisor :=
  let φ := SchemeWeilDivisor.sheafι D.toWeilDivisor
  have hφ : ∀ (U : X.Opens) (s : Γ(SchemeWeilDivisor.sheaf D.toWeilDivisor, U)),
      Scheme.Modules.Hom.app φ U s ∈ D.sections U := fun U s ↦
    (cartierSections_eq_toWeilDivisor D U).symm ▸
      SchemeWeilDivisor.sheafι_app_mem D.toWeilDivisor U s
  have : IsIso (D.sheafLift φ hφ) :=
    D.isIso_sheafLift φ hφ
      (SchemeWeilDivisor.sheafι_app_injective D.toWeilDivisor)
      (fun U s hs ↦ ⟨SchemeWeilDivisor.sectionMk s
        ((cartierSections_eq_toWeilDivisor D U) ▸ hs), by
          exact SchemeWeilDivisor.sheafι_app_sectionMk s _⟩)
  (asIso (D.sheafLift φ hφ)).symm

@[reassoc (attr := simp)]
theorem cartierSheafIsoToWeilDivisor_inv_ι (D : Scheme.CartierDivisor X) :
    (cartierSheafIsoToWeilDivisor D).inv ≫ D.sheafι =
      SchemeWeilDivisor.sheafι D.toWeilDivisor := by
  simp [cartierSheafIsoToWeilDivisor, sheafLift_ι]

@[reassoc (attr := simp)]
theorem cartierSheafIsoToWeilDivisor_hom_ι (D : Scheme.CartierDivisor X) :
    (cartierSheafIsoToWeilDivisor D).hom ≫
      SchemeWeilDivisor.sheafι D.toWeilDivisor = D.sheafι := by
  calc
    _ = (cartierSheafIsoToWeilDivisor D).hom ≫
        ((cartierSheafIsoToWeilDivisor D).inv ≫ D.sheafι) := by
          rw [cartierSheafIsoToWeilDivisor_inv_ι]
    _ = D.sheafι := by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end NormalCartierWeil

section AbstractTensorRestriction

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

private def unitIsoSheafZero (Y : Scheme.{u}) [IsIntegral Y] :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅ (0 : Scheme.CartierDivisor Y).sheaf :=
  unitIsoSheafPrincipalCartierDivisor Y 1 ≪≫
    eqToIso (congrArg Scheme.CartierDivisor.sheaf (Scheme.principalCartierDivisor_one Y))

private lemma unitIsoSheafZero_inv_toRationalFunctions (Y : Scheme.{u}) [IsIntegral Y] :
    (unitIsoSheafZero Y).inv ≫ Scheme.toRationalFunctions Y =
      (0 : Scheme.CartierDivisor Y).sheafι := by
  have he (E F : Scheme.CartierDivisor Y) (h : E = F) :
      (eqToIso (congrArg Scheme.CartierDivisor.sheaf h)).inv ≫ E.sheafι = F.sheafι := by
    subst h
    simp
  have hp : (unitIsoSheafPrincipalCartierDivisor Y 1).inv ≫ Scheme.toRationalFunctions Y =
      (Scheme.principalCartierDivisor Y 1).sheafι :=
    (unitIsoSheafPrincipalCartierDivisor_inv_toRationalFunctions 1).trans <|
      (congrArg ((Scheme.principalCartierDivisor Y 1).sheafι ≫ ·)
        (Scheme.rationalFunctionsMul_one (X := Y))).trans (Category.comp_id _)
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) hp).trans (he _ _ (Scheme.principalCartierDivisor_one Y))

private def cartierTensorIso (D E : Scheme.CartierDivisor X) :
    D.sheaf ⊗ E.sheaf ≅ (D + E).sheaf :=
  SheafOfModules.tensorUnderlyingIso (R := X.sheaf) D.sheaf E.sheaf ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf D.sheaf E.sheaf).symm ≪≫
    tensorProductSheafIso D E

omit [AlgebraicGeometry.IsNoetherian X] [IsNormalScheme X] in
/-- Compatibility of `cartierTensorIso` with inclusion of `(-E).sheaf ↪ 0.sheaf` into rational
functions, via `SheafOfModules.tensorUnderlyingIso_naturality` and `sheafificationAdjunction`. -/
private lemma cartierTensorIso_incl_comm (D E : Scheme.CartierDivisor X) (hE : E.IsEffective) :
    let inclNeg : (-E).sheaf ⟶ (0 : Scheme.CartierDivisor X).sheaf :=
      (0 : Scheme.CartierDivisor X).sheafLift (-E).sheafι
        (fun U s ↦ hE.sections_neg_le_zero U ((-E).sheafι_app_mem U s))
    (D.sheaf ◁ inclNeg) ≫ (cartierTensorIso D 0).hom ≫ (D + 0).sheafι =
      (cartierTensorIso D (-E)).hom ≫ (D + -E).sheafι := by
  intro inclNeg
  let ℛ := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let DM : SheafOfModules ℛ := D.sheaf
  let EM : SheafOfModules ℛ := (-E).sheaf
  let ZM : SheafOfModules ℛ := (0 : Scheme.CartierDivisor X).sheaf
  let ratM : SheafOfModules ℛ := Scheme.rationalFunctions X
  let incM : EM ⟶ ZM := inclNeg
  let g0 : (PresheafOfModules.sheafification (𝟙 ℛ.obj)).obj (DM.val ⊗ ZM.val) ⟶ ratM :=
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf D.sheaf
        (0 : Scheme.CartierDivisor X).sheaf).inv ≫
      (tensorProductSheafIso D 0).hom ≫ (D + 0).sheafι
  let gE : (PresheafOfModules.sheafification (𝟙 ℛ.obj)).obj (DM.val ⊗ EM.val) ⟶ ratM :=
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf D.sheaf (-E).sheaf).inv ≫
      (tensorProductSheafIso D (-E)).hom ≫ (D + -E).sheafι
  have heq : (𝟙 DM ⊗ₘ incM) ≫ (DM.tensorUnderlyingIso ZM).hom ≫ g0 =
      (DM.tensorUnderlyingIso EM).hom ≫ gE := by
    rw [SheafOfModules.tensorUnderlyingIso_naturality_assoc (R := X.sheaf) (𝟙 DM) incM]
    congr 1
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 ℛ.obj)
    apply (adj.homEquiv (DM.val ⊗ EM.val) ratM).injective
    rw [adj.homEquiv_naturality_left]
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ ?_
    have hL :
        (((𝟙 DM.val ⊗ₘ incM.val) ≫ adj.homEquiv (DM.val ⊗ ZM.val) ratM g0).app U) (s ⊗ₜ t) =
        ((adj.homEquiv (DM.val ⊗ ZM.val) ratM g0).app U)
          (s ⊗ₜ Scheme.Modules.Hom.app inclNeg U.unop t) := by
      simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp]
      exact congrArg ((adj.homEquiv (DM.val ⊗ ZM.val) ratM g0).app U)
        (ModuleCat.MonoidalCategory.tensorHom_tmul (R := X.sheaf.obj.obj U)
          (𝟙 (DM.val.obj U)) (incM.val.app U) s t)
    have heval : ∀ (A B : Scheme.CartierDivisor X)
        (a : Γ(A.sheaf, U.unop)) (b : Γ(B.sheaf, U.unop)),
        ((adj.homEquiv
            ((A.sheaf : SheafOfModules ℛ).val ⊗ (B.sheaf : SheafOfModules ℛ).val) ratM
            ((TauCeti.SheafOfModules.tensorProductIso X.sheaf A.sheaf B.sheaf).inv ≫
              (tensorProductSheafIso A B).hom ≫ (A + B).sheafι)).app U) (a ⊗ₜ b) =
        Scheme.rationalFunctionsMulBilin X U.unop
          (Scheme.Modules.Hom.app A.sheafι U.unop a)
          (Scheme.Modules.Hom.app B.sheafι U.unop b) := fun A B a b ↦ by
      rw [adj.homEquiv_unit]
      exact (congrArg (Scheme.Modules.Hom.app (A + B).sheafι U.unop)
        (tensorProductSheafIso_hom_tmul A B U.unop a b)).trans
        (sheafι_app_sectionsMul A B U.unop a b)
    refine hL.trans ((heval D 0 s (Scheme.Modules.Hom.app inclNeg U.unop t)).trans ?_)
    refine Eq.trans ?_ (heval D (-E) s t).symm
    congr 1
    exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U.unop t) (sheafLift_ι _ _ _)
  rw [MonoidalCategory.id_tensorHom] at heq
  dsimp only [g0, gE, DM, EM, ZM, ratM, incM] at heq
  have hhom : ∀ A B : Scheme.CartierDivisor X,
      (cartierTensorIso A B).hom =
        (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) A.sheaf B.sheaf).hom ≫
          ((TauCeti.SheafOfModules.tensorProductIso X.sheaf A.sheaf B.sheaf).inv ≫
            (tensorProductSheafIso A B).hom) := fun _ _ ↦ rfl
  rw [hhom D 0, hhom D (-E)]
  exact heq

/-- For an effective Cartier ideal sheaf `I` with Cartier divisor `Dj = ofEffectiveCartier hI` and
any Cartier divisor `DL` on a normal Noetherian integral scheme `X`, the cokernel of the Weil
inclusion `𝒪(DL_Weil - Dj_Weil) ↪ 𝒪(DL_Weil)` is isomorphic to `i_* (i^* DL)`. -/
private def cokernelWeilSubIsoPushforwardPullback
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (DL : Scheme.CartierDivisor X)
    {L E : SchemeWeilDivisor X} (hDL : DL.toWeilDivisor = L)
    (hDj : (ofEffectiveCartier hI).toWeilDivisor = E) (hLE : L - E ≤ L) :
    cokernel (SchemeWeilDivisor.sheafHomOfLE hLE) ≅
      (Scheme.Modules.pushforward I.subschemeι).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj DL.toInvertibleSheaf).obj := by
  let Dj : Scheme.CartierDivisor X := ofEffectiveCartier hI
  have hDj_eff : Dj.IsEffective := isEffective_ofEffectiveCartier hI
  have hsub_weil : (DL + -Dj).toWeilDivisor = L - E := by
    rw [← toWeilDivisorHom_apply, map_add, map_neg, toWeilDivisorHom_apply,
      toWeilDivisorHom_apply, hDL, hDj, sub_eq_add_neg]
  have hzero_weil : (DL + 0).toWeilDivisor = L := by
    rw [add_zero, hDL]
  let unitM : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let ιI : I.sheaf ⟶ unitM := I.sheafι
  let eI : I.sheaf ≅ (-Dj).sheaf :=
    eqToIso (congrArg Scheme.IdealSheafData.sheaf
      (idealSheaf_isEffective_ofEffectiveCartier hI).symm) ≪≫ hDj_eff.idealSheafIso.symm
  let e0 : unitM ≅ (0 : Scheme.CartierDivisor X).sheaf := unitIsoSheafZero X
  let inclNeg : (-Dj).sheaf ⟶ (0 : Scheme.CartierDivisor X).sheaf :=
    (0 : Scheme.CartierDivisor X).sheafLift (-Dj).sheafι
      (fun U s ↦ hDj_eff.sections_neg_le_zero U ((-Dj).sheafι_app_mem U s))
  have hI_comm : ιI ≫ e0.hom = eI.hom ≫ inclNeg := by
    rw [← cancel_mono (0 : Scheme.CartierDivisor X).sheafι]
    have hL1 : (ιI ≫ e0.hom) ≫ (0 : Scheme.CartierDivisor X).sheafι =
        ιI ≫ Scheme.toRationalFunctions X := by
      exact (Category.assoc ιI e0.hom _).trans <|
        congrArg (ιI ≫ ·) <|
          (congrArg (e0.hom ≫ ·) (unitIsoSheafZero_inv_toRationalFunctions X).symm).trans <|
            (Category.assoc e0.hom e0.inv _).symm.trans <|
              (congrArg (· ≫ _) e0.hom_inv_id).trans (Category.id_comp _)
    have hR1 : (eI.hom ≫ inclNeg) ≫ (0 : Scheme.CartierDivisor X).sheafι =
        eI.hom ≫ (-Dj).sheafι := by
      rw [Category.assoc, sheafLift_ι]
    rw [hL1, hR1]
    have h1 : ∀ (J : X.IdealSheafData) (hJ : J = I),
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf hJ)).hom ≫ I.sheafι ≫
          Scheme.toRationalFunctions X = J.sheafι ≫ Scheme.toRationalFunctions X := by
      rintro J rfl; simp
    have h2 : eI.inv ≫ ιI ≫ Scheme.toRationalFunctions X = (-Dj).sheafι := by
      change (hDj_eff.idealSheafIso.hom ≫
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf
          (idealSheaf_isEffective_ofEffectiveCartier hI))).hom) ≫
        I.sheafι ≫ Scheme.toRationalFunctions X = (-Dj).sheafι
      rw [Category.assoc, h1 hDj_eff.idealSheaf (idealSheaf_isEffective_ofEffectiveCartier hI)]
      exact hDj_eff.idealSheafIso_hom_ι
    calc
      ιI ≫ Scheme.toRationalFunctions X
          = eI.hom ≫ eI.inv ≫ ιI ≫ Scheme.toRationalFunctions X := by simp
      _ = eI.hom ≫ (-Dj).sheafι := by rw [h2]
  let e₁ : DL.sheaf ⊗ I.sheaf ≅ SchemeWeilDivisor.sheaf (L - E) :=
    (curriedTensor X.Modules |>.obj DL.sheaf).mapIso eI ≪≫
      cartierTensorIso DL (-Dj) ≪≫
      cartierSheafIsoToWeilDivisor (DL + -Dj) ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf hsub_weil)
  let e₂ : DL.sheaf ⊗ unitM ≅ SchemeWeilDivisor.sheaf L :=
    (curriedTensor X.Modules |>.obj DL.sheaf).mapIso e0 ≪≫
      cartierTensorIso DL 0 ≪≫
      cartierSheafIsoToWeilDivisor (DL + 0) ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf hzero_weil)
  have heq_sheafι (D₁ D₂ : SchemeWeilDivisor X) (h : D₁ = D₂) :
      (eqToIso (congrArg SchemeWeilDivisor.sheaf h)).hom ≫ SchemeWeilDivisor.sheafι D₂ =
        SchemeWeilDivisor.sheafι D₁ := by
    subst h; simp
  have hsq : (DL.sheaf ◁ ιI) ≫ e₂.hom = e₁.hom ≫ SchemeWeilDivisor.sheafHomOfLE hLE := by
    rw [← cancel_mono (SchemeWeilDivisor.sheafι L)]
    have hwhisker : (DL.sheaf ◁ ιI) ≫ (DL.sheaf ◁ e0.hom) =
        (DL.sheaf ◁ eI.hom) ≫ (DL.sheaf ◁ inclNeg) := by
      rw [← MonoidalCategory.whiskerLeft_comp, hI_comm, MonoidalCategory.whiskerLeft_comp]
    have hL_side : (DL.sheaf ◁ ιI) ≫ e₂.hom ≫ SchemeWeilDivisor.sheafι L =
        (DL.sheaf ◁ eI.hom) ≫ (DL.sheaf ◁ inclNeg) ≫ (cartierTensorIso DL 0).hom ≫
          (DL + 0).sheafι := by
      dsimp only [e₂, Iso.trans_hom, Functor.mapIso_hom, curriedTensor_obj_map]
      rw [Category.assoc, Category.assoc, Category.assoc, heq_sheafι _ _ hzero_weil,
        cartierSheafIsoToWeilDivisor_hom_ι, ← Category.assoc (DL.sheaf ◁ ιI), hwhisker,
        Category.assoc]
    have hR_side : e₁.hom ≫ SchemeWeilDivisor.sheafHomOfLE hLE ≫ SchemeWeilDivisor.sheafι L =
        (DL.sheaf ◁ eI.hom) ≫ (cartierTensorIso DL (-Dj)).hom ≫ (DL + -Dj).sheafι := by
      dsimp only [e₁, Iso.trans_hom, Functor.mapIso_hom, curriedTensor_obj_map]
      rw [SchemeWeilDivisor.sheafHomOfLE_ι, Category.assoc, Category.assoc, Category.assoc,
        heq_sheafι _ _ hsub_weil, cartierSheafIsoToWeilDivisor_hom_ι]
    rw [Category.assoc, hL_side, Category.assoc, hR_side]
    congr 1
    exact cartierTensorIso_incl_comm DL Dj hDj_eff
  let eCok : cokernel (DL.sheaf ◁ ιI) ≅ cokernel (SchemeWeilDivisor.sheafHomOfLE hLE) :=
    cokernel.mapIso (DL.sheaf ◁ ιI) (SchemeWeilDivisor.sheafHomOfLE hLE) e₁ e₂ hsq
  let E_flf : FiniteLocallyFreeSheaf X :=
    (InvertibleSheaf.toFiniteLocallyFree X).obj DL.toInvertibleSheaf
  have hE_obj : E_flf.obj = DL.sheaf := by
    change ((InvertibleSheaf.toFiniteLocallyFree X).obj DL.toInvertibleSheaf).obj = DL.sheaf
    rw [ObjectProperty.ιOfLE_obj_obj, toInvertibleSheaf_obj]
  have : DL.sheaf.IsLocallyFree := hE_obj ▸ E_flf.property.1
  have : DL.sheaf.IsFinitePresentation := hE_obj ▸ E_flf.property.2
  have : DL.sheaf.IsFiniteType := inferInstance
  have hS := I.shortExact_tensor_toPushforwardSubscheme DL.sheaf
  let eTens : cokernel (DL.sheaf ◁ ιI) ≅
      DL.sheaf ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf) :=
    (colimit.isColimit _).coconePointUniqueUpToIso hS.gIsCokernel
  have hu : 𝟙_ I.subscheme.Modules = SheafOfModules.unit I.subscheme.ringCatSheaf :=
    TauCeti.SheafOfModules.tensorUnit_eq I.subscheme.sheaf
  let eProj :
      DL.sheaf ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf) ≅
      (Scheme.Modules.pushforward I.subschemeι).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj DL.toInvertibleSheaf).obj :=
    eqToIso (congrArg
        (DL.sheaf ⊗ (Scheme.Modules.pushforward I.subschemeι).obj ·) hu.symm) ≪≫
      eqToIso (congrArg (· ⊗ _) hE_obj.symm) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι E_flf ≪≫
      (Scheme.Modules.pushforward I.subschemeι).mapIso
        (eqToIso (by
          change ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj
            ((InvertibleSheaf.toFiniteLocallyFree X).obj DL.toInvertibleSheaf)).obj =
            ((InvertibleSheaf.pullback I.subschemeι).obj DL.toInvertibleSheaf).obj
          rw [FiniteLocallyFreeSheaf.pullback_obj_obj, ObjectProperty.ιOfLE_obj_obj,
            InvertibleSheaf.pullback_obj_obj]))
  exact eCok.symm ≪≫ eTens ≪≫ eProj

end AbstractTensorRestriction

section SingularCurveVanishing

universe u

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [hC : C.IsCurveOver k]

private lemma relativeDimensionLE_one_of_isCurveOver :
    RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
  (relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr
    (by rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k]; exact le_rfl)

omit [C.IsCurveOver k] in
private lemma subsingleton_cohomology_tensor_sheaf_iff_of_two_le
    (I : C.IdealSheafData) [IsFinite (I.subschemeι ≫ C ↘ Spec (.of k))]
    (M : InvertibleSheaf C) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (Scheme.Modules.Cohomology (M.obj ⊗ I.sheaf) n) ↔
      Subsingleton (Scheme.Modules.Cohomology M.obj n) := by
  let E := (InvertibleSheaf.toFixedRankOne C).obj M
  have hE : E.obj.obj = M.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let S : ShortComplex C.Modules :=
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft M.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme M.obj
  have : IsFinite (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsFinite (I.subschemeι ≫ C ↘ Spec (.of k)))
  have hsubX₃ (m : ℕ) (hm : 1 ≤ m) : Subsingleton (Scheme.Modules.Cohomology S.X₃ m) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨e⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite k
      ((FiniteLocallyFreeSheaf.FixedRank.pullback I.subschemeι).obj E)
    have hu : 𝟙_ I.subscheme.Modules = SheafOfModules.unit I.subscheme.ringCatSheaf :=
      TauCeti.SheafOfModules.tensorUnit_eq I.subscheme.sheaf
    let e₃ : S.X₃ ≅ (Scheme.Modules.pushforward I.subschemeι).obj
        (FiniteLocallyFreeSheaf.FixedRank.free I.subscheme 1).obj.obj :=
      eqToIso (congrArg
          (M.obj ⊗ (Scheme.Modules.pushforward I.subschemeι).obj ·) hu.symm) ≪≫
        eqToIso (congrArg (· ⊗ _) hE.symm) ≪≫
        FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι E.obj ≪≫
        (Scheme.Modules.pushforward I.subschemeι).mapIso
          (eqToIso (congrArg (·.obj)
              (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj I.subschemeι E).symm) ≪≫
            (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
              ((FiniteLocallyFreeSheaf.isConstantRank _ 1).ι.mapIso e))
    have hfree : Subsingleton (Scheme.Modules.Cohomology
        (FiniteLocallyFreeSheaf.FixedRank.free I.subscheme 1).obj.obj (m' + 1)) :=
      Scheme.Modules.subsingleton_cohomology_succ_of_isAffineHom (I.subscheme ↘ Spec (.of k)) _ m'
    have hpush : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward I.subschemeι).obj
          (FiniteLocallyFreeSheaf.FixedRank.free I.subscheme 1).obj.obj) (m' + 1)) :=
      (cohomologyPushforwardIso I.subschemeι _
        (m' + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e₃ (m' + 1)).subsingleton
  have h1 : Subsingleton (Scheme.Modules.Cohomology S.X₃ (n - 1)) := hsubX₃ (n - 1) (by omega)
  have h2 : Subsingleton (Scheme.Modules.Cohomology S.X₃ n) := hsubX₃ n (by omega)
  have hbij : Function.Bijective (Scheme.Modules.cohomologyMap S.f n) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦
      (Scheme.Modules.exact_cohomologyMap_cohomologyMap hS n y).mp (h2.elim _ _)⟩
    obtain ⟨z, rfl⟩ :=
      (Scheme.Modules.exact_cohomologyδ_cohomologyMap hS (n - 1) n (by omega) x).mp hx
    exact (congrArg _ (h1.elim z 0)).trans (map_zero _)
  let eUnit : S.X₂ ≅ M.obj :=
    eqToIso (congrArg (M.obj ⊗ ·)
      (TauCeti.SheafOfModules.tensorUnit_eq C.sheaf).symm) ≪≫ ρ_ M.obj
  have hX₂ : Subsingleton (Scheme.Modules.Cohomology S.X₂ n) ↔
      Subsingleton (Scheme.Modules.Cohomology M.obj n) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eUnit n).toEquiv.subsingleton_congr
  exact (Equiv.ofBijective _ hbij).subsingleton_congr.trans hX₂

include hC in
/-- **Grothendieck vanishing for any line bundle on a possibly singular proper integral curve**:
for any proper integral curve `C` over a field `k` and any invertible sheaf `L` on `C`,
`H^n(C, L) = 0` for all `n ≥ 2`. -/
private theorem subsingleton_cohomology_of_two_le_of_isCurveOver_invertible
    (L : InvertibleSheaf C) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Scheme.Modules.Cohomology L.obj n) := by
  have := Scheme.IsCurveOver.isNoetherian k C
  have := relativeDimensionLE_one_of_isCurveOver k (C := C)
  obtain ⟨E, F, hE, hF, hEF⟩ :=
    Scheme.CartierDivisor.exists_isEffective_toLineBundleClass_mul_inv_eq
      (Scheme.IsCurveOver.coheight_le_one (k := k)) (LineBundleClass.mk L)
  have htwist : ∀ (D : Scheme.CartierDivisor C) (hD : D.IsEffective) (a : LineBundleClass C),
      (∀ M : InvertibleSheaf C, LineBundleClass.mk M = a * D.toLineBundleClass →
          Subsingleton (Scheme.Modules.Cohomology M.obj n)) ↔
        (∀ M : InvertibleSheaf C, LineBundleClass.mk M = a →
          Subsingleton (Scheme.Modules.Cohomology M.obj n)) := by
    intro D hD a
    have hI := hD.isEffectiveCartier_sectionsIdealSheaf
    have : IsFinite (hD.sectionsIdealSheaf.subschemeι ≫ C ↘ Spec (.of k)) :=
      hI.isFinite_subschemeι_comp
    have key (M N : InvertibleSheaf C)
        (h : LineBundleClass.mk M = LineBundleClass.mk N * D.toLineBundleClass⁻¹) :
        Subsingleton (Scheme.Modules.Cohomology M.obj n) ↔
          Subsingleton (Scheme.Modules.Cohomology (N.obj ⊗ hD.sectionsIdealSheaf.sheaf) n) := by
      rw [← hD.mk_toInvertibleSheaf_sectionsIdealSheaf, ← LineBundleClass.mk_tensorProduct,
        LineBundleClass.mk_eq_mk_iff] at h
      obtain ⟨e⟩ := h
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
        (e ≪≫ InvertibleSheaf.tensorProductObjIso N hI.toInvertibleSheaf ≪≫
          eqToIso (by rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]))
        n).toEquiv.subsingleton_congr
    constructor
    · intro h M hM
      obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective (a * D.toLineBundleClass)
      refine (key M N (by rw [hN, hM, mul_inv_cancel_right])).mpr ?_
      exact (subsingleton_cohomology_tensor_sheaf_iff_of_two_le k
        hD.sectionsIdealSheaf N hn).mpr (h N hN)
    · intro h M hM
      refine (subsingleton_cohomology_tensor_sheaf_iff_of_two_le k
        hD.sectionsIdealSheaf M hn).mp ?_
      exact (key (M.tensorProduct hI.toInvertibleSheaf) M (by
        rw [LineBundleClass.mk_tensorProduct, hD.mk_toInvertibleSheaf_sectionsIdealSheaf])).mp
        (h (M.tensorProduct hI.toInvertibleSheaf) (by
          rw [LineBundleClass.mk_tensorProduct, hD.mk_toInvertibleSheaf_sectionsIdealSheaf,
            hM, mul_inv_cancel_right]))
  have h₁ : ∀ M : InvertibleSheaf C, LineBundleClass.mk M = 1 →
      Subsingleton (Scheme.Modules.Cohomology M.obj n) := by
    intro M hM
    rw [← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff] at hM
    obtain ⟨e⟩ := hM
    have := Scheme.Modules.subsingleton_cohomology_trivial_of_two_le_of_isCurveOver k
      (X := C) n hn
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e n).toEquiv.subsingleton_congr.mpr
      inferInstance
  have h₂ := (htwist F hF F.toLineBundleClass⁻¹).mp (by rwa [inv_mul_cancel])
  have h₃ := (htwist E hE F.toLineBundleClass⁻¹).mpr h₂
  exact h₃ L (by rw [← hEF, mul_comm])

end SingularCurveVanishing

section ThirdIsoCokernel

private lemma subsingleton_cohomology_of_isZero {X : Scheme.{0}} {M : X.Modules}
    (hM : IsZero M) (q : ℕ) : Subsingleton (Scheme.Modules.Cohomology M q) := by
  refine subsingleton_iff.mpr fun x y ↦ ?_
  have h01 : (0 : M ⟶ M) = 𝟙 M := hM.eq_of_src 0 (𝟙 M)
  have hx (a : Scheme.Modules.Cohomology M q) : a = 0 := by
    have h1 := congrArg (fun φ : M ⟶ M ↦ Scheme.Modules.cohomologyMapLinear φ q a) h01
    rw [Scheme.Modules.cohomologyMapLinear_id, LinearMap.id_apply] at h1
    have h0 : Scheme.Modules.cohomologyMapLinear (0 : M ⟶ M) q a = 0 := by
      have hz : Scheme.Modules.cohomologyMapLinear (0 : M ⟶ M) q =
          Scheme.Modules.cohomologyMapLinear (0 + 0 : M ⟶ M) q := by simp
      rw [Scheme.Modules.cohomologyMapLinear_add] at hz
      have hza := congrArg (fun f ↦ f a) hz
      simp only [LinearMap.add_apply] at hza
      exact left_eq_add.mp hza
    exact h1.symm.trans h0
  rw [hx x, hx y]

/-- **Third isomorphism short exact sequence for cokernels of composable monomorphisms**:
given monomorphisms `f : A ⟶ B` and `g : B ⟶ C` in an abelian category, the canonical sequence
`0 ⟶ cokernel f ⟶ cokernel (f ≫ g) ⟶ cokernel g ⟶ 0` is short exact. -/
private def cokernelCompShortComplex {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
    {A B C : 𝒜} (f : A ⟶ B) (g : B ⟶ C) : ShortComplex 𝒜 :=
  ShortComplex.mk
    (cokernel.desc f (g ≫ cokernel.π (f ≫ g)) (by rw [← Category.assoc, cokernel.condition]))
    (cokernel.desc (f ≫ g) (cokernel.π g)
      (by rw [Category.assoc, cokernel.condition, comp_zero]))
    (by
      apply coequalizer.hom_ext
      simp only [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.condition,
        comp_zero])

private lemma cokernelCompShortComplex_shortExact {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
    {A B C : 𝒜} (f : A ⟶ B) (g : B ⟶ C) [Mono g] :
    (cokernelCompShortComplex f g).ShortExact := by
  let M₁ : ShortComplex 𝒜 := ShortComplex.mk (𝟙 A) (0 : A ⟶ 0) (by simp)
  let M₂ : ShortComplex 𝒜 := ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
  have hM₂ : M₂.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel g) inferInstance inferInstance
  have hM₁ : M₁.Exact :=
    (M₁.exact_iff_epi rfl).mpr (by change Epi (𝟙 A); infer_instance)
  have : Epi M₁.g := by
    change Epi (0 : A ⟶ 0)
    exact epi_of_target_iso_zero _ (Iso.refl _)
  let v : M₁ ⟶ M₂ :=
    { τ₁ := f
      τ₂ := f ≫ g
      τ₃ := 0
      comm₁₂ := by simp [M₁, M₂]
      comm₂₃ := by simp [M₁, M₂, Category.assoc, cokernel.condition] }
  have : Mono v.τ₃ := by
    change Mono (0 : (0 : 𝒜) ⟶ cokernel g)
    exact mono_of_source_iso_zero _ (Iso.refl _)
  let π : M₂ ⟶ cokernelCompShortComplex f g :=
    { τ₁ := cokernel.π f
      τ₂ := cokernel.π (f ≫ g)
      τ₃ := 𝟙 (cokernel g)
      comm₁₂ := by simp [M₂, cokernelCompShortComplex]
      comm₂₃ := by simp [M₂, cokernelCompShortComplex] }
  have hw : v ≫ π = 0 := by
    ext
    · change f ≫ cokernel.π f = 0; exact cokernel.condition f
    · change (f ≫ g) ≫ cokernel.π (f ≫ g) = 0; exact cokernel.condition (f ≫ g)
  have hcolim : IsColimit (CokernelCofork.ofπ π hw) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun {S} s hs ↦ ?_) (fun {S} s hs ↦ ?_)
      (fun {S} s hs m hm ↦ ?_)
    · have hs₁ : f ≫ s.τ₁ = 0 := congrArg ShortComplex.Hom.τ₁ hs
      have hs₂ : (f ≫ g) ≫ s.τ₂ = 0 := congrArg ShortComplex.Hom.τ₂ hs
      refine
        { τ₁ := cokernel.desc f s.τ₁ hs₁
          τ₂ := cokernel.desc (f ≫ g) s.τ₂ hs₂
          τ₃ := s.τ₃
          comm₁₂ := by
            apply coequalizer.hom_ext
            dsimp only [cokernelCompShortComplex]
            rw [cokernel.π_desc_assoc, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
            exact s.comm₁₂
          comm₂₃ := by
            apply coequalizer.hom_ext
            dsimp only [cokernelCompShortComplex]
            rw [cokernel.π_desc_assoc, cokernel.π_desc_assoc]
            exact s.comm₂₃ }
    · refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
      · exact cokernel.π_desc f s.τ₁ (congrArg ShortComplex.Hom.τ₁ hs)
      · exact cokernel.π_desc (f ≫ g) s.τ₂ (congrArg ShortComplex.Hom.τ₂ hs)
      · exact Category.id_comp s.τ₃
    · refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
      · apply coequalizer.hom_ext
        have h1 : cokernel.π f ≫ m.τ₁ = s.τ₁ := congrArg ShortComplex.Hom.τ₁ hm
        exact h1.trans (cokernel.π_desc f s.τ₁ (congrArg ShortComplex.Hom.τ₁ hs)).symm
      · apply coequalizer.hom_ext
        have h2 : cokernel.π (f ≫ g) ≫ m.τ₂ = s.τ₂ := congrArg ShortComplex.Hom.τ₂ hm
        exact h2.trans
          (cokernel.π_desc (f ≫ g) s.τ₂ (congrArg ShortComplex.Hom.τ₂ hs)).symm
      · have h3 : 𝟙 (cokernel g) ≫ m.τ₃ = s.τ₃ := congrArg ShortComplex.Hom.τ₃ hm
        exact (Category.id_comp _).symm.trans h3
  exact ShortComplex.ShortExact.of_isColimit_cokernelCofork hM₂ hM₁ v π hw hcolim

end ThirdIsoCokernel

section GoodResolutionGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : AlgebraicGeometry.GoodSurfaceResolution ι)

/-- `R.resolution` is a regular scheme (being smooth over `Spec ℂ`). -/
theorem isRegular_resolution : TauCeti.AlgebraicGeometry.IsRegular R.resolution :=
  TauCeti.AlgebraicGeometry.IsRegular.of_smooth (R.resolution ↘ Spec (.of ℂ))

/-- The affine base surface `R.base` has topological Krull dimension `2`. -/
theorem topologicalKrullDim_base_eq_two : topologicalKrullDim R.base = 2 := by
  have he : topologicalKrullDim R.base = topologicalKrullDim (Spec Γ(R.base, ⊤)) :=
    R.base.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  rw [he]
  change topologicalKrullDim (PrimeSpectrum Γ(R.base, ⊤)) = 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, R.ringKrullDim_base]

/-- The good resolution `R.resolution` has topological Krull dimension `2`. -/
theorem topologicalKrullDim_resolution_eq_two : topologicalKrullDim R.resolution = 2 := by
  have hbir : R.resolution.Birational R.base :=
    IsModification.birational R.morphism
  rw [Scheme.Birational.topologicalKrullDim_eq_of_locallyOfFiniteType hbir
    (R.resolution ↘ Spec (.of ℂ)) (R.base ↘ Spec (.of ℂ)),
    topologicalKrullDim_base_eq_two R]

/-- Every point of `R.resolution` has codimension at most `2`. -/
theorem coheight_le_two_resolution (x : R.resolution) : Order.coheight x ≤ 2 := by
  have h : (Order.coheight x : WithBot ℕ∞) ≤ (2 : ℕ∞) :=
    (TauCeti.coheight_le_topologicalKrullDim x).trans
      (topologicalKrullDim_resolution_eq_two R).le
  exact WithBot.coe_le_coe.mp h

/-- Every local ring of `R.resolution` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_stalk_resolution (x : R.resolution) :
    UniqueFactorizationMonoid (R.resolution.presheaf.stalk x) :=
  have := isRegular_resolution R
  TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk x
    (coheight_le_two_resolution R x)

/-- The vanishing ideal sheaf of the `j`-th irreducible exceptional curve `E_j`. -/
def exceptionalCurveIdeal (j : ι) : R.resolution.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {(R.exceptionalPoint j).1}, isClosed_closure⟩

/-- The `j`-th irreducible exceptional curve `E_j` with its reduced induced subscheme structure. -/
def exceptionalCurve (j : ι) : Scheme.{0} :=
  (exceptionalCurveIdeal R j).subscheme

/-- The closed immersion `E_j ↪ \widetilde{X}`. -/
def exceptionalCurveι (j : ι) : exceptionalCurve R j ⟶ R.resolution :=
  (exceptionalCurveIdeal R j).subschemeι

private lemma isEffectiveCartier_exceptionalCurveIdeal (j : ι) :
    (exceptionalCurveIdeal R j).IsEffectiveCartier :=
  have := isRegular_resolution R
  Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
    (coheight_le_two_resolution R) (R.exceptionalPoint j).2

private lemma isIntegral_exceptionalCurve (j : ι) : IsIntegral (exceptionalCurve R j) :=
  Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton
    (R.exceptionalPoint j).1

private lemma isProper_exceptionalCurve (j : ι) :
    let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
      ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
    IsProper (exceptionalCurve R j ↘ Spec (.of ℂ)) := by
  let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
    ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
  let E := exceptionalCurve R j
  let ιE : E ⟶ R.resolution := exceptionalCurveι R j
  have : IsIntegral E := isIntegral_exceptionalCurve R j
  have : IsClosedImmersion ιE :=
    inferInstanceAs (IsClosedImmersion (exceptionalCurveIdeal R j).subschemeι)
  let g : E ⟶ Spec Γ(R.base, ⊤) := ιE ≫ R.morphism ≫ R.base.isoSpec.hom
  let p : Spec Γ(R.base, ⊤) := R.base.isoSpec.hom R.singularity
  have hp_closed : IsClosed ({p} : Set (Spec Γ(R.base, ⊤))) := by
    have hcl := R.singularity_isClosed
    have himg : R.base.isoSpec.hom '' ({R.singularity} : Set R.base) = {p} :=
      Set.image_singleton
    rw [← himg]
    exact R.base.isoSpec.hom.homeomorph.isClosedEmbedding.isClosedMap _ hcl
  have hp_max : p.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp_closed
  have hrange : Set.range ιE = closure {(R.exceptionalPoint j).1} := by
    change Set.range (exceptionalCurveIdeal R j).subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, exceptionalCurveIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hgen_img : ιE (genericPoint E) = (R.exceptionalPoint j).1 := by
    have hcl_gen : closure {ιE (genericPoint E)} = closure {(R.exceptionalPoint j).1} := by
      have h1 : closure (ιE '' {genericPoint E}) = Set.range ιE := by
        rw [← Set.image_univ, ← genericPoint_closure (α := E)]
        exact ιE.isClosedEmbedding.closure_image_eq _
      simpa only [Set.image_singleton] using h1.trans hrange
    exact (isGenericPoint_def.mpr hcl_gen).eq
      (isGenericPoint_closure (x := (R.exceptionalPoint j).1))
  have hg_gen : g (genericPoint E) = p := by
    simp only [g, p, Scheme.Hom.comp_apply, hgen_img, R.exceptionalPoint_mapsTo]
  have hker : p.asIdeal ≤
      RingHom.ker ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv ≫ g.appTop).hom := by
    intro a ha
    rw [RingHom.mem_ker]
    refine E.germToFunctionField_injective ⊤ ?_
    rw [map_zero, ← E.algebraMap_germ_eq_germToFunctionField (Scheme.genericPoint_mem ⊤)]
    have hloc : IsLocalHom (g.stalkMap (genericPoint E)).hom := inferInstance
    have hgerm_eq :
        E.presheaf.germ ⊤ (genericPoint E) (Scheme.genericPoint_mem ⊤)
          (((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv ≫ g.appTop).hom a) =
        (g.stalkMap (genericPoint E)).hom
          ((Spec Γ(R.base, ⊤)).presheaf.germ ⊤ (g (genericPoint E))
            (by trivial) ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a)) := by
      have hnat := g.germ_stalkMap (⊤ : (Spec Γ(R.base, ⊤)).Opens)
        (genericPoint E) (by trivial)
      exact congrArg
        (fun φ ↦ φ.hom ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a))
        hnat.symm
    have hmem_max :
        (Spec Γ(R.base, ⊤)).presheaf.germ ⊤ (g (genericPoint E)) (by trivial)
          ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a) ∈
          IsLocalRing.maximalIdeal
            ((Spec Γ(R.base, ⊤)).presheaf.stalk (g (genericPoint E))) := by
      rw [hg_gen]
      let p' : PrimeSpectrum.Top Γ(R.base, ⊤) := p
      let 𝒪 := AlgebraicGeometry.structurePresheafInCommRingCat Γ(R.base, ⊤)
      have hgerm :
          ((Spec Γ(R.base, ⊤)).presheaf.germ ⊤ p' trivial).hom
            ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a) =
          algebraMap Γ(R.base, ⊤) (𝒪.stalk p') a :=
        congrArg (fun φ ↦ φ.hom a) (StructureSheaf.algebraMap_germ ⊤ p' trivial)
      change ((Spec Γ(R.base, ⊤)).presheaf.germ ⊤ p' trivial).hom
          ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a) ∈
        IsLocalRing.maximalIdeal ((Spec Γ(R.base, ⊤)).presheaf.stalk p')
      rw [hgerm]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (𝒪.stalk p') p'.asIdeal a
        (h := inferInstanceAs (IsLocalRing ((Spec Γ(R.base, ⊤)).presheaf.stalk p')))).mpr ha
    have hstalk_zero :
        (g.stalkMap (genericPoint E)).hom
          ((Spec Γ(R.base, ⊤)).presheaf.germ ⊤ (g (genericPoint E))
            (by trivial) ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a)) = 0 := by
      have hmem' : (g.stalkMap (genericPoint E)).hom
          ((Spec Γ(R.base, ⊤)).presheaf.germ ⊤ (g (genericPoint E))
            (by trivial) ((Scheme.ΓSpecIso Γ(R.base, ⊤)).inv.hom a)) ∈
          IsLocalRing.maximalIdeal (E.presheaf.stalk (genericPoint E)) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem_max ⊢
        exact fun hu ↦ hmem_max (isUnit_of_map_unit (g.stalkMap (genericPoint E)).hom _ hu)
      have hbot : IsLocalRing.maximalIdeal (E.presheaf.stalk (genericPoint E)) = ⊥ :=
        IsLocalRing.maximalIdeal_eq_bot
      rwa [hbot, Ideal.mem_bot] at hmem'
    rw [hgerm_eq, hstalk_zero, map_zero]
  let q : E ⟶ Spec (.of (Γ(R.base, ⊤) ⧸ p.asIdeal)) := g.liftQuotient p.asIdeal hker
  let incl : Spec (.of (Γ(R.base, ⊤) ⧸ p.asIdeal)) ⟶ Spec Γ(R.base, ⊤) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal))
  have hfac : q ≫ incl = g := g.liftQuotient_comp p.asIdeal hker
  have : IsClosedImmersion incl :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsProper g := inferInstance
  have : IsProper (q ≫ incl) := hfac.symm ▸ inferInstance
  have : IsProper q := IsProper.of_comp q incl
  -- `Γ(R.base, ⊤) ⧸ p.asIdeal` is finitely generated over `ℂ` and a field, hence finite.
  have hbase_fin :
      IsProper (Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk p.asIdeal).comp
          (Scheme.Modules.baseRingToGlobalSections ℂ R.base))) :
        Spec (.of (Γ(R.base, ⊤) ⧸ p.asIdeal)) ⟶ Spec (.of ℂ)) ∧
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal)) :
        Spec (.of (Γ(R.base, ⊤) ⧸ p.asIdeal)) ⟶ Spec Γ(R.base, ⊤)) ≫
          R.base.isoSpec.inv ≫ (R.base ↘ Spec (.of ℂ)) =
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk p.asIdeal).comp
            (Scheme.Modules.baseRingToGlobalSections ℂ R.base))) := by
    obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = R.base.isoSpec.inv ≫ R.base ↘ Spec (.of ℂ) :=
      ⟨_, Spec.map_preimage _⟩
    have hφ_eq : φ.hom = Scheme.Modules.baseRingToGlobalSections ℂ R.base := by
      ext c
      have h1 := congrArg (fun f : Spec Γ(R.base, ⊤) ⟶ Spec (.of ℂ) ↦
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫
          (Scheme.ΓSpecIso Γ(R.base, ⊤)).hom).hom c) hφ
      rw [Scheme.Modules.baseRingToGlobalSections_apply ℂ R.base c]
      have hiso : R.base.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(R.base, ⊤)).hom = 𝟙 _ := by
        have hhom : R.base.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(R.base, ⊤)).hom :=
          Scheme.toSpecΓ_appTop R.base
        rw [← hhom, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
      have hspec :
          (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map φ).appTop ≫
            (Scheme.ΓSpecIso Γ(R.base, ⊤)).hom = φ := by
        simp
      rw [hspec] at h1
      rw [h1]
      change (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (R.base ↘ Spec (.of ℂ)).appTop) ≫
          (R.base.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(R.base, ⊤)).hom)).hom c = _
      rw [hiso, Category.comp_id]
      rfl
    have hft_base : (Scheme.Modules.baseRingToGlobalSections ℂ R.base).FiniteType := by
      have : LocallyOfFiniteType (R.base.isoSpec.inv ≫ R.base ↘ Spec (.of ℂ)) := inferInstance
      have hft : φ.hom.FiniteType :=
        (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp
          (hφ ▸ inferInstance)
      exact hφ_eq ▸ hft
    have hft_comp : ((Ideal.Quotient.mk p.asIdeal).comp
        (Scheme.Modules.baseRingToGlobalSections ℂ R.base)).FiniteType :=
      (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hft_base
    have hfin_of_ft : ∀ {K : Type} [Field K] [Algebra ℂ K],
        (algebraMap ℂ K).FiniteType → (algebraMap ℂ K).Finite := fun {K} _ _ hft ↦ by
      have : Algebra.FiniteType ℂ K := (RingHom.finiteType_algebraMap (B := K)).mp hft
      exact (RingHom.finite_algebraMap (A := ℂ) (B := K)).mpr
        (finite_of_finite_type_of_isJacobsonRing ℂ K)
    have hfin_hom : ((Ideal.Quotient.mk p.asIdeal).comp
        (Scheme.Modules.baseRingToGlobalSections ℂ R.base)).Finite :=
      @hfin_of_ft (Γ(R.base, ⊤) ⧸ p.asIdeal) (Ideal.Quotient.field p.asIdeal)
        ((Ideal.Quotient.mk p.asIdeal).comp
          (Scheme.Modules.baseRingToGlobalSections ℂ R.base)).toAlgebra hft_comp
    have : IsFinite (Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk p.asIdeal).comp
          (Scheme.Modules.baseRingToGlobalSections ℂ R.base)))) :=
      (IsFinite.SpecMap_iff _).mpr hfin_hom
    refine ⟨inferInstance, ?_⟩
    rw [← hφ, ← Spec.map_comp]
    congr 1
    ext c
    exact congrArg (Ideal.Quotient.mk p.asIdeal) (congrArg (fun f : ℂ →+* _ ↦ f c) hφ_eq)
  let πpt : Spec (.of (Γ(R.base, ⊤) ⧸ p.asIdeal)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom
      ((Ideal.Quotient.mk p.asIdeal).comp
        (Scheme.Modules.baseRingToGlobalSections ℂ R.base)))
  have : IsProper πpt := hbase_fin.1
  have hcomp_eq : q ≫ πpt = E ↘ Spec (.of ℂ) := by
    have hbase : incl ≫ R.base.isoSpec.inv ≫ (R.base ↘ Spec (.of ℂ)) = πpt := hbase_fin.2
    have hmor_over : R.morphism ≫ (R.base ↘ Spec (.of ℂ)) = R.resolution ↘ Spec (.of ℂ) :=
      (Scheme.Hom.isOver_iff (S := Spec (.of ℂ))).mp inferInstance
    calc
      q ≫ πpt = q ≫ incl ≫ R.base.isoSpec.inv ≫ (R.base ↘ Spec (.of ℂ)) := by
          rw [hbase]
      _ = g ≫ R.base.isoSpec.inv ≫ (R.base ↘ Spec (.of ℂ)) := by
          rw [← Category.assoc, hfac]
      _ = ιE ≫ R.morphism ≫ (R.base ↘ Spec (.of ℂ)) := by simp [g, Category.assoc]
      _ = ιE ≫ (R.resolution ↘ Spec (.of ℂ)) := by rw [hmor_over]
      _ = E ↘ Spec (.of ℂ) := rfl
  change IsProper (E ↘ Spec (.of ℂ))
  rw [← hcomp_eq]
  infer_instance

private lemma topologicalKrullDim_exceptionalCurve_eq_one (j : ι) :
    topologicalKrullDim (exceptionalCurve R j) = 1 := by
  let E := exceptionalCurve R j
  let ιE : E ⟶ R.resolution := exceptionalCurveι R j
  have : IsIntegral E := isIntegral_exceptionalCurve R j
  have : IsClosedImmersion ιE :=
    inferInstanceAs (IsClosedImmersion (exceptionalCurveIdeal R j).subschemeι)
  have hrange : Set.range ιE = closure {(R.exceptionalPoint j).1} := by
    change Set.range (exceptionalCurveIdeal R j).subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, exceptionalCurveIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  -- Upper bound `dim E ≤ 1` from `IsInducing.topologicalKrullDim_add_one_le`.
  have hnot_dense : ¬DenseRange ιE := by
    intro hd
    have hcl : closure (Set.range ιE) = Set.univ := hd.closure_eq
    rw [hrange, closure_closure] at hcl
    have hgen : IsGenericPoint (R.exceptionalPoint j).1 (Set.univ : Set R.resolution) :=
      isGenericPoint_def.mpr hcl
    have heq : (R.exceptionalPoint j).1 = genericPoint R.resolution :=
      hgen.eq (genericPoint_spec R.resolution)
    have h0 : Order.coheight (R.exceptionalPoint j).1 = 0 := by
      rw [heq, Order.coheight_eq_zero]
      exact Scheme.isMax_genericPoint
    exact absurd ((R.exceptionalPoint j).2.symm.trans h0) (by decide)
  have hadd : topologicalKrullDim E + 1 ≤ topologicalKrullDim R.resolution :=
    ιE.isClosedEmbedding.isInducing.topologicalKrullDim_add_one_le hnot_dense
  rw [topologicalKrullDim_resolution_eq_two R] at hadd
  have hle : topologicalKrullDim E ≤ 1 := by
    cases hE : topologicalKrullDim E with
    | bot => exact bot_le
    | coe n =>
        rw [hE] at hadd
        have hadd' : n + 1 ≤ 2 := WithBot.coe_le_coe.mp hadd
        have hn : n ≤ 1 := (ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp hadd'
        exact WithBot.coe_le_coe.mpr hn
  -- Lower bound `1 ≤ dim E`: `(R.exceptionalPoint j).1` is NOT closed in `R.resolution`.
  have hge : (1 : WithBot ℕ∞) ≤ topologicalKrullDim E := by
    by_contra hlt
    push Not at hlt
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim E :=
      (WithBot.coe_le_coe.mpr (zero_le : (0 : ℕ∞) ≤ _)).trans
        (TauCeti.coheight_le_topologicalKrullDim (genericPoint E))
    have hdim0 : topologicalKrullDim E = 0 :=
      le_antisymm (ENat.WithBot.lt_add_one_iff (m := 0).mp (by simpa using hlt)) h0
    have hsub : Subsingleton E :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hdim0
    have hclosed_pt : IsClosed ({(R.exceptionalPoint j).1} : Set R.resolution) := by
      have hcl_eq : closure {(R.exceptionalPoint j).1} = {(R.exceptionalPoint j).1} := by
        refine Set.Subset.antisymm ?_ subset_closure
        intro y hy
        rw [← hrange] at hy
        obtain ⟨z, rfl⟩ := hy
        have hgen_mem : (R.exceptionalPoint j).1 ∈ Set.range ιE :=
          hrange ▸ subset_closure (Set.mem_singleton _)
        obtain ⟨w, hw⟩ := hgen_mem
        rw [Subsingleton.elim z w, hw]
        rfl
      rw [← hcl_eq]
      exact isClosed_closure
    have hdim_stalk :=
      TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (R.resolution ↘ Spec (.of ℂ)) hclosed_pt
    rw [ringKrullDim_stalk_eq_coheight, (R.exceptionalPoint j).2,
      topologicalKrullDim_resolution_eq_two R] at hdim_stalk
    exact absurd hdim_stalk (by decide)
  exact le_antisymm hle hge

/-- Each irreducible exceptional curve `E_j` is a proper integral curve over `ℂ`. -/
theorem isCurveOver_exceptionalCurve (j : ι) :
    let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
      ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
    (exceptionalCurve R j).IsCurveOver ℂ := by
  let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
    ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
  exact (Scheme.isCurveOver_iff (k := ℂ)).mpr
    ⟨isIntegral_exceptionalCurve R j, isProper_exceptionalCurve R j,
      topologicalKrullDim_exceptionalCurve_eq_one R j⟩

end GoodResolutionGeometry

section InductiveEulerCharacteristic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : AlgebraicGeometry.GoodSurfaceResolution ι)

/-- Sum of positive coordinates of an effective cycle, used as the induction measure. -/
private def cycleWeight (D : ExceptionalCycle ι) : ℕ :=
  ∑ j : ι, (D j).toNat

omit [DecidableEq ι] in
private lemma cycleWeight_eq_zero_iff {D : ExceptionalCycle ι}
    (hD : 0 ≤ D) : cycleWeight D = 0 ↔ D = 0 := by
  simp only [cycleWeight, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h
    ext j
    have hj0 : 0 ≤ D j := hD j
    have hj := h j
    change D j = 0
    omega
  · rintro rfl j
    simp

private lemma exists_sub_basisCycle_of_pos {D : ExceptionalCycle ι} (hD : 0 ≤ D)
    (hpos : D ≠ 0) :
    ∃ j : ι, 0 ≤ D - basisCycle j ∧ cycleWeight (D - basisCycle j) + 1 = cycleWeight D := by
  have hex : ∃ j : ι, 0 < D j := by
    by_contra hall
    push Not at hall
    apply hpos
    ext j
    exact le_antisymm (hall j) (hD j)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun k ↦ ?_, ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      change (0 : ℤ) ≤ D k - basisCycle k k
      simp only [basisCycle_def, Pi.single_eq_same]
      omega
    · change (0 : ℤ) ≤ D k - basisCycle j k
      simp only [basisCycle_def, Pi.single_eq_of_ne hkj, sub_zero]
      exact hD k
  · have hterm (k : ι) :
        ((D - basisCycle j) k).toNat + (if k = j then 1 else 0) = (D k).toNat := by
      by_cases hkj : k = j
      · subst hkj
        simp only [Pi.sub_apply, basisCycle_def, Pi.single_eq_same, ↓reduceIte]
        omega
      · simp only [Pi.sub_apply, basisCycle_def, Pi.single_eq_of_ne hkj, sub_zero, hkj,
          ↓reduceIte, add_zero]
    have h1 : (1 : ℕ) = ∑ k : ι, if k = j then 1 else 0 := by
      simp
    simp only [cycleWeight]
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k

private lemma restrictedSheaf_zero_isZero (L : SchemeWeilDivisor R.resolution) :
    IsZero (R.restrictedSheaf 0 le_rfl L) := by
  have hle : L - R.exceptionalWeilDivisor 0 = L := by
    rw [R.exceptionalWeilDivisor_zero, sub_zero]
  have h1 : ∀ (L' : SchemeWeilDivisor R.resolution) (h : L' ≤ L) (heq : L' = L),
      IsIso (SchemeWeilDivisor.sheafHomOfLE h) := by
    rintro L' h rfl
    have hid : SchemeWeilDivisor.sheafHomOfLE h = 𝟙 _ := by
      rw [← cancel_mono (SchemeWeilDivisor.sheafι L'), SchemeWeilDivisor.sheafHomOfLE_ι,
        Category.id_comp]
    rw [hid]
    infer_instance
  have : IsIso (SchemeWeilDivisor.sheafHomOfLE (R.sub_exceptionalWeilDivisor_le L le_rfl)) :=
    h1 _ _ hle
  exact Limits.isZero_cokernel_of_epi _

private lemma restrictedSheaf_step_shortExact {D : ExceptionalCycle ι} (hD : 0 ≤ D)
    (j : ι) (L : SchemeWeilDivisor R.resolution) :
    ∃ (S : ShortComplex R.resolution.Modules), S.ShortExact ∧
      Nonempty (S.X₁ ≅ R.restrictedSheaf D hD (L - R.exceptionalWeilDivisor (basisCycle j))) ∧
      Nonempty (S.X₂ ≅ R.restrictedSheaf (D + basisCycle j)
        (add_nonneg hD (basisCycle_nonneg j)) L) ∧
      Nonempty (S.X₃ ≅ R.restrictedSheaf (basisCycle j) (basisCycle_nonneg j) L) := by
  let L₁ := L - R.exceptionalWeilDivisor (basisCycle j)
  have h1 : L₁ - R.exceptionalWeilDivisor D ≤ L₁ :=
    R.sub_exceptionalWeilDivisor_le L₁ hD
  have h2 : L₁ ≤ L :=
    R.sub_exceptionalWeilDivisor_le L (basisCycle_nonneg j)
  have h12_eq : L₁ - R.exceptionalWeilDivisor D =
      L - R.exceptionalWeilDivisor (D + basisCycle j) := by
    simp only [L₁, R.exceptionalWeilDivisor_add]
    abel
  let f := SchemeWeilDivisor.sheafHomOfLE h1
  let g := SchemeWeilDivisor.sheafHomOfLE h2
  have hfg : f ≫ g =
      (eqToIso (congrArg SchemeWeilDivisor.sheaf h12_eq)).hom ≫
        SchemeWeilDivisor.sheafHomOfLE
          (R.sub_exceptionalWeilDivisor_le L (add_nonneg hD (basisCycle_nonneg j))) := by
    rw [← cancel_mono (SchemeWeilDivisor.sheafι L), Category.assoc, Category.assoc,
      SchemeWeilDivisor.sheafHomOfLE_ι, SchemeWeilDivisor.sheafHomOfLE_ι,
      SchemeWeilDivisor.sheafHomOfLE_ι]
    clear f g h1 h2
    revert h12_eq
    generalize L₁ - R.exceptionalWeilDivisor D = A
    generalize L - R.exceptionalWeilDivisor (D + basisCycle j) = B
    rintro rfl
    simp
  refine ⟨cokernelCompShortComplex f g, cokernelCompShortComplex_shortExact f g,
    ⟨Iso.refl _⟩, ⟨?_⟩, ⟨Iso.refl _⟩⟩
  exact cokernel.mapIso (f ≫ g)
    (SchemeWeilDivisor.sheafHomOfLE
      (R.sub_exceptionalWeilDivisor_le L (add_nonneg hD (basisCycle_nonneg j))))
    (eqToIso (congrArg SchemeWeilDivisor.sheaf h12_eq)) (Iso.refl _)
    (by simp [hfg])

private def restrictedSheafBasisCycleIso (j : ι) (L : SchemeWeilDivisor R.resolution) :
    have := uniqueFactorizationMonoid_stalk_resolution R
    R.restrictedSheaf (basisCycle j) (basisCycle_nonneg j) L ≅
      (Scheme.Modules.pushforward (exceptionalCurveι R j)).obj
        ((InvertibleSheaf.pullback (exceptionalCurveι R j)).obj
          ((toWeilDivisorAddEquiv R.resolution).symm L).toInvertibleSheaf).obj := by
  have := uniqueFactorizationMonoid_stalk_resolution R
  exact cokernelWeilSubIsoPushforwardPullback (isEffectiveCartier_exceptionalCurveIdeal R j)
    ((toWeilDivisorAddEquiv R.resolution).symm L)
    (by rw [← toWeilDivisorAddEquiv_apply, AddEquiv.apply_symm_apply])
    (by
      rw [R.exceptionalWeilDivisor_basisCycle, ← one_zsmul (WeilDivisor.ofPoint _),
        ← WeilDivisor.single_eq_zsmul_ofPoint]
      exact toWeilDivisor_ofEffectiveCartier_vanishingIdeal_closure_singleton
        (R.exceptionalPoint j))
    (R.sub_exceptionalWeilDivisor_le L (basisCycle_nonneg j))

/-- **Cohomology vanishing above degree `1` on effective exceptional cycles**: for every effective
exceptional cycle `D ≥ 0` and every Weil divisor `L` on `R.resolution`,
`H^q(\widetilde{X}, \mathcal{O}_D(L)) = 0` for all `q ≥ 2`. -/
theorem subsingleton_cohomology_restrictedSheaf_of_two_le (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (Scheme.Modules.Cohomology (R.restrictedSheaf D hD L) q) := by
  suffices h : ∀ (n : ℕ) (D : ExceptionalCycle ι) (hD : 0 ≤ D)
      (L : SchemeWeilDivisor R.resolution),
      cycleWeight D = n →
      Subsingleton (Scheme.Modules.Cohomology (R.restrictedSheaf D hD L) q) from
    h (cycleWeight D) D hD L rfl
  intro n
  induction n with
  | zero =>
      intro D hD L hw
      have hD0 : D = 0 := (cycleWeight_eq_zero_iff hD).mp hw
      subst hD0
      exact subsingleton_cohomology_of_isZero (restrictedSheaf_zero_isZero R L) q
  | succ n ih =>
      intro D hD L hw
      have hne : D ≠ 0 := fun h0 ↦ by rw [h0] at hw; simp [cycleWeight] at hw
      obtain ⟨j, hD', hw'⟩ := exists_sub_basisCycle_of_pos hD hne
      have hD_eq : (D - basisCycle j) + basisCycle j = D := sub_add_cancel D (basisCycle j)
      obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
        restrictedSheaf_step_shortExact R hD' j L
      have h1 : Subsingleton (Scheme.Modules.Cohomology S.X₁ q) := by
        have := ih (D - basisCycle j) hD' (L - R.exceptionalWeilDivisor (basisCycle j)) (by omega)
        exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ e₁ q).toEquiv
          |>.subsingleton_congr.mpr inferInstance
      have h3 : Subsingleton (Scheme.Modules.Cohomology S.X₃ q) := by
        let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
          ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
        have := isCurveOver_exceptionalCurve R j
        have := uniqueFactorizationMonoid_stalk_resolution R
        have hcurve := subsingleton_cohomology_of_two_le_of_isCurveOver_invertible ℂ
          ((InvertibleSheaf.pullback (exceptionalCurveι R j)).obj
            ((toWeilDivisorAddEquiv R.resolution).symm L).toInvertibleSheaf) q hq
        have : IsClosedImmersion (exceptionalCurveι R j) :=
          inferInstanceAs (IsClosedImmersion (exceptionalCurveIdeal R j).subschemeι)
        have hpush : Subsingleton (Scheme.Modules.Cohomology
            ((Scheme.Modules.pushforward (exceptionalCurveι R j)).obj
              ((InvertibleSheaf.pullback (exceptionalCurveι R j)).obj
                ((toWeilDivisorAddEquiv R.resolution).symm L).toInvertibleSheaf).obj) q) :=
          (cohomologyPushforwardIso (exceptionalCurveι R j) _
            q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
        exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
          (e₃ ≪≫ restrictedSheafBasisCycleIso R j L) q).toEquiv.subsingleton_congr.mpr hpush
      have h2 : Subsingleton (Scheme.Modules.Cohomology S.X₂ q) := by
        refine subsingleton_iff.mpr fun x y ↦ ?_
        have hxy : Scheme.Modules.cohomologyMap S.g q (x - y) = 0 := h3.elim _ _
        obtain ⟨z, hz⟩ := (Scheme.Modules.exact_cohomologyMap_cohomologyMap hS q (x - y)).mp hxy
        have hz0 : z = 0 := h1.elim z 0
        rw [hz0, map_zero] at hz
        exact sub_eq_zero.mp hz.symm
      have heD : R.restrictedSheaf ((D - basisCycle j) + basisCycle j)
          (add_nonneg hD' (basisCycle_nonneg j)) L ≅ R.restrictedSheaf D hD L :=
        eqToIso (by congr 1)
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
        (e₂ ≪≫ heD) q).toEquiv.subsingleton_congr.mp h2

/-- **Finite-dimensionality of restricted exceptional cohomology**: for every effective exceptional
cycle `D ≥ 0`, every Weil divisor `L` on `R.resolution`, and every degree `q : ℕ`,
`H^q(\widetilde{X}, \mathcal{O}_D(L))` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_cohomology_restrictedSheaf (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) (q : ℕ) :
    FiniteDimensional ℂ (Scheme.Modules.Cohomology (R.restrictedSheaf D hD L) q) := by
  by_cases hq : 2 ≤ q
  · have := subsingleton_cohomology_restrictedSheaf_of_two_le R D hD L hq
    infer_instance
  suffices h : ∀ (n : ℕ) (D : ExceptionalCycle ι) (hD : 0 ≤ D)
      (L : SchemeWeilDivisor R.resolution),
      cycleWeight D = n →
      FiniteDimensional ℂ (Scheme.Modules.Cohomology (R.restrictedSheaf D hD L) q) from
    h (cycleWeight D) D hD L rfl
  intro n
  induction n with
  | zero =>
      intro D hD L hw
      have hD0 : D = 0 := (cycleWeight_eq_zero_iff hD).mp hw
      subst hD0
      have := subsingleton_cohomology_of_isZero (restrictedSheaf_zero_isZero R L) q
      infer_instance
  | succ n ih =>
      intro D hD L hw
      have hne : D ≠ 0 := fun h0 ↦ by rw [h0] at hw; simp [cycleWeight] at hw
      obtain ⟨j, hD', hw'⟩ := exists_sub_basisCycle_of_pos hD hne
      have hD_eq : (D - basisCycle j) + basisCycle j = D := sub_add_cancel D (basisCycle j)
      obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
        restrictedSheaf_step_shortExact R hD' j L
      have h1 : FiniteDimensional ℂ (Scheme.Modules.Cohomology S.X₁ q) := by
        have := ih (D - basisCycle j) hD' (L - R.exceptionalWeilDivisor (basisCycle j)) (by omega)
        exact (Scheme.Modules.finiteDimensional_cohomology_congr ℂ e₁ q).mpr inferInstance
      have h3 : FiniteDimensional ℂ (Scheme.Modules.Cohomology S.X₃ q) := by
        let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
          ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
        have : (exceptionalCurveι R j).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
        have := isCurveOver_exceptionalCurve R j
        have := relativeDimensionLE_one_of_isCurveOver ℂ (C := exceptionalCurve R j)
        have := uniqueFactorizationMonoid_stalk_resolution R
        have : IsClosedImmersion (exceptionalCurveι R j) :=
          inferInstanceAs (IsClosedImmersion (exceptionalCurveIdeal R j).subschemeι)
        have hcurve : FiniteDimensional ℂ (Scheme.Modules.Cohomology
            ((InvertibleSheaf.pullback (exceptionalCurveι R j)).obj
              ((toWeilDivisorAddEquiv R.resolution).symm L).toInvertibleSheaf).obj q) :=
          InvertibleSheaf.finiteDimensional_cohomology_of_isIntegral ℂ _ (by omega)
        have hpush : FiniteDimensional ℂ (Scheme.Modules.Cohomology
            ((Scheme.Modules.pushforward (exceptionalCurveι R j)).obj
              ((InvertibleSheaf.pullback (exceptionalCurveι R j)).obj
                ((toWeilDivisorAddEquiv R.resolution).symm L).toInvertibleSheaf).obj) q) :=
          (Scheme.Hom.moduleFinite_cohomology_pushforward_iff (exceptionalCurveι R j) ℂ _ q).mpr
            hcurve
        exact (Scheme.Modules.finiteDimensional_cohomology_congr ℂ
          (e₃ ≪≫ restrictedSheafBasisCycleIso R j L) q).mpr hpush
      have h2 : FiniteDimensional ℂ (Scheme.Modules.Cohomology S.X₂ q) :=
        Scheme.Modules.finiteDimensional_cohomology_X₂ ℂ R.resolution hS q
      have heD : R.restrictedSheaf ((D - basisCycle j) + basisCycle j)
          (add_nonneg hD' (basisCycle_nonneg j)) L ≅ R.restrictedSheaf D hD L :=
        eqToIso (by congr 1)
      exact (Scheme.Modules.finiteDimensional_cohomology_congr ℂ (e₂ ≪≫ heD) q).mp h2

private lemma restrictedSheaf_basisCycle_eq_restrictedDivisorSheaf (j : ι)
    (L : SchemeWeilDivisor R.resolution) :
    R.restrictedSheaf (basisCycle j) (basisCycle_nonneg j) L =
      restrictedDivisorSheaf (WeilDivisor.ofPoint (R.exceptionalPoint j)) L
        (WeilDivisor.ofPoint_nonneg _) := by
  have aux : ∀ (D₁ D₂ : SchemeWeilDivisor R.resolution)
      (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂),
      D₁ = D₂ → restrictedDivisorSheaf D₁ L h₁ = restrictedDivisorSheaf D₂ L h₂ := by
    rintro _ _ _ _ rfl; rfl
  exact aux _ _ (by rw [R.exceptionalWeilDivisor_basisCycle]; exact WeilDivisor.ofPoint_nonneg _)
    (WeilDivisor.ofPoint_nonneg _) (R.exceptionalWeilDivisor_basisCycle j)

private lemma eulerChar_restrictedSheaf_basisCycle (j : ι) (l : ExceptionalCycle ι) :
    Scheme.Modules.eulerCharBelow ℂ R.resolution
        (R.restrictedSheaf (basisCycle j) (basisCycle_nonneg j) (R.exceptionalWeilDivisor l)) 2 =
      R.graph.cycleEuler (basisCycle j) + R.graph.inter l (basisCycle j) := by
  let _ : (exceptionalCurve R j).Over (Spec (.of ℂ)) :=
    ⟨exceptionalCurveι R j ≫ R.resolution ↘ Spec (.of ℂ)⟩
  have : (exceptionalCurveι R j).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have := isCurveOver_exceptionalCurve R j
  have := relativeDimensionLE_one_of_isCurveOver ℂ (C := exceptionalCurve R j)
  have := uniqueFactorizationMonoid_stalk_resolution R
  have : IsClosedImmersion (exceptionalCurveι R j) :=
    inferInstanceAs (IsClosedImmersion (exceptionalCurveIdeal R j).subschemeι)
  let E := exceptionalCurve R j
  let ιE := exceptionalCurveι R j
  have hchi_eq (L : SchemeWeilDivisor R.resolution) :
      Scheme.Modules.eulerCharBelow ℂ R.resolution
          (R.restrictedSheaf (basisCycle j) (basisCycle_nonneg j) L) 2 =
        LineBundleClass.intersectionNumber ℂ ιE
            (((toWeilDivisorAddEquiv R.resolution).symm L).toLineBundleClass) +
          (1 - (R.graph.genus j : ℤ)) := by
    let DL := (toWeilDivisorAddEquiv R.resolution).symm L
    have he := restrictedSheafBasisCycleIso R j L
    rw [Scheme.Modules.eulerCharBelow_congr ℂ he 2,
      Scheme.Hom.eulerCharBelow_pushforward ιE ℂ _ 2]
    have hdeg :
        LineBundleClass.intersectionNumber ℂ ιE DL.toLineBundleClass =
          Scheme.Modules.eulerCharBelow ℂ E
            ((InvertibleSheaf.pullback ιE).obj DL.toInvertibleSheaf).obj 2 -
          Scheme.Modules.eulerCharBelow ℂ E (InvertibleSheaf.trivial E).obj 2 := by
      have hmk : DL.toLineBundleClass = LineBundleClass.mk DL.toInvertibleSheaf :=
        toLineBundleClass_eq_mk_iff.mpr ⟨eqToIso (toInvertibleSheaf_obj DL).symm⟩
      rw [hmk, LineBundleClass.intersectionNumber_mk, InvertibleSheaf.eulerDegree_def]
    have hO_eq :
        Scheme.Modules.eulerCharBelow ℂ E (InvertibleSheaf.trivial E).obj 2 =
          1 - (R.graph.genus j : ℤ) := by
      have he0 := restrictedSheafBasisCycleIso R j 0
      have h0_eq :
          Scheme.Modules.eulerCharBelow ℂ R.resolution
            (R.restrictedSheaf (basisCycle j) (basisCycle_nonneg j) 0) 2 =
          1 - (R.graph.genus j : ℤ) := by
        rw [Scheme.Modules.eulerCharBelow_two,
          restrictedSheaf_basisCycle_eq_restrictedDivisorSheaf R j 0]
        change (restrictedDivisorCohomDim (WeilDivisor.ofPoint (R.exceptionalPoint j)) 0
            (WeilDivisor.ofPoint_nonneg _) 0 : ℤ) -
          (restrictedDivisorCohomDim (WeilDivisor.ofPoint (R.exceptionalPoint j)) 0
            (WeilDivisor.ofPoint_nonneg _) 1 : ℤ) = 1 - (R.graph.genus j : ℤ)
        rw [R.curve_h0_eq_one j, ← R.graph_genus_eq j]
        norm_num
      rw [← h0_eq, Scheme.Modules.eulerCharBelow_congr ℂ he0 2,
        Scheme.Hom.eulerCharBelow_pushforward ιE ℂ _ 2]
      have htriv :
          LineBundleClass.mk ((InvertibleSheaf.pullback ιE).obj
            ((toWeilDivisorAddEquiv R.resolution).symm 0).toInvertibleSheaf) =
            LineBundleClass.mk (InvertibleSheaf.trivial E) := by
        rw [map_zero, LineBundleClass.mk_trivial, ← LineBundleClass.pullback_mk,
          ← toLineBundleClass_eq_mk_iff.mpr ⟨eqToIso (toInvertibleSheaf_obj 0).symm⟩,
          toLineBundleClass_zero, LineBundleClass.pullback_one]
      obtain ⟨et⟩ := LineBundleClass.mk_eq_mk_iff.mp htriv
      exact (Scheme.Modules.eulerCharBelow_congr ℂ et 2).symm
    linarith
  rw [hchi_eq (R.exceptionalWeilDivisor l), R.graph.cycleEuler_basisCycle]
  have hinter_basis (i : ι) :
      LineBundleClass.intersectionNumber ℂ ιE
          (((toWeilDivisorAddEquiv R.resolution).symm
            (WeilDivisor.ofPoint (R.exceptionalPoint i))).toLineBundleClass) =
        R.graph.interMatrix i j := by
    have h1 := hchi_eq (WeilDivisor.ofPoint (R.exceptionalPoint i))
    have h2 := R.graph_interMatrix_eq i j
    rw [Scheme.Modules.eulerCharBelow_two,
      restrictedSheaf_basisCycle_eq_restrictedDivisorSheaf R j _] at h1
    change (restrictedDivisorCohomDim (WeilDivisor.ofPoint (R.exceptionalPoint j))
        (WeilDivisor.ofPoint (R.exceptionalPoint i)) (WeilDivisor.ofPoint_nonneg _) 0 : ℤ) -
      (restrictedDivisorCohomDim (WeilDivisor.ofPoint (R.exceptionalPoint j))
        (WeilDivisor.ofPoint (R.exceptionalPoint i))
        (WeilDivisor.ofPoint_nonneg _) 1 : ℤ) = _ at h1
    linarith
  have hsum :
      ((toWeilDivisorAddEquiv R.resolution).symm
        (R.exceptionalWeilDivisor l)).toLineBundleClass =
      ∏ i : ι, (((toWeilDivisorAddEquiv R.resolution).symm
        (WeilDivisor.ofPoint (R.exceptionalPoint i))).toLineBundleClass) ^ (l i) := by
    have hweil : R.exceptionalWeilDivisor l =
        ∑ i : ι, l i • WeilDivisor.ofPoint (R.exceptionalPoint i) := rfl
    rw [hweil, map_sum]
    have hmap : ∀ (s : Finset ι) (f : ι → Scheme.CartierDivisor R.resolution),
        (∑ i ∈ s, f i).toLineBundleClass = ∏ i ∈ s, (f i).toLineBundleClass := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, toLineBundleClass_add, ih]
    rw [hmap]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_zsmul]
    have hzsmul : ∀ (n : ℤ) (C : Scheme.CartierDivisor R.resolution),
        (n • C).toLineBundleClass = C.toLineBundleClass ^ n := by
      intro n C
      have := map_zsmul (toLineBundleClassHom (X := R.resolution)) n C
      simpa using congrArg Additive.toMul this
    exact hzsmul (l i) _
  rw [hsum, LineBundleClass.intersectionNumber_prod_of_isIntegral]
  have hrhs : R.graph.inter l (basisCycle j) = ∑ i : ι, l i * R.graph.interMatrix i j :=
    R.graph.inter_basisCycle_right l j
  rw [hrhs]
  have hsum_eq :
      ∑ i : ι, LineBundleClass.intersectionNumber ℂ ιE
          ((((toWeilDivisorAddEquiv R.resolution).symm
            (WeilDivisor.ofPoint (R.exceptionalPoint i))).toLineBundleClass) ^ l i) =
        ∑ i : ι, l i * R.graph.interMatrix i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LineBundleClass.intersectionNumber_zpow_of_isIntegral, hinter_basis i]
  rw [hsum_eq]
  ring

/-- **Riemann–Roch on effective exceptional cycles**: for every effective exceptional cycle
`D ≥ 0` and every exceptional cycle `l` on a good resolution `R`,
`\chi(\mathcal{O}_D(E(l))) = \chi(D) + (D \cdot l)`. -/
theorem eulerChar_restrictedSheaf_eq_cycleEuler_add_inter (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (l : ExceptionalCycle ι) :
    Scheme.Modules.eulerCharBelow ℂ R.resolution
        (R.restrictedSheaf D hD (R.exceptionalWeilDivisor l)) 2 =
      R.graph.cycleEuler D + R.graph.inter D l := by
  suffices h : ∀ (n : ℕ) (D : ExceptionalCycle ι) (hD : 0 ≤ D) (l : ExceptionalCycle ι),
      cycleWeight D = n →
      Scheme.Modules.eulerCharBelow ℂ R.resolution
          (R.restrictedSheaf D hD (R.exceptionalWeilDivisor l)) 2 =
        R.graph.cycleEuler D + R.graph.inter D l from
    h (cycleWeight D) D hD l rfl
  intro n
  induction n with
  | zero =>
      intro D hD l hw
      have hD0 : D = 0 := (cycleWeight_eq_zero_iff hD).mp hw
      subst hD0
      have hz := restrictedSheaf_zero_isZero R (R.exceptionalWeilDivisor l)
      rw [Scheme.Modules.eulerCharBelow_two]
      have h0 := subsingleton_cohomology_of_isZero hz 0
      have h1 := subsingleton_cohomology_of_isZero hz 1
      simp [Module.finrank_zero_of_subsingleton, R.graph.cycleEuler_zero,
        ResolutionGraph.inter_def]
  | succ n ih =>
      intro D hD l hw
      have hne : D ≠ 0 := fun h0 ↦ by rw [h0] at hw; simp [cycleWeight] at hw
      obtain ⟨j, hD', hw'⟩ := exists_sub_basisCycle_of_pos hD hne
      let D' := D - basisCycle j
      have hD'_w : cycleWeight D' = n := by dsimp only [D']; omega
      have hD_eq : D' + basisCycle j = D := sub_add_cancel D (basisCycle j)
      obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
        restrictedSheaf_step_shortExact R hD' j (R.exceptionalWeilDivisor l)
      have hLsub :
          R.exceptionalWeilDivisor l - R.exceptionalWeilDivisor (basisCycle j) =
            R.exceptionalWeilDivisor (l - basisCycle j) :=
        (R.exceptionalWeilDivisor_sub l (basisCycle j)).symm
      have he₁' :
          S.X₁ ≅ R.restrictedSheaf D' hD' (R.exceptionalWeilDivisor (l - basisCycle j)) :=
        e₁ ≪≫ eqToIso (by rw [hLsub])
      have heD : R.restrictedSheaf (D' + basisCycle j)
          (add_nonneg hD' (basisCycle_nonneg j)) (R.exceptionalWeilDivisor l) ≅
          R.restrictedSheaf D hD (R.exceptionalWeilDivisor l) :=
        eqToIso (by congr 1)
      have hfd₁ :
          ∀ i < 2, 0 < i → FiniteDimensional ℂ (Scheme.Modules.Cohomology S.X₁ i) :=
        fun i _ _ ↦ (Scheme.Modules.finiteDimensional_cohomology_congr ℂ he₁' i).mpr
          (finiteDimensional_cohomology_restrictedSheaf R D' hD' _ i)
      have hfd₂ : ∀ i < 2, FiniteDimensional ℂ (Scheme.Modules.Cohomology S.X₂ i) :=
        fun i _ ↦ (Scheme.Modules.finiteDimensional_cohomology_congr ℂ (e₂ ≪≫ heD) i).mpr
          (finiteDimensional_cohomology_restrictedSheaf R D hD _ i)
      have hvan₁ : Subsingleton (Scheme.Modules.Cohomology S.X₁ 2) := by
        have := subsingleton_cohomology_restrictedSheaf_of_two_le R D' hD'
          (R.exceptionalWeilDivisor (l - basisCycle j)) le_rfl
        exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
          he₁' 2).toEquiv.subsingleton_congr.mpr inferInstance
      have hadd := Scheme.Modules.eulerCharBelow_eq_add ℂ hS 2 hfd₁ hfd₂ hvan₁
      rw [Scheme.Modules.eulerCharBelow_congr ℂ (e₂ ≪≫ heD) 2,
        Scheme.Modules.eulerCharBelow_congr ℂ he₁' 2,
        Scheme.Modules.eulerCharBelow_congr ℂ e₃ 2] at hadd
      rw [hadd, ih D' hD' (l - basisCycle j) hD'_w,
        eulerChar_restrictedSheaf_basisCycle R j l]
      rw [← hD_eq, R.graph.cycleEuler_add, R.graph.inter_add_left,
        R.graph.inter_symm (basisCycle j) l, sub_eq_add_neg, R.graph.inter_add_right]
      have hneg : R.graph.inter D' (-basisCycle j) = -R.graph.inter D' (basisCycle j) := by
        have h := R.graph.inter_add_right D' (basisCycle j) (-basisCycle j)
        rw [add_neg_cancel] at h
        have h0 : R.graph.inter D' 0 = 0 := by simp [ResolutionGraph.inter_def]
        linarith
      rw [hneg]
      ring

/-- **Self-restricted Euler characteristic identity**: for every effective exceptional cycle
`D ≥ 0` on a good resolution `R`, `\chi(\mathcal{O}_D(D)) = -\chi(-D)`. -/
theorem eulerChar_restrictedSheaf_self_eq_neg_cycleEuler_neg (D : ExceptionalCycle ι)
    (hD : 0 ≤ D) :
    Scheme.Modules.eulerCharBelow ℂ R.resolution
        (R.restrictedSheaf D hD (R.exceptionalWeilDivisor D)) 2 =
      -R.graph.cycleEuler (-D) := by
  rw [eulerChar_restrictedSheaf_eq_cycleEuler_add_inter R D hD D]
  have h1 := R.graph.two_mul_cycleEuler D
  have h2 := R.graph.two_mul_cycleEuler (-D)
  have hinter_neg : R.graph.inter (-D) (-D) = R.graph.inter D D := by
    simp [ResolutionGraph.inter_def]
  have hcan_neg : R.graph.canonicalInter (-D) = -R.graph.canonicalInter D := by
    have h := R.graph.canonicalInter_add D (-D)
    rw [add_neg_cancel, R.graph.canonicalInter_zero] at h
    linarith
  rw [hinter_neg, hcan_neg] at h2
  omega

end InductiveEulerCharacteristic

end

end PaperLib.AlgebraicGeometry
