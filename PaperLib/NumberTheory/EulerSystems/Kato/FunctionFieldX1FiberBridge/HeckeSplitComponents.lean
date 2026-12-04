/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.ConnectedComponentPullback
public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.FunctionFieldPicardEquiv
public import
  PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge.LineBundlePowerTower
public import
  PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeCorrespondences
public import
  PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingGalois

import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.ConnectedComponentPullback
import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.FunctionFieldPicardEquiv
import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeCorrespondences
import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingCover
import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingGalois

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic

/-!
# Connected Components and Function-Field Embeddings of the Hecke Splitting Cover

Instantiates `ConnectedComponentPullback` to the geometric fiber `xOneHeckeSplitFiber L ℓ h4` of
`xOneHeckeSplitScheme L ℓ h4` over `PaperLib.Ω`:

1. `smoothOfRelativeDimension_xOneHeckeSplitFiber`: `SmoothOfRelativeDimension 1` over `Spec Ω`.
2. `surjective_pow_globalSectionsUnits_xOneHeckeSplitFiber`: unconditional `p`-divisibility of
   global units (`hdivW`).
3. `isDominant_xOneHeckeSplitComponentProj` and `isDominant_xOneHeckeSplitComponentHecke`:
   dominance of `c_x` and `q_{H, x}` on every connected component `C_x`.
4. `xOneHeckeSplitComponentEmb`, `xOneHeckeSplitComponentEmb_proj`, and
   `xOneHeckeSplitComponentEmb_hecke`: canonical `ℚ`-embedding
   `j_x : HeckeSplitField L ℓ h4 →ₐ[ℚ] C_x.functionField` matching `c_x` and `q_{H, x}`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open scoped IntermediateField Polynomial TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

/-! ### Section 3: Geometric Fiber of `xOneHeckeSplitScheme` and Component Embeddings -/

section XOneHeckeSplitFiber


/-- `HeckeSplitField L ℓ h4` is the fraction field of `WFin L ℓ h4`. -/
theorem isFractionRing_wFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    let _ : Algebra (WFin L ℓ h4) (HeckeSplitField L ℓ h4) := (wFinToField L ℓ h4).toAlgebra
    IsFractionRing (WFin L ℓ h4) (HeckeSplitField L ℓ h4) := by
  let _ : Algebra (WFin L ℓ h4) (HeckeSplitField L ℓ h4) := (wFinToField L ℓ h4).toAlgebra
  have _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L) ℚ := (localizationAwayIntToRat L).toAlgebra
  have _ : IsFractionRing (AwayLevel L) ℚ := isFractionRing_awayLevel_rat L
  let _ : Algebra (AwayLevel L)[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (localizationAwayIntToRat L))).toAlgebra
  have _ : IsFractionRing (AwayLevel L)[X] (RatFunc ℚ) :=
    isFractionRing_polynomial_ratFunc (A := AwayLevel L) (K := ℚ)
  let _ : Algebra (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) :=
    (y1JAlgHom (AwayLevel L) L).toRingHom.toAlgebra
  let _ : Algebra (AwayLevel L)[X] (HeckeSplitField L ℓ h4) :=
    ((y1CoordAwayToSplitField L ℓ h4).comp (y1JAlgHom (AwayLevel L) L).toRingHom).toAlgebra
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  have _ : IsScalarTower (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L)
      (HeckeSplitField L ℓ h4) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fJ : RatFunc ℚ →+* Y1FunctionField ℚ L :=
    @AlgHom.toRingHom ℚ (RatFunc ℚ) (Y1FunctionField ℚ L) _ _ _
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ (y1JRatFuncHom (algebraMap ℚ ℂ) L h4)
  let _ : Algebra (RatFunc ℚ) (Y1FunctionField ℚ L) := fJ.toAlgebra
  let _ : Algebra (RatFunc ℚ) (HeckeSplitField L ℓ h4) :=
    ((algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).comp fJ).toAlgebra
  have _ : IsScalarTower (RatFunc ℚ) (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (AwayLevel L)[X] (RatFunc ℚ) (HeckeSplitField L ℓ h4) := by
    refine IsScalarTower.of_algebraMap_eq fun p ↦ ?_
    change algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
        (y1CoordAwayToFunctionField L h4 (y1JAlgHom (AwayLevel L) L p)) =
      algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
        (fJ (algebraMap ℚ[X] (RatFunc ℚ) (p.map (localizationAwayIntToRat L))))
    congr 1
    rw [y1CoordAwayToFunctionField_apply]
    have hfJ : fJ (algebraMap ℚ[X] (RatFunc ℚ) (p.map (localizationAwayIntToRat L))) =
        algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
          (y1JAlgHom ℚ L (p.map (localizationAwayIntToRat L))) :=
      y1JRatFuncHom_algebraMap (algebraMap ℚ ℂ) L h4 (p.map (localizationAwayIntToRat L))
    rw [hfJ]
    congr 1
    exact DFunLike.congr_fun (y1CoordRingMap_comp_y1JAlgHom (localizationAwayIntToRat L) L h4) p
  have _ : Algebra.IsIntegral (RatFunc ℚ) (HeckeSplitField L ℓ h4) := by
    have _ : FiniteDimensional (RatFunc ℚ) (Y1FunctionField ℚ L) := by
      change @Module.Finite (RatFunc ℚ) (Y1FunctionField ℚ L) _ _
        (y1JRatFuncHom (algebraMap ℚ ℂ) L h4).toAlgebra.toModule
      exact finiteDimensional_y1FunctionField_ratFunc (algebraMap ℚ ℂ) L h4
    have _ : FiniteDimensional (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
      finiteDimensional_heckeSplitField L ℓ h4 hℓ
    have _ : FiniteDimensional (RatFunc ℚ) (HeckeSplitField L ℓ h4) :=
      Module.Finite.trans (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
    exact Algebra.IsIntegral.of_finite (RatFunc ℚ) (HeckeSplitField L ℓ h4)
  refine
    { map_units := fun s ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦
        nonZeroDivisors.ne_zero s.2 (injective_wFinToField L ℓ h4 (h0.trans (map_zero _).symm)))
      surj := fun z ↦ ?_
      exists_of_eq := fun h ↦ ⟨1, by
        change (1 : WFin L ℓ h4) * _ = (1 : WFin L ℓ h4) * _
        rw [one_mul, one_mul]
        exact injective_wFinToField L ℓ h4 h⟩ }
  obtain ⟨⟨d, hd⟩, hdz⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors (AwayLevel L)[X]) z
      (Algebra.IsIntegral.isIntegral (R := RatFunc ℚ) z)
  have hdz' : _root_.IsIntegral (Y1CoordRing (AwayLevel L) L)
      (algebraMap (AwayLevel L)[X] _ d * z) := by
    rw [← Algebra.smul_def]
    exact IsIntegral.tower_top (R := (AwayLevel L)[X]) (A := Y1CoordRing (AwayLevel L) L) hdz
  obtain ⟨w, hw⟩ := (mem_range_wFinToField_iff L ℓ h4 _).mpr hdz'
  let s : WFin L ℓ h4 := algebraMap (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4)
    (y1JAlgHom (AwayLevel L) L d)
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 := congrArg (wFinToField L ℓ h4) h0
    rw [map_zero, wFinToField_algebraMap] at h1
    have h2 : algebraMap (AwayLevel L)[X] (RatFunc ℚ) d = 0 := by
      apply (algebraMap (RatFunc ℚ) (HeckeSplitField L ℓ h4)).injective
      rw [map_zero, ← IsScalarTower.algebraMap_apply (AwayLevel L)[X] (RatFunc ℚ)
        (HeckeSplitField L ℓ h4)]
      exact h1
    exact nonZeroDivisors.ne_zero hd (IsFractionRing.injective (AwayLevel L)[X] (RatFunc ℚ)
      (h2.trans (map_zero _).symm))
  refine ⟨⟨w, ⟨s, mem_nonZeroDivisors_of_ne_zero hs_ne⟩⟩, ?_⟩
  change z * wFinToField L ℓ h4 s = wFinToField L ℓ h4 w
  rw [hw, mul_comm]
  rfl


/-- Canonical ring homomorphism `R →+* Γ(Y, i ''ᵁ ⊤)` attached to an open affine chart
`i : Spec (.of R) ⟶ Y`. -/
def openSpecSectionsHom {R : Type} [CommRing R] {Y : Scheme.{0}}
    (i : Spec (.of R) ⟶ Y) [IsOpenImmersion i] : R →+* Γ(Y, i ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (i.appIso ⊤).inv).hom

private lemma openSpecSectionsHom_naturality {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {Y Z : Scheme.{0}}
    (iY : Spec (.of R) ⟶ Y) [IsOpenImmersion iY]
    (iZ : Spec (.of S) ⟶ Z) [IsOpenImmersion iZ]
    (g : Z ⟶ Y) (hsq : iZ ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ iY)
    (hle : iZ ''ᵁ ⊤ ≤ g ⁻¹ᵁ (iY ''ᵁ ⊤)) (a : R) :
    g.appLE (iY ''ᵁ ⊤) (iZ ''ᵁ ⊤) hle (openSpecSectionsHom iY a) =
      openSpecSectionsHom iZ (φ a) := by
  suffices hs : (Scheme.ΓSpecIso (.of R)).inv ≫ (iY.appIso ⊤).inv ≫
      g.appLE (iY ''ᵁ ⊤) (iZ ''ᵁ ⊤) hle ≫ (iZ.appIso ⊤).hom =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv by
    have h1 := congr($(hs =≫ (iZ.appIso ⊤).inv) a)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    exact h1
  rw [Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_comp_appLE iZ g (iY ''ᵁ ⊤) (iZ ''ᵁ ⊤) ⊤ hle
      (Scheme.Hom.preimage_image_eq _ _).ge]
  have hsq' : ∀ (pf : ⊤ ≤ (iZ ≫ g) ⁻¹ᵁ (iY ''ᵁ ⊤)),
      (iZ ≫ g).appLE (iY ''ᵁ ⊤) ⊤ pf =
        (iY.appIso ⊤).hom ≫ (Spec.map (CommRingCat.ofHom φ)).appTop := by
    rw [hsq]
    intro pf
    have htop : (⊤ : (Spec (.of S)).Opens) ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤ := by simp
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φ)) iY (iY ''ᵁ ⊤) ⊤ ⊤
      (Scheme.Hom.preimage_image_eq _ _).ge htop, ← Scheme.Hom.appIso_hom']
    congr 1
  rw [hsq', Iso.inv_hom_id_assoc]
  exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

private lemma openSpecSectionsHom_germToFunctionField_comp
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {Y Z W₀ : Scheme.{0}} [IsIntegral W₀]
    (iY : Spec (.of R) ⟶ Y) [IsOpenImmersion iY]
    (iZ : Spec (.of S) ⟶ Z) [IsOpenImmersion iZ]
    (g : Z ⟶ Y) (hsq : iZ ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ iY)
    (f : W₀ ⟶ Z) (hgen : f (genericPoint W₀) ∈ iZ ''ᵁ ⊤) (a : R) :
    have hle : iZ ''ᵁ ⊤ ≤ g ⁻¹ᵁ (iY ''ᵁ ⊤) := by
      rintro _ ⟨z, -, rfl⟩
      refine ⟨(Spec.map (CommRingCat.ofHom φ)) z, trivial, ?_⟩
      change (Spec.map (CommRingCat.ofHom φ) ≫ iY) z = (iZ ≫ g) z
      rw [hsq]
    have hgenY : (f ≫ g) (genericPoint W₀) ∈ iY ''ᵁ ⊤ := hle hgen
    let _ : Nonempty (f ⁻¹ᵁ (iZ ''ᵁ ⊤)) := ⟨⟨genericPoint W₀, hgen⟩⟩
    let _ : Nonempty ((f ≫ g) ⁻¹ᵁ (iY ''ᵁ ⊤)) := ⟨⟨genericPoint W₀, hgenY⟩⟩
    W₀.germToFunctionField (f ⁻¹ᵁ (iZ ''ᵁ ⊤))
        (f.app (iZ ''ᵁ ⊤) (openSpecSectionsHom iZ (φ a))) =
      W₀.germToFunctionField ((f ≫ g) ⁻¹ᵁ (iY ''ᵁ ⊤))
        ((f ≫ g).app (iY ''ᵁ ⊤) (openSpecSectionsHom iY a)) := by
  have hle : iZ ''ᵁ ⊤ ≤ g ⁻¹ᵁ (iY ''ᵁ ⊤) := by
    rintro _ ⟨z, -, rfl⟩
    refine ⟨(Spec.map (CommRingCat.ofHom φ)) z, trivial, ?_⟩
    change (Spec.map (CommRingCat.ofHom φ) ≫ iY) z = (iZ ≫ g) z
    rw [hsq]
  have hleW : f ⁻¹ᵁ (iZ ''ᵁ ⊤) ≤ (f ≫ g) ⁻¹ᵁ (iY ''ᵁ ⊤) := fun _ hw ↦ hle hw
  have hgenY : (f ≫ g) (genericPoint W₀) ∈ iY ''ᵁ ⊤ := hleW hgen
  let _ : Nonempty (f ⁻¹ᵁ (iZ ''ᵁ ⊤)) := ⟨⟨genericPoint W₀, hgen⟩⟩
  let _ : Nonempty ((f ≫ g) ⁻¹ᵁ (iY ''ᵁ ⊤)) := ⟨⟨genericPoint W₀, hgenY⟩⟩
  rw [← openSpecSectionsHom_naturality φ iY iZ g hsq hle a]
  have hres := W₀.presheaf.germ_res_apply (homOfLE hleW) (genericPoint W₀)
    (Scheme.genericPoint_mem _) ((f ≫ g).app (iY ''ᵁ ⊤) (openSpecSectionsHom iY a))
  refine (congrArg (W₀.germToFunctionField (f ⁻¹ᵁ (iZ ''ᵁ ⊤))) ?_).trans hres
  have hc := congr($(Scheme.Hom.appLE_comp_appLE f g (iY ''ᵁ ⊤) (iZ ''ᵁ ⊤) (f ⁻¹ᵁ (iZ ''ᵁ ⊤))
    hle le_rfl) (openSpecSectionsHom iY a))
  have hr : (f ≫ g).appLE (iY ''ᵁ ⊤) (f ⁻¹ᵁ (iZ ''ᵁ ⊤)) hleW =
      (f ≫ g).app (iY ''ᵁ ⊤) ≫ W₀.presheaf.map (homOfLE hleW).op := rfl
  have hl : f.appLE (iZ ''ᵁ ⊤) (f ⁻¹ᵁ (iZ ''ᵁ ⊤)) le_rfl = f.app (iZ ''ᵁ ⊤) :=
    Scheme.Hom.appLE_eq_app _
  rw [hr, hl] at hc
  exact hc


private lemma germToFunctionField_app_congr {X Y : Scheme} [IsIntegral X] {U : Y.Opens}
    {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) (h₁ : f₁ (genericPoint X) ∈ U) (h₂ : f₂ (genericPoint X) ∈ U)
    (s : Γ(Y, U)) :
    let _ : Nonempty (f₁ ⁻¹ᵁ U) := ⟨⟨genericPoint X, h₁⟩⟩
    let _ : Nonempty (f₂ ⁻¹ᵁ U) := ⟨⟨genericPoint X, h₂⟩⟩
    X.germToFunctionField (f₁ ⁻¹ᵁ U) (f₁.app U s) =
      X.germToFunctionField (f₂ ⁻¹ᵁ U) (f₂.app U s) := by
  subst hf; rfl


/-- If a ring homomorphism `j : F →+* E` maps `ℚ` and a generator `a` with `[F : ℚ(a)] < ∞` into
the range of `K → E`, then `j b` is algebraic over `K` for every `b : F`. -/
private lemma isAlgebraic_of_eval_mem_range {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra ℚ F] [Algebra K E] (j : F →+* E)
    (hQ : ∀ q : ℚ, j (algebraMap ℚ F q) ∈ Set.range (algebraMap K E))
    {a b : F} (hfin : FiniteDimensional ℚ⟮a⟯ F)
    (ha : j a ∈ Set.range (algebraMap K E)) :
    IsAlgebraic K (j b) := by
  classical
  have _ : FiniteDimensional ℚ⟮a⟯ F := hfin
  have halg : IsAlgebraic ℚ⟮a⟯ b := Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨P, hP0, hPeval⟩ := halg
  have hsub_mem : ∀ z ∈ ℚ⟮a⟯, j z ∈ Set.range (algebraMap K E) := by
    let SF : Subfield F := (algebraMap K E).fieldRange.comap j
    let S : IntermediateField ℚ F := SF.toIntermediateField hQ
    have hle : ℚ⟮a⟯ ≤ S := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha)
    exact fun z hz ↦ hle hz
  let ψ : ℚ⟮a⟯ →+* K :=
    { toFun := fun z ↦ Classical.choose (hsub_mem z.1 z.2)
      map_one' := (algebraMap K E).injective <| by
        rw [Classical.choose_spec (hsub_mem (1 : ℚ⟮a⟯).1 (1 : ℚ⟮a⟯).2), map_one]; exact map_one j
      map_mul' := fun u v ↦ (algebraMap K E).injective <| by
        rw [map_mul, Classical.choose_spec (hsub_mem (u * v).1 (u * v).2),
          Classical.choose_spec (hsub_mem u.1 u.2), Classical.choose_spec (hsub_mem v.1 v.2),
          IntermediateField.coe_mul, map_mul]
      map_zero' := (algebraMap K E).injective <| by
        rw [Classical.choose_spec (hsub_mem (0 : ℚ⟮a⟯).1 (0 : ℚ⟮a⟯).2), map_zero]; exact map_zero j
      map_add' := fun u v ↦ (algebraMap K E).injective <| by
        rw [map_add, Classical.choose_spec (hsub_mem (u + v).1 (u + v).2),
          Classical.choose_spec (hsub_mem u.1 u.2), Classical.choose_spec (hsub_mem v.1 v.2),
          IntermediateField.coe_add, map_add] }
  refine ⟨P.map ψ, Polynomial.map_ne_zero hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp_ψ : (algebraMap K E).comp ψ = j.comp (algebraMap ℚ⟮a⟯ F) :=
    RingHom.ext fun z ↦ Classical.choose_spec (hsub_mem z.1 z.2)
  rw [hcomp_ψ]
  have hev := congrArg j hPeval
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hev
  exact hev

/-- Transcendence over `ℚ` persists under constant-field extension `F ↦ FractionRing (F ⊗[ℚ] K)`.
-/
private lemma transcendental_constExt_tmul_one {F K : Type*} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K]
    {z : F} (hz : Transcendental ℚ z) :
    let _ : Algebra K (F ⊗[ℚ] K) := Algebra.TensorProduct.rightAlgebra
    let _ : IsScalarTower ℚ K (F ⊗[ℚ] K) := Algebra.TensorProduct.right_isScalarTower
    Transcendental K (algebraMap (F ⊗[ℚ] K) (FractionRing (F ⊗[ℚ] K)) (z ⊗ₜ[ℚ] (1 : K))) := by
  intro _ _ ⟨p, hp0, hp⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hp
  have hten0 : ∑ i ∈ Finset.range (p.natDegree + 1), (z ^ i) ⊗ₜ[ℚ] (p.coeff i) = 0 := by
    apply IsFractionRing.injective (F ⊗[ℚ] K) (FractionRing (F ⊗[ℚ] K))
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hp
    have hpow : (algebraMap (F ⊗[ℚ] K) (FractionRing (F ⊗[ℚ] K)) (z ⊗ₜ[ℚ] (1 : K))) ^ i =
        algebraMap (F ⊗[ℚ] K) (FractionRing (F ⊗[ℚ] K)) ((z ^ i) ⊗ₜ[ℚ] (1 : K)) := by
      rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [hpow, IsScalarTower.algebraMap_apply K (F ⊗[ℚ] K), ← map_mul]
    change _ = algebraMap _ _ (((1 : F) ⊗ₜ[ℚ] p.coeff i) * ((z ^ i) ⊗ₜ[ℚ] (1 : K)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hcoeff_ne : p.coeff p.natDegree ≠ 0 := p.leadingCoeff_ne_zero.mpr hp0
  let b := Module.Basis.ofVectorSpace ℚ K
  have hrepr_ne : b.repr (p.coeff p.natDegree) ≠ 0 := fun h0 ↦
    hcoeff_ne (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
  let φ : K →ₗ[ℚ] ℚ := b.coord j
  have hφ_ne : φ (p.coeff p.natDegree) ≠ 0 := Finsupp.mem_support_iff.mp hj
  let evφ : F ⊗[ℚ] K →ₗ[ℚ] F :=
    (TensorProduct.rid ℚ F).toLinearMap.comp (LinearMap.lTensor F φ)
  have hsum0 := congrArg evφ hten0
  rw [map_zero, map_sum] at hsum0
  let qQ : ℚ[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i
  have hqQ_ne : qQ ≠ 0 := fun h0 ↦ hφ_ne <| by
    have hc := congrArg (fun r : ℚ[X] ↦ r.coeff p.natDegree) h0
    simp only [qQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_self, ↓reduceIte] at hc
    exact hc
  apply hz
  refine ⟨qQ, hqQ_ne, ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum0
  simp only [evφ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.smul_def]


end XOneHeckeSplitFiber

end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
