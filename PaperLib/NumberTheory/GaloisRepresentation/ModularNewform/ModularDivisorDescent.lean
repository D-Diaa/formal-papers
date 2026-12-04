/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDivisorReduction

/-!
# Function-Field Base Change, Number-Field Descent, and Order Comparison on `X₁(L)`

This module sets up function-field base change and finite number-field descent for `X₁(L)`:
1. Injectivity of `y1CoordRingMap (algebraMap K Ω)` over field extensions `K → Ω` and the induced
   embedding `y1FunctionFieldMap : Y1FunctionField K L →+* Y1FunctionField Ω L`, compatible with
   `x1FiberFunctionFieldEquivExplicit` and `x1FiberBaseChange`.
2. Finite number-field descent of a nonzero rational function `f ∈ (Y1FunctionField ℚ̄ L)ˣ`,
   a finite set of places `S`, and a finite set of scalars `T ⊂ ℚ̄` to an intermediate field
   `K ⊂ ℚ̄` finite over `ℚ`.
3. Invariance of orders of vanishing at `K`-rational points under field base change `K → Ω`,
   vanishing of orders outside the support, and exact descent of principal divisors
   `div_{X_K}(f_K) = ∑_{v ∈ S} (div_{ℚ̄}(f) v) • [p_v]`.

## Main Declarations

* `injective_y1CoordRingMap_of_field`, `y1FunctionFieldMap`,
  `x1FiberFunctionFieldEquivExplicit_naturality`
* `exists_descent_numberField_of_unit_and_places`
* `eq_of_baseChange_eq_section`, `ord_baseChange_eq_of_section`,
  `ord_eq_zero_of_ord_baseChange_eq_zero`
* `schemeWeilDivisorEquivY1Divisor`, `schemeWeilDivisorEquivY1Divisor_principal`,
  `principalDivisor_descent_eq_sum`
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorDescent

/-! ### 1. Function Field Base Change and Naturality -/

section FunctionFieldBaseChange

/-- Over a field extension `K → Ω` with `L` invertible in `K`, the base-change ring homomorphism
`Y1CoordRing K L →+* Y1CoordRing Ω L` is injective. -/
theorem injective_y1CoordRingMap_of_field (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) :
    Function.Injective (y1CoordRingMap (algebraMap K Ω) L h4) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K Ω)
    (LinearMap.ker_eq_bot.mpr (algebraMap K Ω).injective)
  let e := y1CoordRingBaseChangeEquiv K Ω L h4 hLK
  let _ : Algebra K (Y1CoordRing Ω L) :=
    ((algebraMap Ω (Y1CoordRing Ω L)).comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω (Y1CoordRing Ω L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let proj : Y1CoordRing Ω L →ₗ[K] Y1CoordRing K L :=
    (TensorProduct.lid K (Y1CoordRing K L)).toLinearMap ∘ₗ
      (TensorProduct.map r LinearMap.id) ∘ₗ
        (e.symm.toLinearEquiv.restrictScalars K).toLinearMap
  have hleft : ∀ a : Y1CoordRing K L, proj (y1CoordRingMap (algebraMap K Ω) L h4 a) = a := by
    intro a
    have h1 : e (1 ⊗ₜ[K] a) = y1CoordRingMap (algebraMap K Ω) L h4 a := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    rw [← h1]
    simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, AlgEquiv.toLinearEquiv_apply,
      AlgEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lid_tmul]
    have hr1 : r 1 = 1 := by
      have := LinearMap.congr_fun hr 1
      simpa [Algebra.linearMap_apply] using this
    rw [hr1, one_smul]
  exact Function.LeftInverse.injective hleft

/-- Canonical embedding of function fields `Y1FunctionField K L →+* Y1FunctionField Ω L` induced by
a field extension `K → Ω`. -/
noncomputable def y1FunctionFieldMap (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    [IsDomain (Y1CoordRing K L)] [IsDomain (Y1CoordRing Ω L)] :
    ModularCurveReduction.Y1FunctionField K L →+*
      ModularCurveReduction.Y1FunctionField Ω L :=
  IsFractionRing.lift
    (g := (algebraMap (Y1CoordRing Ω L)
      (ModularCurveReduction.Y1FunctionField Ω L)).comp
        (y1CoordRingMap (algebraMap K Ω) L h4))
    ((IsFractionRing.injective (Y1CoordRing Ω L)
      (ModularCurveReduction.Y1FunctionField Ω L)).comp
      (injective_y1CoordRingMap_of_field K Ω L h4 hLK))

@[simp]
theorem y1FunctionFieldMap_algebraMap (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    [IsDomain (Y1CoordRing K L)] [IsDomain (Y1CoordRing Ω L)]
    (a : Y1CoordRing K L) :
    y1FunctionFieldMap K Ω L h4 hLK
        (algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L) a) =
      algebraMap (Y1CoordRing Ω L) (ModularCurveReduction.Y1FunctionField Ω L)
        (y1CoordRingMap (algebraMap K Ω) L h4 a) :=
  IsLocalization.lift_eq _ a

theorem y1FunctionFieldMap_injective (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    [IsDomain (Y1CoordRing K L)] [IsDomain (Y1CoordRing Ω L)] :
    Function.Injective (y1FunctionFieldMap K Ω L h4 hLK) :=
  (y1FunctionFieldMap K Ω L h4 hLK).injective

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]

/-- Base change of `X₁(L)` along any field extension `K → Ω` is surjective. -/
instance surjective_x1FiberBaseChange_of_field (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω] :
    Surjective (x1FiberBaseChange L ℓ h4 hℓL K Ω) := by
  have hSpec : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
    ⟨fun y ↦ ⟨closedPoint Ω, Subsingleton.elim _ _⟩⟩
  exact MorphismProperty.of_isPullback (isPullback_x1FiberBaseChange L ℓ h4 hℓL K Ω).flip hSpec

/-- Base change of `X₁(L)` along any field extension `K → Ω` is dominant. -/
instance isDominant_x1FiberBaseChange_of_field (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω] :
    IsDominant (x1FiberBaseChange L ℓ h4 hℓL K Ω) :=
  inferInstance

/-- The affine chart `Y₁(L)` commutes with base change `x1FiberBaseChange K Ω`. -/
private theorem x1FiberAffineChart_comp_baseChange (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω] :
    x1FiberAffineChart L ℓ h4 hℓL Ω ≫ x1FiberBaseChange L ℓ h4 hℓL K Ω =
      Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap K Ω) L h4)) ≫
        x1FiberAffineChart L ℓ h4 hℓL K := by
  refine (isPullback_x1Fiber L ℓ h4 hℓL K).hom_ext ?_ ?_
  · rw [Category.assoc, x1FiberBaseChange_comp_fst,
      ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL Ω).w,
      Category.assoc, ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL K).w,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← y1CoordRingMap_comp,
      IsScalarTower.algebraMap_eq (ZLocAt ℓ) K Ω]
  · rw [Category.assoc, x1FiberBaseChange_comp_over,
      ← Category.assoc, x1FiberAffineChart_over,
      Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext c
    exact (y1CoordRingMap_algebraMap (algebraMap K Ω) L h4 c).symm

/-- On the affine chart `Y₁(L)`, pullback of sections along `x1FiberBaseChange K Ω` corresponds to
`y1CoordRingMap (algebraMap K Ω)` under `x1FiberAffineSectionsEquiv`. -/
theorem x1FiberAffineSectionsEquiv_naturality (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    (s : Γ(X1Fiber L ℓ h4 hℓL K, x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤)) :
    let g := x1FiberBaseChange L ℓ h4 hℓL K Ω
    let UK := x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤
    let UΩ := x1FiberAffineChart L ℓ h4 hℓL Ω ''ᵁ ⊤
    have hle : UΩ ≤ g ⁻¹ᵁ UK := by
      rintro _ ⟨x, -, rfl⟩
      change g (x1FiberAffineChart L ℓ h4 hℓL Ω x) ∈ UK
      rw [← Scheme.Hom.comp_apply, x1FiberAffineChart_comp_baseChange, Scheme.Hom.comp_apply]
      exact ⟨_, trivial, rfl⟩
    x1FiberAffineSectionsEquiv L ℓ h4 hℓL Ω (g.appLE UK UΩ hle s) =
      y1CoordRingMap (algebraMap K Ω) L h4 (x1FiberAffineSectionsEquiv L ℓ h4 hℓL K s) := by
  intro g UK UΩ hle
  let ιK := x1FiberAffineChart L ℓ h4 hℓL K
  let ιΩ := x1FiberAffineChart L ℓ h4 hℓL Ω
  have hw := x1FiberAffineChart_comp_baseChange L ℓ h4 hℓL K Ω
  have hθ : g.appLE UK UΩ hle ≫ (ιΩ.appIso ⊤).hom ≫
        (Scheme.ΓSpecIso (.of (Y1CoordRing Ω L))).hom =
      (ιK.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom ≫
        CommRingCat.ofHom (y1CoordRingMap (algebraMap K Ω) L h4) := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
      reassoc_of% Scheme.Hom.appLE_comp_appLE ιΩ g UK UΩ ⊤ hle
        (Scheme.Hom.preimage_image_eq _ _).ge]
    have hcomp : ∀ pf : ⊤ ≤ (ιΩ ≫ g) ⁻¹ᵁ UK,
        (ιΩ ≫ g).appLE UK ⊤ pf ≫ (Scheme.ΓSpecIso (.of (Y1CoordRing Ω L))).hom =
          ιK.appLE UK ⊤ (Scheme.Hom.preimage_image_eq _ _).ge ≫
            (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom ≫
              CommRingCat.ofHom (y1CoordRingMap (algebraMap K Ω) L h4) := by
      rw [hw]
      intro pf
      rw [← Scheme.Hom.appLE_comp_appLE
        (Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap K Ω) L h4))) ιK UK ⊤ ⊤
        (Scheme.Hom.preimage_image_eq _ _).ge le_top, Category.assoc]
      congr 1
      rw [show Scheme.Hom.appLE _ ⊤ ⊤ le_top = Scheme.Hom.appTop _ from Scheme.Hom.appLE_eq_app _,
        Scheme.ΓSpecIso_naturality]
    exact hcomp _
  rw [x1FiberAffineSectionsEquiv_apply, x1FiberAffineSectionsEquiv_apply]
  exact congrArg (fun f : Γ(X1Fiber L ℓ h4 hℓL K, UK) ⟶ _ ↦ f.hom s) hθ

/-- Naturality of `x1FiberFunctionFieldEquivExplicit` with respect to field base change `K → Ω`. -/
theorem x1FiberFunctionFieldEquivExplicit_naturality (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsIntegral (X1Fiber L ℓ h4 hℓL Ω)]
    [IsDomain (Y1CoordRing K L)] [IsDomain (Y1CoordRing Ω L)] (hLK : IsUnit (L : K))
    (f : (X1Fiber L ℓ h4 hℓL K).functionField) :
    x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL Ω
        ((x1FiberBaseChange L ℓ h4 hℓL K Ω).functionFieldMap f) =
      y1FunctionFieldMap K Ω L h4 hLK (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K f) := by
  let g := x1FiberBaseChange L ℓ h4 hℓL K Ω
  let UK := x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤
  let UΩ := x1FiberAffineChart L ℓ h4 hℓL Ω ''ᵁ ⊤
  have hVK : IsAffineOpen UK := (isAffineOpen_top _).image_of_isOpenImmersion _
  have := functionField_isFractionRing_of_isAffineOpen (X1Fiber L ℓ h4 hℓL K) UK hVK
  have hle : UΩ ≤ g ⁻¹ᵁ UK := by
    rintro _ ⟨x, -, rfl⟩
    change g (x1FiberAffineChart L ℓ h4 hℓL Ω x) ∈ UK
    rw [← Scheme.Hom.comp_apply, x1FiberAffineChart_comp_baseChange, Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  let φ₁ : (X1Fiber L ℓ h4 hℓL K).functionField →+* ModularCurveReduction.Y1FunctionField Ω L :=
    (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL Ω).toRingHom.comp g.functionFieldMap.hom
  let φ₂ : (X1Fiber L ℓ h4 hℓL K).functionField →+* ModularCurveReduction.Y1FunctionField Ω L :=
    (y1FunctionFieldMap K Ω L h4 hLK).comp
      (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K).toRingHom
  suffices h : φ₁ = φ₂ from RingHom.congr_fun h f
  refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(X1Fiber L ℓ h4 hℓL K, UK)) ?_
  ext s
  change x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL Ω
      (g.functionFieldMap ((X1Fiber L ℓ h4 hℓL K).germToFunctionField UK s)) =
    y1FunctionFieldMap K Ω L h4 hLK
      (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
        ((X1Fiber L ℓ h4 hℓL K).germToFunctionField UK s))
  have hgerm : g.functionFieldMap ((X1Fiber L ℓ h4 hℓL K).germToFunctionField UK s) =
      (X1Fiber L ℓ h4 hℓL Ω).germToFunctionField UΩ (g.appLE UK UΩ hle s) := by
    have h1 : (X1Fiber L ℓ h4 hℓL K).germToFunctionField UK ≫ g.functionFieldMap =
        g.appLE UK UΩ hle ≫ (X1Fiber L ℓ h4 hℓL Ω).germToFunctionField UΩ := by
      rw [g.germToFunctionField_functionFieldMap UK, Scheme.Hom.appLE, Category.assoc]
      congr 1
      have hgenUΩ : genericPoint (X1Fiber L ℓ h4 hℓL Ω) ∈ UΩ :=
        ((genericPoint_spec _).mem_open_set_iff UΩ.2).mpr
          ⟨_, trivial, (Classical.arbitrary UΩ).2⟩
      exact (TopCat.Presheaf.germ_res (X1Fiber L ℓ h4 hℓL Ω).presheaf
        (homOfLE hle) (genericPoint _) hgenUΩ).symm
    exact congrArg (fun k : Γ(X1Fiber L ℓ h4 hℓL K, UK) ⟶ _ ↦ k.hom s) h1
  rw [hgerm, x1FiberFunctionFieldEquivExplicit_germ, x1FiberFunctionFieldEquivExplicit_germ,
    y1FunctionFieldMap_algebraMap, x1FiberAffineSectionsEquiv_naturality]

end FunctionFieldBaseChange

/-! ### 2. Finite Number-Field Descent and Order Comparison -/

section DescentAndOrderComparison

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]

omit [Fact ℓ.Prime] [IsDomain (Y1CoordRing ℚ L)] in
/-- Every element of `Y1CoordRing (AlgebraicClosure ℚ) L` descends to a finite set of scalars in
`AlgebraicClosure ℚ`. -/
theorem exists_finset_descent_y1CoordRing (a : Y1CoordRing (AlgebraicClosure ℚ) L) :
    ∃ F : Finset (AlgebraicClosure ℚ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)),
      (F : Set (AlgebraicClosure ℚ)) ⊆ (K : Set (AlgebraicClosure ℚ)) →
      ∃ aK : Y1CoordRing K L,
        y1CoordRingMap (algebraMap K (AlgebraicClosure ℚ)) L h4 aK = a := by
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let e := y1CoordRingBaseChangeEquiv ℚ (AlgebraicClosure ℚ) L h4 hLℚ
  obtain ⟨z, rfl⟩ := e.surjective a
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    refine ⟨{c}, fun K hK ↦ ?_⟩
    have hc : c ∈ K := hK (by simp)
    refine ⟨algebraMap K (Y1CoordRing K L) ⟨c, hc⟩ *
        y1CoordRingMap (algebraMap ℚ K) L h4 b, ?_⟩
    rw [map_mul, y1CoordRingMap_algebraMap]
    have hcomp1 : y1CoordRingMap (algebraMap K (AlgebraicClosure ℚ)) L h4
        (y1CoordRingMap (algebraMap ℚ K) L h4 b) =
        y1CoordRingMap (algebraMap ℚ (AlgebraicClosure ℚ)) L h4 b := by
      rw [← RingHom.comp_apply, ← y1CoordRingMap_comp]
      have hcomp : (algebraMap K (AlgebraicClosure ℚ)).comp (algebraMap ℚ K) =
          algebraMap ℚ (AlgebraicClosure ℚ) := by
        ext q; exact (IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure ℚ) q).symm
      rw [hcomp]
    rw [hcomp1, y1CoordRingBaseChangeEquiv_tmul]
    rfl
  | add z₁ z₂ ih₁ ih₂ =>
    classical
    obtain ⟨F₁, hF₁⟩ := ih₁
    obtain ⟨F₂, hF₂⟩ := ih₂
    refine ⟨F₁ ∪ F₂, fun K hK ↦ ?_⟩
    have hK₁ : (F₁ : Set (AlgebraicClosure ℚ)) ⊆ (K : Set (AlgebraicClosure ℚ)) := by
      intro x hx; exact hK (by simp [hx])
    have hK₂ : (F₂ : Set (AlgebraicClosure ℚ)) ⊆ (K : Set (AlgebraicClosure ℚ)) := by
      intro x hx; exact hK (by simp [hx])
    obtain ⟨a₁, ha₁⟩ := hF₁ K hK₁
    obtain ⟨a₂, ha₂⟩ := hF₂ K hK₂
    exact ⟨a₁ + a₂, by rw [map_add, map_add, ha₁, ha₂]⟩

/-- For any intermediate field `K` of `AlgebraicClosure ℚ / ℚ`, the canonical `ZLocAt ℓ → K` map
composes with `K → AlgebraicClosure ℚ` to the standard `ZLocAt ℓ → AlgebraicClosure ℚ` map. -/
theorem zLocAtToCharZero_comp_intermediateField
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (algebraMap K (AlgebraicClosure ℚ)).comp (zLocAtToCharZero ℓ K) =
      algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) := by
  rw [algebraMap_zLocAt_algClosure_eq (ℓ := ℓ)]
  exact IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (by
    ext n
    change algebraMap K (AlgebraicClosure ℚ) (zLocAtToCharZero ℓ K (algebraMap ℤ (ZLocAt ℓ) n)) =
      zLocAtToCharZero ℓ (AlgebraicClosure ℚ) (algebraMap ℤ (ZLocAt ℓ) n)
    simp only [eq_intCast, map_intCast])

/-- Every `AlgebraicClosure ℚ`-point of `X1Model` over `ZLocAt ℓ` descends to a finite set of
scalars in `AlgebraicClosure ℚ`. -/
theorem exists_finset_descent_x1Model_point
    (x : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Model L ℓ h4 hℓL)
    (hx : x ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ)))) :
    ∃ F : Finset (AlgebraicClosure ℚ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)),
      (F : Set (AlgebraicClosure ℚ)) ⊆ (K : Set (AlgebraicClosure ℚ)) →
      ∃ xK : Spec (.of K) ⟶ X1Model L ℓ h4 hℓL,
        xK ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
          Spec.map (CommRingCat.ofHom (zLocAtToCharZero ℓ K)) ∧
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))) ≫ xK = x := by
  let p := x (closedPoint (AlgebraicClosure ℚ))
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ :=
    (X1Model L ℓ h4 hℓL).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  let U' : (X1Model L ℓ h4 hℓL).Opens := U
  have hU' : IsAffineOpen U' := hU
  have hxU : Set.range x ⊆ (U' : Set (X1Model L ℓ h4 hℓL)) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (closedPoint (AlgebraicClosure ℚ))]
    exact hpU
  let xU : Spec (.of (AlgebraicClosure ℚ)) ⟶ Spec Γ(X1Model L ℓ h4 hℓL, U') :=
    IsOpenImmersion.lift U'.ι x (by simpa using hxU) ≫ hU'.isoSpec.hom
  have hxU_fac : xU ≫ hU'.fromSpec = x := by
    rw [Category.assoc, hU'.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
  let φ : Γ(X1Model L ℓ h4 hℓL, U') →+* AlgebraicClosure ℚ :=
    (Spec.preimage xU).hom
  have hx_eq : Spec.map (CommRingCat.ofHom φ) ≫ hU'.fromSpec = x := by
    rw [← hxU_fac]
    congr 1
    exact Spec.map_preimage xU
  let toBase := X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))
  let ψ : ZLocAt ℓ →+* Γ(X1Model L ℓ h4 hℓL, U') :=
    ((Scheme.ΓSpecIso (.of (ZLocAt ℓ))).inv ≫ toBase.appLE ⊤ U' le_top).hom
  have hfromSpec_over : hU'.fromSpec ≫ toBase = Spec.map (CommRingCat.ofHom ψ) := by
    have h1 : hU'.fromSpec = hU'.isoSpec.inv ≫ U'.ι := hU'.isoSpec_inv_ι.symm
    have h3 : (hU'.fromSpec ≫ toBase).appTop =
        (Scheme.ΓSpecIso (.of (ZLocAt ℓ))).hom ≫ CommRingCat.ofHom ψ ≫
          (Scheme.ΓSpecIso Γ(X1Model L ℓ h4 hℓL, U')).inv := by
      rw [Scheme.Hom.comp_appTop, h1, Scheme.Hom.comp_appTop, hU'.isoSpec_inv_appTop]
      simp only [ψ, CommRingCat.ofHom_hom, Category.assoc, Iso.hom_inv_id_assoc]
      have hι : U'.ι.appTop ≫ U'.topIso.hom =
          (X1Model L ℓ h4 hℓL).presheaf.map (homOfLE le_top).op := by
        rw [Scheme.Hom.appTop, Scheme.Opens.ι_app, Scheme.Opens.topIso_hom]
        exact ((X1Model L ℓ h4 hℓL).presheaf.map_comp _ _).symm.trans
          (congrArg _ (Subsingleton.elim _ _))
      rw [← Category.assoc U'.ι.appTop, hι, ← Category.assoc]
      congr 1
    rw [← Spec.map_preimage (hU'.fromSpec ≫ toBase)]
    congr 1
    rw [← cancel_epi (Scheme.ΓSpecIso (.of (ZLocAt ℓ))).hom,
      ← cancel_mono (Scheme.ΓSpecIso Γ(X1Model L ℓ h4 hℓL, U')).inv]
    have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage (hU'.fromSpec ≫ toBase))
    rw [Spec.map_preimage] at hnat
    rw [Category.assoc, Category.assoc, ← h3, ← Category.assoc, ← hnat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hφψ : φ.comp ψ = algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) := by
    have hSpec : Spec.map (CommRingCat.ofHom (φ.comp ψ)) =
        Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ))) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hfromSpec_over, ← Category.assoc, hx_eq, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp hSpec)
  have hFT : ψ.FiniteType := by
    have h1 : (toBase.appLE ⊤ U' le_top).hom.FiniteType :=
      toBase.finiteType_appLE (isAffineOpen_top _) hU' le_top
    have h2 : ((Scheme.ΓSpecIso (.of (ZLocAt ℓ))).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of (ZLocAt ℓ))).symm.commRingCatIsoToRingEquiv.surjective
    exact h1.comp h2
  let _ : Algebra (ZLocAt ℓ) Γ(X1Model L ℓ h4 hℓL, U') := ψ.toAlgebra
  have hAlgFT : Algebra.FiniteType (ZLocAt ℓ) Γ(X1Model L ℓ h4 hℓL, U') :=
    RingHom.finiteType_algebraMap.mp hFT
  obtain ⟨G, hG⟩ := hAlgFT.out
  classical
  refine ⟨G.image φ, fun K hK ↦ ?_⟩
  have hmem : ∀ a : Γ(X1Model L ℓ h4 hℓL, U'), φ a ∈ K := by
    have hsub : (⊤ : Subalgebra (ZLocAt ℓ) Γ(X1Model L ℓ h4 hℓL, U')) ≤
        { carrier := {a | φ a ∈ K}
          mul_mem' := fun ha hb ↦ by simpa using K.mul_mem ha hb
          one_mem' := by simp
          add_mem' := fun ha hb ↦ by simpa using K.add_mem ha hb
          zero_mem' := by simp
          algebraMap_mem' := fun r ↦ by
            change φ (ψ r) ∈ K
            rw [← RingHom.comp_apply, hφψ, ← zLocAtToCharZero_comp_intermediateField ℓ K,
              RingHom.comp_apply]
            exact (zLocAtToCharZero ℓ K r).2 } := by
      rw [← hG, Algebra.adjoin_le_iff]
      intro g hg
      exact hK (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hg))
    intro a
    exact hsub (Algebra.mem_top : a ∈ (⊤ : Subalgebra (ZLocAt ℓ) _))
  let φK : Γ(X1Model L ℓ h4 hℓL, U') →+* K := φ.codRestrict K.toSubring hmem
  refine ⟨Spec.map (CommRingCat.ofHom φK) ≫ hU'.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, hfromSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext
    exact IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (by
      ext n
      change φ (ψ (algebraMap ℤ (ZLocAt ℓ) n)) =
        (zLocAtToCharZero ℓ K (algebraMap ℤ (ZLocAt ℓ) n) : AlgebraicClosure ℚ)
      rw [← RingHom.comp_apply, hφψ, ← zLocAtToCharZero_comp_intermediateField ℓ K,
        RingHom.comp_apply]
      rfl)
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hx_eq]
    congr 2

/-- **Finite number-field descent**: given a nonzero rational function `f`, a finite set of places
`S` on `Y₁(L)_{ℚ̄}`, and a finite set of scalars `T ⊂ ℚ̄`, there exists a finite number field
`K : IntermediateField ℚ ℚ̄` such that `f` descends to `fK ∈ (Y1FunctionField K L)ˣ`, every place
in `S` descends to a `K`-section of `X₁(L)_K`, and `T ⊆ K`. -/
theorem exists_descent_numberField_of_unit_and_places
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (f : (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)ˣ)
    (S : Finset (Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)))
    (T : Finset (AlgebraicClosure ℚ)) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ K ∧
      (∀ t ∈ T, t ∈ K) ∧
      let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
      let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
        IsScalarTower.of_algebraMap_eq fun r ↦
          (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
      let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_charZero L h4 K
      (∃ fK : (ModularCurveReduction.Y1FunctionField K L)ˣ,
        y1FunctionFieldMap K (AlgebraicClosure ℚ) L h4
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))) (fK : _) = (f : _)) ∧
      (∀ v ∈ S, ∃ (sK : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
        (hsK : sK ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))),
        sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) sK hsK =
          ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v).1) := by
  classical
  have : IsIntegral (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)) :=
    isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL (AlgebraicClosure ℚ)
      (algebraMap_zLocAt_algClosure_eq (ℓ := ℓ))
  obtain ⟨⟨num, den⟩, hf_eq⟩ := IsLocalization.mk'_surjective
    (nonZeroDivisors (Y1CoordRing (AlgebraicClosure ℚ) L))
    (f : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
  dsimp only at hf_eq
  obtain ⟨F_num, hF_num⟩ := exists_finset_descent_y1CoordRing L h4 num
  obtain ⟨F_den, hF_den⟩ := exists_finset_descent_y1CoordRing L h4 (den : _)
  have hS_desc : ∀ v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L),
      ∃ Fv : Finset (AlgebraicClosure ℚ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)),
        (Fv : Set (AlgebraicClosure ℚ)) ⊆ (K : Set (AlgebraicClosure ℚ)) →
        ∃ xK : Spec (.of K) ⟶ X1Model L ℓ h4 hℓL,
          xK ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
            Spec.map (CommRingCat.ofHom (zLocAtToCharZero ℓ K)) ∧
          Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))) ≫ xK =
            ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v).1 ≫
              x1FiberFst L ℓ h4 hℓL (AlgebraicClosure ℚ) := fun v ↦ by
    let s := (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v
    refine exists_finset_descent_x1Model_point L ℓ h4 hℓL
      (s.1 ≫ x1FiberFst L ℓ h4 hℓL (AlgebraicClosure ℚ)) ?_
    rw [Category.assoc, (isPullback_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)).w,
      ← Category.assoc, s.2, Category.id_comp]
  choose Fv hFv using hS_desc
  let F : Finset (AlgebraicClosure ℚ) := F_num ∪ F_den ∪ T ∪ S.biUnion Fv
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (F : Set (AlgebraicClosure ℚ))
  have hFinK : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hF_sub : (F : Set (AlgebraicClosure ℚ)) ⊆ (K : Set (AlgebraicClosure ℚ)) :=
    IntermediateField.subset_adjoin ℚ (F : Set (AlgebraicClosure ℚ))
  refine ⟨K, hFinK, fun t ht ↦ hF_sub (by simp [F, ht]), ?_⟩
  let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_charZero L h4 K
  constructor
  · obtain ⟨numK, hnumK⟩ := hF_num K (fun x hx ↦ hF_sub (by simp [F, hx]))
    obtain ⟨denK, hdenK⟩ := hF_den K (fun x hx ↦ hF_sub (by simp [F, hx]))
    have hden_ne : (den : Y1CoordRing (AlgebraicClosure ℚ) L) ≠ 0 :=
      nonZeroDivisors.ne_zero den.2
    have hdenK_ne : denK ≠ 0 := fun h0 ↦ hden_ne (by rw [← hdenK, h0, map_zero])
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hf0 : (f : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) = 0 := by
        rw [← hf_eq, h0, IsLocalization.mk'_zero]
      exact Units.ne_zero f hf0
    have hnumK_ne : numK ≠ 0 := fun h0 ↦ hnum_ne (by rw [← hnumK, h0, map_zero])
    let valK : ModularCurveReduction.Y1FunctionField K L :=
      algebraMap (Y1CoordRing K L) _ numK / algebraMap (Y1CoordRing K L) _ denK
    have hvalK_ne : valK ≠ 0 := div_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hnumK_ne)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hdenK_ne)
    refine ⟨Units.mk0 valK hvalK_ne, ?_⟩
    rw [Units.val_mk0, map_div₀, y1FunctionFieldMap_algebraMap, y1FunctionFieldMap_algebraMap,
      hnumK, hdenK, ← hf_eq, IsFractionRing.mk'_eq_div]
  · intro v hv
    obtain ⟨xK, hxK_over, hxK_comp⟩ := hFv v K (fun x hx ↦
      hF_sub (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hx⟩))))
    let sK : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K :=
      (isPullback_x1Fiber L ℓ h4 hℓL K).lift xK (𝟙 (Spec (.of K)))
        (by rw [hxK_over, Category.id_comp])
    have hsK : sK ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) :=
      IsPullback.lift_snd _ _ _ _
    refine ⟨sK, hsK, ?_⟩
    refine (isPullback_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)).hom_ext ?_ ?_
    · conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL K (AlgebraicClosure ℚ)]
      rw [← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc,
        IsPullback.lift_fst, hxK_comp]
    · rw [sectionBaseChange_over,
        ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v).2]

/-- **Uniqueness of base-changed rational points**: if `s_K` is a `K`-section of `X₁(L)_K` and
`w : X₁(L)_Ω` maps to `s_K (closedPoint K)` under `x1FiberBaseChange K Ω`, then `w` is the image of
`closedPoint Ω` under `sectionBaseChange K Ω s_K`. -/
theorem eq_of_baseChange_eq_section (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    (sK : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
    (hsK : sK ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (w : X1Fiber L ℓ h4 hℓL Ω)
    (hw : x1FiberBaseChange L ℓ h4 hℓL K Ω w = sK (closedPoint K)) :
    w = sectionBaseChange L ℓ h4 hℓL K Ω sK hsK (closedPoint Ω) := by
  let g := x1FiberBaseChange L ℓ h4 hℓL K Ω
  let sΩ := sectionBaseChange L ℓ h4 hℓL K Ω sK hsK
  let hpb := isPullback_sectionBaseChange L ℓ h4 hℓL K Ω sK hsK
  obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := sK)
    w (closedPoint K) hw
  let e : Spec (.of Ω) ≅ Limits.pullback g sK := hpb.isoPullback
  let u : Spec (.of Ω) := e.inv z
  have hu : sΩ u = w := by
    have hcomp : sΩ = e.hom ≫ Limits.pullback.fst g sK := (hpb.isoPullback_hom_fst).symm
    rw [hcomp, Scheme.Hom.comp_apply]
    change (Limits.pullback.fst g sK) ((e.inv ≫ e.hom) z) = w
    rw [Iso.inv_hom_id]
    exact hz₁
  rw [← hu, Subsingleton.elim u (closedPoint Ω)]

/-- For a field-valued section `s : Spec K ⟶ X` on an affine open `U` containing
`p = s (closedPoint K)`, the ideal `s.ker.ideal U` equals `(U.2.primeIdealOf ⟨p, hpU⟩).asIdeal`. -/
private theorem ker_ideal_section_eq_primeIdealOf {K : Type} [Field K] {X : Scheme.{0}}
    (s : Spec (.of K) ⟶ X) [IsClosedImmersion s]
    (U : X.affineOpens) (hpU : s (closedPoint K) ∈ U.1) :
    s.ker.ideal U = (U.2.primeIdealOf ⟨s (closedPoint K), hpU⟩).asIdeal := by
  ext a
  have hpre : s ⁻¹ᵁ U.1 = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    change s z ∈ U.1
    rw [Subsingleton.elim z (closedPoint K)]
    exact hpU
  let eField : Γ(Spec (.of K), s ⁻¹ᵁ U.1) ≃+* K :=
    ((Spec (.of K)).presheaf.mapIso (eqToIso hpre).op).commRingCatIsoToRingEquiv.symm.trans
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have : Nontrivial ((Spec (.of K)).presheaf.stalk (closedPoint K)) :=
    ((Spec (.of K)).isLocalRing (closedPoint K)).toNontrivial
  have hunit_iff : ∀ r : Γ(Spec (.of K), s ⁻¹ᵁ U.1),
      IsUnit (((Spec (.of K)).presheaf.germ (s ⁻¹ᵁ U.1) (closedPoint K) hpU).hom r) ↔ r ≠ 0 := by
    intro r
    constructor
    · intro hu hr0
      rw [hr0, map_zero] at hu
      exact not_isUnit_zero hu
    · intro hr
      have hr' : IsUnit (eField r) := isUnit_iff_ne_zero.mpr (by simpa using hr)
      have hrU : IsUnit r := by
        simpa [eField.symm_apply_apply] using hr'.map eField.symm.toRingHom
      exact hrU.map _
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker,
    ← not_ne_iff, ← hunit_iff,
    ← Scheme.mem_basicOpen (Spec (.of K)) ((s.app U.1).hom a) (closedPoint K) hpU,
    ← Scheme.preimage_basicOpen]
  exact (U.2.mem_basicOpen_iff_notMem_primeIdealOf ⟨s (closedPoint K), hpU⟩ a).not.trans not_not

/-- **Stalk maximal-ideal preservation under field base change at a `K`-rational point**: if
`g := x1FiberBaseChange K Ω` and `p_Ω` is the base change of a `K`-section `s_K` with image `p_K`,
then `g.stalkMap p_Ω` maps `maximalIdeal 𝒪_{X_K, p_K}` onto `maximalIdeal 𝒪_{X_Ω, p_Ω}`. -/
private theorem map_maximalIdeal_stalkMap_section (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    (sK : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
    (hsK : sK ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    let g := x1FiberBaseChange L ℓ h4 hℓL K Ω
    let sΩ := sectionBaseChange L ℓ h4 hℓL K Ω sK hsK
    let pΩ := sΩ (closedPoint Ω)
    (maximalIdeal ((X1Fiber L ℓ h4 hℓL K).presheaf.stalk (g pΩ))).map (g.stalkMap pΩ).hom =
      maximalIdeal ((X1Fiber L ℓ h4 hℓL Ω).presheaf.stalk pΩ) := by
  intro g sΩ pΩ
  let XK := X1Fiber L ℓ h4 hℓL K
  let XΩ := X1Fiber L ℓ h4 hℓL Ω
  have : IsClosedImmersion sK := sK.isClosedImmersion_of_comp_eq_id hsK
  have : IsClosedImmersion sΩ :=
    sΩ.isClosedImmersion_of_comp_eq_id (sectionBaseChange_over L ℓ h4 hℓL K Ω sK hsK)
  have hgpΩ : g pΩ = sK (closedPoint K) := by
    change (sΩ ≫ g) (closedPoint Ω) = sK (closedPoint K)
    rw [sectionBaseChange_comp_baseChange]
    exact congrArg sK (Subsingleton.elim _ _)
  obtain ⟨_, ⟨U, hU, rfl⟩, hpKU, -⟩ :=
    XK.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g pΩ)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hpΩV, hVU⟩ :=
    XΩ.isBasis_affineOpens.exists_subset_of_mem_open hpKU (g ⁻¹ᵁ U).isOpen
  have hkerΩ : sΩ.ker = sK.ker.comap g :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback sK
      (isPullback_sectionBaseChange L ℓ h4 hℓL K Ω sK hsK)
  have hUK : (sK.ker.ideal ⟨U, hU⟩).map (XK.presheaf.germ U (g pΩ) hpKU).hom =
      maximalIdeal (XK.presheaf.stalk (g pΩ)) := by
    let _ := XK.presheaf.algebra_section_stalk ⟨g pΩ, hpKU⟩
    have := hU.isLocalization_stalk ⟨g pΩ, hpKU⟩
    have hprime : sK.ker.ideal ⟨U, hU⟩ = (hU.primeIdealOf ⟨g pΩ, hpKU⟩).asIdeal := by
      rw [ker_ideal_section_eq_primeIdealOf sK ⟨U, hU⟩ (hgpΩ ▸ hpKU)]
      congr 2
      exact Subtype.ext hgpΩ.symm
    rw [hprime]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal
      (hU.primeIdealOf ⟨g pΩ, hpKU⟩).asIdeal (XK.presheaf.stalk (g pΩ))
  have hVΩ : (sΩ.ker.ideal ⟨V, hV⟩).map (XΩ.presheaf.germ V pΩ hpΩV).hom =
      maximalIdeal (XΩ.presheaf.stalk pΩ) := by
    let _ := XΩ.presheaf.algebra_section_stalk ⟨pΩ, hpΩV⟩
    have := hV.isLocalization_stalk ⟨pΩ, hpΩV⟩
    rw [ker_ideal_section_eq_primeIdealOf sΩ ⟨V, hV⟩ hpΩV]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal
      (hV.primeIdealOf ⟨pΩ, hpΩV⟩).asIdeal (XΩ.presheaf.stalk pΩ)
  have hcomm : g.appLE U V hVU ≫ XΩ.presheaf.germ V pΩ hpΩV =
      XK.presheaf.germ U (g pΩ) hpKU ≫ g.stalkMap pΩ := by
    simp only [Scheme.Hom.appLE, Category.assoc]
    rw [TopCat.Presheaf.germ_res, Scheme.Hom.germ_stalkMap]
  rw [← hUK, ← hVΩ, hkerΩ, Scheme.IdealSheafData.ideal_comap_of_le sK.ker g ⟨U, hU⟩ ⟨V, hV⟩ hVU,
    Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hcomm]

/-- Every nonzero element of the fraction field of a DVR with uniformizer `ϖ` has the form
`u * ϖ ^ n` for a unit `u` of the DVR and an integer `n : ℤ`. -/
private theorem exists_eq_mul_zpow_dvr {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) {x : K} (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : Rˣ), x = algebraMap R K (u : R) * (algebraMap R K ϖ) ^ n := by
  obtain ⟨⟨a, s⟩, hx_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  dsimp only at hx_eq
  have ha : a ≠ 0 := fun h0 ↦ hx (by rw [← hx_eq, h0, IsLocalization.mk'_zero])
  have hs : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  obtain ⟨m, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  obtain ⟨k, us, hs_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hϖ
  have hϖK : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  refine ⟨(m : ℤ) - (k : ℤ), ua * us⁻¹, ?_⟩
  rw [← hx_eq, IsFractionRing.mk'_eq_div, hs_eq]
  simp only [Units.val_mul, map_mul, map_pow, zpow_sub₀ hϖK, zpow_natCast]
  have hus : algebraMap R K (us : R) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (Units.ne_zero us)
  have hus_inv : algebraMap R K ((us⁻¹ : Rˣ) : R) = (algebraMap R K (us : R))⁻¹ := by
    apply mul_left_cancel₀ hus
    rw [← map_mul, mul_inv_cancel₀ hus]
    exact (congrArg (algebraMap R K) us.mul_inv).trans (map_one _)
  rw [hus_inv]
  field_simp [hus, pow_ne_zero _ hϖK]

/-- **Order invariance at a `K`-rational point under field base change**: for any `K`-section `s_K`
of `X₁(L)_K`, the order of vanishing of `g.functionFieldMap f_K` at the base-changed point `p_Ω`
equals the order of vanishing of `f_K` at `p_K`. -/
theorem ord_baseChange_eq_of_section (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsIntegral (X1Fiber L ℓ h4 hℓL Ω)]
    (sK : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
    (hsK : sK ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (fK : (X1Fiber L ℓ h4 hℓL K).functionField) :
    let g := x1FiberBaseChange L ℓ h4 hℓL K Ω
    let pΩ := sectionBaseChange L ℓ h4 hℓL K Ω sK hsK (closedPoint Ω)
    (X1Fiber L ℓ h4 hℓL Ω).ord (g.functionFieldMap fK) pΩ =
      (X1Fiber L ℓ h4 hℓL K).ord fK (sK (closedPoint K)) := by
  intro g pΩ
  let XK := X1Fiber L ℓ h4 hℓL K
  let XΩ := X1Fiber L ℓ h4 hℓL Ω
  have hgpΩ : g pΩ = sK (closedPoint K) := by
    change (sectionBaseChange L ℓ h4 hℓL K Ω sK hsK ≫ g) (closedPoint Ω) = sK (closedPoint K)
    rw [sectionBaseChange_comp_baseChange]
    exact congrArg sK (Subsingleton.elim _ _)
  rcases eq_or_ne fK 0 with rfl | hfK
  · simp
  have hpK_codim : Order.coheight (g pΩ) = 1 :=
    (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K (g pΩ)).mp
      (hgpΩ ▸ TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hsK)
  have hpΩ_codim : Order.coheight pΩ = 1 :=
    (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL Ω pΩ).mp
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
        (sectionBaseChange_over L ℓ h4 hℓL K Ω sK hsK))
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL Ω
  have : IsDiscreteValuationRing (XK.presheaf.stalk (g pΩ)) :=
    inferInstanceAs (IsDiscreteValuationRing (XK.presheaf.stalk (⟨g pΩ, hpK_codim⟩ :
      CodimensionOnePoint XK)))
  have : IsDiscreteValuationRing (XΩ.presheaf.stalk pΩ) :=
    inferInstanceAs (IsDiscreteValuationRing (XΩ.presheaf.stalk (⟨pΩ, hpΩ_codim⟩ :
      CodimensionOnePoint XΩ)))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (XK.presheaf.stalk (g pΩ))
  have hϖ_max : maximalIdeal (XK.presheaf.stalk (g pΩ)) = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖΩ_max : maximalIdeal (XΩ.presheaf.stalk pΩ) = Ideal.span {(g.stalkMap pΩ).hom ϖ} := by
    rw [← map_maximalIdeal_stalkMap_section L ℓ h4 hℓL K Ω sK hsK, hϖ_max, Ideal.map_span,
      Set.image_singleton]
  have hϖ_ne : algebraMap (XK.presheaf.stalk (g pΩ)) XK.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero
  have hord_ϖK : XK.ord (algebraMap (XK.presheaf.stalk (g pΩ)) XK.functionField ϖ) (g pΩ) = 1 :=
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one (X := XK)
      hpK_codim (specializes_rfl : g pΩ ⤳ g pΩ) (p := ϖ)
      (by simpa [TopCat.Presheaf.stalkSpecializes_refl] using hϖ_max)
  have hord_ϖΩ : XΩ.ord (g.functionFieldMap
      (algebraMap (XK.presheaf.stalk (g pΩ)) XK.functionField ϖ)) pΩ = 1 := by
    rw [g.functionFieldMap_algebraMap_stalk pΩ ϖ]
    exact TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one (X := XΩ)
      hpΩ_codim (specializes_rfl : pΩ ⤳ pΩ) (p := (g.stalkMap pΩ).hom ϖ)
      (by simpa [TopCat.Presheaf.stalkSpecializes_refl] using hϖΩ_max)
  obtain ⟨n, u, hu⟩ := exists_eq_mul_zpow_dvr hϖ hfK
  have huK_ne : algebraMap (XK.presheaf.stalk (g pΩ)) XK.functionField (u : _) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Units.ne_zero u)
  have huK_ord : XK.ord (algebraMap (XK.presheaf.stalk (g pΩ)) XK.functionField (u : _)) (g pΩ) =
      0 := by
    rw [TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff (X := XK)
      hpK_codim specializes_rfl (Units.ne_zero u)]
    simp [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal, u.isUnit]
  have huΩ_ne : (g.stalkMap pΩ).hom (u : _) ≠ 0 :=
    (u.isUnit.map (g.stalkMap pΩ).hom).ne_zero
  have huΩ_ord : XΩ.ord (g.functionFieldMap
      (algebraMap (XK.presheaf.stalk (g pΩ)) XK.functionField (u : _))) pΩ = 0 := by
    rw [g.functionFieldMap_algebraMap_stalk pΩ (u : _),
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff (X := XΩ)
        hpΩ_codim specializes_rfl huΩ_ne]
    simp [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal]
  have hordK : XK.ord fK (g pΩ) = n := by
    rw [hu, XK.ord_mul huK_ne (zpow_ne_zero n hϖ_ne), XK.ord_zpow, huK_ord, hord_ϖK, zero_add,
      mul_one]
  have hordΩ : XΩ.ord (g.functionFieldMap fK) pΩ = n := by
    rw [hu, map_mul, map_zpow₀,
      XΩ.ord_mul ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr huK_ne)
        (zpow_ne_zero n ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr hϖ_ne)),
      XΩ.ord_zpow, huΩ_ord, hord_ϖΩ, zero_add, mul_one]
  rw [← hgpΩ, hordΩ, hordK]

/-- If `g.functionFieldMap f_K` has order `0` at a codimension-one point `w : X₁(L)_Ω`, then `f_K`
has order `0` at `g w : X₁(L)_K`. -/
theorem ord_eq_zero_of_ord_baseChange_eq_zero (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsIntegral (X1Fiber L ℓ h4 hℓL Ω)]
    {fK : (X1Fiber L ℓ h4 hℓL K).functionField} (hfK : fK ≠ 0)
    (w : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL Ω))
    (hw : (X1Fiber L ℓ h4 hℓL Ω).ord ((x1FiberBaseChange L ℓ h4 hℓL K Ω).functionFieldMap fK)
      (w : X1Fiber L ℓ h4 hℓL Ω) = 0) :
    (X1Fiber L ℓ h4 hℓL K).ord fK (x1FiberBaseChange L ℓ h4 hℓL K Ω w) = 0 := by
  let g := x1FiberBaseChange L ℓ h4 hℓL K Ω
  let XK := X1Fiber L ℓ h4 hℓL K
  let XΩ := X1Fiber L ℓ h4 hℓL Ω
  by_cases hgw : Order.coheight (g w) = 1
  swap
  · exact AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one hgw fK
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  have : IsDiscreteValuationRing (XK.presheaf.stalk (g w)) :=
    inferInstanceAs (IsDiscreteValuationRing (XK.presheaf.stalk (⟨g w, hgw⟩ :
      CodimensionOnePoint XK)))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (XK.presheaf.stalk (g w))
  obtain ⟨n, u, hu⟩ := exists_eq_mul_zpow_dvr hϖ hfK
  have hϖ_ne : algebraMap (XK.presheaf.stalk (g w)) XK.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero
  have huK_ne : algebraMap (XK.presheaf.stalk (g w)) XK.functionField (u : _) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Units.ne_zero u)
  have huΩ_ne : (g.stalkMap (w : XΩ)).hom (u : _) ≠ 0 :=
    (u.isUnit.map (g.stalkMap (w : XΩ)).hom).ne_zero
  have huΩ_ord : XΩ.ord (g.functionFieldMap
      (algebraMap (XK.presheaf.stalk (g w)) XK.functionField (u : _))) (w : XΩ) = 0 := by
    rw [g.functionFieldMap_algebraMap_stalk (w : XΩ) (u : _),
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff (X := XΩ)
        w.2 specializes_rfl huΩ_ne]
    simp [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal]
  have hϖΩ_ne : (g.stalkMap (w : XΩ)) ϖ ≠ 0 := by
    intro h0
    have h1 := g.functionFieldMap_algebraMap_stalk (w : XΩ) ϖ
    rw [h0, map_zero] at h1
    exact ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr hϖ_ne) h1
  have hϖΩ_ord_ne : XΩ.ord (g.functionFieldMap
      (algebraMap (XK.presheaf.stalk (g w)) XK.functionField ϖ)) (w : XΩ) ≠ 0 := by
    rw [g.functionFieldMap_algebraMap_stalk (w : XΩ) ϖ]
    change XΩ.ord (algebraMap (XΩ.presheaf.stalk (w : XΩ)) XΩ.functionField
      ((g.stalkMap (w : XΩ)) ϖ)) (w : XΩ) ≠ 0
    rw [ne_eq, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff (X := XΩ)
      w.2 specializes_rfl hϖΩ_ne]
    simp only [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id,
      not_not]
    exact fun hu ↦ hϖ.not_isUnit (isUnit_of_map_unit (g.stalkMap (w : XΩ)).hom ϖ hu)
  have hmul : n * XΩ.ord (g.functionFieldMap
      (algebraMap (XK.presheaf.stalk (g w)) XK.functionField ϖ)) (w : XΩ) = 0 := by
    have hcalc := hw
    rw [hu, map_mul, map_zpow₀,
      XΩ.ord_mul ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr huK_ne)
        (zpow_ne_zero n ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr hϖ_ne)),
      XΩ.ord_zpow, huΩ_ord, zero_add] at hcalc
    exact hcalc
  have hn0 : n = 0 := (mul_eq_zero.mp hmul).resolve_right hϖΩ_ord_ne
  rw [hu, hn0, zpow_zero, mul_one,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff (X := XK)
      hgw specializes_rfl (Units.ne_zero u)]
  simp [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal, u.isUnit]

/-- Canonical divisor equivalence between `SchemeWeilDivisor (X₁(L)_K)` and
`Divisor K (Y1FunctionField K L)`. -/
noncomputable def schemeWeilDivisorEquivY1Divisor (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)] :
    SchemeWeilDivisor (X1Fiber L ℓ h4 hℓL K) ≃+
      Divisor K (ModularCurveReduction.Y1FunctionField K L) :=
  Finsupp.domCongr (codimOneEquivY1Place L ℓ h4 hℓL K)

@[simp]
theorem schemeWeilDivisorEquivY1Divisor_ofPoint (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (x : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K)) :
    schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL K (WeilDivisor.ofPoint x) =
      WeilDivisor.ofPoint (codimOneEquivY1Place L ℓ h4 hℓL K x) := by
  rw [schemeWeilDivisorEquivY1Divisor, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, ← WeilDivisor.pushforward_apply,
    WeilDivisor.pushforward_ofPoint]

theorem schemeWeilDivisorEquivY1Divisor_principal (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (hF : TauCeti.IsFunctionField K (ModularCurveReduction.Y1FunctionField K L))
    (z : (X1Fiber L ℓ h4 hℓL K).functionFieldˣ) :
    schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL K
        ((WeilDivisor.OrderSystem.ofScheme (X1Fiber L ℓ h4 hℓL K)).principalDivisor
          (Additive.ofMul z)) =
      Divisor.principal hF
        (Units.map (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K :
          (X1Fiber L ℓ h4 hℓL K).functionField →*
            ModularCurveReduction.Y1FunctionField K L) z) := by
  let XK := X1Fiber L ℓ h4 hℓL K
  let e := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
  have : XK.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (XK ↘ Spec (.of K))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (XK ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (XK ↘ Spec (.of K)))).1
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  have hFX : TauCeti.IsFunctionField K XK.functionField :=
    isFunctionField_of_algEquiv hF e.symm
  have hcomp : schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL K =
      (SchemeWeilDivisor.equivFunctionFieldDivisor hex
        (coheight_le_one_x1Fiber L ℓ h4 hℓL K)).trans (Finsupp.domCongr (Place.mapEquiv e)) := by
    have heq : codimOneEquivY1Place L ℓ h4 hℓL K =
        (CodimensionOnePoint.equivPlace hex (coheight_le_one_x1Fiber L ℓ h4 hℓL K)).trans
          (Place.mapEquiv e) :=
      Equiv.ext fun x ↦ codimOneEquivY1Place_apply L ℓ h4 hℓL K hex x
    rw [AddEquiv.ext_iff]
    intro D
    apply WeilDivisor.ext
    intro P
    rw [AddEquiv.trans_apply, schemeWeilDivisorEquivY1Divisor, Finsupp.domCongr_apply,
      SchemeWeilDivisor.equivFunctionFieldDivisor_eq_domCongr, Finsupp.domCongr_apply,
      Finsupp.domCongr_apply, ← Finsupp.equivMapDomain_trans, heq]
  rw [hcomp, AddEquiv.trans_apply,
    SchemeWeilDivisor.equivFunctionFieldDivisor_principal hex _ hFX z,
    Place.mapEquiv_eq_equivOfRingEquiv e,
    Divisor.domCongr_equivOfRingEquiv_principal (RingEquiv.refl K) e.toRingEquiv
      (fun c ↦ e.commutes c) hFX hF z]
  rfl

/-- **Exact descent of a principal divisor**: if `f` and the support `S` of `Divisor.principal hF f`
descend to `K`, then the scheme-theoretic principal divisor of `fK` on `X₁(L)_K` is the exact sum
`∑ v ∈ S, (Divisor.principal hF f v) • ofPoint p_v`. -/
theorem principalDivisor_descent_eq_sum
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (f : (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)ˣ)
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    [IsDomain (Y1CoordRing K L)]
    (fK : (ModularCurveReduction.Y1FunctionField K L)ˣ)
    (hfK : y1FunctionFieldMap K (AlgebraicClosure ℚ) L h4
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))) (fK : _) = (f : _))
    (sK : ∀ v ∈ (Divisor.principal hF f).support,
      Spec (.of K) ⟶
        let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
        X1Fiber L ℓ h4 hℓL K)
    (hsK : ∀ v (hv : v ∈ (Divisor.principal hF f).support),
      let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
      sK v hv ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hsK_bc : ∀ v (hv : v ∈ (Divisor.principal hF f).support),
      let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
      let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
        IsScalarTower.of_algebraMap_eq fun r ↦
          (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
      sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v hv) (hsK v hv) =
        ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v).1) :
    let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
    let _ : IsIntegral (X1Fiber L ℓ h4 hℓL K) := isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL K rfl
    let zK : (X1Fiber L ℓ h4 hℓL K).functionFieldˣ :=
      Units.map (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K).symm.toMonoidHom fK
    (WeilDivisor.OrderSystem.ofScheme (X1Fiber L ℓ h4 hℓL K)).principalDivisor (Additive.ofMul zK) =
      ∑ v ∈ (Divisor.principal hF f).support.attach,
        (Divisor.principal hF f v.1) •
          WeilDivisor.ofPoint (⟨sK v.1 v.2 (closedPoint K),
            (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K _).mp
              (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (hsK v.1 v.2))⟩ :
            CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K)) := by
  classical
  let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
  let _ : IsIntegral (X1Fiber L ℓ h4 hℓL K) := isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL K rfl
  let XK := X1Fiber L ℓ h4 hℓL K
  let XΩ := X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let g := x1FiberBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ)
  let eK := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
  let eΩ := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let zK : XK.functionFieldˣ := Units.map eK.symm.toMonoidHom fK
  let zΩ : XΩ.functionFieldˣ := Units.map eΩ.symm.toMonoidHom f
  have hLK : IsUnit (L : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hz_bc : g.functionFieldMap (zK : XK.functionField) = (zΩ : XΩ.functionField) := by
    apply eΩ.injective
    rw [x1FiberFunctionFieldEquivExplicit_naturality L ℓ h4 hℓL K (AlgebraicClosure ℚ) hLK]
    change y1FunctionFieldMap K (AlgebraicClosure ℚ) L h4 hLK (eK (eK.symm fK.1)) = eΩ (eΩ.symm f.1)
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact hfK
  have hprinΩ : schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)
      ((WeilDivisor.OrderSystem.ofScheme XΩ).principalDivisor (Additive.ofMul zΩ)) =
      Divisor.principal hF f := by
    rw [schemeWeilDivisorEquivY1Divisor_principal L ℓ h4 hℓL (AlgebraicClosure ℚ) hF zΩ]
    congr 1; apply Units.ext
    simp [zΩ, eΩ]
  let pOf : ∀ _v : (Divisor.principal hF f).support, CodimensionOnePoint XK := fun v ↦
    ⟨sK v.1 v.2 (closedPoint K),
      (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K _).mp
        (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (hsK v.1 v.2))⟩
  have hpOf_inj : Function.Injective pOf := by
    intro v₁ v₂ hEq
    have hpt : sK v₁.1 v₁.2 (closedPoint K) = sK v₂.1 v₂.2 (closedPoint K) :=
      congrArg Subtype.val hEq
    let sΩ₁ := sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v₁.1 v₁.2) (hsK v₁.1 v₁.2)
    let sΩ₂ := sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v₂.1 v₂.2) (hsK v₂.1 v₂.2)
    have hgw : g (sΩ₁ (closedPoint (AlgebraicClosure ℚ))) = sK v₂.1 v₂.2 (closedPoint K) := by
      rw [← hpt]
      change (sΩ₁ ≫ g) (closedPoint (AlgebraicClosure ℚ)) = sK v₁.1 v₁.2 (closedPoint K)
      rw [sectionBaseChange_comp_baseChange]
      exact congrArg (sK v₁.1 v₁.2) (Subsingleton.elim _ _)
    have hptΩ : sΩ₁ (closedPoint (AlgebraicClosure ℚ)) = sΩ₂ (closedPoint (AlgebraicClosure ℚ)) :=
      eq_of_baseChange_eq_section L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v₂.1 v₂.2) (hsK v₂.1 v₂.2)
        (sΩ₁ (closedPoint (AlgebraicClosure ℚ))) hgw
    have hsec : (⟨sΩ₁, sectionBaseChange_over L ℓ h4 hℓL K (AlgebraicClosure ℚ)
          (sK v₁.1 v₁.2) (hsK v₁.1 v₁.2)⟩ :
        {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ XΩ //
          s ≫ (XΩ ↘ Spec (.of (AlgebraicClosure ℚ))) = 𝟙 _}) =
        ⟨sΩ₂, sectionBaseChange_over L ℓ h4 hℓL K (AlgebraicClosure ℚ)
          (sK v₂.1 v₂.2) (hsK v₂.1 v₂.2)⟩ := by
      apply (sectionEquivCodimOne L ℓ h4 hℓL (AlgebraicClosure ℚ)).injective
      exact Subtype.ext (by simp only [coe_sectionEquivCodimOne_apply]; exact hptΩ)
    have hv12 : (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v₁.1 =
        (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v₂.1 := by
      apply Subtype.ext
      rw [← hsK_bc v₁.1 v₁.2, ← hsK_bc v₂.1 v₂.2]
      exact congrArg Subtype.val hsec
    exact Subtype.ext ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm.injective hv12)
  apply WeilDivisor.ext
  intro y
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, toMul_ofMul]
  change XK.ord (zK : XK.functionField) (y : XK) =
    (∑ v ∈ (Divisor.principal hF f).support.attach,
      (Divisor.principal hF f v.1) • WeilDivisor.ofPoint (pOf v)) y
  rw [← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases hy : ∃ v : (Divisor.principal hF f).support, pOf v = y
  · obtain ⟨v, rfl⟩ := hy
    rw [Finset.sum_eq_single v
      (fun u _ hu ↦ by
        rw [Finsupp.smul_apply, smul_eq_mul]
        change (Divisor.principal hF f u.1) * WeilDivisor.coeff (WeilDivisor.ofPoint (pOf u))
          (pOf v) = 0
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hu (hpOf_inj h.symm)), mul_zero])
      (fun hv ↦ absurd (Finset.mem_attach _ v) hv)]
    rw [Finsupp.smul_apply, smul_eq_mul]
    change XK.ord (zK : XK.functionField) (pOf v : XK) =
      (Divisor.principal hF f v.1) * WeilDivisor.coeff (WeilDivisor.ofPoint (pOf v)) (pOf v)
    rw [WeilDivisor.coeff_ofPoint_self, mul_one]
    rw [← ord_baseChange_eq_of_section L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v.1 v.2) (hsK v.1 v.2)
      (zK : XK.functionField), hz_bc]
    let pΩ : CodimensionOnePoint XΩ :=
      ⟨sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v.1 v.2) (hsK v.1 v.2)
          (closedPoint (AlgebraicClosure ℚ)),
        (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL (AlgebraicClosure ℚ) _).mp
          (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
            (sectionBaseChange_over L ℓ h4 hℓL K (AlgebraicClosure ℚ)
              (sK v.1 v.2) (hsK v.1 v.2)))⟩
    have hpΩ_place : codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ) pΩ = v.1 := by
      have hsec : (⟨sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v.1 v.2) (hsK v.1 v.2),
            sectionBaseChange_over L ℓ h4 hℓL K (AlgebraicClosure ℚ)
              (sK v.1 v.2) (hsK v.1 v.2)⟩ :
          {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ XΩ //
            s ≫ (XΩ ↘ Spec (.of (AlgebraicClosure ℚ))) = 𝟙 _}) =
          (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1 :=
        Subtype.ext (hsK_bc v.1 v.2)
      have h1 : sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)
          ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1) = v.1 :=
        Equiv.apply_symm_apply _ _
      rw [← hsec, sectionEquivY1Place_apply] at h1
      have hpΩ_eq : sectionEquivCodimOne L ℓ h4 hℓL (AlgebraicClosure ℚ)
          ⟨sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v.1 v.2) (hsK v.1 v.2),
            sectionBaseChange_over L ℓ h4 hℓL K (AlgebraicClosure ℚ)
              (sK v.1 v.2) (hsK v.1 v.2)⟩ = pΩ :=
        Subtype.ext (coe_sectionEquivCodimOne_apply L ℓ h4 hℓL (AlgebraicClosure ℚ) _)
      rwa [hpΩ_eq] at h1
    have hcoeff : schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)
        ((WeilDivisor.OrderSystem.ofScheme XΩ).principalDivisor (Additive.ofMul zΩ))
          (codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ) pΩ) =
        Divisor.principal hF f v.1 := by
      rw [hpΩ_place]
      exact DFunLike.congr_fun hprinΩ v.1
    rw [← hcoeff, schemeWeilDivisorEquivY1Divisor, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    change XΩ.ord (zΩ : XΩ.functionField) (pΩ : XΩ) =
      WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme XΩ).principalDivisor
        (Additive.ofMul zΩ)) pΩ
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, toMul_ofMul]
  · rw [Finset.sum_eq_zero fun v _ ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul]
      change (Divisor.principal hF f v.1) * WeilDivisor.coeff (WeilDivisor.ofPoint (pOf v)) y = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hy ⟨v, h.symm⟩), mul_zero]]
    obtain ⟨w, hw⟩ := g.surjective (y : XK)
    have hw_ne_gen : w ≠ genericPoint XΩ := by
      intro hgen
      have hgy : (y : XK) = genericPoint XK := by
        rw [← hw, hgen, g.genericPoint_eq_of_isDominant]
      have hpos : 0 < Order.coheight (y : XK) := by rw [y.2]; exact zero_lt_one
      rw [hgy, Order.coheight_pos] at hpos
      exact hpos fun z _ ↦ genericPoint_specializes z
    have hw_codim : Order.coheight w = 1 := by
      have hpos : 0 < Order.coheight w := by
        rw [Order.coheight_pos]
        intro hmax
        exact hw_ne_gen (Inseparable.eq <| inseparable_iff_specializes_and.mpr
          ⟨hmax (genericPoint_specializes w), genericPoint_specializes w⟩)
      exact le_antisymm (coheight_le_one_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) w)
        (Order.one_le_iff_pos.mpr hpos)
    let w' : CodimensionOnePoint XΩ := ⟨w, hw_codim⟩
    have hw_ord : XΩ.ord (g.functionFieldMap (zK : XK.functionField)) (w' : XΩ) = 0 := by
      rw [hz_bc]
      let v' := codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ) w'
      have hv'_notMem : v' ∉ (Divisor.principal hF f).support := by
        intro hv'
        have hsec := hsK_bc v' hv'
        let sΩ := sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v' hv') (hsK v' hv')
        have hw_eq : (w' : XΩ) = sΩ (closedPoint (AlgebraicClosure ℚ)) := by
          have h1 : sectionEquivCodimOne L ℓ h4 hℓL (AlgebraicClosure ℚ)
              ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v') = w' := by
            apply (codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).injective
            rw [← sectionEquivY1Place_apply, Equiv.apply_symm_apply]
          have h2 : sΩ = ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v').1 :=
            hsec
          rw [← h1, coe_sectionEquivCodimOne_apply, ← h2]
        have hgy : (y : XK) = (pOf ⟨v', hv'⟩ : XK) := by
          rw [← hw]
          change g (w' : XΩ) = sK v' hv' (closedPoint K)
          rw [hw_eq]
          change (sΩ ≫ g) (closedPoint (AlgebraicClosure ℚ)) = sK v' hv' (closedPoint K)
          rw [sectionBaseChange_comp_baseChange]
          exact congrArg (sK v' hv') (Subsingleton.elim _ _)
        exact hy ⟨⟨v', hv'⟩, Subtype.ext hgy.symm⟩
      have h0 : Divisor.principal hF f v' = 0 := Finsupp.notMem_support_iff.mp hv'_notMem
      have hcoeff := DFunLike.congr_fun hprinΩ v'
      rw [h0] at hcoeff
      rw [← hcoeff, schemeWeilDivisorEquivY1Divisor, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
      change XΩ.ord (zΩ : XΩ.functionField) (w' : XΩ) =
        WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme XΩ).principalDivisor
          (Additive.ofMul zΩ)) w'
      rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
        SchemeWeilDivisor.orderAt_apply, toMul_ofMul]
    rw [← hw]
    exact ord_eq_zero_of_ord_baseChange_eq_zero L ℓ h4 hℓL K (AlgebraicClosure ℚ)
      (Units.ne_zero zK) w' hw_ord

end DescentAndOrderComparison

end PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorDescent
