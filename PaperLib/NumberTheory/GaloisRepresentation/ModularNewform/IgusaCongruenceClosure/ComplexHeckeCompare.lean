/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.PicardFiberSpecialize
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.TateTensorCharpoly
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveKummer

/-!
# Complex Picard–Modular-Symbol Comparison and Algebraic Hecke Transpose on `Pic⁰(Y₁(L)_{ℚ̄})[n]`

For every level `L ≥ 5`, integer `n ≥ 1`, and prime `ℓ ∤ L`, this module constructs the algebraic
Hecke and diamond operators on `Pic⁰(Y₁(L)_{ℚ̄})[n]`, identifies `Pic⁰(Y₁(L)_{ℚ̄})[n]` with
the `ZMod n`-dual of cuspidal weight-two modular symbols via base change to `ℂ`, and deduces the
algebraic transpose identity `T_ℓ = ⟨ℓ⟩ ∘ T₁₂` strictly under standard Lean axioms:

1. **Base-change comparison to `X₁(L)(ℂ)`** (`finite_picZeroY1_torsionBy`,
   `picZeroY1EquivDualSymbols`): the constant-extension conorm map and complex function-field
   isomorphism yield a canonical `AddEquiv` from `Pic⁰(Y₁(L)_{ℚ̄})[n]` to
   `Hom(ker(∂), ZMod n)`.
2. **Hecke and diamond operators and intertwining** (`y1HeckePicEnd`, `y1HeckePicEnd₁₂`,
   `y1DiamondPicAut`, `coe_y1DiamondPicAut_apply`, `picZeroY1EquivDualSymbols_hecke`,
   `picZeroY1EquivDualSymbols_diamond`): `picZeroY1EquivDualSymbols` intertwines `y1HeckePicEnd`
   with `cuspidalHeckeTDual` and `y1DiamondPicAut` with `cuspidalDiamondDual`.
3. **Algebraic Hecke transpose** (`y1HeckePicEnd_eq_diamond_mul`): pulling back
   `analyticHeckeDual_span_eq` along the injective comparison isomorphism proves
   `y1HeckePicEnd = y1DiamondPicAut ⟨ℓ⟩ ∘ y1HeckePicEnd₁₂` on `Pic⁰(Y₁(L)_{ℚ̄})[n]`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the
  Mathematical Society of Japan **11**, Princeton University Press (1971), Ch. 7–8.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 8–9.
-/

public noncomputable section

open AlgebraicGeometry CongruenceSubgroup
open PaperLib.GaloisRepresentation.ModularNewform
open AlgebraicPicardDescent AnalyticHeckeSpan CastelnuovoCorrespondence ConstantExtensionPlaces
  CorrSpanFunctoriality ModularCurveComparison ModularCurveDescent ModularCurveHecke
  ModularCurveKummer ModularCurveModel ModularCurveReduction ModularDivisorReduction
  ModularPicardReduction ModularSymbolFreeness RationalBaseModel RationalHeckeBase
  RationalHeckeModel RationalModularModel SpanDivisorAction
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure

section ComplexHeckeCompare

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

private noncomputable local instance instAlgRatClosureComplexLocal :
    Algebra (AlgebraicClosure ℚ) ℂ :=
  ratAlgClosureToComplex.toRingHom.toAlgebra

private local instance instScalarTowerRatClosureComplexLocal :
    IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
  IsScalarTower.of_algebraMap_eq fun q ↦ (ratAlgClosureToComplex.commutes q).symm

private theorem isDomain_geom_complexLocal {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    IsDomain (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isGeometricallyReduced_of_perfectField
    (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)
  isDomain_tensorProduct_of_isGeometricallyReduced
    (isIntegrallyClosedIn_of_isAlgClosed (k := AlgebraicClosure ℚ)
      (A := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))) ℂ

private noncomputable def constExtComplexTensorEquivLocal {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) ≃+* (ℂ ⊗[ℚ] F₀) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  let j := RingEquiv.ofBijective (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F)
    (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)
  let jAlg : (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] F := AlgEquiv.ofRingEquiv (f := j)
    fun c ↦ (IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ)
      (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F c).symm
  let commF : (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] (AlgebraicClosure ℚ ⊗[ℚ] F₀) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm ℚ F₀ (AlgebraicClosure ℚ)).toRingEquiv)
      fun _ ↦ rfl
  (Algebra.TensorProduct.comm (AlgebraicClosure ℚ) F ℂ).toRingEquiv.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := AlgebraicClosure ℚ) (A₁ := ℂ))
      (jAlg.symm.trans commF)).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange ℚ (AlgebraicClosure ℚ) ℂ ℂ F₀).toRingEquiv

private theorem constExtComplexTensorEquivLocal_apply {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (a : F₀) (b : AlgebraicClosure ℚ) (c : ℂ) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    constExtComplexTensorEquivLocal hF₀ hex₀
        ((algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
            (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)) (a ⊗ₜ[ℚ] b))
          ⊗ₜ[AlgebraicClosure ℚ] c) = (ratAlgClosureToComplex b * c) ⊗ₜ[ℚ] a := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let j := RingEquiv.ofBijective (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
    (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)))
    (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)
  dsimp only [constExtComplexTensorEquivLocal, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change Algebra.TensorProduct.cancelBaseChange ℚ (AlgebraicClosure ℚ) ℂ ℂ F₀
    (c ⊗ₜ[AlgebraicClosure ℚ] (Algebra.TensorProduct.comm ℚ F₀ (AlgebraicClosure ℚ)
      (j.symm (j (a ⊗ₜ[ℚ] b))))) = _
  rw [j.symm_apply_apply, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.cancelBaseChange_tmul]; rfl

private noncomputable def constExtComplexEquivLocal {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_geom_complexLocal hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    FractionRing (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ]
      FractionRing (ℂ ⊗[ℚ] F₀) := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complexLocal hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  refine AlgEquiv.ofRingEquiv
    (f := IsFractionRing.ringEquivOfRingEquiv (constExtComplexTensorEquivLocal hF₀ hex₀)) fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply ℂ (F ⊗[AlgebraicClosure ℚ] ℂ)
      (FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ)),
    IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)),
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1; change constExtComplexTensorEquivLocal hF₀ hex₀ ((1 : F) ⊗ₜ[AlgebraicClosure ℚ] c) = _
  have h1 : (1 : F) = algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F ((1 : F₀) ⊗ₜ 1) := (map_one _).symm
  rw [h1, constExtComplexTensorEquivLocal_apply, map_one, _root_.one_mul]; rfl

private theorem constExtComplexEquivLocal_comp_constExtAlgHom {F₀ E₀ : Type} [Field F₀] [Field E₀]
    [Algebra ℚ F₀] [Algebra ℚ E₀] (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (fMap : F₀ →ₐ[ℚ] E₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
    let _ := isDomain_geom_complexLocal hF₀ hex₀; let _ := isDomain_geom_complexLocal hE₀ hexE₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    (constExtComplexEquivLocal hE₀ hexE₀).toAlgHom.comp
        (constExtAlgHom (K := ℂ) (constExtAlgHom (K := AlgebraicClosure ℚ) fMap)) =
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ fMap).comp
        (constExtComplexEquivLocal hF₀ hex₀).toAlgHom := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complexLocal hF₀ hex₀; let _ := isDomain_geom_complexLocal hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  let fbar := constExtAlgHom (K := AlgebraicClosure ℚ) fMap
  have hbij : Function.Bijective (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F) :=
    algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀
  let φ₁ : FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ) →+* FractionRing (ℂ ⊗[ℚ] E₀) :=
    (constExtComplexEquivLocal hE₀ hexE₀).toRingHom.comp (constExtAlgHom (K := ℂ) fbar).toRingHom
  let φ₂ : FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ) →+* FractionRing (ℂ ⊗[ℚ] E₀) :=
    (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ fMap).toRingHom.comp
      (constExtComplexEquivLocal hF₀ hex₀).toRingHom
  apply AlgHom.toRingHom_injective
  refine IsFractionRing.ringHom_ext (A := F ⊗[AlgebraicClosure ℚ] ℂ) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx hy =>
    change φ₁ (algebraMap _ _ (x₁ + x₂)) = φ₂ (algebraMap _ _ (x₁ + x₂))
    rw [RingHom.map_add, φ₁.map_add, φ₂.map_add]; exact congrArg₂ (· + ·) hx hy
  | tmul z c =>
    obtain ⟨t, rfl⟩ := hbij.2 z
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      have heq : algebraMap (F ⊗[AlgebraicClosure ℚ] ℂ) (FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ))
            (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F (t₁ + t₂) ⊗ₜ[AlgebraicClosure ℚ] c) =
          algebraMap (F ⊗[AlgebraicClosure ℚ] ℂ) (FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ))
            (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F t₁ ⊗ₜ[AlgebraicClosure ℚ] c) +
          algebraMap (F ⊗[AlgebraicClosure ℚ] ℂ) (FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ))
            (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F t₂ ⊗ₜ[AlgebraicClosure ℚ] c) := by
        rw [RingHom.map_add, TensorProduct.add_tmul, RingHom.map_add]
      change φ₁ _ = φ₂ _
      exact (congrArg φ₁ heq).trans ((φ₁.map_add _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans
        ((φ₂.map_add _ _).symm.trans (congrArg φ₂ heq.symm))))
    | tmul a b =>
      change constExtComplexEquivLocal hE₀ hexE₀ (constExtAlgHom (K := ℂ) fbar _) =
        complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ fMap (constExtComplexEquivLocal hF₀ hex₀ _)
      rw [constExtAlgHom_algebraMap_tensor, constExtAlgHom_algebraMap_tensor]
      change IsFractionRing.ringEquivOfRingEquiv (constExtComplexTensorEquivLocal hE₀ hexE₀) _ =
        complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ fMap
          (IsFractionRing.ringEquivOfRingEquiv (constExtComplexTensorEquivLocal hF₀ hex₀) _)
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        constExtComplexTensorEquivLocal_apply, constExtComplexTensorEquivLocal_apply,
        complexBaseChangeAlgHom_algebraMap_tensor]

private noncomputable def tensorRightFracEquiv {k K A B : Type*} [Field k] [Field K] [Algebra k K]
    [Field A] [Field B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) : FractionRing (A ⊗[k] K) ≃ₐ[K] FractionRing (B ⊗[k] K) :=
  let eT : (A ⊗[k] K) ≃ₐ[K] (B ⊗[k] K) :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr e (AlgEquiv.refl : K ≃ₐ[k] K)).toRingEquiv)
      fun c ↦ by change e 1 ⊗ₜ[k] c = 1 ⊗ₜ[k] c; rw [map_one]
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv eT.toRingEquiv) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (A ⊗[k] K) (FractionRing (A ⊗[k] K)),
      IsScalarTower.algebraMap_apply K (B ⊗[k] K) (FractionRing (B ⊗[k] K)),
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap (B ⊗[k] K) (FractionRing (B ⊗[k] K))) (eT.commutes c)

private theorem tensorRightFracEquiv_toAlgHom {k K A B : Type*} [Field k] [Field K] [Algebra k K]
    [Field A] [Field B] [Algebra k A] [Algebra k B] [IsDomain (A ⊗[k] K)] [IsDomain (B ⊗[k] K)]
    (e : A ≃ₐ[k] B) :
    (tensorRightFracEquiv (K := K) e).toAlgHom = constExtAlgHom (K := K) e.toAlgHom := by
  apply AlgHom.toRingHom_injective
  refine IsFractionRing.ringHom_ext (A := A ⊗[k] K) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    change IsFractionRing.ringEquivOfRingEquiv
        (Algebra.TensorProduct.congr e (AlgEquiv.refl : K ≃ₐ[k] K)).toRingEquiv
        (algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (a ⊗ₜ[k] c)) =
      constExtAlgHom (K := K) e.toAlgHom
        (algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (a ⊗ₜ[k] c))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, constExtAlgHom_algebraMap_tensor]; rfl
  | add x₁ x₂ h₁ h₂ =>
    change (tensorRightFracEquiv (K := K) e) (algebraMap _ _ (x₁ + x₂)) =
      constExtAlgHom (K := K) e.toAlgHom (algebraMap _ _ (x₁ + x₂))
    rw [RingHom.map_add, map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

private theorem constExtAlgHom_comp_eq {k K A B C : Type*} [Field k] [Field K] [Algebra k K]
    [Field A] [Field B] [Field C] [Algebra k A] [Algebra k B] [Algebra k C]
    [IsDomain (A ⊗[k] K)] [IsDomain (B ⊗[k] K)] [IsDomain (C ⊗[k] K)]
    (f : B →ₐ[k] C) (g : A →ₐ[k] B) :
    constExtAlgHom (K := K) (f.comp g) =
      (constExtAlgHom (K := K) f).comp (constExtAlgHom (K := K) g) := by
  apply AlgHom.toRingHom_injective
  refine IsFractionRing.ringHom_ext (A := A ⊗[k] K) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    change constExtAlgHom (K := K) (f.comp g) _ =
      constExtAlgHom (K := K) f (constExtAlgHom (K := K) g _)
    rw [constExtAlgHom_algebraMap_tensor, constExtAlgHom_algebraMap_tensor,
      constExtAlgHom_algebraMap_tensor]; rfl
  | add x₁ x₂ h₁ h₂ =>
    change constExtAlgHom (K := K) (f.comp g) (algebraMap _ _ (x₁ + x₂)) =
      ((constExtAlgHom (K := K) f).comp (constExtAlgHom (K := K) g)) (algebraMap _ _ (x₁ + x₂))
    rw [RingHom.map_add, map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

private theorem isDomain_y1AlgClosure_complex (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    IsDomain (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L ⊗[AlgebraicClosure ℚ]
      ℂ) :=
  let _ := isGeometricallyReduced_of_perfectField
    (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
  isDomain_tensorProduct_of_isGeometricallyReduced
    (isIntegrallyClosedIn_of_isAlgClosed (k := AlgebraicClosure ℚ)
      (A := ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) ℂ

private theorem complexCompare_comp_hom_abstract {F₀ E₀ FΩ M₁ M₂ : Type}
    [Field F₀] [Field E₀] [Field FΩ] [Field M₁] [Field M₂]
    [Algebra ℚ F₀] [Algebra ℚ E₀] [Algebra (AlgebraicClosure ℚ) FΩ] [Algebra ℂ M₁] [Algebra ℂ M₂]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] [IsDomain (E₀ ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ)]
    [IsDomain (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ)]
    [IsDomain (FΩ ⊗[AlgebraicClosure ℚ] ℂ)]
    (eΩ : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] FΩ)
    (eF : FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] M₁) (eE : FractionRing (ℂ ⊗[ℚ] E₀) ≃ₐ[ℂ] M₂)
    (f : F₀ →ₐ[ℚ] E₀) (g : M₁ →ₐ[ℂ] M₂)
    (hfg : ∀ x, eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ f x) = g (eF x)) :
    let eFC := ((tensorRightFracEquiv (K := ℂ) eΩ.symm).trans
      (constExtComplexEquivLocal hF₀ hex₀)).trans eF
    let eEC := (constExtComplexEquivLocal hE₀ hexE₀).trans eE
    let ιΩ := (constExtAlgHom (K := AlgebraicClosure ℚ) f).comp eΩ.symm.toAlgHom
    eEC.toAlgHom.comp (constExtAlgHom (K := ℂ) ιΩ) = g.comp eFC.toAlgHom := by
  intro eFC eEC ιΩ
  refine AlgHom.ext fun z ↦ ?_
  have h1 := AlgHom.congr_fun (constExtAlgHom_comp_eq (K := ℂ)
    (constExtAlgHom (K := AlgebraicClosure ℚ) f) eΩ.symm.toAlgHom) z
  have h2 := AlgHom.congr_fun (constExtComplexEquivLocal_comp_constExtAlgHom hF₀ hex₀ hE₀ hexE₀ f)
    (tensorRightFracEquiv (K := ℂ) eΩ.symm z)
  have h3 := AlgHom.congr_fun (tensorRightFracEquiv_toAlgHom (K := ℂ) eΩ.symm) z
  rw [AlgEquiv.coe_toAlgHom] at h3
  change eE (constExtComplexEquivLocal hE₀ hexE₀ (constExtAlgHom (K := ℂ) ιΩ z)) =
    g (eF (constExtComplexEquivLocal hF₀ hex₀ (tensorRightFracEquiv (K := ℂ) eΩ.symm z)))
  rw [show constExtAlgHom (K := ℂ) ιΩ z = _ from h1, AlgHom.comp_apply, ← h3]
  change eE (((constExtComplexEquivLocal hE₀ hexE₀).toAlgHom.comp
      (constExtAlgHom (K := ℂ) (constExtAlgHom (K := AlgebraicClosure ℚ) f)))
    (tensorRightFracEquiv (K := ℂ) eΩ.symm z)) = _
  rw [h2, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact hfg _

private theorem complexCompare_comp_aut_abstract {F₀ FΩ M₁ : Type}
    [Field F₀] [Field FΩ] [Field M₁] [Algebra ℚ F₀] [Algebra (AlgebraicClosure ℚ) FΩ] [Algebra ℂ M₁]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ)]
    [IsDomain (FΩ ⊗[AlgebraicClosure ℚ] ℂ)]
    (eΩ : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] FΩ)
    (eF : FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] M₁)
    (d₀ : F₀ ≃ₐ[ℚ] F₀) (dΩ : FΩ ≃ₐ[AlgebraicClosure ℚ] FΩ) (dC : M₁ ≃ₐ[ℂ] M₁)
    (hdΩ : ∀ w, eΩ (constExtAlgHom (K := AlgebraicClosure ℚ) d₀.toAlgHom w) = dΩ (eΩ w))
    (hdC : ∀ x, eF (complexBaseChangeAlgHom hF₀ hex₀ hF₀ hex₀ d₀.toAlgHom x) = dC (eF x)) :
    let eFC := ((tensorRightFracEquiv (K := ℂ) eΩ.symm).trans
      (constExtComplexEquivLocal hF₀ hex₀)).trans eF
    eFC.toAlgHom.comp (constExtAlgHom (K := ℂ) dΩ.toAlgHom) = dC.toAlgHom.comp eFC.toAlgHom := by
  intro eFC
  have hconj : eΩ.symm.toAlgHom.comp dΩ.toAlgHom =
      (constExtAlgHom (K := AlgebraicClosure ℚ) d₀.toAlgHom).comp eΩ.symm.toAlgHom := by
    refine AlgHom.ext fun w ↦ eΩ.injective ?_
    change eΩ (eΩ.symm (dΩ w)) =
      eΩ (constExtAlgHom (K := AlgebraicClosure ℚ) d₀.toAlgHom (eΩ.symm w))
    rw [hdΩ, eΩ.apply_symm_apply, eΩ.apply_symm_apply]
  refine AlgHom.ext fun z ↦ ?_
  have htr : tensorRightFracEquiv (K := ℂ) eΩ.symm (constExtAlgHom (K := ℂ) dΩ.toAlgHom z) =
      constExtAlgHom (K := ℂ) (constExtAlgHom (K := AlgebraicClosure ℚ) d₀.toAlgHom)
        (tensorRightFracEquiv (K := ℂ) eΩ.symm z) := by
    have h1 := AlgHom.congr_fun (constExtAlgHom_comp_eq (K := ℂ) eΩ.symm.toAlgHom dΩ.toAlgHom) z
    have h2 := AlgHom.congr_fun (constExtAlgHom_comp_eq (K := ℂ)
      (constExtAlgHom (K := AlgebraicClosure ℚ) d₀.toAlgHom) eΩ.symm.toAlgHom) z
    have h3 := tensorRightFracEquiv_toAlgHom (K := ℂ) eΩ.symm
    change (tensorRightFracEquiv (K := ℂ) eΩ.symm).toAlgHom _ = _
    rw [h3]
    change ((constExtAlgHom (K := ℂ) eΩ.symm.toAlgHom).comp _) z = _
    rw [← h1, hconj, h2, AlgHom.comp_apply, ← h3]; rfl
  have h2 := AlgHom.congr_fun
    (constExtComplexEquivLocal_comp_constExtAlgHom hF₀ hex₀ hF₀ hex₀ d₀.toAlgHom)
    (tensorRightFracEquiv (K := ℂ) eΩ.symm z)
  change eF (constExtComplexEquivLocal hF₀ hex₀
      (tensorRightFracEquiv (K := ℂ) eΩ.symm (constExtAlgHom (K := ℂ) dΩ.toAlgHom z))) =
    dC (eF (constExtComplexEquivLocal hF₀ hex₀ (tensorRightFracEquiv (K := ℂ) eΩ.symm z)))
  rw [htr]
  change eF (((constExtComplexEquivLocal hF₀ hex₀).toAlgHom.comp
      (constExtAlgHom (K := ℂ) (constExtAlgHom (K := AlgebraicClosure ℚ) d₀.toAlgHom)))
    (tensorRightFracEquiv (K := ℂ) eΩ.symm z)) = _
  rw [h2, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact hdC _

private noncomputable def y1AlgClosureComplexEquivRaw (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    FractionRing
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L ⊗[AlgebraicClosure ℚ] ℂ)
      ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complexLocal (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  ((tensorRightFracEquiv (K := ℂ) (y1RatTensorAlgClosureEquiv L hL).symm).trans
    (constExtComplexEquivLocal (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL))).trans (y1RatComplexEquiv hL)

private theorem exists_y1AlgClosureComplexEquiv (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    ∃ e : FractionRing
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L ⊗[AlgebraicClosure ℚ] ℂ)
      ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L), e = y1AlgClosureComplexEquivRaw L hL :=
  ⟨y1AlgClosureComplexEquivRaw L hL, rfl⟩

private noncomputable def y1AlgClosureComplexEquiv (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    FractionRing
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L ⊗[AlgebraicClosure ℚ] ℂ)
      ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  (exists_y1AlgClosureComplexEquiv L hL).choose

private noncomputable def y1EllAlgClosureComplexEquivRaw (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hL : 5 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) :
    FractionRing (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)
        ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complexLocal (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
  (constExtComplexEquivLocal (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)).trans
    (y1EllRatComplexEquiv hL hℓ hcop)

private theorem exists_y1EllAlgClosureComplexEquiv (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hL : 5 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) :
    ∃ e : FractionRing (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)
        ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ),
      e = y1EllAlgClosureComplexEquivRaw L ℓ hL hℓ hcop :=
  ⟨y1EllAlgClosureComplexEquivRaw L ℓ hL hℓ hcop, rfl⟩

private noncomputable def y1EllAlgClosureComplexEquiv (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hL : 5 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) :
    FractionRing (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)
        ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  (exists_y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop).choose

private theorem y1EllAlgClosureComplexEquiv_comp_hecke₁ (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hL : 5 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)
      ⊗[AlgebraicClosure ℚ] ℂ)]
    [IsDomain (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L
      ⊗[AlgebraicClosure ℚ] ℂ)] :
    let ι₁Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
      (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom
    (y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop).toAlgHom.comp (constExtAlgHom (K := ℂ) ι₁Ω) =
      (heckeComap₁ L ℓ).comp (y1AlgClosureComplexEquiv L hL).toAlgHom := by
  dsimp only [y1EllAlgClosureComplexEquiv, y1AlgClosureComplexEquiv]
  rw [(exists_y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop).choose_spec,
    (exists_y1AlgClosureComplexEquiv L hL).choose_spec]
  let _ := isDomain_geom_complexLocal (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
  exact complexCompare_comp_hom_abstract (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    (y1RatTensorAlgClosureEquiv L hL) (y1RatComplexEquiv hL) (y1EllRatComplexEquiv hL hℓ hcop)
    (y1RatHeckeComap₁ hL hℓ hcop) (heckeComap₁ L ℓ)
    (y1EllRatComplexEquiv_complexBaseChangeAlgHom_heckeComap₁ hL hℓ hcop)

private theorem y1EllAlgClosureComplexEquiv_comp_hecke₂ (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hL : 5 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)
      ⊗[AlgebraicClosure ℚ] ℂ)]
    [IsDomain (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L
      ⊗[AlgebraicClosure ℚ] ℂ)] :
    let ι₂Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
      (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom
    (y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop).toAlgHom.comp (constExtAlgHom (K := ℂ) ι₂Ω) =
      (heckeComap₂ hcop).comp (y1AlgClosureComplexEquiv L hL).toAlgHom := by
  dsimp only [y1EllAlgClosureComplexEquiv, y1AlgClosureComplexEquiv]
  rw [(exists_y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop).choose_spec,
    (exists_y1AlgClosureComplexEquiv L hL).choose_spec]
  let _ := isDomain_geom_complexLocal (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
  exact complexCompare_comp_hom_abstract (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    (y1RatTensorAlgClosureEquiv L hL) (y1RatComplexEquiv hL) (y1EllRatComplexEquiv hL hℓ hcop)
    (y1RatHeckeComap₂ hL hℓ hcop) (heckeComap₂ hcop)
    (y1EllRatComplexEquiv_complexBaseChangeAlgHom_heckeComap₂ hL hℓ hcop)

private theorem y1AlgClosureComplexEquiv_comp_diamond (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L
      ⊗[AlgebraicClosure ℚ] ℂ)] :
    (y1AlgClosureComplexEquiv L hL).toAlgHom.comp
        (constExtAlgHom (K := ℂ) (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u).toAlgHom) =
      (analyticDiamondAut hL u).toAlgHom.comp (y1AlgClosureComplexEquiv L hL).toAlgHom := by
  dsimp only [y1AlgClosureComplexEquiv]
  rw [(exists_y1AlgClosureComplexEquiv L hL).choose_spec]
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complexLocal (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
  exact complexCompare_comp_aut_abstract (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL) (y1RatTensorAlgClosureEquiv L hL)
    (y1RatComplexEquiv hL) (y1RatDiamondAut hL u) (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u)
    (analyticDiamondAut hL u) (y1RatTensorAlgClosureEquiv_diamondAut L hL h4 u)
    (y1RatComplexEquiv_complexBaseChangeAlgHom_diamondAut hL u)

private noncomputable def localConormPicZeroTorsionEquiv {k K F : Type*} [Field k] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (basePlace : Place k F)
    (hbasePlace : basePlace.degree = 1) {n : ℕ} (hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ))] :
    AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ) :=
  let f : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) →+
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ) :=
    AddMonoidHom.codRestrict
      ((conormPicZero (K := K) hF).comp
        (AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)).subtype) _ fun ⟨_, hc⟩ ↦ by
      rw [AddSubgroup.torsionBy.nsmul_iff] at hc ⊢
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← map_nsmul, hc, map_zero]
  let e := picZeroTorsionConormEquiv (K := K) hF hex basePlace hbasePlace hn
  have hfin_dom : Finite (AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :=
    Finite.of_equiv _ e.symm.toEquiv
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (conormPicZero_injective (K := K) hF (congrArg Subtype.val h))
  have hbij : Function.Bijective f := by
    have hcomp : Function.Bijective (e.symm ∘ f) :=
      Finite.injective_iff_bijective.mp (e.symm.injective.comp hf_inj)
    exact ⟨hf_inj, fun y ↦ by
      obtain ⟨x, hx⟩ := hcomp.2 (e.symm y)
      exact ⟨x, e.symm.injective hx⟩⟩
  AddEquiv.ofBijective f hbij

private theorem coe_localConormPicZeroTorsionEquiv_apply {k K F : Type*} [Field k] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (basePlace : Place k F)
    (hbasePlace : basePlace.degree = 1) {n : ℕ} (hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ))]
    (t : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    (localConormPicZeroTorsionEquiv (K := K) hF hex basePlace hbasePlace hn t).1 =
      conormPicZero (K := K) hF t.1 := rfl

private theorem exists_picZeroComplexEquiv_abstract {FΩ M₁ : Type} [Field FΩ] [Field M₁]
    [Algebra (AlgebraicClosure ℚ) FΩ] [Algebra ℂ M₁] [IsDomain (FΩ ⊗[AlgebraicClosure ℚ] ℂ)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ) FΩ) (hM₁ : IsFunctionField ℂ M₁)
    (n : ℕ) (hn : 1 ≤ n) (e₁ : FractionRing (FΩ ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ] M₁)
    [Finite (AddSubgroup.torsionBy (Divisor.degreeClass hM₁).ker (n : ℤ))] :
    ∃ e : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass hM₁).ker (n : ℤ),
    ∀ t, (e t).1 =
      degreeZeroClassGroupEquivOfAlgEquiv (isFunctionFieldConstExt (K := ℂ) hFΩ) hM₁ e₁
        (conormPicZero (K := ℂ) hFΩ t.1) := by
  let hFΩC := isFunctionFieldConstExt (K := ℂ) hFΩ
  let e_ext := restrictPicZeroEquivToTorsion hFΩC hM₁ n
    (degreeZeroClassGroupEquivOfAlgEquiv hFΩC hM₁ e₁)
  let _ : Finite (AddSubgroup.torsionBy (Divisor.degreeClass hFΩC).ker (n : ℤ)) :=
    Finite.of_equiv _ e_ext.symm.toEquiv
  let P₀ := (Place.nonempty hFΩ).some
  let e_con := localConormPicZeroTorsionEquiv (K := ℂ) hFΩ isIntegrallyClosedIn_of_isAlgClosed P₀
    (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hFΩ) hn
  refine ⟨e_con.trans e_ext, fun t ↦ ?_⟩
  exact (coe_restrictPicZeroEquivToTorsion_apply hFΩC hM₁ n _ (e_con t)).trans
    (congrArg _ (coe_localConormPicZeroTorsionEquiv_apply (K := ℂ) hFΩ
      isIntegrallyClosedIn_of_isAlgClosed P₀
      (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hFΩ) hn t))

private theorem exists_picZeroY1EquivComplex (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    let _ := isDomain_y1AlgClosure_complex L h4
    ∃ e : AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ),
    ∀ t, (e t).1 =
      degreeZeroClassGroupEquivOfAlgEquiv
        (isFunctionFieldConstExt (K := ℂ)
          (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4))
        (isFunctionField_X1 hL) (y1AlgClosureComplexEquiv L hL)
        (conormPicZero (K := ℂ)
          (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) t.1) :=
  let _ := isDomain_y1AlgClosure_complex L h4
  let _ := ModularCurveKummer.finite_torsionBy_picZero_X1 hL hn
  exists_picZeroComplexEquiv_abstract
    (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) (isFunctionField_X1 hL) n hn
    (y1AlgClosureComplexEquiv L hL)

private noncomputable def picZeroY1EquivComplex (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ) :=
  let _ := isDomain_y1AlgClosure_complex L h4
  (exists_picZeroY1EquivComplex L n hL h4 hn).choose

private theorem coe_picZeroY1EquivComplex_apply (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    let _ := isDomain_y1AlgClosure_complex L h4
    (picZeroY1EquivComplex L n hL h4 hn t).1 =
      degreeZeroClassGroupEquivOfAlgEquiv
        (isFunctionFieldConstExt (K := ℂ)
          (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4))
        (isFunctionField_X1 hL) (y1AlgClosureComplexEquiv L hL)
        (conormPicZero (K := ℂ)
          (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) t.1) :=
  let _ := isDomain_y1AlgClosure_complex L h4
  (exists_picZeroY1EquivComplex L n hL h4 hn).choose_spec t

/-- Finiteness of the `n`-torsion subgroup `Pic⁰(Y₁(L)_{ℚ̄})[n]` for `L ≥ 5` and `n ≥ 1`. -/
theorem finite_picZeroY1_torsionBy (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :=
  let _ := ModularCurveKummer.finite_torsionBy_picZero_X1 hL hn
  Finite.of_equiv _ (picZeroY1EquivComplex L n hL h4 hn).symm.toEquiv

/-- Canonical additive equivalence `Pic⁰(Y₁(L)_{ℚ̄})[n] ≃+ Hom(ker(∂), ZMod n)` with the `ZMod n`
dual of cuspidal weight-two modular symbols of level `L`. -/
def picZeroY1EquivDualSymbols (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) ≃+
      (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :=
  (picZeroY1EquivComplex L n hL h4 hn).trans (ModularCurveKummer.analyticKummerPicardEquiv hL hn)

/-- Transparent Hecke correspondence endomorphism `T_ℓ = span(ι₂, ι₁)` on `Pic⁰(Y₁(L)_{ℚ̄})[n]`. -/
def y1HeckePicEnd (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) →+
      AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
  let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₁ hL hℓ hcop)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₂ hL hℓ hcop)
  let eΩ := y1RatTensorAlgClosureEquiv L hL
  let ι₁Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
    eΩ.symm.toAlgHom
  let ι₂Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
    eΩ.symm.toAlgHom
  let _ : FiniteDimensional ι₁Ω.fieldRange _ := finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
  let _ : FiniteDimensional ι₂Ω.fieldRange _ := finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
  restrictPicZeroEndToTorsion (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) n
    (spanPicZeroEnd (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
      (isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
        (isFunctionField_y1EllRatFunctionField hL hℓ hcop)) ι₂Ω ι₁Ω)

/-- Transposed Hecke correspondence endomorphism `T₁₂ = span(ι₁, ι₂)` on `Pic⁰(Y₁(L)_{ℚ̄})[n]`. -/
def y1HeckePicEnd₁₂ (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (h4 : 4 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) →+
      AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
  let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₁ hL hℓ hcop)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₂ hL hℓ hcop)
  let eΩ := y1RatTensorAlgClosureEquiv L hL
  let ι₁Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
    eΩ.symm.toAlgHom
  let ι₂Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
    eΩ.symm.toAlgHom
  let _ : FiniteDimensional ι₁Ω.fieldRange _ := finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
  let _ : FiniteDimensional ι₂Ω.fieldRange _ := finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
  restrictPicZeroEndToTorsion (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) n
    (spanPicZeroEnd (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
      (isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
        (isFunctionField_y1EllRatFunctionField hL hℓ hcop)) ι₁Ω ι₂Ω)

/-- Transparent diamond automorphism `⟨u⟩` on `Pic⁰(Y₁(L)_{ℚ̄})[n]`. -/
def y1DiamondPicAut (L n : ℕ) [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
      IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
    AddAut (AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :=
  let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
    IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  restrictPicZeroEquivToTorsion hFΩ hFΩ n
    (degreeZeroClassGroupEquivOfAlgEquiv hFΩ hFΩ (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u))

/-- Evaluation of `y1DiamondPicAut` as the underlying Picard automorphism. -/
@[simp]
theorem coe_y1DiamondPicAut_apply (L n : ℕ) [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
      IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
    ∀ (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)),
    (y1DiamondPicAut L n h4 u t).1 =
      degreeZeroClassGroupEquivOfAlgEquiv
        (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
        (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
        (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u) t.1 :=
  let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
    IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
  fun t ↦ coe_restrictPicZeroEquivToTorsion_apply _ _ n _ t

/-- Evaluation of `y1HeckePicEnd` as the underlying correspondence span on `Pic⁰`. -/
theorem coe_y1HeckePicEnd_apply (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
    let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
    let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
      (y1RatHeckeComap₁ hL hℓ hcop)
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
      (y1RatHeckeComap₂ hL hℓ hcop)
    let eΩ := y1RatTensorAlgClosureEquiv L hL
    let ι₁Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
      eΩ.symm.toAlgHom
    let ι₂Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
      eΩ.symm.toAlgHom
    let _ : FiniteDimensional ι₁Ω.fieldRange _ :=
      finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
    let _ : FiniteDimensional ι₂Ω.fieldRange _ :=
      finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
    (y1HeckePicEnd L ℓ n hL h4 hℓ hcop t).1 =
      spanPicZeroEnd (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
        (isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
          (isFunctionField_y1EllRatFunctionField hL hℓ hcop)) ι₂Ω ι₁Ω t.1 :=
  coe_restrictPicZeroEndToTorsion_apply _ n _ t

/-- Evaluation of `y1HeckePicEnd₁₂` as the underlying transposed correspondence span on `Pic⁰`. -/
theorem coe_y1HeckePicEnd₁₂_apply (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
    let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
    let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
      (y1RatHeckeComap₁ hL hℓ hcop)
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
      (y1RatHeckeComap₂ hL hℓ hcop)
    let eΩ := y1RatTensorAlgClosureEquiv L hL
    let ι₁Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
      eΩ.symm.toAlgHom
    let ι₂Ω := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
      eΩ.symm.toAlgHom
    let _ : FiniteDimensional ι₁Ω.fieldRange _ :=
      finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
    let _ : FiniteDimensional ι₂Ω.fieldRange _ :=
      finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm
    (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ hcop t).1 =
      spanPicZeroEnd (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
        (isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
          (isFunctionField_y1EllRatFunctionField hL hℓ hcop)) ι₁Ω ι₂Ω t.1 :=
  coe_restrictPicZeroEndToTorsion_apply _ n _ t

private theorem finiteDimensional_algEquiv_fieldRange_local {K A B : Type*} [Field K] [Field A]
    [Field B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    FiniteDimensional e.toAlgHom.fieldRange B := by
  let eB : e.toAlgHom.fieldRange ≃+* B :=
    RingEquiv.ofBijective (algebraMap e.toAlgHom.fieldRange B)
      ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, e.symm y, e.apply_symm_apply y⟩, rfl⟩⟩
  exact Module.Finite.of_equiv_equiv eB.symm (RingEquiv.refl B) (RingHom.ext fun x ↦ by
    change eB (eB.symm x) = x; exact eB.apply_symm_apply x)

private theorem degreeZeroClassGroupEquivOfAlgEquiv_spanPicZeroEnd_local
    {K F E F' E' : Type*} [Field K] [Field F] [Field E] [Field F'] [Field E']
    [Algebra K F] [Algebra K E] [Algebra K F'] [Algebra K E']
    (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (hF' : IsFunctionField K F') (hE' : IsFunctionField K E')
    (ι₁ ι₂ : F →ₐ[K] E) (ι₁' ι₂' : F' →ₐ[K] E')
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    [FiniteDimensional ι₁'.fieldRange E'] [FiniteDimensional ι₂'.fieldRange E']
    (eF : F ≃ₐ[K] F') (eE : E ≃ₐ[K] E') (hcomm₁ : eE.toAlgHom.comp ι₁ = ι₁'.comp eF.toAlgHom)
    (hcomm₂ : eE.toAlgHom.comp ι₂ = ι₂'.comp eF.toAlgHom) (x : (Divisor.degreeClass hF).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF (spanPicZeroEnd hF hE ι₁ ι₂ x) =
      spanPicZeroEnd hF' hE' ι₁' ι₂' (degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF x) := by
  let _ := finiteDimensional_algEquiv_fieldRange_local eF
  let _ := finiteDimensional_algEquiv_fieldRange_local eE
  let _ := finiteDimensional_comp_fieldRange ι₁ eE.toAlgHom
  let _ := finiteDimensional_comp_fieldRange eF.toAlgHom ι₁'
  let _ := finiteDimensional_comp_fieldRange ι₂ eE.toAlgHom
  let _ := finiteDimensional_comp_fieldRange eF.toAlgHom ι₂'
  have hcon : (degreeZeroClassGroupEquivOfAlgEquiv hE hE' eE).toAddMonoidHom.comp
      (algHomConormPicZero hF hE ι₁) = (algHomConormPicZero hF' hE' ι₁').comp
      (degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF).toAddMonoidHom := by
    rw [← algHomConormPicZero_algEquiv hE hE' eE, ← algHomConormPicZero_comp hF hE hE' ι₁
        eE.toAlgHom, algHomConormPicZero_congr hF hE' hcomm₁,
      algHomConormPicZero_comp hF hF' hE' eF.toAlgHom ι₁',
      algHomConormPicZero_algEquiv hF hF' eF]
  have hconx := DFunLike.congr_fun hcon x
  have hn := algHomNormPicZero_congr hF hE' hcomm₂
  rw [algHomNormPicZero_comp hF hE hE' ι₂ eE.toAlgHom, algHomNormPicZero_comp hF hF' hE'
    eF.toAlgHom ι₂', algHomNormPicZero_algEquiv hE hE' eE,
    algHomNormPicZero_algEquiv hF hF' eF] at hn
  have hnorm : degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF
      (algHomNormPicZero hF hE ι₂ (algHomConormPicZero hF hE ι₁ x)) =
      algHomNormPicZero hF' hE' ι₂' (degreeZeroClassGroupEquivOfAlgEquiv hE hE' eE
        (algHomConormPicZero hF hE ι₁ x)) :=
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF).symm.injective <| by
      simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply] using DFunLike.congr_fun hn
          (degreeZeroClassGroupEquivOfAlgEquiv hE hE' eE (algHomConormPicZero hF hE ι₁ x))
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hconx
  rw [spanPicZeroEnd_eq_comp, spanPicZeroEnd_eq_comp]
  exact hnorm.trans (congrArg (algHomNormPicZero hF' hE' ι₂') hconx)

private theorem picZeroComplexEquiv_span_abstract {FΩ EΩ M₁ M₂ : Type}
    [Field FΩ] [Field EΩ] [Field M₁] [Field M₂]
    [Algebra (AlgebraicClosure ℚ) FΩ] [Algebra (AlgebraicClosure ℚ) EΩ]
    [Algebra ℂ M₁] [Algebra ℂ M₂]
    [IsDomain (FΩ ⊗[AlgebraicClosure ℚ] ℂ)] [IsDomain (EΩ ⊗[AlgebraicClosure ℚ] ℂ)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ) FΩ)
    (hEΩ : IsFunctionField (AlgebraicClosure ℚ) EΩ)
    (hM₁ : IsFunctionField ℂ M₁) (hM₂ : IsFunctionField ℂ M₂)
    (n : ℕ) (e₁ : FractionRing (FΩ ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ] M₁)
    (e₂ : FractionRing (EΩ ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ] M₂)
    (eT : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass hM₁).ker (n : ℤ))
    (heT : ∀ t, (eT t).1 =
      degreeZeroClassGroupEquivOfAlgEquiv (isFunctionFieldConstExt (K := ℂ) hFΩ) hM₁ e₁
        (conormPicZero (K := ℂ) hFΩ t.1))
    (ι₁ ι₂ : FΩ →ₐ[AlgebraicClosure ℚ] EΩ)
    [FiniteDimensional ι₁.fieldRange EΩ] [FiniteDimensional ι₂.fieldRange EΩ]
    (g₁ g₂ : M₁ →ₐ[ℂ] M₂) [FiniteDimensional g₁.fieldRange M₂] [FiniteDimensional g₂.fieldRange M₂]
    (hg₁ : e₂.toAlgHom.comp (constExtAlgHom (K := ℂ) ι₁) = g₁.comp e₁.toAlgHom)
    (hg₂ : e₂.toAlgHom.comp (constExtAlgHom (K := ℂ) ι₂) = g₂.comp e₁.toAlgHom)
    (t : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker (n : ℤ)) :
    eT (restrictPicZeroEndToTorsion hFΩ n (spanPicZeroEnd hFΩ hEΩ ι₁ ι₂) t) =
      restrictPicZeroEndToTorsion hM₁ n (spanPicZeroEnd hM₁ hM₂ g₁ g₂) (eT t) := by
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := ℂ) ι₁
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := ℂ) ι₂
  refine Subtype.ext <|
    (heT _).trans <|
      (congrArg (degreeZeroClassGroupEquivOfAlgEquiv (isFunctionFieldConstExt (K := ℂ) hFΩ) hM₁ e₁)
        ((congrArg (conormPicZero (K := ℂ) hFΩ)
          (coe_restrictPicZeroEndToTorsion_apply hFΩ n (spanPicZeroEnd hFΩ hEΩ ι₁ ι₂) t)).trans
          (conormPicZero_spanPicZeroEnd hFΩ hEΩ ι₁ ι₂ t.1))).trans <|
      (degreeZeroClassGroupEquivOfAlgEquiv_spanPicZeroEnd_local
        (isFunctionFieldConstExt (K := ℂ) hFΩ) (isFunctionFieldConstExt (K := ℂ) hEΩ) hM₁ hM₂
        (constExtAlgHom (K := ℂ) ι₁) (constExtAlgHom (K := ℂ) ι₂) g₁ g₂ e₁ e₂ hg₁ hg₂ _).trans <|
      (congrArg (spanPicZeroEnd hM₁ hM₂ g₁ g₂) (heT t).symm).trans
        (coe_restrictPicZeroEndToTorsion_apply hM₁ n (spanPicZeroEnd hM₁ hM₂ g₁ g₂) (eT t)).symm

private theorem constExtAlgHom_id_abstract {k K F : Type*} [Field k] [Field K] [Algebra k K]
    [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)] :
    constExtAlgHom (K := K) (AlgHom.id k F) = AlgHom.id K (FractionRing (F ⊗[k] K)) := by
  apply AlgHom.toRingHom_injective
  refine IsFractionRing.ringHom_ext (A := F ⊗[k] K) fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul a c =>
    change constExtAlgHom (K := K) (AlgHom.id k F) _ = algebraMap _ _ (a ⊗ₜ[k] c)
    rw [constExtAlgHom_algebraMap_tensor]; rfl
  | add w₁ w₂ h₁ h₂ =>
    change constExtAlgHom (K := K) (AlgHom.id k F) (algebraMap _ _ (w₁ + w₂)) =
      algebraMap _ _ (w₁ + w₂)
    rw [RingHom.map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂

private theorem restrictPicZeroEquivToTorsion_eq_span_id_abstract {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (n : ℕ) (d : F ≃ₐ[K] F)
    [FiniteDimensional d.toAlgHom.fieldRange F]
    [FiniteDimensional (AlgHom.id K F).fieldRange F]
    (t : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    restrictPicZeroEquivToTorsion hF hF n (degreeZeroClassGroupEquivOfAlgEquiv hF hF d) t =
      restrictPicZeroEndToTorsion hF n (spanPicZeroEnd hF hF d.toAlgHom (AlgHom.id K F)) t :=
  Subtype.ext <|
    (coe_restrictPicZeroEquivToTorsion_apply hF hF n (degreeZeroClassGroupEquivOfAlgEquiv hF hF d)
      t).trans <|
      (show degreeZeroClassGroupEquivOfAlgEquiv hF hF d t.1 =
          spanPicZeroEnd hF hF d.toAlgHom (AlgHom.id K F) t.1 by
        rw [spanPicZeroEnd_eq_comp, algHomNormPicZero_id, algHomConormPicZero_algEquiv,
          AddMonoidHom.id_comp]; rfl).trans
        (coe_restrictPicZeroEndToTorsion_apply hF n
          (spanPicZeroEnd hF hF d.toAlgHom (AlgHom.id K F)) t).symm

private theorem finiteDimensional_constExt_comp_algEquiv {F₀ E₀ FΩ : Type} [Field F₀] [Field E₀]
    [Field FΩ] [Algebra ℚ F₀] [Algebra ℚ E₀] [Algebra (AlgebraicClosure ℚ) FΩ]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] [IsDomain (E₀ ⊗[ℚ] AlgebraicClosure ℚ)]
    (f : F₀ →ₐ[ℚ] E₀) [FiniteDimensional f.fieldRange E₀]
    (eΩ : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] FΩ) :
    FiniteDimensional
      ((constExtAlgHom (K := AlgebraicClosure ℚ) f).comp eΩ.symm.toAlgHom).fieldRange
      (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ)) :=
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) f
  finiteDimensional_comp_algEquiv_fieldRange _ eΩ.symm

private theorem picZeroY1EquivComplex_hecke_both (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (h4 : 4 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) (hn : 1 ≤ n)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [FiniteDimensional (heckeComap₁ L ℓ).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    [FiniteDimensional (heckeComap₂ hcop).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    picZeroY1EquivComplex L n hL h4 hn (y1HeckePicEnd L ℓ n hL h4 hℓ hcop t) =
      restrictPicZeroEndToTorsion (isFunctionField_X1 hL) n
        (spanPicZeroEnd (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop)
          (heckeComap₂ hcop) (heckeComap₁ L ℓ)) (picZeroY1EquivComplex L n hL h4 hn t) ∧
    picZeroY1EquivComplex L n hL h4 hn (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ hcop t) =
      restrictPicZeroEndToTorsion (isFunctionField_X1 hL) n
        (spanPicZeroEnd (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop)
          (heckeComap₁ L ℓ) (heckeComap₂ hcop)) (picZeroY1EquivComplex L n hL h4 hn t) := by
  let _ := isDomain_y1AlgClosure_complex L h4
  let _ := isDomain_y1RatCoordRing hL
  let _ := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complexLocal (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
  let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
  let _ := finiteDimensional_constExt_comp_algEquiv (y1RatHeckeComap₁ hL hℓ hcop)
    (y1RatTensorAlgClosureEquiv L hL)
  let _ := finiteDimensional_constExt_comp_algEquiv (y1RatHeckeComap₂ hL hℓ hcop)
    (y1RatTensorAlgClosureEquiv L hL)
  let ι₁ := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
    (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom
  let ι₂ := (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
    (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom
  exact ⟨picZeroComplexEquiv_span_abstract
      (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
      (isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
        (isFunctionField_y1EllRatFunctionField hL hℓ hcop))
      (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop) n
      (y1AlgClosureComplexEquiv L hL) (y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop)
      (picZeroY1EquivComplex L n hL h4 hn) (coe_picZeroY1EquivComplex_apply L n hL h4 hn)
      ι₂ ι₁ (heckeComap₂ hcop) (heckeComap₁ L ℓ)
      (y1EllAlgClosureComplexEquiv_comp_hecke₂ L ℓ hL hℓ hcop)
      (y1EllAlgClosureComplexEquiv_comp_hecke₁ L ℓ hL hℓ hcop) t,
    picZeroComplexEquiv_span_abstract
      (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
      (isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
        (isFunctionField_y1EllRatFunctionField hL hℓ hcop))
      (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop) n
      (y1AlgClosureComplexEquiv L hL) (y1EllAlgClosureComplexEquiv L ℓ hL hℓ hcop)
      (picZeroY1EquivComplex L n hL h4 hn) (coe_picZeroY1EquivComplex_apply L n hL h4 hn)
      ι₁ ι₂ (heckeComap₁ L ℓ) (heckeComap₂ hcop)
      (y1EllAlgClosureComplexEquiv_comp_hecke₁ L ℓ hL hℓ hcop)
      (y1EllAlgClosureComplexEquiv_comp_hecke₂ L ℓ hL hℓ hcop) t⟩

private theorem picZeroY1EquivComplex_diamond (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) (u : (ZMod L)ˣ) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [FiniteDimensional (analyticDiamondAut hL u).toAlgHom.fieldRange
      (RiemannSurface.MeromorphicFunction (X1 L))]
    [FiniteDimensional (AlgHom.id ℂ (RiemannSurface.MeromorphicFunction (X1 L))).fieldRange
      (RiemannSurface.MeromorphicFunction (X1 L))]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    picZeroY1EquivComplex L n hL h4 hn (y1DiamondPicAut L n h4 u t) =
      restrictPicZeroEndToTorsion (isFunctionField_X1 hL) n
        (spanPicZeroEnd (isFunctionField_X1 hL) (isFunctionField_X1 hL)
          (analyticDiamondAut hL u).toAlgHom (AlgHom.id ℂ _))
        (picZeroY1EquivComplex L n hL h4 hn t) := by
  let _ := isDomain_y1AlgClosure_complex L h4
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let dΩ := localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u
  let _ := finiteDimensional_algEquiv_fieldRange dΩ
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure ℚ)
    (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
  have hidC : (y1AlgClosureComplexEquiv L hL).toAlgHom.comp
      (constExtAlgHom (K := ℂ) (AlgHom.id (AlgebraicClosure ℚ)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))) =
      (AlgHom.id ℂ _).comp (y1AlgClosureComplexEquiv L hL).toAlgHom := by
    rw [constExtAlgHom_id_abstract]; rfl
  exact (congrArg (picZeroY1EquivComplex L n hL h4 hn)
      (restrictPicZeroEquivToTorsion_eq_span_id_abstract hFΩ n dΩ t)).trans
    (picZeroComplexEquiv_span_abstract hFΩ hFΩ (isFunctionField_X1 hL) (isFunctionField_X1 hL) n
      (y1AlgClosureComplexEquiv L hL) (y1AlgClosureComplexEquiv L hL)
      (picZeroY1EquivComplex L n hL h4 hn) (coe_picZeroY1EquivComplex_apply L n hL h4 hn)
      dΩ.toAlgHom (AlgHom.id _ _) (analyticDiamondAut hL u).toAlgHom (AlgHom.id ℂ _)
      (y1AlgClosureComplexEquiv_comp_diamond L hL h4 u) hidC t)

/-- `picZeroY1EquivDualSymbols` intertwines `y1HeckePicEnd` with `cuspidalHeckeTDual`. -/
theorem picZeroY1EquivDualSymbols_hecke (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (h4 : 4 ≤ L) (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) (hn : 1 ≤ n)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    picZeroY1EquivDualSymbols L n hL h4 hn
        (y1HeckePicEnd L ℓ n hL h4 hℓ (hℓ.coprime_iff_not_dvd.mpr hℓL) t) =
      cuspidalHeckeTDual L ℓ n (picZeroY1EquivDualSymbols L n hL h4 hn t) := by
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  let _ := finiteDimensional_heckeComap₁ hL hcop
  let _ := finiteDimensional_heckeComap₂ hL hcop
  exact (congrArg (ModularCurveKummer.analyticKummerPicardEquiv hL hn)
      ((picZeroY1EquivComplex_hecke_both L ℓ n hL h4 hℓ hcop hn t).1.trans
        (AnalyticHeckeSpan.restrictPicZeroEndToTorsion_spanPicZeroEnd_heckeComap_eq hL hℓ hℓL
          (picZeroY1EquivComplex L n hL h4 hn t)))).trans
    ((ModularCurveHecke.analyticKummerPicardEquiv_analyticHeckeTPicZero hL hn hℓ hℓL
        (picZeroY1EquivComplex L n hL h4 hn t)).trans
      (AnalyticHeckeSpan.cuspidalHeckeTDual_eq hℓ hℓL
        (picZeroY1EquivDualSymbols L n hL h4 hn t)).symm)

/-- `picZeroY1EquivDualSymbols` intertwines `y1DiamondPicAut` with `cuspidalDiamondDual`. -/
theorem picZeroY1EquivDualSymbols_diamond (L n : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hn : 1 ≤ n) (u : (ZMod L)ˣ) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    picZeroY1EquivDualSymbols L n hL h4 hn (y1DiamondPicAut L n h4 u t) =
      cuspidalDiamondDual L n u (picZeroY1EquivDualSymbols L n hL h4 hn t) := by
  let _ := finiteDimensional_algEquiv_fieldRange (analyticDiamondAut hL u)
  let _ := finiteDimensional_id_fieldRange ℂ (RiemannSurface.MeromorphicFunction (X1 L))
  exact (congrArg (ModularCurveKummer.analyticKummerPicardEquiv hL hn)
      ((picZeroY1EquivComplex_diamond L n hL h4 hn u t).trans
        (AnalyticHeckeSpan.restrictPicZeroEndToTorsion_spanPicZeroEnd_analyticDiamondAut_eq hL u
          (picZeroY1EquivComplex L n hL h4 hn t)))).trans
    ((ModularCurveHecke.analyticKummerPicardEquiv_analyticDiamondPicZero hL hn u
        (picZeroY1EquivComplex L n hL h4 hn t)).trans
      (AnalyticHeckeSpan.cuspidalDiamondDual_eq u
        (picZeroY1EquivDualSymbols L n hL h4 hn t)).symm)

private theorem restrictPicZeroEndToTorsion_dual_abstract {K F E : Type*} [Field K] [Field F]
    [Field E] [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (n : ℕ) (ι₁ ι₂ : F →ₐ[K] E) [FiniteDimensional ι₁.fieldRange E]
    [FiniteDimensional ι₂.fieldRange E] (d : F ≃ₐ[K] F)
    [FiniteDimensional d.toAlgHom.fieldRange F] [FiniteDimensional (AlgHom.id K F).fieldRange F]
    (hdual : ∀ x, spanPicZeroEnd hF hE ι₂ ι₁ x =
      degreeZeroClassGroupEquivOfAlgEquiv hF hF d (spanPicZeroEnd hF hE ι₁ ι₂ x))
    (x : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    restrictPicZeroEndToTorsion hF n (spanPicZeroEnd hF hE ι₂ ι₁) x =
      restrictPicZeroEndToTorsion hF n (spanPicZeroEnd hF hF d.toAlgHom (AlgHom.id K F))
        (restrictPicZeroEndToTorsion hF n (spanPicZeroEnd hF hE ι₁ ι₂) x) :=
  (Subtype.ext <|
      (coe_restrictPicZeroEndToTorsion_apply hF n (spanPicZeroEnd hF hE ι₂ ι₁) x).trans <|
        (hdual x.1).trans <|
          (congrArg (degreeZeroClassGroupEquivOfAlgEquiv hF hF d)
            (coe_restrictPicZeroEndToTorsion_apply hF n (spanPicZeroEnd hF hE ι₁ ι₂) x).symm).trans
            (coe_restrictPicZeroEquivToTorsion_apply hF hF n
              (degreeZeroClassGroupEquivOfAlgEquiv hF hF d) _).symm).trans
    (restrictPicZeroEquivToTorsion_eq_span_id_abstract hF n d _)

/-- **Algebraic Hecke transpose identity on `Pic⁰(Y₁(L)_{ℚ̄})[n]`**:
`y1HeckePicEnd L ℓ n = ⟨ℓ⟩ ∘ y1HeckePicEnd₁₂ L ℓ n`. -/
theorem y1HeckePicEnd_eq_diamond_mul (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (h4 : 4 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) (hn : 1 ≤ n)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    y1HeckePicEnd L ℓ n hL h4 hℓ hcop t =
      y1DiamondPicAut L n h4 (ZMod.unitOfCoprime ℓ hcop)
        (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ hcop t) := by
  let _ := finiteDimensional_heckeComap₁ hL hcop
  let _ := finiteDimensional_heckeComap₂ hL hcop
  let _ := finiteDimensional_algEquiv_fieldRange (analyticDiamondAut hL (ZMod.unitOfCoprime ℓ hcop))
  let _ := finiteDimensional_id_fieldRange ℂ (RiemannSurface.MeromorphicFunction (X1 L))
  exact (picZeroY1EquivComplex L n hL h4 hn).injective <|
    (picZeroY1EquivComplex_hecke_both L ℓ n hL h4 hℓ hcop hn t).1.trans <|
      (restrictPicZeroEndToTorsion_dual_abstract (isFunctionField_X1 hL)
        (isFunctionField_X1Upper0 hL hcop) n (heckeComap₁ L ℓ) (heckeComap₂ hcop)
        (analyticDiamondAut hL (ZMod.unitOfCoprime ℓ hcop))
        (fun x ↦ DFunLike.congr_fun (analyticHeckeDual_span_eq L ℓ hL hcop) x)
        (picZeroY1EquivComplex L n hL h4 hn t)).trans <|
        ((picZeroY1EquivComplex_diamond L n hL h4 hn (ZMod.unitOfCoprime ℓ hcop)
            (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ hcop t)).trans
          (congrArg _ (picZeroY1EquivComplex_hecke_both L ℓ n hL h4 hℓ hcop hn t).2)).symm

end ComplexHeckeCompare

end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
