/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrDifferentialFaithful
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.KodairaSpencerEquiv
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialGalois
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeBase

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GraphPlaceExtension
import TauCeti.FieldTheory.FunctionField.Differential.Equiv

/-!
# Complex Differential Pullback of Rational Correspondences and Analytic Hecke Action

This module establishes the complex analytic faithfulness and operator-matching bridge connecting
characteristic-zero divisorial correspondences to classical weight-two cusp forms on $X_1(M)$
($M \ge 5$), under standard Lean axioms:

1. **Complex base-change of `corrDiffPullback` (`complexCorrDiffPullback`)**: for any
   characteristic-zero function field $F_0 / \mathbb{Q}$ with exact constant field $\mathbb{Q}$
   and complex comparison isomorphism $e_F : \mathrm{Frac}(\mathbb{C} \otimes_{\mathbb{Q}} F_0)
   \simeq_{\mathbb{C}} F_{\mathbb{C}}$, extending `CorrDifferentialFaithful.corrDiffPullback`
   along $\overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$ yields an injective ring homomorphism
   `CorrZero hF₀ hex₀ →+* (Module.End ℂ (RegularDiff ℂ F_C))ᵐᵒᵖ` sending any $\mathbb{Q}$-defined
   span `baseChangeSpanCorr hF₀ hex₀ hE₀ hexE₀ ι₁ ι₂` to
   `MulOpposite.op (spanDiffPullback hFC hEC ι₁C ι₂C)`.
2. **Analytic diamond and Hecke span pullbacks (`spanDiffPullback_diamond_cuspForm`,
   `spanDiffPullback_hecke_cuspForm`)**: on $\mathcal{M}(X_1(M))$, the differential pullback
   `spanDiffPullback` of the analytic diamond automorphism $\langle u^{-1} \rangle^*$ and of the
   analytic Hecke span $(\pi_1^*, \pi_2^*)$ at a prime $q \nmid M$ agree under
   `KodairaSpencerEquiv.cuspFormToRegularDiffEquiv` with `diamondOpCusp 2 u` and
   `heckeTCuspNat 2 q`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 3, 5, and 7.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press (1971), Ch. 2 and 7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Ch. 3 and 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.ProjectiveSpecialLinearGroup
  Matrix.SpecialLinearGroup MulAction Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.ModularGroup TauCeti.UpperHalfPlane UpperHalfPlane
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open PaperLib.GaloisRepresentation.ModularNewform.CorrDifferentialFaithful
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension
open PaperLib.GaloisRepresentation.ModularNewform.KodairaSpencerEquiv
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBase
open PaperLib.GaloisRepresentation.ModularNewform.SpanDifferentialAction
open PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction
open scoped IntermediateField LaurentSeries Manifold MatrixGroups ModularForm Pointwise
  TensorProduct Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.HeckeDiffFaithful

/-! ### 1. Complex Base-Change Differential Pullback `complexCorrDiffPullback` -/

section ComplexBaseChangeDiff

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Canonical $\mathbb{Q}$-algebra embedding `AlgebraicClosure ℚ →ₐ[ℚ] ℂ`. -/
def algClosureRatToComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- The tensor product `ℂ ⊗[ℚ̄] GeomFunctionField ℚ F₀` is an integral domain. -/
theorem isDomain_complex_tensor_geomFunctionField {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    IsDomain (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  have hFbar := isFunctionField_geomFunctionField hF₀ hex₀
  exact isDomain_tensorProduct_left hFbar ℂ

private def complexTensorGeomRingEquiv {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) ≃ₐ[ℂ] (ℂ ⊗[ℚ] F₀) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (algClosureRatToComplex.commutes q).symm
  let Fbar := GeomFunctionField ℚ F₀ hF₀ hex₀
  let jF : (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] Fbar :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) _ _)
      (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)
  let toC_Q : F₀ ⊗[ℚ] AlgebraicClosure ℚ →ₐ[ℚ] ℂ ⊗[ℚ] F₀ :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := F₀))
      (((Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℂ) (A := ℂ)
        (B := F₀)).restrictScalars ℚ).comp algClosureRatToComplex)
      (fun _ _ ↦ Commute.all _ _)
  let toC_bar : F₀ ⊗[ℚ] AlgebraicClosure ℚ →ₐ[AlgebraicClosure ℚ] ℂ ⊗[ℚ] F₀ :=
    { toRingHom := toC_Q.toRingHom
      commutes' := fun a ↦ by
        change toC_Q ((1 : F₀) ⊗ₜ[ℚ] a) = algClosureRatToComplex a ⊗ₜ[ℚ] (1 : F₀)
        simp [toC_Q] }
  let φ_bar : ℂ ⊗[AlgebraicClosure ℚ] Fbar →ₐ[AlgebraicClosure ℚ] ℂ ⊗[ℚ] F₀ :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℂ) (A := ℂ) (B := F₀)).restrictScalars
        (AlgebraicClosure ℚ))
      (toC_bar.comp jF.symm.toAlgHom)
      (fun _ _ ↦ Commute.all _ _)
  let φ : ℂ ⊗[AlgebraicClosure ℚ] Fbar →ₐ[ℂ] ℂ ⊗[ℚ] F₀ :=
    { toRingHom := φ_bar.toRingHom
      commutes' := fun c ↦ by
        change φ_bar (c ⊗ₜ[AlgebraicClosure ℚ] (1 : Fbar)) = c ⊗ₜ[ℚ] (1 : F₀)
        simp [φ_bar] }
  let ψ_Q : ℂ ⊗[ℚ] F₀ →ₐ[ℚ] ℂ ⊗[AlgebraicClosure ℚ] Fbar :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := AlgebraicClosure ℚ) (S := ℂ) (A := ℂ)
        (B := Fbar)).restrictScalars ℚ)
      (((Algebra.TensorProduct.includeRight (R := AlgebraicClosure ℚ) (A := ℂ)
        (B := Fbar)).restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ F₀ Fbar))
      (fun _ _ ↦ Commute.all _ _)
  let ψ : ℂ ⊗[ℚ] F₀ →ₐ[ℂ] ℂ ⊗[AlgebraicClosure ℚ] Fbar :=
    { toRingHom := ψ_Q.toRingHom
      commutes' := fun c ↦ by
        change ψ_Q (c ⊗ₜ[ℚ] (1 : F₀)) = c ⊗ₜ[AlgebraicClosure ℚ] (1 : Fbar)
        simp [ψ_Q] }
  have hφψ : φ.comp ψ = AlgHom.id ℂ (ℂ ⊗[ℚ] F₀) := by
    refine AlgHom.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c x =>
      change φ (ψ_Q (c ⊗ₜ[ℚ] x)) = c ⊗ₜ[ℚ] x
      have hψx : ψ_Q (c ⊗ₜ[ℚ] x) = c ⊗ₜ[AlgebraicClosure ℚ] algebraMap F₀ Fbar x := by
        change (c ⊗ₜ[AlgebraicClosure ℚ] (1 : Fbar)) *
          ((1 : ℂ) ⊗ₜ[AlgebraicClosure ℚ] algebraMap F₀ Fbar x) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
      have hjx : jF.symm (algebraMap F₀ Fbar x) = x ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ) := by
        apply jF.injective
        rw [AlgEquiv.apply_symm_apply]
        change algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) Fbar (x ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ)) =
          algebraMap F₀ Fbar x
        exact (IsScalarTower.algebraMap_apply F₀ (F₀ ⊗[ℚ] AlgebraicClosure ℚ) Fbar x).symm
      rw [hψx]
      change (c ⊗ₜ[ℚ] (1 : F₀)) * toC_Q (jF.symm (algebraMap F₀ Fbar x)) = c ⊗ₜ[ℚ] x
      rw [hjx]
      change (c ⊗ₜ[ℚ] (1 : F₀)) * (((1 : ℂ) ⊗ₜ[ℚ] x) * (algClosureRatToComplex 1 ⊗ₜ[ℚ] (1 : F₀))) =
        c ⊗ₜ[ℚ] x
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hψφ : ψ.comp φ = AlgHom.id ℂ (ℂ ⊗[AlgebraicClosure ℚ] Fbar) := by
    refine AlgHom.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c y =>
      obtain ⟨u, rfl⟩ := jF.surjective y
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, TensorProduct.tmul_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | tmul x a =>
        change ψ (φ_bar (c ⊗ₜ[AlgebraicClosure ℚ] jF (x ⊗ₜ[ℚ] a))) =
          c ⊗ₜ[AlgebraicClosure ℚ] jF (x ⊗ₜ[ℚ] a)
        have hφxa : φ_bar (c ⊗ₜ[AlgebraicClosure ℚ] jF (x ⊗ₜ[ℚ] a)) =
            (c * algClosureRatToComplex a) ⊗ₜ[ℚ] x := by
          change (c ⊗ₜ[ℚ] (1 : F₀)) * toC_Q (jF.symm (jF (x ⊗ₜ[ℚ] a))) = _
          rw [AlgEquiv.symm_apply_apply]
          change (c ⊗ₜ[ℚ] (1 : F₀)) *
            (((1 : ℂ) ⊗ₜ[ℚ] x) * (algClosureRatToComplex a ⊗ₜ[ℚ] (1 : F₀))) = _
          simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
        rw [hφxa]
        change ((c * algClosureRatToComplex a) ⊗ₜ[AlgebraicClosure ℚ] (1 : Fbar)) *
          ((1 : ℂ) ⊗ₜ[AlgebraicClosure ℚ] algebraMap F₀ Fbar x) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
        have hxa : jF (x ⊗ₜ[ℚ] a) = a • algebraMap F₀ Fbar x := by
          change algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) Fbar (x ⊗ₜ[ℚ] a) = _
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ)
            (F₀ ⊗[ℚ] AlgebraicClosure ℚ) Fbar,
            IsScalarTower.algebraMap_apply F₀ (F₀ ⊗[ℚ] AlgebraicClosure ℚ) Fbar, ← map_mul]
          congr 1
          change x ⊗ₜ[ℚ] a = ((1 : F₀) ⊗ₜ[ℚ] a) * (x ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ))
          rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one]
        rw [hxa, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        rfl
  exact AlgEquiv.ofAlgHom φ ψ hφψ hψφ

private theorem complexTensorGeomRingEquiv_tmul {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (c : ℂ) (x : F₀) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    complexTensorGeomRingEquiv hF₀ hex₀
        (c ⊗ₜ[AlgebraicClosure ℚ] algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x) =
      c ⊗ₜ[ℚ] x := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (algClosureRatToComplex.commutes q).symm
  unfold complexTensorGeomRingEquiv
  change (c ⊗ₜ[ℚ] (1 : F₀)) *
    ((Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := F₀))
      (((Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℂ) (A := ℂ)
        (B := F₀)).restrictScalars ℚ).comp algClosureRatToComplex)
      (fun _ _ ↦ Commute.all _ _))
      ((AlgEquiv.ofBijective
        (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
          (GeomFunctionField ℚ F₀ hF₀ hex₀))
        (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)).symm
        (algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x))) = c ⊗ₜ[ℚ] x
  have hj : (AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
        (GeomFunctionField ℚ F₀ hF₀ hex₀))
      (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)).symm
      (algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x) = x ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ) := by
    apply (AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
        (GeomFunctionField ℚ F₀ hF₀ hex₀))
      (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)).injective
    rw [AlgEquiv.apply_symm_apply]
    change algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)
      (x ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ)) = algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x
    exact (IsScalarTower.algebraMap_apply F₀ (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
      (GeomFunctionField ℚ F₀ hF₀ hex₀) x).symm
  rw [hj]
  change (c ⊗ₜ[ℚ] (1 : F₀)) * (((1 : ℂ) ⊗ₜ[ℚ] x) * (algClosureRatToComplex 1 ⊗ₜ[ℚ] (1 : F₀))) =
    c ⊗ₜ[ℚ] x
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Canonical $\mathbb{C}$-algebra isomorphism
`FractionRing (ℂ ⊗[ℚ̄] GeomFunctionField ℚ F₀) ≃ₐ[ℂ] FractionRing (ℂ ⊗[ℚ] F₀)`. -/
def complexTensorGeomEquivComplexTensor {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    FractionRing (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) ≃ₐ[ℂ]
      FractionRing (ℂ ⊗[ℚ] F₀) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let eTensor := complexTensorGeomRingEquiv hF₀ hex₀
  exact AlgEquiv.ofRingEquiv
    (f := IsFractionRing.ringEquivOfRingEquiv eTensor.toRingEquiv) fun c ↦ by
      rw [IsScalarTower.algebraMap_apply ℂ
          (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) _,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        show eTensor.toRingEquiv (algebraMap ℂ _ c) = algebraMap ℂ (ℂ ⊗[ℚ] F₀) c from
          eTensor.commutes c,
        ← IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F₀) _]

private theorem complexTensorGeomEquivComplexTensor_tmul {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (c : ℂ) (x : F₀) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    complexTensorGeomEquivComplexTensor hF₀ hex₀
        (algebraMap (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) _
          (c ⊗ₜ[AlgebraicClosure ℚ] algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x)) =
      algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) (c ⊗ₜ[ℚ] x) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  change IsFractionRing.ringEquivOfRingEquiv (complexTensorGeomRingEquiv hF₀ hex₀).toRingEquiv
      (algebraMap (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀)
        (FractionRing (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀)) _) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)))
    (complexTensorGeomRingEquiv_tmul hF₀ hex₀ c x)

private theorem complexTensorGeomEquivComplexTensor_fracBaseChange {F₀ E₀ : Type} [Field F₀]
    [Field E₀] [Algebra ℚ F₀] [Algebra ℚ E₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (ι : F₀ →ₐ[ℚ] E₀) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
    let _ := isDomain_complex_tensor_geomFunctionField hE₀ hexE₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    (complexTensorGeomEquivComplexTensor hE₀ hexE₀).toAlgHom.comp
        (fracBaseChange ℂ (geomBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι)) =
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι).comp
        (complexTensorGeomEquivComplexTensor hF₀ hex₀).toAlgHom := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (algClosureRatToComplex.commutes q).symm
  let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
  let _ := isDomain_complex_tensor_geomFunctionField hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  apply IsLocalization.algHom_ext (nonZeroDivisors (ℂ ⊗[AlgebraicClosure ℚ]
    GeomFunctionField ℚ F₀ hF₀ hex₀))
  refine AlgHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul c y =>
    obtain ⟨u, rfl⟩ := (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀).2 y
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, TensorProduct.tmul_add, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul x a =>
      have hsplit : c ⊗ₜ[AlgebraicClosure ℚ]
            algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)
              (x ⊗ₜ[ℚ] a) =
          (c * algClosureRatToComplex a) ⊗ₜ[AlgebraicClosure ℚ]
            algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x := by
        have hxa : algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)
              (x ⊗ₜ[ℚ] a) =
            a • algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ)
            (F₀ ⊗[ℚ] AlgebraicClosure ℚ) _,
            IsScalarTower.algebraMap_apply F₀ (F₀ ⊗[ℚ] AlgebraicClosure ℚ) _, ← map_mul]
          congr 1
          change x ⊗ₜ[ℚ] a = ((1 : F₀) ⊗ₜ[ℚ] a) * (x ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ))
          rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one]
        rw [hxa, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        rfl
      change complexTensorGeomEquivComplexTensor hE₀ hexE₀
          (fracBaseChange ℂ (geomBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι)
            (algebraMap (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) _
              (c ⊗ₜ[AlgebraicClosure ℚ] _))) =
        complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι
          (complexTensorGeomEquivComplexTensor hF₀ hex₀
            (algebraMap (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) _
              (c ⊗ₜ[AlgebraicClosure ℚ] _)))
      rw [hsplit, fracBaseChange_algebraMap, complexTensorGeomEquivComplexTensor_tmul]
      change complexTensorGeomEquivComplexTensor hE₀ hexE₀
          (algebraMap (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ E₀ hE₀ hexE₀) _
            ((c * algClosureRatToComplex a) ⊗ₜ[AlgebraicClosure ℚ]
              geomBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι
                (algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x))) = _
      have hgeom : geomBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι
            (algebraMap F₀ (GeomFunctionField ℚ F₀ hF₀ hex₀) x) =
          algebraMap E₀ (GeomFunctionField ℚ E₀ hE₀ hexE₀) (ι x) := by
        rw [IsScalarTower.algebraMap_apply F₀ (F₀ ⊗[ℚ] AlgebraicClosure ℚ) _,
          IsScalarTower.algebraMap_apply E₀ (E₀ ⊗[ℚ] AlgebraicClosure ℚ) _]
        exact geomBaseChangeAlgHom_apply_tensor hF₀ hex₀ hE₀ hexE₀ ι x 1
      rw [hgeom, complexTensorGeomEquivComplexTensor_tmul,
        complexBaseChangeAlgHom_algebraMap_tensor]

private theorem linearIndependent_tensorRightMap_finBasis {k F E : Type*} [Field k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E)
    [FiniteDimensional ι.fieldRange E] :
    LinearIndependent (fracBaseChange K ι).fieldRange
      (fun i : Fin (Module.finrank ι.fieldRange E) ↦
        tensorRightMap k K E (Module.finBasis ι.fieldRange E i)) := by
  let F_K := FractionRing (K ⊗[k] F)
  let E_K := FractionRing (K ⊗[k] E)
  let _L := (fracBaseChange K ι).fieldRange
  let b := Module.finBasis ι.fieldRange E
  rw [Fintype.linearIndependent_iff]
  intro g hsum i₀
  by_contra hgi₀
  have hex_frac : ∀ i, ∃ (n d : K ⊗[k] F), d ≠ 0 ∧
      (g i : E_K) = fracBaseChange K ι (algebraMap (K ⊗[k] F) F_K n /
        algebraMap (K ⊗[k] F) F_K d) := fun i ↦ by
    obtain ⟨y, hy⟩ := (g i).2
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] F) y
    exact ⟨n, d, nonZeroDivisors.ne_zero hd, hy.symm⟩
  choose n d hd0 hgi_eq using hex_frac
  let D : K ⊗[k] F := ∏ i, d i
  have _hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd0 i
  let N : Fin (Module.finrank ι.fieldRange E) → K ⊗[k] F := fun i ↦
    n i * ∏ j ∈ Finset.univ.erase i, d j
  have hNi₀ : N i₀ ≠ 0 := by
    intro h0
    have hni₀ : n i₀ = 0 := (mul_eq_zero.mp h0).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd0 j)
    apply hgi₀; apply Subtype.ext
    rw [hgi_eq i₀, hni₀, map_zero, zero_div, map_zero]; rfl
  have hDN : ∀ i, algebraMap (K ⊗[k] F) F_K D * (algebraMap (K ⊗[k] F) F_K (n i) /
      algebraMap (K ⊗[k] F) F_K (d i)) = algebraMap (K ⊗[k] F) F_K (N i) := fun i ↦ by
    have hdi : algebraMap (K ⊗[k] F) F_K (d i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[k] F) F_K)).mpr (hd0 i)
    have hDs : D = d i * ∏ j ∈ Finset.univ.erase i, d j :=
      (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
    rw [hDs, map_mul]
    field_simp [hdi]
    simp [N, map_mul, mul_comm]
  have hten0 : ∑ i, Algebra.TensorProduct.map (AlgHom.id k K) ι (N i) *
      ((1 : K) ⊗ₜ[k] b i) = (0 : K ⊗[k] E) := by
    apply IsFractionRing.injective (K ⊗[k] E) E_K
    rw [map_zero, map_sum]
    have hm := congrArg (fracBaseChange K ι (algebraMap (K ⊗[k] F) F_K D) * ·) hsum
    rw [mul_zero, Finset.mul_sum] at hm
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hm
    change algebraMap (K ⊗[k] E) E_K
        (Algebra.TensorProduct.map (AlgHom.id k K) ι (N i) * ((1 : K) ⊗ₜ[k] b i)) =
      fracBaseChange K ι (algebraMap (K ⊗[k] F) F_K D) *
        ((g i : E_K) * tensorRightMap k K E (b i))
    have hfrac_t (t : K ⊗[k] F) :
        fracBaseChange K ι (algebraMap (K ⊗[k] F) F_K t) =
          algebraMap (K ⊗[k] E) E_K (Algebra.TensorProduct.map (AlgHom.id k K) ι t) := by
      induction t using TensorProduct.inductionOn with
      | tmul c f => exact fracBaseChange_algebraMap K ι c f
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [map_mul, ← mul_assoc, hgi_eq i, ← map_mul (fracBaseChange K ι), hDN i, hfrac_t (N i),
      tensorRightMap_apply]
  let bK := Module.Basis.ofVectorSpace k K
  have hNi₀_rep :
      ∃ α, TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α)) (N i₀) ≠ 0 := by
    classical
    by_contra hall; push Not at hall
    apply hNi₀
    have hex : ∀ x : K ⊗[k] F, ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k K),
        x = ∑ α ∈ s, bK α ⊗ₜ[k]
          (TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α)) x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul c f =>
        refine ⟨(bK.repr c).support, ?_⟩
        have hc : ∑ α ∈ (bK.repr c).support, (bK.repr c α) • bK α = c := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
            bK.linearCombination_repr c
        conv_lhs => rw [← hc]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp [TensorProduct.smul_tmul, Module.Basis.coord_apply]
      | add x y hx' hy' =>
        obtain ⟨sx, hsx⟩ := hx'; obtain ⟨sy, hsy⟩ := hy'
        refine ⟨sx ∪ sy, ?_⟩
        have h0x (α) (hα : α ∉ sx) :
            TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α)) x = 0 := by
          rw [hsx, map_sum]
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          have hne : α ≠ β := fun h ↦ hα (h ▸ hβ)
          simp [Module.Basis.coord_apply, bK.repr_self, Finsupp.single_eq_of_ne hne]
        have h0y (α) (hα : α ∉ sy) :
            TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α)) y = 0 := by
          rw [hsy, map_sum]
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          have hne : α ≠ β := fun h ↦ hα (h ▸ hβ)
          simp [Module.Basis.coord_apply, bK.repr_self, Finsupp.single_eq_of_ne hne]
        have hx'' : x = ∑ α ∈ sx ∪ sy, bK α ⊗ₜ[k]
            (TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α)) x) := by
          conv_lhs => rw [hsx]
          exact Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
            rw [h0x α hα, TensorProduct.tmul_zero]
        have hy'' : y = ∑ α ∈ sx ∪ sy, bK α ⊗ₜ[k]
            (TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α)) y) := by
          conv_lhs => rw [hsy]
          exact Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ by
            rw [h0y α hα, TensorProduct.tmul_zero]
        conv_lhs => rw [hx'', hy'']
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [map_add, TensorProduct.tmul_add]
    obtain ⟨s, hs⟩ := hex (N i₀)
    rw [hs]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [hall α, TensorProduct.tmul_zero]
  obtain ⟨α, hα⟩ := hNi₀_rep
  let projF : K ⊗[k] F →ₗ[k] F := TensorProduct.lift ((LinearMap.lsmul k F).comp (bK.coord α))
  let projE : K ⊗[k] E →ₗ[k] E := TensorProduct.lift ((LinearMap.lsmul k E).comp (bK.coord α))
  have hproj_term : ∀ (t : K ⊗[k] F) (e : E),
      projE (Algebra.TensorProduct.map (AlgHom.id k K) ι t * ((1 : K) ⊗ₜ[k] e)) =
        ι (projF t) * e := fun t e ↦ by
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
    | tmul c f =>
      change projE ((c ⊗ₜ[k] ι f) * ((1 : K) ⊗ₜ[k] e)) = ι (bK.coord α c • f) * e
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      change bK.coord α c • (ι f * e) = ι (bK.coord α c • f) * e
      rw [map_smul, smul_mul_assoc]
  have h0E := congrArg projE hten0
  rw [map_zero, map_sum] at h0E
  have hrelE : ∑ i, (⟨ι (projF (N i)), ⟨projF (N i), rfl⟩⟩ : ι.fieldRange) • b i = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0E
    exact (hproj_term (N i) (b i)).symm
  have h0i₀ := Fintype.linearIndependent_iff.mp b.linearIndependent _ hrelE i₀
  exact hα (ι.injective ((congrArg Subtype.val h0i₀).trans (map_zero ι).symm))

private theorem trace_fracBaseChange_tensorRightMap {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E)
    [FiniteDimensional ι.fieldRange E] (a : E) :
    let _ := (finiteDimensional_and_finrank_le_fracBaseChange K ι).1
    ((Algebra.trace (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E))
        (tensorRightMap k K E a) : (fracBaseChange K ι).fieldRange) : FractionRing (K ⊗[k] E)) =
      tensorRightMap k K E ((Algebra.trace ι.fieldRange E a : ι.fieldRange) : E) := by
  let _ := (finiteDimensional_and_finrank_le_fracBaseChange K ι).1
  let E_K := FractionRing (K ⊗[k] E)
  let L := (fracBaseChange K ι).fieldRange
  let b := Module.finBasis ι.fieldRange E
  let v : Fin (Module.finrank ι.fieldRange E) → E_K := fun i ↦ tensorRightMap k K E (b i)
  have hv_lin : LinearIndependent L v := linearIndependent_tensorRightMap_finBasis K ι
  have hv_span : Submodule.span L (Set.range v) = ⊤ := by
    have hle : Module.finrank L E_K ≤ Module.finrank ι.fieldRange E :=
      (finiteDimensional_and_finrank_le_fracBaseChange K ι).2
    have hge : Module.finrank ι.fieldRange E ≤ Module.finrank L E_K := by
      simpa [Fintype.card_fin] using hv_lin.fintype_card_le_finrank
    have hcard : Fintype.card (Fin (Module.finrank ι.fieldRange E)) = Module.finrank L E_K := by
      rw [Fintype.card_fin]; exact le_antisymm hge hle
    have : Nonempty (Fin (Module.finrank ι.fieldRange E)) :=
      Fin.pos_iff_nonempty.mp Module.finrank_pos
    exact hv_lin.span_eq_top_of_card_eq_finrank hcard
  obtain ⟨bK, hbK_apply⟩ : ∃ bK : Module.Basis (Fin (Module.finrank ι.fieldRange E)) L E_K,
      ∀ i, bK i = tensorRightMap k K E (b i) :=
    ⟨Module.Basis.mk hv_lin hv_span.ge, Module.Basis.mk_apply hv_lin hv_span.ge⟩
  have hmat : ∀ i j,
      LinearMap.toMatrix bK bK (Algebra.lmul L E_K (tensorRightMap k K E a)) i j =
        ⟨tensorRightMap k K E ((LinearMap.toMatrix b b (Algebra.lmul ι.fieldRange E a) i j :
            ι.fieldRange) : E), by
          obtain ⟨f, hf⟩ := (LinearMap.toMatrix b b (Algebra.lmul ι.fieldRange E a) i j).2
          exact ⟨tensorRightMap k K F f, by
            change fracBaseChange K ι (tensorRightMap k K F f) = _
            rw [fracBaseChange_tensorRightMap, ← hf]; rfl⟩⟩ := by
    intro i j
    have hcol : Algebra.lmul ι.fieldRange E a (b j) =
        ∑ r, LinearMap.toMatrix b b (Algebra.lmul ι.fieldRange E a) r j • b r := by
      rw [← b.sum_repr (Algebra.lmul ι.fieldRange E a (b j))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
    let c : Fin (Module.finrank ι.fieldRange E) → L := fun r ↦
      ⟨tensorRightMap k K E ((LinearMap.toMatrix b b (Algebra.lmul ι.fieldRange E a) r j :
          ι.fieldRange) : E), by
        obtain ⟨f, hf⟩ := (LinearMap.toMatrix b b (Algebra.lmul ι.fieldRange E a) r j).2
        exact ⟨tensorRightMap k K F f, by
          change fracBaseChange K ι (tensorRightMap k K F f) = _
          rw [fracBaseChange_tensorRightMap, ← hf]; rfl⟩⟩
    have hcolK : Algebra.lmul L E_K (tensorRightMap k K E a) (bK j) = ∑ r, c r • bK r := by
      change tensorRightMap k K E a * bK j = _
      rw [hbK_apply j, ← map_mul]
      change tensorRightMap k K E (Algebra.lmul ι.fieldRange E a (b j)) = _
      rw [hcol, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, map_mul, hbK_apply r, Algebra.smul_def]; rfl
    have heq_f : ∑ r, c r • bK r = bK.equivFun.symm c := (bK.equivFun_symm_apply c).symm
    have heval : bK.repr (bK.equivFun.symm c) i = c i := by
      have h := congrArg (fun f : Fin _ → L ↦ f i) (bK.equivFun.apply_symm_apply c)
      rwa [Module.Basis.equivFun_apply] at h
    rw [LinearMap.toMatrix_apply, hcolK, heq_f, heval]
  rw [Algebra.trace_apply, Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L bK,
    LinearMap.trace_eq_matrix_trace ι.fieldRange b]
  simp only [Matrix.trace, Matrix.diag]
  change L.val (∑ i, _) = tensorRightMap k K E (ι.fieldRange.val (∑ i, _))
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Subtype.val (hmat i i)

/-- Base-change linear map from `RegularDiff ℚ̄ (GeomFunctionField ℚ F₀)` to `RegularDiff ℂ F_C`
induced by a complex comparison isomorphism `eF : FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C`. -/
def geomToComplexRegularDiff {F₀ F_C : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C]
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀) →ₗ[AlgebraicClosure ℚ]
      RegularDiff ℂ F_C := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  have hFbar := isFunctionField_geomFunctionField hF₀ hex₀
  have hFbarC := isFunctionField_fractionRing_tensorProduct hFbar ℂ
  let eBarC : FractionRing (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) ≃ₐ[ℂ] F_C :=
    (complexTensorGeomEquivComplexTensor hF₀ hex₀).trans eF
  exact ((regularDiffEquivOfAlgEquiv eBarC).toLinearMap.restrictScalars (AlgebraicClosure ℚ)).comp
    (regularDiffBaseChange hFbar ℂ hFbarC)

private def geomRegularDiffFinBasis {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :
    let _ := finiteDimensional_regularDiff (isFunctionField_geomFunctionField hF₀ hex₀)
    Module.Basis (Fin (Module.finrank (AlgebraicClosure ℚ)
        (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀))))
      (AlgebraicClosure ℚ)
      (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)) :=
  let _ : AddCommGroup (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)) :=
    Submodule.addCommGroup _
  let _ := finiteDimensional_regularDiff (isFunctionField_geomFunctionField hF₀ hex₀)
  Module.finBasis (AlgebraicClosure ℚ)
    (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀))

private theorem geomToComplexRegularDiff_linearIndependent_and_span {F₀ F_C : Type} [Field F₀]
    [Algebra ℚ F₀] (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C] (hFC : IsFunctionField ℂ F_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C) :
    let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
    let b := geomRegularDiffFinBasis hF₀ hex₀
    LinearIndependent ℂ (fun i ↦ geomToComplexRegularDiff hF₀ hex₀ eF (b i)) ∧
      Submodule.span ℂ (Set.range (fun i ↦ geomToComplexRegularDiff hF₀ hex₀ eF (b i))) = ⊤ := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  have hFbar := isFunctionField_geomFunctionField hF₀ hex₀
  have hFbarC := isFunctionField_fractionRing_tensorProduct hFbar ℂ
  let _ := finiteDimensional_regularDiff hFbar
  let _ : FiniteDimensional ℂ (RegularDiff ℂ F_C) := finiteDimensional_regularDiff hFC
  let b := geomRegularDiffFinBasis hF₀ hex₀
  let eBarC : FractionRing (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) ≃ₐ[ℂ] F_C :=
    (complexTensorGeomEquivComplexTensor hF₀ hex₀).trans eF
  have hspan_base : Submodule.span ℂ (Set.range (fun i ↦
      regularDiffBaseChange hFbar ℂ hFbarC (b i))) = ⊤ := by
    rw [← span_range_regularDiffBaseChange_eq_top hFbar ℂ hFbarC]
    refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨ω, rfl⟩
    rw [← b.sum_repr ω, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : Submodule.span ℂ (Set.range (fun i ↦
      geomToComplexRegularDiff hF₀ hex₀ eF (b i))) = ⊤ := by
    have hmap := congrArg (Submodule.map (regularDiffEquivOfAlgEquiv eBarC).toLinearMap) hspan_base
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at hmap
    exact hmap
  have hrank : Module.finrank ℂ (RegularDiff ℂ F_C) =
      Module.finrank (AlgebraicClosure ℚ)
        (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)) := by
    rw [← (regularDiffEquivOfAlgEquiv eBarC).finrank_eq,
      finrank_regularDiff hFbarC isIntegrallyClosedIn_of_isAlgClosed,
      finrank_regularDiff hFbar isIntegrallyClosedIn_of_isAlgClosed,
      genus_fractionRing_tensorProduct_eq hFbar ℂ hFbarC]
  have hcard : Fintype.card (Fin (Module.finrank (AlgebraicClosure ℚ)
      (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)))) =
      Module.finrank ℂ (RegularDiff ℂ F_C) := by rw [Fintype.card_fin, hrank]
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard, hspan⟩

/-- Base-change ring homomorphism
`End_{ℚ̄}(RegularDiff ℚ̄ F̄) →+* End_ℂ(RegularDiff ℂ F_C)` extending every `ℚ̄`-linear endomorphism
uniquely to `ℂ`. -/
def baseChangeEndComplex {F₀ F_C : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C] (hFC : IsFunctionField ℂ F_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C) :
    Module.End (AlgebraicClosure ℚ)
        (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)) →+*
      Module.End ℂ (RegularDiff ℂ F_C) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let b := geomRegularDiffFinBasis hF₀ hex₀
  have hbc := geomToComplexRegularDiff_linearIndependent_and_span hF₀ hex₀ hFC eF
  let bC : Module.Basis _ ℂ (RegularDiff ℂ F_C) := Module.Basis.mk hbc.1 hbc.2.ge
  let φ := geomToComplexRegularDiff hF₀ hex₀ eF
  have hbC_apply (i) : bC i = φ (b i) := Module.Basis.mk_apply hbc.1 hbc.2.ge i
  let extEnd : Module.End (AlgebraicClosure ℚ)
        (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)) →
      Module.End ℂ (RegularDiff ℂ F_C) := fun T ↦ bC.constr ℂ (fun i ↦ φ (T (b i)))
  have hext_spec (T) (ω) : extEnd T (φ ω) = φ (T ω) := by
    rw [← b.sum_repr ω, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul φ, ← IsScalarTower.algebraMap_smul ℂ ((b.repr ω) i) (φ (b i)), map_smul (extEnd T),
      map_smul T, map_smul φ, ← IsScalarTower.algebraMap_smul ℂ ((b.repr ω) i) (φ (T (b i))),
      ← hbC_apply i, Module.Basis.constr_basis]
  refine
    { toFun := extEnd
      map_one' := bC.ext fun i ↦ by rw [hbC_apply i, hext_spec]; rfl
      map_mul' := fun T₁ T₂ ↦ bC.ext fun i ↦ by
        rw [hbC_apply i]
        change extEnd (T₁ * T₂) (φ (b i)) = extEnd T₁ (extEnd T₂ (φ (b i)))
        rw [hext_spec, hext_spec, hext_spec]; rfl
      map_zero' := bC.ext fun i ↦ by
        rw [hbC_apply i, hext_spec, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      map_add' := fun T₁ T₂ ↦ bC.ext fun i ↦ by
        rw [hbC_apply i, LinearMap.add_apply, hext_spec, hext_spec, hext_spec,
          LinearMap.add_apply, map_add] }

@[simp]
theorem baseChangeEndComplex_apply_geomToComplex {F₀ F_C : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C] (hFC : IsFunctionField ℂ F_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C)
    (T : Module.End (AlgebraicClosure ℚ)
      (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)))
    (ω : RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)) :
    baseChangeEndComplex hF₀ hex₀ hFC eF T (geomToComplexRegularDiff hF₀ hex₀ eF ω) =
      geomToComplexRegularDiff hF₀ hex₀ eF (T ω) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let b := geomRegularDiffFinBasis hF₀ hex₀
  let φ := geomToComplexRegularDiff hF₀ hex₀ eF
  rw [← b.sum_repr ω, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul φ, ← IsScalarTower.algebraMap_smul ℂ,
    map_smul (baseChangeEndComplex hF₀ hex₀ hFC eF T), map_smul T, map_smul φ,
    ← IsScalarTower.algebraMap_smul ℂ]
  congr 1
  unfold baseChangeEndComplex
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hbc := geomToComplexRegularDiff_linearIndependent_and_span hF₀ hex₀ hFC eF
  rw [← Module.Basis.mk_apply hbc.1 hbc.2.ge i, Module.Basis.constr_basis]

theorem baseChangeEndComplex_injective {F₀ F_C : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C] (hFC : IsFunctionField ℂ F_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C) :
    Function.Injective (baseChangeEndComplex hF₀ hex₀ hFC eF) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let b := geomRegularDiffFinBasis hF₀ hex₀
  have hbc := geomToComplexRegularDiff_linearIndependent_and_span hF₀ hex₀ hFC eF
  have hφ_inj : Function.Injective (geomToComplexRegularDiff hF₀ hex₀ eF) := by
    rw [injective_iff_map_eq_zero]; intro ω hω
    rw [← b.sum_repr ω, map_sum] at hω
    have hsum : ∑ i, (algClosureRatToComplex (b.repr ω i)) •
        geomToComplexRegularDiff hF₀ hex₀ eF (b i) = 0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hω
      rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ]; rfl
    have h0 := Fintype.linearIndependent_iff.mp hbc.1 _ hsum
    rw [← b.sum_repr ω]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [algClosureRatToComplex.injective ((h0 i).trans (map_zero _).symm), zero_smul]
  intro T₁ T₂ hT
  apply LinearMap.ext; intro ω
  apply hφ_inj
  rw [← baseChangeEndComplex_apply_geomToComplex hF₀ hex₀ hFC eF T₁ ω,
    ← baseChangeEndComplex_apply_geomToComplex hF₀ hex₀ hFC eF T₂ ω, hT]

/-- **Complex differential pullback of rational correspondences**: injective contravariant ring
homomorphism `CorrZero hF₀ hex₀ →+* (Module.End ℂ (RegularDiff ℂ F_C))ᵐᵒᵖ` obtained by extending
`CorrDifferentialFaithful.corrDiffPullback hF₀ hex₀` along $\overline{\mathbb{Q}} \hookrightarrow
\mathbb{C}$ and transporting across `eF : FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C`. -/
def complexCorrDiffPullback {F₀ F_C : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C] (hFC : IsFunctionField ℂ F_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C) :
    CorrZero hF₀ hex₀ →+* (Module.End ℂ (RegularDiff ℂ F_C))ᵐᵒᵖ :=
  let opMap : (Module.End (AlgebraicClosure ℚ)
        (RegularDiff (AlgebraicClosure ℚ) (GeomFunctionField ℚ F₀ hF₀ hex₀)))ᵐᵒᵖ →+*
      (Module.End ℂ (RegularDiff ℂ F_C))ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (baseChangeEndComplex hF₀ hex₀ hFC eF x.unop)
      map_one' := by simp [MulOpposite.op_one]
      map_mul' := fun x y ↦ by simp [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp [MulOpposite.op_zero]
      map_add' := fun x y ↦ by simp [MulOpposite.unop_add, map_add, MulOpposite.op_add] }
  opMap.comp (corrDiffPullback hF₀ hex₀)

/-- **Faithfulness of `complexCorrDiffPullback`**: injective on `CorrZero hF₀ hex₀`. -/
theorem complexCorrDiffPullback_injective {F₀ F_C : Type} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    [Field F_C] [Algebra ℂ F_C] (hFC : IsFunctionField ℂ F_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C) :
    Function.Injective (complexCorrDiffPullback hF₀ hex₀ hFC eF) := by
  intro x y hxy
  apply corrDiffPullback_injective hF₀ hex₀
  apply MulOpposite.unop_injective
  exact baseChangeEndComplex_injective hF₀ hex₀ hFC eF (congrArg MulOpposite.unop hxy)

/-- Coordinate formula for transporting regular differentials along a field isomorphism. -/
theorem regularDiffCoord_equivOfAlgEquiv {k F₁ F₂ : Type*} [Field k] [CharZero k]
    [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂] (hF₁ : IsFunctionField k F₁)
    (hF₂ : IsFunctionField k F₂) (hex₁ : IsIntegrallyClosedIn k F₁)
    (hex₂ : IsIntegrallyClosedIn k F₂) (e : F₁ ≃ₐ[k] F₂) {x : F₁} (hx : Transcendental k x)
    (ω : RegularDiff k F₁) :
    regularDiffCoord hF₂ hex₂ (transcendental_map_algHom e.toAlgHom hx)
        (regularDiffEquivOfAlgEquiv e ω) =
      e (regularDiffCoord hF₁ hex₁ hx ω) := by
  have _ : CharZero F₁ := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have _ : CharZero F₂ := charZero_of_injective_algebraMap (algebraMap k F₂).injective
  have hx₂ : Transcendental k (e.toAlgHom x) := transcendental_map_algHom e.toAlgHom hx
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : CharZero k⟮e.toAlgHom x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : FiniteDimensional k⟮x⟯ F₁ := hF₁.finiteDimensional_adjoin hx
  have _ : FiniteDimensional k⟮e.toAlgHom x⟯ F₂ := hF₂.finiteDimensional_adjoin hx₂
  have _ : Algebra.IsSeparable k⟮x⟯ F₁ := inferInstance
  have _ : Algebra.IsSeparable k⟮e.toAlgHom x⟯ F₂ := inferInstance
  refine regularDiffCoord_eq_of_eq_mul_dx hF₂ hex₂ hx₂ _ _ ?_
  rw [coe_regularDiffEquivOfAlgEquiv, coe_regularDiff_eq_mul_dx hF₁ hex₁ hx ω,
    repartitionDualEquivOfRingEquiv_repartitionDualMul (RingEquiv.refl k) e.toRingEquiv
      (algEquiv_commutes_ringEquiv e) hF₁ hF₂]
  congr 1
  have hdx : (weilDifferentialOfSeparating hF₂ hx₂).1 =
      repartitionDualEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
        (algEquiv_commutes_ringEquiv e) (weilDifferentialOfSeparating hF₁ hx).1 := by
    let A₁ := ratFuncAlgebraOfTranscendental hx
    have t₁ := isScalarTower_ratFuncAlgebraOfTranscendental hx
    have f₁ : @FiniteDimensional (RatFunc k) F₁ _ _ A₁.toModule :=
      let _ := A₁; isFunctionField_iff_functionField.mp hF₁
    have s₁ := isSeparable_ratFuncAlgebraOfTranscendental hx
    let _ := ratFuncAlgebraOfTranscendental hx₂
    have _ := isScalarTower_ratFuncAlgebraOfTranscendental hx₂
    have _ := isFunctionField_iff_functionField.mp hF₂
    have _ := isSeparable_ratFuncAlgebraOfTranscendental hx₂
    symm
    rw [weilDifferentialOfSeparating_def hF₂ hx₂]
    refine eq_weilDifferentialCotrace (IsFunctionField.ratFunc k) hF₂ _
      ((repartitionDualEquivOfRingEquiv_mem_weilDifferentialSpace_iff _ _ _ _).mpr
        (weilDifferentialOfSeparating hF₁ hx).2) fun β ↦ ?_
    rw [Algebra.trace_self_apply, repartitionDualEquivOfRingEquiv_apply_apply,
      RingEquiv.refl_apply, weilDifferentialOfSeparating_def hF₁ hx]
    refine weilDifferentialCotrace_apply_eq_repartitionTrace (i₁ := A₁)
      (IsFunctionField.ratFunc k) hF₁ e
      (map_algebraMap_ratFuncAlgebraOfTranscendental e.toAlgHom hx) _ β _ fun P ↦ ?_
    rw [coe_repartitionSpaceEquivOfRingEquiv_symm_apply, relativeRepartitionPullback_apply,
      ← Place.map_eq_equivOfRingEquiv e P]
    rfl
  rw [hdx]

/-- Naturality of `spanDiffPullback` under field isomorphisms intertwining the two embeddings. -/
theorem spanDiffPullback_conj_algEquiv {k F₁ E₁ F₂ E₂ : Type*} [Field k] [CharZero k]
    [Field F₁] [Field E₁] [Field F₂] [Field E₂] [Algebra k F₁] [Algebra k E₁] [Algebra k F₂]
    [Algebra k E₂] (hF₁ : IsFunctionField k F₁) (hE₁ : IsFunctionField k E₁)
    (hF₂ : IsFunctionField k F₂) (hE₂ : IsFunctionField k E₂)
    (hex₁ : IsIntegrallyClosedIn k F₁) (hexE₁ : IsIntegrallyClosedIn k E₁)
    (hex₂ : IsIntegrallyClosedIn k F₂) (hexE₂ : IsIntegrallyClosedIn k E₂)
    (eF : F₁ ≃ₐ[k] F₂) (eE : E₁ ≃ₐ[k] E₂)
    (ι₁ ι₂ : F₁ →ₐ[k] E₁) (ι₁' ι₂' : F₂ →ₐ[k] E₂)
    [FiniteDimensional ι₁.fieldRange E₁] [FiniteDimensional ι₂.fieldRange E₁]
    [FiniteDimensional ι₁'.fieldRange E₂] [FiniteDimensional ι₂'.fieldRange E₂]
    (h₁ : eE.toAlgHom.comp ι₁ = ι₁'.comp eF.toAlgHom)
    (h₂ : eE.toAlgHom.comp ι₂ = ι₂'.comp eF.toAlgHom) (ω : RegularDiff k F₁) :
    regularDiffEquivOfAlgEquiv eF (spanDiffPullback hF₁ hE₁ ι₁ ι₂ ω) =
      spanDiffPullback hF₂ hE₂ ι₁' ι₂' (regularDiffEquivOfAlgEquiv eF ω) := by
  have _ : CharZero F₁ := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have _ : CharZero E₁ := charZero_of_injective_algebraMap (algebraMap k E₁).injective
  have _ : CharZero F₂ := charZero_of_injective_algebraMap (algebraMap k F₂).injective
  have _ : CharZero E₂ := charZero_of_injective_algebraMap (algebraMap k E₂).injective
  let x := hF₁.exists_transcendental.choose
  let hx := hF₁.exists_transcendental.choose_spec
  have hx₂ : Transcendental k (eF.toAlgHom x) := transcendental_map_algHom eF.toAlgHom hx
  have hxι₁ : Transcendental k (ι₁ x) := transcendental_map_algHom ι₁ hx
  have hxι₁' : Transcendental k (ι₁' (eF.toAlgHom x)) := transcendental_map_algHom ι₁' hx₂
  have _ : CharZero k⟮ι₁ x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : CharZero k⟮ι₁' (eF.toAlgHom x)⟯ :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : FiniteDimensional k⟮ι₁ x⟯ E₁ := hE₁.finiteDimensional_adjoin hxι₁
  have _ : FiniteDimensional k⟮ι₁' (eF.toAlgHom x)⟯ E₂ := hE₂.finiteDimensional_adjoin hxι₁'
  have _ : Algebra.IsSeparable k⟮ι₁ x⟯ E₁ := inferInstance
  have _ : Algebra.IsSeparable k⟮ι₁' (eF.toAlgHom x)⟯ E₂ := inferInstance
  apply regularDiffCoord_injective hF₂ hex₂ hx₂
  apply ι₁'.injective
  have hL := spanDiffPullback_coord_eq hF₁ hE₁ hex₁ hexE₁ ι₁ ι₂ hx ω
  have hR := spanDiffPullback_coord_eq hF₂ hE₂ hex₂ hexE₂ ι₁' ι₂' hx₂
    (regularDiffEquivOfAlgEquiv eF ω)
  have h1_apply : ∀ y, ι₁' (eF y) = eE (ι₁ y) := fun y ↦ (AlgHom.congr_fun h₁ y).symm
  change ι₁' (regularDiffCoord hF₂ hex₂ hx₂ _) = ι₁' (regularDiffCoord hF₂ hex₂ hx₂ _)
  rw [regularDiffCoord_equivOfAlgEquiv hF₁ hF₂ hex₁ hex₂ eF hx, hR,
    regularDiffCoord_equivOfAlgEquiv hF₁ hF₂ hex₁ hex₂ eF hx, h1_apply, hL]
  have hder : eE (derivativeOfSeparating hxι₁ (ι₂ x)) =
      derivativeOfSeparating hxι₁' (ι₂' (eF.toAlgHom x)) := by
    let _ : Algebra E₁ E₂ := eE.toAlgHom.toRingHom.toAlgebra
    have _ : IsScalarTower k E₁ E₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (eE.commutes c).symm
    have hch :=
      ((derivativeOfSeparating hxι₁').compAlgebraMap E₁).apply_eq_derivativeOfSeparating_smul
        hxι₁ (ι₂ x)
    have h1x : eE (ι₁ x) = ι₁' (eF.toAlgHom x) := AlgHom.congr_fun h₁ x
    have h2x : eE (ι₂ x) = ι₂' (eF.toAlgHom x) := AlgHom.congr_fun h₂ x
    change derivativeOfSeparating hxι₁' (eE (ι₂ x)) =
      eE (derivativeOfSeparating hxι₁ (ι₂ x)) * derivativeOfSeparating hxι₁' (eE (ι₁ x)) at hch
    rw [h1x, h2x, derivativeOfSeparating_self, mul_one] at hch
    exact hch.symm
  have harg : eE (ι₂ (regularDiffCoord hF₁ hex₁ hx ω) * derivativeOfSeparating hxι₁ (ι₂ x)) =
      ι₂' (eF (regularDiffCoord hF₁ hex₁ hx ω)) *
        derivativeOfSeparating hxι₁' (ι₂' (eF.toAlgHom x)) := by
    rw [map_mul, hder, ← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply, h₂]; rfl
  rw [← harg]
  let eSub : ι₁.fieldRange ≃ₐ[k] ι₁'.fieldRange :=
    { toFun := fun z ↦ ⟨eE z.1, by
        obtain ⟨y, hy⟩ := z.2
        exact ⟨eF y, by rw [← hy]; exact (AlgHom.congr_fun h₁ y).symm⟩⟩
      invFun := fun z ↦ ⟨eE.symm z.1, by
        obtain ⟨y, hy⟩ := z.2
        refine ⟨eF.symm y, eE.injective ?_⟩
        rw [AlgEquiv.apply_symm_apply, ← hy]
        simpa using AlgHom.congr_fun h₁ (eF.symm y)⟩
      left_inv := fun z ↦ Subtype.ext (eE.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (eE.apply_symm_apply z.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eE _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eE _ _)
      commutes' := fun c ↦ Subtype.ext (eE.commutes c) }
  let b := Module.finBasis ι₁.fieldRange E₁
  obtain ⟨b', hb'_apply⟩ :
      ∃ b' : Module.Basis (Fin (Module.finrank ι₁.fieldRange E₁)) ι₁'.fieldRange E₂,
        ∀ i, b' i = eE (b i) :=
    ⟨Module.Basis.mk
      (by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have hg' : ∑ j, eSub.symm (g j) • b j = 0 := by
          apply eE.injective
          rw [map_zero, map_sum]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
          change eE ((eSub.symm (g j) : E₁) * b j) = (g j : E₂) * eE (b j)
          rw [map_mul]
          exact congrArg (· * eE (b j)) (congrArg Subtype.val (eSub.apply_symm_apply (g j)))
        have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i
        exact eSub.symm.injective (h0.trans (map_zero eSub.symm).symm))
      (by
        intro z _
        have hz := congrArg eE (b.sum_repr (eE.symm z))
        rw [AlgEquiv.apply_symm_apply, map_sum] at hz
        rw [← hz]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have hterm : eE (b.repr (eE.symm z) i • b i) =
            eSub (b.repr (eE.symm z) i) • eE (b i) := map_mul eE _ _
        rw [hterm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)),
      Module.Basis.mk_apply _ _⟩
  have htr : ∀ a : E₁,
      eE ((Algebra.trace ι₁.fieldRange E₁ a : ι₁.fieldRange) : E₁) =
        ((Algebra.trace ι₁'.fieldRange E₂ (eE a) : ι₁'.fieldRange) : E₂) := fun a ↦ by
    rw [Algebra.trace_apply, Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ι₁.fieldRange b,
      LinearMap.trace_eq_matrix_trace ι₁'.fieldRange b']
    simp only [Matrix.trace, Matrix.diag]
    change eE (ι₁.fieldRange.val (∑ i, _)) = ι₁'.fieldRange.val (∑ i, _)
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : Algebra.lmul ι₁.fieldRange E₁ a (b i) =
        ∑ j, LinearMap.toMatrix b b (Algebra.lmul ι₁.fieldRange E₁ a) j i • b j := by
      rw [← b.sum_repr (Algebra.lmul ι₁.fieldRange E₁ a (b i))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.toMatrix_apply]
    let c : Fin (Module.finrank ι₁.fieldRange E₁) → ι₁'.fieldRange := fun j ↦
      eSub (LinearMap.toMatrix b b (Algebra.lmul ι₁.fieldRange E₁ a) j i)
    have hcol' : Algebra.lmul ι₁'.fieldRange E₂ (eE a) (b' i) = ∑ j, c j • b' j := by
      change eE a * b' i = _
      rw [hb'_apply i, ← map_mul]
      change eE (Algebra.lmul ι₁.fieldRange E₁ a (b i)) = _
      rw [hcol, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb'_apply j]
      exact map_mul eE _ _
    have hentry : LinearMap.toMatrix b' b' (Algebra.lmul ι₁'.fieldRange E₂ (eE a)) i i = c i := by
      rw [LinearMap.toMatrix_apply, hcol']
      have heq_f : ∑ j, c j • b' j = b'.equivFun.symm c := (b'.equivFun_symm_apply c).symm
      rw [heq_f, ← b'.equivFun_apply, LinearEquiv.apply_symm_apply]
    change eE (LinearMap.toMatrix b b (Algebra.lmul ι₁.fieldRange E₁ a) i i : E₁) =
      (LinearMap.toMatrix b' b' (Algebra.lmul ι₁'.fieldRange E₂ (eE a)) i i : E₂)
    rw [hentry]; rfl
  exact htr _

private theorem spanDiffPullback_baseChange_comm {k F E : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E)))
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (ω : RegularDiff k F) :
    let _ := (finiteDimensional_and_finrank_le_fracBaseChange K ι₁).1
    let _ := (finiteDimensional_and_finrank_le_fracBaseChange K ι₂).1
    regularDiffBaseChange hF K hFK (spanDiffPullback hF hE ι₁ ι₂ ω) =
      spanDiffPullback hFK hEK (fracBaseChange K ι₁) (fracBaseChange K ι₂)
        (regularDiffBaseChange hF K hFK ω) := by
  let _ := (finiteDimensional_and_finrank_le_fracBaseChange K ι₁).1
  let _ := (finiteDimensional_and_finrank_le_fracBaseChange K ι₂).1
  let x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  have hxK := transcendental_tensorRightMap hF K hFK hx
  have hx₁ := transcendental_map_algHom ι₁ hx
  have hx₁K := transcendental_map_algHom (fracBaseChange K ι₁) hxK
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have _ : CharZero (FractionRing (K ⊗[k] F)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have _ : CharZero (FractionRing (K ⊗[k] E)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have _ : CharZero k⟮ι₁ x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : CharZero K⟮fracBaseChange K ι₁ (tensorRightMap k K F x)⟯ :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have _ : FiniteDimensional k⟮ι₁ x⟯ E := hE.finiteDimensional_adjoin hx₁
  have _ : FiniteDimensional K⟮fracBaseChange K ι₁ (tensorRightMap k K F x)⟯
      (FractionRing (K ⊗[k] E)) := hEK.finiteDimensional_adjoin hx₁K
  have _ : Algebra.IsSeparable k⟮ι₁ x⟯ E := inferInstance
  have _ : Algebra.IsSeparable K⟮fracBaseChange K ι₁ (tensorRightMap k K F x)⟯
      (FractionRing (K ⊗[k] E)) := inferInstance
  apply regularDiffCoord_injective hFK isIntegrallyClosedIn_of_isAlgClosed hxK
  apply (fracBaseChange K ι₁).injective
  change fracBaseChange K ι₁ (regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK _) =
    fracBaseChange K ι₁ (regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK _)
  rw [regularDiffCoord_baseChange hF K hFK hx,
    spanDiffPullback_coord_eq hFK hEK isIntegrallyClosedIn_of_isAlgClosed
      isIntegrallyClosedIn_of_isAlgClosed _ _ hxK,
    regularDiffCoord_baseChange hF K hFK hx, fracBaseChange_tensorRightMap,
    spanDiffPullback_coord_eq hF hE isIntegrallyClosedIn_of_isAlgClosed
      isIntegrallyClosedIn_of_isAlgClosed _ _ hx,
    ← trace_fracBaseChange_tensorRightMap K ι₁]
  congr 1
  rw [map_mul, fracBaseChange_tensorRightMap]
  congr 1
  have hder := (((derivativeOfSeparating hx₁K).restrictScalars k).compAlgebraMap
    E).apply_eq_derivativeOfSeparating_smul hx₁ (ι₂ x)
  have halg_eq (z : E) :
      algebraMap E (FractionRing (K ⊗[k] E)) z = tensorRightMap k K E z := by
    rw [tensorRightMap_apply, IsScalarTower.algebraMap_apply E (K ⊗[k] E)]; rfl
  simp only [Derivation.compAlgebraMap_apply, Derivation.restrictScalars_apply,
    Algebra.smul_def] at hder
  rw [halg_eq, halg_eq, halg_eq, ← fracBaseChange_tensorRightMap K ι₁,
    ← fracBaseChange_tensorRightMap K ι₂, derivativeOfSeparating_self, mul_one] at hder
  exact congrArg (_ * ·) hder.symm

/-- **Complex evaluation of `baseChangeSpanCorr`**: under `complexCorrDiffPullback`, any
$\mathbb{Q}$-defined span `(E₀, ι₁, ι₂)` whose complex base change intertwines with `(E_C, ι₁C,
ι₂C)` acts on `RegularDiff ℂ F_C` as `MulOpposite.op (spanDiffPullback hFC hEC ι₁C ι₂C)`. -/
theorem complexCorrDiffPullback_baseChangeSpanCorr {F₀ E₀ F_C E_C : Type} [Field F₀] [Field E₀]
    [Algebra ℚ F₀] [Algebra ℚ E₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
    [Field F_C] [Field E_C] [Algebra ℂ F_C] [Algebra ℂ E_C]
    (hFC : IsFunctionField ℂ F_C) (hEC : IsFunctionField ℂ E_C)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F_C)
    (eE : let _ := isDomain_complex_tensorProduct hE₀ hexE₀; FractionRing (ℂ ⊗[ℚ] E₀) ≃ₐ[ℂ] E_C)
    (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) (ι₁C ι₂C : F_C →ₐ[ℂ] E_C)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    [FiniteDimensional ι₁C.fieldRange E_C] [FiniteDimensional ι₂C.fieldRange E_C]
    (hcomm₁ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      let _ := isDomain_complex_tensorProduct hE₀ hexE₀
      ∀ z, eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁ z) = ι₁C (eF z))
    (hcomm₂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      let _ := isDomain_complex_tensorProduct hE₀ hexE₀
      ∀ z, eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂ z) = ι₂C (eF z)) :
    complexCorrDiffPullback hF₀ hex₀ hFC eF (baseChangeSpanCorr hF₀ hex₀ hE₀ hexE₀ ι₁ ι₂) =
      MulOpposite.op (spanDiffPullback hFC hEC ι₁C ι₂C) := by
  let _ : Algebra (AlgebraicClosure ℚ) ℂ := algClosureRatToComplex.toRingHom.toAlgebra
  let _ := isDomain_complex_tensor_geomFunctionField hF₀ hex₀
  let _ := isDomain_complex_tensor_geomFunctionField hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let hFbar := isFunctionField_geomFunctionField hF₀ hex₀
  let hEbar := isFunctionField_geomFunctionField hE₀ hexE₀
  let hFbarC := isFunctionField_fractionRing_tensorProduct hFbar ℂ
  let hEbarC := isFunctionField_fractionRing_tensorProduct hEbar ℂ
  let ι₁bar := geomBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁
  let ι₂bar := geomBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₁
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₂
  let _ := (finiteDimensional_and_finrank_le_fracBaseChange ℂ ι₁bar).1
  let _ := (finiteDimensional_and_finrank_le_fracBaseChange ℂ ι₂bar).1
  let eBarF : FractionRing (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ F₀ hF₀ hex₀) ≃ₐ[ℂ] F_C :=
    (complexTensorGeomEquivComplexTensor hF₀ hex₀).trans eF
  let eBarE : FractionRing (ℂ ⊗[AlgebraicClosure ℚ] GeomFunctionField ℚ E₀ hE₀ hexE₀) ≃ₐ[ℂ] E_C :=
    (complexTensorGeomEquivComplexTensor hE₀ hexE₀).trans eE
  have heBar₁ : eBarE.toAlgHom.comp (fracBaseChange ℂ ι₁bar) = ι₁C.comp eBarF.toAlgHom := by
    refine AlgHom.ext fun z ↦ ?_
    change eE (complexTensorGeomEquivComplexTensor hE₀ hexE₀ (fracBaseChange ℂ ι₁bar z)) =
      ι₁C (eF (complexTensorGeomEquivComplexTensor hF₀ hex₀ z))
    have h1 := AlgHom.congr_fun
      (complexTensorGeomEquivComplexTensor_fracBaseChange hF₀ hex₀ hE₀ hexE₀ ι₁) z
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
    rw [h1, hcomm₁]
  have heBar₂ : eBarE.toAlgHom.comp (fracBaseChange ℂ ι₂bar) = ι₂C.comp eBarF.toAlgHom := by
    refine AlgHom.ext fun z ↦ ?_
    change eE (complexTensorGeomEquivComplexTensor hE₀ hexE₀ (fracBaseChange ℂ ι₂bar z)) =
      ι₂C (eF (complexTensorGeomEquivComplexTensor hF₀ hex₀ z))
    have h2 := AlgHom.congr_fun
      (complexTensorGeomEquivComplexTensor_fracBaseChange hF₀ hex₀ hE₀ hexE₀ ι₂) z
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h2
    rw [h2, hcomm₂]
  apply MulOpposite.unop_injective
  have h1 : (complexCorrDiffPullback hF₀ hex₀ hFC eF
      (baseChangeSpanCorr hF₀ hex₀ hE₀ hexE₀ ι₁ ι₂)).unop =
      baseChangeEndComplex hF₀ hex₀ hFC eF (spanDiffPullback hFbar hEbar ι₁bar ι₂bar) := by
    change baseChangeEndComplex hF₀ hex₀ hFC eF
      (corrDiffPullback hF₀ hex₀ (mkSpanCorr hF₀ hex₀ hEbar ι₁bar ι₂bar)).unop = _
    rw [corrDiffPullback_mkSpanCorr]; rfl
  rw [h1, MulOpposite.unop_op]
  let b := geomRegularDiffFinBasis hF₀ hex₀
  have hbc := geomToComplexRegularDiff_linearIndependent_and_span hF₀ hex₀ hFC eF
  obtain ⟨bC, hbC⟩ : ∃ bC : Module.Basis _ ℂ (RegularDiff ℂ F_C),
      ∀ i, bC i = geomToComplexRegularDiff hF₀ hex₀ eF (b i) :=
    ⟨Module.Basis.mk hbc.1 hbc.2.ge, Module.Basis.mk_apply hbc.1 hbc.2.ge⟩
  apply bC.ext; intro i
  rw [hbC i, baseChangeEndComplex_apply_geomToComplex hF₀ hex₀ hFC eF]
  change regularDiffEquivOfAlgEquiv eBarF
      (regularDiffBaseChange hFbar ℂ hFbarC (spanDiffPullback hFbar hEbar ι₁bar ι₂bar (b i))) =
    spanDiffPullback hFC hEC ι₁C ι₂C
      (regularDiffEquivOfAlgEquiv eBarF (regularDiffBaseChange hFbar ℂ hFbarC (b i)))
  rw [spanDiffPullback_baseChange_comm hFbar hEbar ℂ hFbarC hEbarC ι₁bar ι₂bar (b i)]
  exact spanDiffPullback_conj_algEquiv hFbarC hEbarC hFC hEC
    isIntegrallyClosedIn_of_isAlgClosed isIntegrallyClosedIn_of_isAlgClosed
    isIntegrallyClosedIn_of_isAlgClosed isIntegrallyClosedIn_of_isAlgClosed
    eBarF eBarE (fracBaseChange ℂ ι₁bar) (fracBaseChange ℂ ι₂bar) ι₁C ι₂C heBar₁ heBar₂ _

end ComplexBaseChangeDiff

/-! ### 2. Analytic Diamond and Hecke Span Action on `CuspForm (Γ₁(M)) 2` -/

section AnalyticSpanPullbacks

/-- `ModularCurveHecke.analyticDiamondAut hM u` coincides with
`ModularDifferential.diamondAlgEquivX1 M u`. -/
theorem analyticDiamondAut_eq_diamondAlgEquivX1 {M : ℕ} (hM : 5 ≤ M) (u : (ZMod M)ˣ) :
    analyticDiamondAut hM u = diamondAlgEquivX1 M u := by
  have _ : NeZero M := ⟨by omega⟩
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := M) u
  refine AlgEquiv.ext fun f ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
  rw [analyticDiamondAut_apply_ofQuotient hM g.2 hg]
  change f (.ofQuotient (Quotient.mk'' ((g : SL(2, ℤ)) • z))) =
    diamondAlgEquivX1 M u f (.ofQuotient (Quotient.mk _ z))
  rw [diamondAlgEquivX1_apply_ofQuotient M u g hg]

private theorem trace_eq_self_of_fieldRange_eq_top {k F : Type*} [Field k] [Field F] [Algebra k F]
    (φ : F →ₐ[k] F) [FiniteDimensional φ.fieldRange F] (htop : φ.fieldRange = ⊤) (y : F) :
    ((Algebra.trace φ.fieldRange F y : φ.fieldRange) : F) = y := by
  have hmem : y ∈ φ.fieldRange := by rw [htop]; trivial
  let e : φ.fieldRange ≃ₗ[φ.fieldRange] F :=
    { toFun := fun z ↦ z.1
      invFun := fun z ↦ ⟨z, by rw [htop]; trivial⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin1 : Module.finrank φ.fieldRange F = 1 :=
    e.finrank_eq.symm.trans (Module.finrank_self φ.fieldRange)
  have hsm : y = (⟨y, hmem⟩ : φ.fieldRange) • (1 : F) := by rw [Algebra.smul_def, mul_one]; rfl
  conv_lhs => rw [hsm]
  rw [map_smul, Algebra.trace_apply, map_one, LinearMap.trace_one, hfin1, Nat.cast_one,
    smul_eq_mul, mul_one]

private theorem analyticDiamondAut_symm {M : ℕ} (hM : 5 ≤ M) (u : (ZMod M)ˣ) :
    (analyticDiamondAut hM u⁻¹).symm = analyticDiamondAut hM u := by
  refine AlgEquiv.ext fun f ↦ (analyticDiamondAut hM u⁻¹).injective ?_
  rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.trans_apply, ← analyticDiamondAut_mul hM u⁻¹ u,
    inv_mul_cancel, analyticDiamondAut_one]; rfl

/-- **Diamond pullback formula**: `spanDiffPullback` along `(analyticDiamondAut hM u⁻¹, id)` acts
on `cuspFormToRegularDiffEquiv hM F` as `diamondOpCusp 2 u`. -/
theorem spanDiffPullback_diamond_cuspForm {M : ℕ} (hM : 5 ≤ M) (u : (ZMod M)ˣ)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let _ := finiteDimensional_algEquiv_fieldRange (analyticDiamondAut hM u⁻¹)
    let _ := finiteDimensional_id_fieldRange ℂ (RiemannSurface.MeromorphicFunction (X1 M))
    spanDiffPullback (isFunctionField_X1 hM) (isFunctionField_X1 hM)
        (analyticDiamondAut hM u⁻¹).toAlgHom (AlgHom.id ℂ _) (cuspFormToRegularDiffEquiv hM F) =
      cuspFormToRegularDiffEquiv hM (diamondOpCusp 2 u F) := by
  intro _ _
  have _ : NeZero M := ⟨by omega⟩
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1 M)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have hx1 := transcendental_map_algHom (analyticDiamondAut hM u⁻¹).toAlgHom
    (transcendental_jFuncX1 M)
  have _ : CharZero ℂ⟮(analyticDiamondAut hM u⁻¹).toAlgHom (jFuncX1 M)⟯ :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : FiniteDimensional ℂ⟮(analyticDiamondAut hM u⁻¹).toAlgHom (jFuncX1 M)⟯
      (RiemannSurface.MeromorphicFunction (X1 M)) :=
    (isFunctionField_X1 hM).finiteDimensional_adjoin hx1
  have _ : Algebra.IsSeparable ℂ⟮(analyticDiamondAut hM u⁻¹).toAlgHom (jFuncX1 M)⟯
      (RiemannSurface.MeromorphicFunction (X1 M)) := inferInstance
  have hcoord := spanDiffPullback_coord_eq (isFunctionField_X1 hM) (isFunctionField_X1 hM)
    (isIntegrallyClosedIn_X1 M) (isIntegrallyClosedIn_X1 M)
    (analyticDiamondAut hM u⁻¹).toAlgHom (AlgHom.id ℂ _) (transcendental_jFuncX1 M)
    (cuspFormToRegularDiffEquiv hM F)
  have hder1 : derivativeOfSeparating hx1 (jFuncX1 M) = 1 := by
    have hj' : (analyticDiamondAut hM u⁻¹).toAlgHom (jFuncX1 M) = jFuncX1 M :=
      analyticDiamondAut_jFuncX1 hM u⁻¹
    have haux : ∀ (y : RiemannSurface.MeromorphicFunction (X1 M)) (hy : Transcendental ℂ y)
        [Algebra.IsSeparable ℂ⟮y⟯ (RiemannSurface.MeromorphicFunction (X1 M))],
        y = jFuncX1 M → derivativeOfSeparating hy (jFuncX1 M) = 1 := by
      rintro _ _ _ rfl; exact derivativeOfSeparating_self _
    exact haux _ hx1 hj'
  have hrange_top : (analyticDiamondAut hM u⁻¹).toAlgHom.fieldRange = ⊤ := by
    rw [eq_top_iff]; intro y _
    exact ⟨(analyticDiamondAut hM u⁻¹).symm y, (analyticDiamondAut hM u⁻¹).apply_symm_apply y⟩
  have htr_id := trace_eq_self_of_fieldRange_eq_top (analyticDiamondAut hM u⁻¹).toAlgHom hrange_top
  have hcoord1 : (analyticDiamondAut hM u⁻¹)
      (regularDiffCoord (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
        (transcendental_jFuncX1 M)
        (spanDiffPullback (isFunctionField_X1 hM) (isFunctionField_X1 hM)
          (analyticDiamondAut hM u⁻¹).toAlgHom (AlgHom.id ℂ _)
          (cuspFormToRegularDiffEquiv hM F))) = cuspFormQuotientJ M F := by
    refine hcoord.trans ?_
    have hrhs : AlgHom.id ℂ _ (regularDiffCoord (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
          (transcendental_jFuncX1 M) (cuspFormToRegularDiffEquiv hM F)) *
        derivativeOfSeparating hx1 (AlgHom.id ℂ _ (jFuncX1 M)) = cuspFormQuotientJ M F := by
      change regularDiffCoord (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
          (transcendental_jFuncX1 M) (cuspFormToRegularDiffEquiv hM F) *
        derivativeOfSeparating hx1 (jFuncX1 M) = cuspFormQuotientJ M F
      rw [hder1, mul_one, regularDiffCoord_cuspFormToRegularDiffEquiv]
    rw [hrhs]
    exact htr_id (cuspFormQuotientJ M F)
  apply regularDiffCoord_injective (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
    (transcendental_jFuncX1 M)
  rw [regularDiffCoord_cuspFormToRegularDiffEquiv]
  have hval := congrArg (analyticDiamondAut hM u⁻¹).symm hcoord1
  rw [AlgEquiv.symm_apply_apply, analyticDiamondAut_symm hM u,
    analyticDiamondAut_eq_diamondAlgEquivX1 hM u] at hval
  exact hval.trans (diamondAlgEquivX1_cuspFormQuotientJ M u F)

private lemma gamma1Upper0_eq_gamma1InterUpper (M q : ℕ) :
    Gamma1Upper0 M q = gamma1InterUpper M q := by
  ext γ
  rw [mem_gamma1InterUpper_iff]
  rfl

/-- Canonical isomorphism `ℳ(X1Upper0 M q) ≃ₐ[ℂ] ℳ(X1Cor M q)` identifying the two models of
$X_1(M) \cap \Gamma^0(q)$. -/
def x1Upper0EquivX1Cor (M q : ℕ) :
    RiemannSurface.MeromorphicFunction (X1Upper0 M q) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Cor M q) :=
  let hle₁ : (gamma1InterUpper M q).map sl2zToPSL2R ≤ (Gamma1Upper0 M q).map sl2zToPSL2R :=
    Subgroup.map_mono (gamma1Upper0_eq_gamma1InterUpper M q).symm.le
  let hle₂ : (Gamma1Upper0 M q).map sl2zToPSL2R ≤ (gamma1InterUpper M q).map sl2zToPSL2R :=
    Subgroup.map_mono (gamma1Upper0_eq_gamma1InterUpper M q).le
  AlgEquiv.ofAlgHom (Subgroup.compactifiedQuotientComap hle₁)
    (Subgroup.compactifiedQuotientComap hle₂)
    (AlgHom.ext fun f ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ by
      simp [Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk])
    (AlgHom.ext fun f ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ by
      simp [Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk])

@[simp]
theorem x1Upper0EquivX1Cor_heckeComap₁ (M q : ℕ) [NeZero M] [NeZero q] :
    (x1Upper0EquivX1Cor M q).toAlgHom.comp (heckeComap₁ M q) = corComapLeft M q := by
  refine AlgHom.ext fun f ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
  change (x1Upper0EquivX1Cor M q) (heckeComap₁ M q f) (.ofQuotient (Quotient.mk'' z)) =
    corComapLeft M q f (.ofQuotient (Quotient.mk'' z))
  rw [x1Upper0EquivX1Cor, AlgEquiv.ofAlgHom_apply, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk,
    ← Quotient.mk''_eq_mk, heckeComap₁_apply_ofQuotient_mk, Quotient.mk''_eq_mk,
    corComapLeft_apply_ofQuotient]

@[simp]
theorem x1Upper0EquivX1Cor_heckeComap₂ {M q : ℕ} [NeZero M] [NeZero q] (hcop : Nat.Coprime q M) :
    (x1Upper0EquivX1Cor M q).toAlgHom.comp (heckeComap₂ hcop) = corComapRight M q := by
  refine AlgHom.ext fun f ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
  change (x1Upper0EquivX1Cor M q) (heckeComap₂ hcop f) (.ofQuotient (Quotient.mk'' z)) =
    corComapRight M q f (.ofQuotient (Quotient.mk'' z))
  rw [x1Upper0EquivX1Cor, AlgEquiv.ofAlgHom_apply, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk,
    ← Quotient.mk''_eq_mk, heckeComap₂_apply_ofQuotient_mk, Quotient.mk''_eq_mk,
    corComapRight_apply_ofQuotient]
  have hsc : heckeDivEll q z = corScaleGL q • z :=
    UpperHalfPlane.ext (by rw [corScaleGL_smul]; rfl)
  rw [hsc]

private theorem algHom_trace_eq_fieldRange {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (ι : F →ₐ[k] E)
    (hfd : let _ : Algebra F E := ι.toRingHom.toAlgebra; FiniteDimensional F E) (a : E) :
    let _ : Algebra F E := ι.toRingHom.toAlgebra
    ι (Algebra.trace F E a) = ((Algebra.trace ι.fieldRange E a : ι.fieldRange) : E) := by
  intro _
  have _ : FiniteDimensional F E := hfd
  let eL : F ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let b := Module.finBasis F E
  obtain ⟨b', hb'_apply⟩ : ∃ b' : Module.Basis _ ι.fieldRange E, ∀ i, b' i = b i :=
    ⟨Module.Basis.mk
      (by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have hg' : ∑ j, eL.symm (g j) • b j = 0 := by
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
          change ι (eL.symm (g j)) * b j = (g j : E) * b j
          congr 1; exact congrArg Subtype.val (eL.apply_symm_apply (g j))
        have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i
        exact eL.symm.injective (h0.trans (map_zero eL.symm).symm))
      (by
        intro z _
        rw [← b.sum_repr z]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have h1 : b.repr z i • b i = (eL (b.repr z i)) • b i := rfl
        rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)),
      Module.Basis.mk_apply _ _⟩
  rw [Algebra.trace_apply, Algebra.trace_apply, LinearMap.trace_eq_matrix_trace F b,
    LinearMap.trace_eq_matrix_trace ι.fieldRange b']
  simp only [Matrix.trace, Matrix.diag]
  change ι (∑ i, _) = ι.fieldRange.val (∑ i, _)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : Algebra.lmul F E a (b i) =
      ∑ j, LinearMap.toMatrix b b (Algebra.lmul F E a) j i • b j := by
    rw [← b.sum_repr (Algebra.lmul F E a (b i))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.toMatrix_apply]
  let c : Fin (Module.finrank F E) → ι.fieldRange :=
    fun j ↦ eL (LinearMap.toMatrix b b (Algebra.lmul F E a) j i)
  have hcol' : Algebra.lmul ι.fieldRange E a (b' i) = ∑ j, c j • b' j := by
    change a * b' i = _
    rw [hb'_apply i]
    change Algebra.lmul F E a (b i) = _
    rw [hcol]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hb'_apply j]; rfl
  have heq_f : ∑ j, c j • b' j = b'.equivFun.symm c := (b'.equivFun_symm_apply c).symm
  have heval : b'.repr (b'.equivFun.symm c) i = c i := by
    have h := congrArg (fun f : Fin _ → ι.fieldRange ↦ f i) (b'.equivFun.apply_symm_apply c)
    rwa [Module.Basis.equivFun_apply] at h
  have hentry : LinearMap.toMatrix b' b' (Algebra.lmul ι.fieldRange E a) i i = c i := by
    rw [LinearMap.toMatrix_apply, hcol', heq_f, heval]
  change ι _ = (LinearMap.toMatrix b' b' (Algebra.lmul ι.fieldRange E a) i i : E)
  rw [hentry]; rfl

private theorem spanDiffPullback_corComap_cuspForm {M q : ℕ} (hM : 5 ≤ M) [NeZero M] (hq : q.Prime)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let _ := finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hM)
      (isFunctionField_X1Cor hM q) (corComapLeft M q)
    let _ := finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hM)
      (isFunctionField_X1Cor hM q) (corComapRight M q)
    spanDiffPullback (isFunctionField_X1 hM) (isFunctionField_X1Cor hM q)
        (corComapLeft M q) (corComapRight M q) (cuspFormToRegularDiffEquiv hM F) =
      cuspFormToRegularDiffEquiv hM (@HeckeRing.GL2.heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩ F) := by
  intro _ _ _
  have hE2 := isFunctionField_X1Cor hM q
  have _ := isSeparable_adjoin_corComapLeft_jFuncX1 hM q
  have hsp_coord := spanDiffPullback_coord_eq (isFunctionField_X1 hM) hE2
    (isIntegrallyClosedIn_X1 M) isIntegrallyClosedIn_of_isAlgClosed
    (corComapLeft M q) (corComapRight M q) (transcendental_jFuncX1 M)
    (cuspFormToRegularDiffEquiv hM F)
  rw [regularDiffCoord_cuspFormToRegularDiffEquiv] at hsp_coord
  have htr_val :
      let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
          (RiemannSurface.MeromorphicFunction (X1Cor M q)) := (corComapLeft M q).toRingHom.toAlgebra
      Algebra.trace (RiemannSurface.MeromorphicFunction (X1 M))
          (RiemannSurface.MeromorphicFunction (X1Cor M q))
          (corComapRight M q (cuspFormQuotientJ M F) *
            derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M q)
              (corComapRight M q (jFuncX1 M))) =
        cuspFormQuotientJ M (@HeckeRing.GL2.heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩ F) := by
    intro _
    rw [corComapRight_cuspFormQuotientJ_mul_deriv_eq_translateQuotientJ hM q F]
    exact algebraTrace_translateQuotientJ hM q F
  apply regularDiffCoord_injective (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
    (transcendental_jFuncX1 M)
  rw [regularDiffCoord_cuspFormToRegularDiffEquiv]
  apply (corComapLeft M q).injective
  exact hsp_coord.trans
    ((algHom_trace_eq_fieldRange (corComapLeft M q) (finiteDimensional_corComapLeft hM q)
      _).symm.trans (congrArg (corComapLeft M q) htr_val))

/-- **Hecke span pullback formula**: for $M \ge 5$ and prime $q \nmid M$, `spanDiffPullback` along
`(heckeComap₁ M q, heckeComap₂ hcop)` acts on `cuspFormToRegularDiffEquiv hM F` as
`heckeTCuspNat 2 q`. -/
theorem spanDiffPullback_hecke_cuspForm {M q : ℕ} (hM : 5 ≤ M) [NeZero M] (hq : q.Prime)
    (hcop : Nat.Coprime q M)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let _ := finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hM)
      (isFunctionField_X1Upper0 hM hcop) (heckeComap₁ M q)
    let _ := finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hM)
      (isFunctionField_X1Upper0 hM hcop) (heckeComap₂ hcop)
    spanDiffPullback (isFunctionField_X1 hM) (isFunctionField_X1Upper0 hM hcop)
        (heckeComap₁ M q) (heckeComap₂ hcop) (cuspFormToRegularDiffEquiv hM F) =
      cuspFormToRegularDiffEquiv hM (@HeckeRing.GL2.heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩ F) := by
  intro _ _ _
  have hE1 := isFunctionField_X1Upper0 hM hcop
  have hE2 := isFunctionField_X1Cor hM q
  let _ := finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hM) hE2
    (corComapLeft M q)
  let _ := finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hM) hE2
    (corComapRight M q)
  have hconj := spanDiffPullback_conj_algEquiv (isFunctionField_X1 hM) hE1
    (isFunctionField_X1 hM) hE2 (isIntegrallyClosedIn_X1 M)
    isIntegrallyClosedIn_of_isAlgClosed (isIntegrallyClosedIn_X1 M)
    isIntegrallyClosedIn_of_isAlgClosed AlgEquiv.refl (x1Upper0EquivX1Cor M q)
    (heckeComap₁ M q) (heckeComap₂ hcop) (corComapLeft M q) (corComapRight M q)
    (x1Upper0EquivX1Cor_heckeComap₁ M q) (x1Upper0EquivX1Cor_heckeComap₂ hcop)
    (cuspFormToRegularDiffEquiv hM F)
  have hrefl : ∀ ω : RegularDiff ℂ (RiemannSurface.MeromorphicFunction (X1 M)),
      regularDiffEquivOfAlgEquiv (AlgEquiv.refl : RiemannSurface.MeromorphicFunction (X1 M) ≃ₐ[ℂ] _)
        ω = ω := fun ω ↦
    regularDiffCoord_injective (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
      (transcendental_jFuncX1 M)
      (regularDiffCoord_equivOfAlgEquiv (isFunctionField_X1 hM) (isFunctionField_X1 hM)
        (isIntegrallyClosedIn_X1 M) (isIntegrallyClosedIn_X1 M) AlgEquiv.refl
        (transcendental_jFuncX1 M) ω)
  rw [hrefl, hrefl] at hconj
  exact hconj.trans (spanDiffPullback_corComap_cuspForm hM hq F)

end AnalyticSpanPullbacks

end PaperLib.GaloisRepresentation.ModularNewform.HeckeDiffFaithful
