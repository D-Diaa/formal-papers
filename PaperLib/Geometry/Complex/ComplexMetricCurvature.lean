/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ComplexMetricConnection

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature and Sectional Curvature of Complex Metrics

Complex tensoriality, curvature operators and `(1, 3)`/`(0, 4)` curvature tensors of complex
connections, Bianchi and pair-interchange symmetries of complex Levi-Civita connections, complex
sectional curvature and constant sectional curvature, exterior covariant derivative `d^∇` on
complex `(1, 1)`-tensors, real-metric compatibility, and flat non-real witnesses.

## Main declarations

- `Manifold.eq_of_contMDiffComplex_tensorial`: tensoriality criterion for operations on smooth
  complex vector fields.
- `Manifold.ComplexConnection.curvatureOperator`, `Manifold.ComplexConnection.curvatureTensor`,
  `Manifold.ComplexConnection.curvatureTensor_antisymm`,
  `Manifold.ComplexConnection.curvatureTensor_cyclic_eq_zero`: `(1, 3)` curvature operator and
  pointwise `ℂ`-trilinear curvature tensor, antisymmetry, and first Bianchi identity.
- `Manifold.ComplexMetric.curvature₀₄`, `Manifold.ComplexMetric.curvature₀₄_antisymm_first`,
  `Manifold.ComplexMetric.curvature₀₄_antisymm_last`, `Manifold.ComplexMetric.curvature₀₄_bianchi`,
  `Manifold.ComplexMetric.curvature₀₄_swap_pairs`: `(0, 4)` curvature tensor and symmetries.
- `Manifold.ComplexMetric.complexPlaneDisc`,
  `Manifold.ComplexMetric.IsComplexNonDegeneratePlane`,
  `Manifold.ComplexMetric.sectionalCurvature`,
  `Manifold.ComplexMetric.IsConstantSectionalCurvature`,
  `Manifold.ComplexMetric.sectionalCurvature_linear_comb`: complex Gram discriminant, sectional
  curvature, `GL(2, ℂ)`-invariance, and constant sectional curvature.
- `Manifold.ComplexConnection.extCovDerivOp`, `Manifold.ComplexConnection.extCovDeriv`: exterior
  covariant derivative `d^∇ Ψ` of a smooth complex `(1, 1)`-tensor.
- `Manifold.ComplexMetric.curvatureTensor_ofNondegenerateMetric_one_tmul`,
  `Manifold.ComplexMetric.const_curvatureTensor_eq_zero`,
  `Manifold.ComplexMetric.const_isConstantSectionalCurvature_zero`,
  `Manifold.ComplexMetric.minkowski2Witness_isConstantSectionalCurvature_zero`,
  `Manifold.ComplexMetric.nonreal2Witness_isConstantSectionalCurvature_zero`: real-metric curvature
  compatibility and flat witnesses.
-/

public section

open Bundle FiberBundle Filter Set TensorProduct VectorField
open scoped ContDiff Manifold TensorProduct Topology

noncomputable section

namespace Manifold

/-! ### 1. Tensoriality on Smooth Complex Vector Fields -/

section Tensoriality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An operation on smooth complex vector fields that is additive and `C^∞(M, ℂ)`-linear
depends only on the value of the vector field at the point of evaluation. -/
theorem eq_of_contMDiffComplex_tensorial [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {A : Type*} [Add A] [SMul ℂ A]
    (Φ : (Π y : M, ℂ ⊗[ℝ] TangentSpace I y) → A) (x : M)
    (hadd : ∀ {Z Z' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y},
      ContMDiffComplexVectorField I Z → ContMDiffComplexVectorField I Z' →
      Φ (Z + Z') = Φ Z + Φ Z')
    (hsmul : ∀ {f : M → ℂ} {Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y},
      ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ContMDiffComplexVectorField I Z →
      Φ (f • Z) = f x • Φ Z)
    {Z Z' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZ : ContMDiffComplexVectorField I Z) (hZ' : ContMDiffComplexVectorField I Z')
    (hZZ' : Z x = Z' x) :
    Φ Z = Φ Z' := by
  let _ : SMul ℝ A := ⟨fun r a ↦ (r : ℂ) • a⟩
  have split (W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :
      W = (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart (TangentSpace I y) (W y)) +
        fun y ↦ Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart (TangentSpace I y) (W y) :=
    funext fun y ↦
      (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I y) (W y)).symm
  have hre : Φ (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart (TangentSpace I y) (Z y)) =
      Φ (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart (TangentSpace I y) (Z' y)) :=
    TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
      (fun X ↦ Φ (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y)) x
      (fun {X X'} hX hX' ↦ by
        have hsum : (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] (X + X') y) =
            (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y) + fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X' y :=
          funext fun y ↦ by simp [tmul_add]
        rw [hsum, hadd (.one_tmul hX) (.one_tmul hX')])
      (fun {f X} hf hX ↦ by
        have hsm : (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] (f • X) y) =
            (fun y ↦ (f y : ℂ)) • fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y :=
          funext fun y ↦ by simp [Complex.real_smul, smul_tmul']
        have hfC : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (f y : ℂ)) :=
          Complex.ofRealCLM.contMDiff.comp hf
        rw [hsm, hsmul hfC (.one_tmul hX)]
        rfl)
      hZ.re hZ'.re (congrArg (TauCeti.realPart (TangentSpace I x)) hZZ')
  have him : Φ (fun y ↦ Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart (TangentSpace I y) (Z y)) =
      Φ (fun y ↦ Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart (TangentSpace I y) (Z' y)) :=
    TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
      (fun X ↦ Φ (fun y ↦ Complex.I ⊗ₜ[ℝ] X y)) x
      (fun {X X'} hX hX' ↦ by
        have hsum : (fun y ↦ Complex.I ⊗ₜ[ℝ] (X + X') y) =
            (fun y ↦ Complex.I ⊗ₜ[ℝ] X y) + fun y ↦ Complex.I ⊗ₜ[ℝ] X' y :=
          funext fun y ↦ by simp [tmul_add]
        rw [hsum, hadd (.I_tmul hX) (.I_tmul hX')])
      (fun {f X} hf hX ↦ by
        have hsm : (fun y ↦ Complex.I ⊗ₜ[ℝ] (f • X) y) =
            (fun y ↦ (f y : ℂ)) • fun y ↦ Complex.I ⊗ₜ[ℝ] X y :=
          funext fun y ↦ by simp [Complex.real_smul, smul_tmul', mul_comm]
        have hfC : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (f y : ℂ)) :=
          Complex.ofRealCLM.contMDiff.comp hf
        rw [hsm, hsmul hfC (.I_tmul hX)]
        rfl)
      hZ.im hZ'.im (congrArg (TauCeti.imaginaryPart (TangentSpace I x)) hZZ')
  rw [split Z, split Z', hadd (.one_tmul hZ.re) (.I_tmul hZ.im),
    hadd (.one_tmul hZ'.re) (.I_tmul hZ'.im), hre, him]

end Tensoriality

/-! ### 2. Complex Curvature Operator and `(1, 3)` Curvature Tensor -/

namespace ComplexConnection

section CurvatureOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : ComplexConnection I M)

/-- Curvature operator of a complex connection:
`R(X, Y) Z = ∇_X (∇_Y Z) - ∇_Y (∇_X Z) - ∇_{[X, Y]} Z`. -/
@[expose] def curvatureOperator (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    ℂ ⊗[ℝ] TangentSpace I x :=
  cov (fun y ↦ cov Z y (Y y)) x (X x) -
    cov (fun y ↦ cov Z y (X y)) x (Y x) -
      cov Z x (TauCeti.complexMlieBracket I X Y x)

theorem curvatureOperator_def (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureOperator X Y Z = fun x ↦
      cov (fun y ↦ cov Z y (Y y)) x (X x) -
        cov (fun y ↦ cov Z y (X y)) x (Y x) -
          cov Z x (TauCeti.complexMlieBracket I X Y x) :=
  rfl

theorem curvatureOperator_apply (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    cov.curvatureOperator X Y Z x =
      cov (fun y ↦ cov Z y (Y y)) x (X x) -
        cov (fun y ↦ cov Z y (X y)) x (Y x) -
          cov Z x (TauCeti.complexMlieBracket I X Y x) :=
  rfl

theorem curvatureOperator_antisymm (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureOperator X Y Z = -cov.curvatureOperator Y X Z := by
  funext x
  simp only [Pi.neg_apply, curvatureOperator_apply,
    TauCeti.complexMlieBracket_swap_apply (Z := X) (W := Y), map_neg]
  abel

@[simp]
theorem curvatureOperator_self (X Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureOperator X X Z = 0 := by
  funext x
  have hs := TauCeti.complexMlieBracket_swap_apply (I := I) (Z := X) (W := X) (x := x)
  have h2 : (2 : ℂ) • TauCeti.complexMlieBracket I X X x = 0 := by
    rw [two_smul]
    nth_rw 2 [hs]
    simp
  have hbr : TauCeti.complexMlieBracket I X X x = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  simp [curvatureOperator_apply, hbr]

@[simp]
theorem curvatureOperator_zero_first (Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureOperator 0 Y Z = 0 := by
  funext x
  have hz : (fun y ↦ cov Z y ((0 : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) y)) = 0 := by
    funext y
    simp
  have hbr : TauCeti.complexMlieBracket I 0 Y x = 0 := by
    apply TauCeti.complexification_ext
    · rw [TauCeti.realPart_complexMlieBracket, map_zero]
      have hz' : (fun y : M ↦ TauCeti.realPart (TangentSpace I y)
          ((0 : Π z : M, ℂ ⊗[ℝ] TangentSpace I z) y)) = 0 := funext fun _ ↦ map_zero _
      have hz'' : (fun y : M ↦ TauCeti.imaginaryPart (TangentSpace I y)
          ((0 : Π z : M, ℂ ⊗[ℝ] TangentSpace I z) y)) = 0 := funext fun _ ↦ map_zero _
      rw [hz', hz'', mlieBracket_zero_left, mlieBracket_zero_left]
      simp only [Pi.zero_apply, sub_self]
    · rw [TauCeti.imaginaryPart_complexMlieBracket, map_zero]
      have hz' : (fun y : M ↦ TauCeti.realPart (TangentSpace I y)
          ((0 : Π z : M, ℂ ⊗[ℝ] TangentSpace I z) y)) = 0 := funext fun _ ↦ map_zero _
      have hz'' : (fun y : M ↦ TauCeti.imaginaryPart (TangentSpace I y)
          ((0 : Π z : M, ℂ ⊗[ℝ] TangentSpace I z) y)) = 0 := funext fun _ ↦ map_zero _
      rw [hz', hz'', mlieBracket_zero_left, mlieBracket_zero_left]
      simp only [Pi.zero_apply, add_zero]
  rw [curvatureOperator_apply, hz, cov.zero, hbr]
  simp

@[simp]
theorem curvatureOperator_zero_second (X Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureOperator X 0 Z = 0 := by
  rw [cov.curvatureOperator_antisymm X 0 Z, cov.curvatureOperator_zero_first]
  simp

@[simp]
theorem curvatureOperator_zero_third (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureOperator X Y 0 = 0 := by
  funext x
  have hzX : (fun y ↦ cov (0 : Π z : M, ℂ ⊗[ℝ] TangentSpace I z) y (X y)) = 0 := by
    funext y
    simp [cov.zero]
  have hzY : (fun y ↦ cov (0 : Π z : M, ℂ ⊗[ℝ] TangentSpace I z) y (Y y)) = 0 := by
    funext y
    simp [cov.zero]
  rw [curvatureOperator_apply, hzX, hzY, cov.zero]
  simp

end CurvatureOp

section CurvatureTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {cov : ComplexConnection I M} [ContMDiffComplexConnection I M cov]

private theorem curvatureOperator_add_first [FiniteDimensional ℝ E]
    {X X' Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hX : ContMDiffComplexVectorField I X) (hX' : ContMDiffComplexVectorField I X')
    (hZ : ContMDiffComplexVectorField I Z) :
    cov.curvatureOperator (X + X') Y Z =
      cov.curvatureOperator X Y Z + cov.curvatureOperator X' Y Z := by
  funext x
  have hXZ := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hX
  have hX'Z := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hX'
  have einner : (fun y ↦ cov Z y ((X + X') y)) =
      (fun y ↦ cov Z y (X y)) + fun y ↦ cov Z y (X' y) :=
    funext fun y ↦ map_add (cov Z y) (X y) (X' y)
  simp only [Pi.add_apply]
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply, einner,
    cov.add (hXZ.isMDiffAt x) (hX'Z.isMDiffAt x),
    TauCeti.complexMlieBracket_add_left ((hX.re x).mdifferentiableAt (by simp))
      ((hX.im x).mdifferentiableAt (by simp)) ((hX'.re x).mdifferentiableAt (by simp))
      ((hX'.im x).mdifferentiableAt (by simp))]
  simp only [Pi.add_apply, map_add, LinearMap.add_apply]
  abel

private theorem curvatureOperator_add_second [FiniteDimensional ℝ E]
    {X Y Y' Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hY : ContMDiffComplexVectorField I Y) (hY' : ContMDiffComplexVectorField I Y')
    (hZ : ContMDiffComplexVectorField I Z) :
    cov.curvatureOperator X (Y + Y') Z =
      cov.curvatureOperator X Y Z + cov.curvatureOperator X Y' Z := by
  rw [cov.curvatureOperator_antisymm X (Y + Y') Z,
    cov.curvatureOperator_add_first hY hY' hZ,
    cov.curvatureOperator_antisymm Y X Z, cov.curvatureOperator_antisymm Y' X Z]
  funext x
  simp only [Pi.add_apply, Pi.neg_apply]
  abel

private theorem curvatureOperator_add_third
    {X Y Z Z' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hX : ContMDiffComplexVectorField I X) (hY : ContMDiffComplexVectorField I Y)
    (hZ : ContMDiffComplexVectorField I Z) (hZ' : ContMDiffComplexVectorField I Z') :
    cov.curvatureOperator X Y (Z + Z') =
      cov.curvatureOperator X Y Z + cov.curvatureOperator X Y Z' := by
  funext x
  have hYZ := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hY
  have hYZ' := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ' hY
  have hXZ := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hX
  have hXZ' := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ' hX
  have hinnerY : (fun y ↦ cov (Z + Z') y (Y y)) =
      (fun y ↦ cov Z y (Y y)) + fun y ↦ cov Z' y (Y y) :=
    funext fun y ↦ by
      rw [cov.add (hZ.isMDiffAt y) (hZ'.isMDiffAt y)]
      rfl
  have hinnerX : (fun y ↦ cov (Z + Z') y (X y)) =
      (fun y ↦ cov Z y (X y)) + fun y ↦ cov Z' y (X y) :=
    funext fun y ↦ by
      rw [cov.add (hZ.isMDiffAt y) (hZ'.isMDiffAt y)]
      rfl
  simp only [Pi.add_apply]
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply,
    hinnerY, hinnerX, cov.add (hYZ.isMDiffAt x) (hYZ'.isMDiffAt x),
    cov.add (hXZ.isMDiffAt x) (hXZ'.isMDiffAt x), cov.add (hZ.isMDiffAt x) (hZ'.isMDiffAt x)]
  simp only [LinearMap.add_apply]
  abel

private theorem curvatureOperator_smul_first [FiniteDimensional ℝ E] {f : M → ℂ}
    {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hX : ContMDiffComplexVectorField I X)
    (hZ : ContMDiffComplexVectorField I Z) :
    cov.curvatureOperator (f • X) Y Z = f • cov.curvatureOperator X Y Z := by
  funext x
  change cov.curvatureOperator (f • X) Y Z x = f x • cov.curvatureOperator X Y Z x
  have hXZ := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hX
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℂ) f x := hf.mdifferentiable (by simp) x
  have einner : (fun y ↦ cov Z y ((f • X) y)) = f • fun y ↦ cov Z y (X y) :=
    funext fun y ↦ map_smul (cov Z y) (f y) (X y)
  rw [curvatureOperator_apply, curvatureOperator_apply, einner,
    cov.leibniz_on hfd (hXZ.isMDiffAt x),
    complexMlieBracket_smul_left hfd (hX.isMDiffAt x)]
  simp only [Pi.smul_apply', map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply]
  let A := f x • cov (fun y ↦ cov Z y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ cov Z y (X y)) x (Y x)
  let C := complexMvfderiv I f x (Y x) • cov Z x (X x)
  let D := f x • cov Z x (TauCeti.complexMlieBracket I X Y x)
  rw [smul_sub, smul_sub]
  change A - (B + C) - (D - C) = A - B - D
  abel

private theorem curvatureOperator_smul_second [FiniteDimensional ℝ E] {f : M → ℂ}
    {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hY : ContMDiffComplexVectorField I Y)
    (hZ : ContMDiffComplexVectorField I Z) :
    cov.curvatureOperator X (f • Y) Z = f • cov.curvatureOperator X Y Z := by
  rw [cov.curvatureOperator_antisymm X (f • Y) Z,
    cov.curvatureOperator_smul_first hf hY hZ, cov.curvatureOperator_antisymm Y X Z]
  simp

private theorem curvatureOperator_smul_third [FiniteDimensional ℝ E] {f : M → ℂ}
    {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hX : ContMDiffComplexVectorField I X)
    (hY : ContMDiffComplexVectorField I Y) (hZ : ContMDiffComplexVectorField I Z) :
    cov.curvatureOperator X Y (f • Z) = f • cov.curvatureOperator X Y Z := by
  funext x
  change cov.curvatureOperator X Y (f • Z) x = f x • cov.curvatureOperator X Y Z x
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℂ) f x := hf.mdifferentiable (by simp) x
  have hdfdY : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ complexMvfderiv I f y (Y y)) x :=
    mdifferentiableAt_complexMvfderiv_apply hf.contMDiffAt (by simp) (hY.isMDiffAt x)
  have hdfdX : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ complexMvfderiv I f y (X y)) x :=
    mdifferentiableAt_complexMvfderiv_apply hf.contMDiffAt (by simp) (hX.isMDiffAt x)
  have hstep (W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y)
      (hW : ContMDiffComplexVectorField I W) :
      (fun y ↦ cov (f • Z) y (W y)) =
        f • (fun y ↦ cov Z y (W y)) +
          (fun y ↦ complexMvfderiv I f y (W y)) • Z :=
    funext fun y ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply'] using
        cov.leibniz (hf.mdifferentiable (by simp) y) (hZ.isMDiffAt y) (W y)
  have hc2 (W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y)
      (hW : ContMDiffComplexVectorField I W)
      (hdW : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ complexMvfderiv I f y (W y)) x)
      (V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :
      cov (fun y ↦ cov (f • Z) y (W y)) x (V x) =
        f x • cov (fun y ↦ cov Z y (W y)) x (V x) +
          complexMvfderiv I f x (V x) • cov Z x (W x) +
            (complexMvfderiv I f x (W x) • cov Z x (V x) +
              complexMvfderiv I (fun y ↦ complexMvfderiv I f y (W y)) x (V x) • Z x) := by
    have hWZ := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hW
    rw [hstep W hW, cov.add ((hWZ.smul hf).isMDiffAt x)
        ((hZ.smul (contMDiff_complexMvfderiv_apply hf hW)).isMDiffAt x),
      LinearMap.add_apply,
      cov.leibniz hfd (hWZ.isMDiffAt x) (V x), cov.leibniz hdW (hZ.isMDiffAt x) (V x)]
  have hcomm := complexMvfderiv_complexMlieBracket (I := I) (f := f)
    (Z := X) (W := Y) hf.contMDiffAt (by simp) (hX.isMDiffAt x) (hY.isMDiffAt x)
  rw [curvatureOperator_apply, curvatureOperator_apply,
    hc2 Y hY hdfdY X, hc2 X hX hdfdX Y,
    cov.leibniz hfd (hZ.isMDiffAt x) (TauCeti.complexMlieBracket I X Y x), hcomm]
  simp only [sub_smul, smul_sub]
  let A := f x • cov (fun y ↦ cov Z y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ cov Z y (X y)) x (Y x)
  let D := f x • cov Z x (TauCeti.complexMlieBracket I X Y x)
  let P := complexMvfderiv I f x (X x) • cov Z x (Y x)
  let Q := complexMvfderiv I f x (Y x) • cov Z x (X x)
  let S := complexMvfderiv I (fun y ↦ complexMvfderiv I f y (Y y)) x (X x) • Z x
  let T := complexMvfderiv I (fun y ↦ complexMvfderiv I f y (X y)) x (Y x) • Z x
  change A + P + (Q + S) - (B + Q + (P + T)) - (D + (S - T)) = A - B - D
  abel

variable [FiniteDimensional ℝ E] [T2Space M]

theorem curvatureOperator_congr
    {X X' Y Y' Z Z' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hX : ContMDiffComplexVectorField I X) (hX' : ContMDiffComplexVectorField I X')
    (hY : ContMDiffComplexVectorField I Y) (hY' : ContMDiffComplexVectorField I Y')
    (hZ : ContMDiffComplexVectorField I Z) (hZ' : ContMDiffComplexVectorField I Z')
    (hXX' : X x = X' x) (hYY' : Y x = Y' x) (hZZ' : Z x = Z' x) :
    cov.curvatureOperator X Y Z x = cov.curvatureOperator X' Y' Z' x := by
  calc
    cov.curvatureOperator X Y Z x = cov.curvatureOperator X' Y Z x :=
      eq_of_contMDiffComplex_tensorial (I := I)
        (fun W ↦ cov.curvatureOperator W Y Z x) x
        (fun hW hW' ↦ congrFun (cov.curvatureOperator_add_first hW hW' hZ) x)
        (fun hf hW ↦ congrFun (cov.curvatureOperator_smul_first hf hW hZ) x)
        hX hX' hXX'
    _ = cov.curvatureOperator X' Y' Z x :=
      eq_of_contMDiffComplex_tensorial (I := I)
        (fun W ↦ cov.curvatureOperator X' W Z x) x
        (fun hW hW' ↦ congrFun (cov.curvatureOperator_add_second hW hW' hZ) x)
        (fun hf hW ↦ congrFun (cov.curvatureOperator_smul_second hf hW hZ) x)
        hY hY' hYY'
    _ = cov.curvatureOperator X' Y' Z' x :=
      eq_of_contMDiffComplex_tensorial (I := I)
        (fun W ↦ cov.curvatureOperator X' Y' W x) x
        (fun hW hW' ↦ congrFun (cov.curvatureOperator_add_third hX' hY' hW hW') x)
        (fun hf hW ↦ congrFun (cov.curvatureOperator_smul_third hf hX' hY' hW) x)
        hZ hZ' hZZ'

private def curvatureValue (cov : ComplexConnection I M) (x : M)
    (u v w : ℂ ⊗[ℝ] TangentSpace I x) : ℂ ⊗[ℝ] TangentSpace I x :=
  cov.curvatureOperator
    (Classical.choose (ContMDiffComplexVectorField.exists_eq (I := I) u))
    (Classical.choose (ContMDiffComplexVectorField.exists_eq (I := I) v))
    (Classical.choose (ContMDiffComplexVectorField.exists_eq (I := I) w)) x

private theorem curvatureValue_eq (x : M)
    {X Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hX : ContMDiffComplexVectorField I X) (hY : ContMDiffComplexVectorField I Y)
    (hZ : ContMDiffComplexVectorField I Z) :
    curvatureValue cov x (X x) (Y x) (Z x) = cov.curvatureOperator X Y Z x :=
  cov.curvatureOperator_congr
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (X x))).1 hX
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (Y x))).1 hY
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (Z x))).1 hZ
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (X x))).2
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (Y x))).2
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (Z x))).2

variable (cov) in
/-- Pointwise `(1, 3)` complex curvature tensor of a smooth complex connection,
`ℂ`-trilinear in its three `ℂ ⊗[ℝ] T_x M` arguments. -/
def curvatureTensor (x : M) :
    (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ]
      (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) :=
  LinearMap.mk₂ ℂ
    (fun u v ↦
      { toFun := curvatureValue cov x u v
        map_add' := fun w w' ↦ by
          obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
          obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
          obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
          obtain ⟨Z', hZ', rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w'
          have h := congrFun (cov.curvatureOperator_add_third hX hY hZ hZ') x
          simp only [Pi.add_apply] at h
          rw [← curvatureValue_eq x hX hY (hZ.add hZ'), ← curvatureValue_eq x hX hY hZ,
            ← curvatureValue_eq x hX hY hZ'] at h
          exact h
        map_smul' := fun c w ↦ by
          obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
          obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
          obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
          have h := congrFun (cov.curvatureOperator_smul_third (f := fun _ ↦ c)
            contMDiff_const hX hY hZ) x
          change cov.curvatureOperator X Y (c • Z) x = c • cov.curvatureOperator X Y Z x at h
          rw [← curvatureValue_eq x hX hY (hZ.const_smul c),
            ← curvatureValue_eq x hX hY hZ] at h
          simpa using h })
    (fun u u' v ↦ LinearMap.ext fun w ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨X', hX', rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u'
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
      have h := congrFun (cov.curvatureOperator_add_first hX hX' hZ (Y := Y)) x
      simp only [Pi.add_apply] at h
      rw [← curvatureValue_eq x (hX.add hX') hY hZ, ← curvatureValue_eq x hX hY hZ,
        ← curvatureValue_eq x hX' hY hZ] at h
      exact h)
    (fun c u v ↦ LinearMap.ext fun w ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
      have h := congrFun (cov.curvatureOperator_smul_first (f := fun _ ↦ c)
        contMDiff_const hX hZ (Y := Y)) x
      change cov.curvatureOperator (c • X) Y Z x = c • cov.curvatureOperator X Y Z x at h
      rw [← curvatureValue_eq x (hX.const_smul c) hY hZ,
        ← curvatureValue_eq x hX hY hZ] at h
      simpa using h)
    (fun u v v' ↦ LinearMap.ext fun w ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      obtain ⟨Y', hY', rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v'
      obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
      have h := congrFun (cov.curvatureOperator_add_second hY hY' hZ (X := X)) x
      simp only [Pi.add_apply] at h
      rw [← curvatureValue_eq x hX (hY.add hY') hZ, ← curvatureValue_eq x hX hY hZ,
        ← curvatureValue_eq x hX hY' hZ] at h
      exact h)
    (fun c u v ↦ LinearMap.ext fun w ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
      have h := congrFun (cov.curvatureOperator_smul_second (f := fun _ ↦ c)
        contMDiff_const hY hZ (X := X)) x
      change cov.curvatureOperator X (c • Y) Z x = c • cov.curvatureOperator X Y Z x at h
      rw [← curvatureValue_eq x hX (hY.const_smul c) hZ,
        ← curvatureValue_eq x hX hY hZ] at h
      simpa using h)

theorem curvatureTensor_apply (x : M)
    {X Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hX : ContMDiffComplexVectorField I X) (hY : ContMDiffComplexVectorField I Y)
    (hZ : ContMDiffComplexVectorField I Z) :
    cov.curvatureTensor x (X x) (Y x) (Z x) = cov.curvatureOperator X Y Z x :=
  curvatureValue_eq x hX hY hZ

theorem curvatureTensor_antisymm (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureTensor x u v = -cov.curvatureTensor x v u := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
  obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
  obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
  simp only [LinearMap.neg_apply, curvatureTensor_apply x hX hY hZ,
    curvatureTensor_apply x hY hX hZ]
  exact congrFun (cov.curvatureOperator_antisymm X Y Z) x

@[simp]
theorem curvatureTensor_self (x : M) (u : ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureTensor x u u = 0 := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
  obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
  simp [curvatureTensor_apply x hX hX hZ]

omit [T2Space M] in
private theorem leibniz_identity_complexMlieBracket_apply
    {Z W U : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZ : ContMDiffComplexVectorField I Z) (hW : ContMDiffComplexVectorField I W)
    (hU : ContMDiffComplexVectorField I U) (x : M) :
    TauCeti.complexMlieBracket I Z (TauCeti.complexMlieBracket I W U) x =
      TauCeti.complexMlieBracket I (TauCeti.complexMlieBracket I Z W) U x +
        TauCeti.complexMlieBracket I W (TauCeti.complexMlieBracket I Z U) x := by
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hcm {A : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) :
      ContMDiffAt I I.tangent (minSmoothness ℝ 2) (fun y ↦ TotalSpace.mk' E y (A y)) x :=
    (hA.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
  have hjac (A B C : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mlieBracket I A (mlieBracket I B C) x =
        mlieBracket I (mlieBracket I A B) C x + mlieBracket I B (mlieBracket I A C) x :=
    leibniz_identity_mlieBracket_apply (hcm hA) (hcm hB) (hcm hC) (x := x)
  have hbr {A B : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      CMDiff ∞ (T% (mlieBracket I A B)) :=
    contMDiff_mlieBracket hA hB
  have hadd_r (A B C : Π y : M, TangentSpace I y)
      (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mlieBracket I A (fun y ↦ B y + C y) x = mlieBracket I A B x + mlieBracket I A C x :=
    mlieBracket_add_right (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  have hsub_r (A B C : Π y : M, TangentSpace I y)
      (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mlieBracket I A (fun y ↦ B y - C y) x = mlieBracket I A B x - mlieBracket I A C x := by
    have hfun : (fun y ↦ B y - C y) = B + (-1 : ℝ) • C := by
      funext y; simp [sub_eq_add_neg]
    rw [hfun, mlieBracket_add_right (hB.mdifferentiableAt (by simp))
        ((hC.const_smul_section (a := (-1 : ℝ))).mdifferentiableAt (by simp)),
      mlieBracket_const_smul_right (hC.mdifferentiableAt (by simp))]
    simp [sub_eq_add_neg]
  have hadd_l (A B C : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mlieBracket I (fun y ↦ A y + B y) C x = mlieBracket I A C x + mlieBracket I B C x :=
    mlieBracket_add_left (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
  have hsub_l (A B C : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mlieBracket I (fun y ↦ A y - B y) C x = mlieBracket I A C x - mlieBracket I B C x := by
    have hfun : (fun y ↦ A y - B y) = A + (-1 : ℝ) • B := by
      funext y; simp [sub_eq_add_neg]
    rw [hfun, mlieBracket_add_left (hA.mdifferentiableAt (by simp))
        ((hB.const_smul_section (a := (-1 : ℝ))).mdifferentiableAt (by simp)),
      mlieBracket_const_smul_left (hB.mdifferentiableAt (by simp))]
    simp [sub_eq_add_neg]
  apply TauCeti.complexification_ext
  · simp only [map_add, TauCeti.realPart_complexMlieBracket,
      TauCeti.imaginaryPart_complexMlieBracket]
    rw [hsub_r _ _ _ (hbr hW.re hU.re) (hbr hW.im hU.im),
      hadd_r _ _ _ (hbr hW.re hU.im) (hbr hW.im hU.re),
      hsub_l _ _ _ (hbr hZ.re hW.re) (hbr hZ.im hW.im),
      hadd_l _ _ _ (hbr hZ.re hW.im) (hbr hZ.im hW.re),
      hsub_r _ _ _ (hbr hZ.re hU.re) (hbr hZ.im hU.im),
      hadd_r _ _ _ (hbr hZ.re hU.im) (hbr hZ.im hU.re),
      hjac _ _ _ hZ.re hW.re hU.re, hjac _ _ _ hZ.re hW.im hU.im,
      hjac _ _ _ hZ.im hW.re hU.im, hjac _ _ _ hZ.im hW.im hU.re]
    abel
  · simp only [map_add, TauCeti.realPart_complexMlieBracket,
      TauCeti.imaginaryPart_complexMlieBracket]
    rw [hadd_r _ _ _ (hbr hW.re hU.im) (hbr hW.im hU.re),
      hsub_r _ _ _ (hbr hW.re hU.re) (hbr hW.im hU.im),
      hsub_l _ _ _ (hbr hZ.re hW.re) (hbr hZ.im hW.im),
      hadd_l _ _ _ (hbr hZ.re hW.im) (hbr hZ.im hW.re),
      hadd_r _ _ _ (hbr hZ.re hU.im) (hbr hZ.im hU.re),
      hsub_r _ _ _ (hbr hZ.re hU.re) (hbr hZ.im hU.im),
      hjac _ _ _ hZ.re hW.re hU.im, hjac _ _ _ hZ.re hW.im hU.re,
      hjac _ _ _ hZ.im hW.re hU.re, hjac _ _ _ hZ.im hW.im hU.im]
    abel

/-- **First Bianchi identity** for a torsion-free smooth complex connection:
`R(u, v)w + R(v, w)u + R(w, u)v = 0`. -/
theorem curvatureTensor_cyclic_eq_zero (ht : cov.IsTorsionFree) (x : M)
    (u v w : ℂ ⊗[ℝ] TangentSpace I x) :
    cov.curvatureTensor x u v w + cov.curvatureTensor x v w u +
      cov.curvatureTensor x w u v = 0 := by
  obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
  obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
  obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
  have htfree := (isTorsionFree_iff cov).mp ht
  have htf {U V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
      (hU : ContMDiffComplexVectorField I U) (hV : ContMDiffComplexVectorField I V) :
      TauCeti.complexMlieBracket I U V x = cov V x (U x) - cov U x (V x) :=
    (htfree (hU.isMDiffAt x) (hV.isMDiffAt x)).symm
  have hbr {U V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
      (hU : ContMDiffComplexVectorField I U) (hV : ContMDiffComplexVectorField I V) :
      ContMDiffComplexVectorField I (TauCeti.complexMlieBracket I U V) :=
    contMDiff_complexMlieBracket hU hV
  have hcovbr {U V W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
      (hU : ContMDiffComplexVectorField I U) (hV : ContMDiffComplexVectorField I V)
      (hW : ContMDiffComplexVectorField I W) :
      cov (TauCeti.complexMlieBracket I V W) x (U x) =
        cov (fun y ↦ cov W y (V y)) x (U x) - cov (fun y ↦ cov V y (W y)) x (U x) := by
    have hfun : TauCeti.complexMlieBracket I V W =
        (fun y ↦ cov W y (V y)) - fun y ↦ cov V y (W y) :=
      funext fun y ↦ (htfree (hV.isMDiffAt y) (hW.isMDiffAt y)).symm
    rw [hfun, cov.sub ((ContMDiffComplexConnection.contMDiff_apply (cov := cov) hW hV).isMDiffAt x)
      ((ContMDiffComplexConnection.contMDiff_apply (cov := cov) hV hW).isMDiffAt x)]
    rfl
  have hj := leibniz_identity_complexMlieBracket_apply hX hY hZ x
  rw [htf hX (hbr hY hZ), htf (hbr hX hY) hZ, htf hY (hbr hX hZ),
    hcovbr hX hY hZ, hcovbr hZ hX hY, hcovbr hY hX hZ] at hj
  rw [curvatureTensor_apply x hX hY hZ, curvatureTensor_apply x hY hZ hX,
    curvatureTensor_apply x hZ hX hY]
  simp only [curvatureOperator_apply]
  rw [TauCeti.complexMlieBracket_swap_apply (Z := Z) (W := X), map_neg]
  convert sub_eq_zero.mpr hj using 1
  abel

end CurvatureTensor

/-! ### 3. Exterior Covariant Derivative `d^∇` on Complex `(1, 1)`-Tensors -/

section ExtCovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : ComplexConnection I M)

/-- Exterior covariant derivative operator `(d^∇ Ψ)(X, Y) = ∇_X(Ψ Y) - ∇_Y(Ψ X) - Ψ([X, Y])`
on a complex `(1, 1)`-tensor field `Ψ`. -/
@[expose] def extCovDerivOp
    (Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x))
    (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) : ℂ ⊗[ℝ] TangentSpace I x :=
  cov (fun y ↦ Ψ y (Y y)) x (X x) -
    cov (fun y ↦ Ψ y (X y)) x (Y x) -
      Ψ x (TauCeti.complexMlieBracket I X Y x)

theorem extCovDerivOp_def
    (Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x))
    (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.extCovDerivOp Ψ X Y = fun x ↦
      cov (fun y ↦ Ψ y (Y y)) x (X x) -
        cov (fun y ↦ Ψ y (X y)) x (Y x) -
          Ψ x (TauCeti.complexMlieBracket I X Y x) :=
  rfl

theorem extCovDerivOp_apply
    (Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x))
    (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    cov.extCovDerivOp Ψ X Y x =
      cov (fun y ↦ Ψ y (Y y)) x (X x) -
        cov (fun y ↦ Ψ y (X y)) x (Y x) -
          Ψ x (TauCeti.complexMlieBracket I X Y x) :=
  rfl

theorem extCovDerivOp_antisymm
    (Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x))
    (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    cov.extCovDerivOp Ψ X Y = -cov.extCovDerivOp Ψ Y X := by
  funext x
  simp only [Pi.neg_apply, extCovDerivOp_apply,
    TauCeti.complexMlieBracket_swap_apply (Z := X) (W := Y), map_neg]
  abel

section ExtCovTensor

variable [IsManifold I ∞ M]

private theorem extCovDerivOp_add_first [FiniteDimensional ℝ E]
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    {X X' Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hX : ContMDiffComplexVectorField I X) (hX' : ContMDiffComplexVectorField I X') :
    cov.extCovDerivOp Ψ (X + X') Y =
      cov.extCovDerivOp Ψ X Y + cov.extCovDerivOp Ψ X' Y := by
  funext x
  have hΨX := hΨ hX
  have hΨX' := hΨ hX'
  have einner : (fun y ↦ Ψ y ((X + X') y)) =
      (fun y ↦ Ψ y (X y)) + fun y ↦ Ψ y (X' y) :=
    funext fun y ↦ map_add (Ψ y) (X y) (X' y)
  simp only [Pi.add_apply]
  rw [extCovDerivOp_apply, extCovDerivOp_apply, extCovDerivOp_apply, einner,
    cov.add (hΨX.isMDiffAt x) (hΨX'.isMDiffAt x),
    TauCeti.complexMlieBracket_add_left ((hX.re x).mdifferentiableAt (by simp))
      ((hX.im x).mdifferentiableAt (by simp)) ((hX'.re x).mdifferentiableAt (by simp))
      ((hX'.im x).mdifferentiableAt (by simp))]
  simp only [Pi.add_apply, map_add, LinearMap.add_apply]
  abel

private theorem extCovDerivOp_add_second [FiniteDimensional ℝ E]
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    {X Y Y' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hY : ContMDiffComplexVectorField I Y) (hY' : ContMDiffComplexVectorField I Y') :
    cov.extCovDerivOp Ψ X (Y + Y') =
      cov.extCovDerivOp Ψ X Y + cov.extCovDerivOp Ψ X Y' := by
  rw [cov.extCovDerivOp_antisymm Ψ X (Y + Y'),
    cov.extCovDerivOp_add_first hΨ hY hY',
    cov.extCovDerivOp_antisymm Ψ Y X, cov.extCovDerivOp_antisymm Ψ Y' X]
  funext x
  simp only [Pi.add_apply, Pi.neg_apply]
  abel

private theorem extCovDerivOp_smul_first [FiniteDimensional ℝ E]
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    {f : M → ℂ} {X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hX : ContMDiffComplexVectorField I X) :
    cov.extCovDerivOp Ψ (f • X) Y = f • cov.extCovDerivOp Ψ X Y := by
  funext x
  change cov.extCovDerivOp Ψ (f • X) Y x = f x • cov.extCovDerivOp Ψ X Y x
  have hΨX := hΨ hX
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℂ) f x := hf.mdifferentiable (by simp) x
  have einner : (fun y ↦ Ψ y ((f • X) y)) = f • fun y ↦ Ψ y (X y) :=
    funext fun y ↦ map_smul (Ψ y) (f y) (X y)
  rw [extCovDerivOp_apply, extCovDerivOp_apply, einner,
    cov.leibniz_on hfd (hΨX.isMDiffAt x),
    complexMlieBracket_smul_left hfd (hX.isMDiffAt x)]
  simp only [Pi.smul_apply', map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply]
  let A := f x • cov (fun y ↦ Ψ y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ Ψ y (X y)) x (Y x)
  let C := complexMvfderiv I f x (Y x) • Ψ x (X x)
  let D := f x • Ψ x (TauCeti.complexMlieBracket I X Y x)
  rw [smul_sub, smul_sub]
  change A - (B + C) - (D - C) = A - B - D
  abel

private theorem extCovDerivOp_smul_second [FiniteDimensional ℝ E]
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    {f : M → ℂ} {X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hY : ContMDiffComplexVectorField I Y) :
    cov.extCovDerivOp Ψ X (f • Y) = f • cov.extCovDerivOp Ψ X Y := by
  rw [cov.extCovDerivOp_antisymm Ψ X (f • Y),
    cov.extCovDerivOp_smul_first hΨ hf hY, cov.extCovDerivOp_antisymm Ψ Y X]
  simp

variable [FiniteDimensional ℝ E] [T2Space M]

theorem extCovDerivOp_congr
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    {X X' Y Y' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hX : ContMDiffComplexVectorField I X) (hX' : ContMDiffComplexVectorField I X')
    (hY : ContMDiffComplexVectorField I Y) (hY' : ContMDiffComplexVectorField I Y')
    (hXX' : X x = X' x) (hYY' : Y x = Y' x) :
    cov.extCovDerivOp Ψ X Y x = cov.extCovDerivOp Ψ X' Y' x := by
  calc
    cov.extCovDerivOp Ψ X Y x = cov.extCovDerivOp Ψ X' Y x :=
      eq_of_contMDiffComplex_tensorial (I := I) (fun W ↦ cov.extCovDerivOp Ψ W Y x) x
        (fun hW hW' ↦ congrFun (cov.extCovDerivOp_add_first hΨ hW hW') x)
        (fun hf hW ↦ congrFun (cov.extCovDerivOp_smul_first hΨ hf hW) x)
        hX hX' hXX'
    _ = cov.extCovDerivOp Ψ X' Y' x :=
      eq_of_contMDiffComplex_tensorial (I := I) (fun W ↦ cov.extCovDerivOp Ψ X' W x) x
        (fun hW hW' ↦ congrFun (cov.extCovDerivOp_add_second hΨ hW hW') x)
        (fun hf hW ↦ congrFun (cov.extCovDerivOp_smul_second hΨ hf hW) x)
        hY hY' hYY'

private def extCovDerivValue
    (Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x))
    (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) : ℂ ⊗[ℝ] TangentSpace I x :=
  cov.extCovDerivOp Ψ
    (Classical.choose (ContMDiffComplexVectorField.exists_eq (I := I) u))
    (Classical.choose (ContMDiffComplexVectorField.exists_eq (I := I) v)) x

private theorem extCovDerivValue_eq
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    (x : M) {X Y : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hX : ContMDiffComplexVectorField I X) (hY : ContMDiffComplexVectorField I Y) :
    extCovDerivValue cov Ψ x (X x) (Y x) = cov.extCovDerivOp Ψ X Y x :=
  cov.extCovDerivOp_congr hΨ
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (X x))).1 hX
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (Y x))).1 hY
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (X x))).2
    (Classical.choose_spec (ContMDiffComplexVectorField.exists_eq (I := I) (Y x))).2

/-- Pointwise exterior covariant derivative `d^∇ Ψ` of a smooth complex `(1, 1)`-tensor field
`Ψ`, `ℂ`-bilinear and alternating in two `ℂ ⊗[ℝ] T_x M` arguments. -/
def extCovDeriv
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    (x : M) :
    (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ]
      (ℂ ⊗[ℝ] TangentSpace I x) :=
  LinearMap.mk₂ ℂ (extCovDerivValue cov Ψ x)
    (fun u u' v ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨X', hX', rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u'
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      have h := congrFun (cov.extCovDerivOp_add_first hΨ hX hX' (Y := Y)) x
      simp only [Pi.add_apply] at h
      rw [← extCovDerivValue_eq cov hΨ x (hX.add hX') hY,
        ← extCovDerivValue_eq cov hΨ x hX hY, ← extCovDerivValue_eq cov hΨ x hX' hY] at h
      exact h)
    (fun c u v ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      have h := congrFun (cov.extCovDerivOp_smul_first hΨ
        (f := fun _ ↦ c) contMDiff_const hX (Y := Y)) x
      change cov.extCovDerivOp Ψ (c • X) Y x = c • cov.extCovDerivOp Ψ X Y x at h
      rw [← extCovDerivValue_eq cov hΨ x (hX.const_smul c) hY,
        ← extCovDerivValue_eq cov hΨ x hX hY] at h
      simpa using h)
    (fun u v v' ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      obtain ⟨Y', hY', rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v'
      have h := congrFun (cov.extCovDerivOp_add_second hΨ hY hY' (X := X)) x
      simp only [Pi.add_apply] at h
      rw [← extCovDerivValue_eq cov hΨ x hX (hY.add hY'),
        ← extCovDerivValue_eq cov hΨ x hX hY, ← extCovDerivValue_eq cov hΨ x hX hY'] at h
      exact h)
    (fun c u v ↦ by
      obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
      obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
      have h := congrFun (cov.extCovDerivOp_smul_second hΨ
        (f := fun _ ↦ c) contMDiff_const hY (X := X)) x
      change cov.extCovDerivOp Ψ X (c • Y) x = c • cov.extCovDerivOp Ψ X Y x at h
      rw [← extCovDerivValue_eq cov hΨ x hX (hY.const_smul c),
        ← extCovDerivValue_eq cov hΨ x hX hY] at h
      simpa using h)

theorem extCovDeriv_apply
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    (x : M) {X Y : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hX : ContMDiffComplexVectorField I X) (hY : ContMDiffComplexVectorField I Y) :
    cov.extCovDeriv hΨ x (X x) (Y x) = cov.extCovDerivOp Ψ X Y x :=
  extCovDerivValue_eq cov hΨ x hX hY

theorem extCovDeriv_antisymm
    {Ψ : Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)}
    (hΨ : ∀ {Z}, ContMDiffComplexVectorField I Z →
      ContMDiffComplexVectorField I (fun y ↦ Ψ y (Z y)))
    (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    cov.extCovDeriv hΨ x u v = -cov.extCovDeriv hΨ x v u := by
  obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
  obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
  rw [cov.extCovDeriv_apply hΨ x hX hY, cov.extCovDeriv_apply hΨ x hY hX]
  exact congrFun (cov.extCovDerivOp_antisymm Ψ X Y) x

end ExtCovTensor

end ExtCovDeriv

end ComplexConnection

/-! ### 4. `(0, 4)` Curvature Tensor and Complex Sectional Curvature -/

namespace ComplexMetric

section CurvatureSymmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ComplexMetric I M)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem isMetricCompatible_mvfderiv_twice
    {cov : ComplexConnection I M} [ContMDiffComplexConnection I M cov]
    (hcov : g.IsMetricCompatible cov) {X Y Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hY : ContMDiffComplexVectorField I Y) (hZ : ContMDiffComplexVectorField I Z)
    (hW : ContMDiffComplexVectorField I W) (x : M) :
    complexMvfderiv I (fun y ↦ complexMvfderiv I (fun z ↦ g.complexify z (Z z) (W z)) y (Y y))
        x (X x) =
      g.complexify x (cov (fun y ↦ cov Z y (Y y)) x (X x)) (W x) +
        g.complexify x (cov Z x (Y x)) (cov W x (X x)) +
        (g.complexify x (cov Z x (X x)) (cov W x (Y x)) +
          g.complexify x (Z x) (cov (fun y ↦ cov W y (Y y)) x (X x))) := by
  have hmc := (g.isMetricCompatible_def cov).mp hcov
  have hYZ := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hZ hY
  have hYW := ContMDiffComplexConnection.contMDiff_apply (cov := cov) hW hY
  have hm : (fun y ↦ complexMvfderiv I (fun z ↦ g.complexify z (Z z) (W z)) y (Y y)) =
      fun y ↦ g.complexify y (cov Z y (Y y)) (W y) +
        g.complexify y (Z y) (cov W y (Y y)) :=
    funext fun y ↦ hmc (hZ.isMDiffAt y) (hW.isMDiffAt y) (Y y)
  rw [hm, complexMvfderiv_fun_add
      (g.mdiffAt_complexify_apply (hYZ.isMDiffAt x) (hW.isMDiffAt x))
      (g.mdiffAt_complexify_apply (hZ.isMDiffAt x) (hYW.isMDiffAt x)),
    LinearMap.add_apply, hmc (hYZ.isMDiffAt x) (hW.isMDiffAt x) (X x),
    hmc (hZ.isMDiffAt x) (hYW.isMDiffAt x) (X x)]

omit [T2Space M] in
theorem IsMetricCompatible.apply_curvatureOperator_eq_neg
    {cov : ComplexConnection I M} [ContMDiffComplexConnection I M cov]
    (hcov : g.IsMetricCompatible cov) {X Y Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hX : ContMDiffComplexVectorField I X) (hY : ContMDiffComplexVectorField I Y)
    (hZ : ContMDiffComplexVectorField I Z) (hW : ContMDiffComplexVectorField I W) (x : M) :
    g.complexify x (cov.curvatureOperator X Y Z x) (W x) =
      -g.complexify x (Z x) (cov.curvatureOperator X Y W x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hmc := (g.isMetricCompatible_def cov).mp hcov
  have hgdiff : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ g.complexify y (Z y) (W y)) x :=
    (g.contMDiff_complexify_apply hZ hW).contMDiffAt
  have hcomm := complexMvfderiv_complexMlieBracket (I := I)
    (f := fun y ↦ g.complexify y (Z y) (W y)) hgdiff (by simp)
    (hX.isMDiffAt x) (hY.isMDiffAt x)
  rw [hmc (hZ.isMDiffAt x) (hW.isMDiffAt x) (TauCeti.complexMlieBracket I X Y x),
    g.isMetricCompatible_mvfderiv_twice hcov hY hZ hW x,
    g.isMetricCompatible_mvfderiv_twice hcov hX hZ hW x] at hcomm
  simp only [ComplexConnection.curvatureOperator_apply, map_sub, LinearMap.sub_apply]
  linear_combination -hcomm

theorem apply_leviCivita_curvatureTensor_eq_neg (x : M)
    (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexify x (g.leviCivitaConnection.curvatureTensor x u v w) z =
      -g.complexify x w (g.leviCivitaConnection.curvatureTensor x u v z) := by
  obtain ⟨X, hX, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) u
  obtain ⟨Y, hY, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) v
  obtain ⟨Z, hZ, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) w
  obtain ⟨W, hW, rfl⟩ := ContMDiffComplexVectorField.exists_eq (I := I) z
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    g.leviCivitaConnection.curvatureTensor_apply x hX hY hW]
  exact IsMetricCompatible.apply_curvatureOperator_eq_neg g
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hX hY hZ hW x

/-- The `(0, 4)` complex Riemann curvature tensor
`R(u, v, w, z) = -g^ℂ(R(u, v)w, z)` of `g`. -/
@[expose] def curvature₀₄ (x : M) :
    (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ]
      (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun u v ↦
      LinearMap.mk₂ ℂ
        (fun w z ↦ -g.complexify x (g.leviCivitaConnection.curvatureTensor x u v w) z)
        (fun w₁ w₂ z ↦ by simp only [map_add, LinearMap.add_apply]; ring)
        (fun c w z ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
        (fun w z₁ z₂ ↦ by simp only [map_add]; ring)
        (fun c w z ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (fun u₁ u₂ v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]; ring)
    (fun c u v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]; ring)
    (fun c u v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)

theorem curvature₀₄_def (x : M) (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v w z =
      -g.complexify x (g.leviCivitaConnection.curvatureTensor x u v w) z :=
  rfl

@[simp]
theorem curvature₀₄_apply (x : M) (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v w z =
      -g.complexify x (g.leviCivitaConnection.curvatureTensor x u v w) z :=
  rfl

theorem curvature₀₄_antisymm_first (x : M) (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v w z = -g.curvature₀₄ x v u w z := by
  simp only [curvature₀₄_apply, g.leviCivitaConnection.curvatureTensor_antisymm x u v,
    LinearMap.neg_apply, map_neg, neg_neg]

theorem curvature₀₄_antisymm_last (x : M) (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v w z = -g.curvature₀₄ x u v z w := by
  simp only [curvature₀₄_apply, g.apply_leviCivita_curvatureTensor_eq_neg x u v w z,
    g.complexify_comm x w, neg_neg]

theorem curvature₀₄_bianchi (x : M) (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v w z + g.curvature₀₄ x v w u z + g.curvature₀₄ x w u v z = 0 := by
  simp only [curvature₀₄_apply]
  have h := congrArg (fun q ↦ -g.complexify x q z)
    (g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero
      g.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree x u v w)
  simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, neg_add, neg_zero]
    using h

theorem curvature₀₄_swap_pairs (x : M) (u v w z : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v w z = g.curvature₀₄ x w z u v := by
  have h₁ := g.curvature₀₄_bianchi x u v w z
  have h₂ := g.curvature₀₄_bianchi x v u z w
  have h₃ := g.curvature₀₄_bianchi x w z u v
  have h₄ := g.curvature₀₄_bianchi x v w z u
  rw [g.curvature₀₄_antisymm_first x v u z w, g.curvature₀₄_antisymm_last x u v z w] at h₂
  rw [g.curvature₀₄_antisymm_first x z u w v, g.curvature₀₄_antisymm_first x u w z v,
    g.curvature₀₄_antisymm_last x u z w v, g.curvature₀₄_antisymm_last x w u z v] at h₃
  rw [g.curvature₀₄_antisymm_last x v w z u, g.curvature₀₄_antisymm_last x w z v u,
    g.curvature₀₄_antisymm_last x z v w u] at h₄
  linear_combination (h₁ + h₂ - h₃ + h₄) / 2

theorem curvature₀₄_self_eval (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.curvature₀₄ x u v u v =
      g.complexify x (g.leviCivitaConnection.curvatureTensor x u v v) u := by
  rw [g.curvature₀₄_antisymm_last x u v u v, curvature₀₄_apply, neg_neg]

theorem curvature₀₄_linear_comb (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) (a b c d : ℂ) :
    g.curvature₀₄ x (a • u + b • v) (c • u + d • v) (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * g.curvature₀₄ x u v u v := by
  have hfirst (p q w z : ℂ ⊗[ℝ] TangentSpace I x) (α β γ δ : ℂ) :
      g.curvature₀₄ x (α • p + β • q) (γ • p + δ • q) w z =
        (α * δ - β * γ) * g.curvature₀₄ x p q w z := by
    have hpp : g.curvature₀₄ x p p w z = 0 := by
      simp [curvature₀₄_apply]
    have hqq : g.curvature₀₄ x q q w z = 0 := by
      simp [curvature₀₄_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hpp, hqq, mul_zero, add_zero, zero_add]
    rw [g.curvature₀₄_antisymm_first x q p w z]
    ring
  have hlast (p q w z : ℂ ⊗[ℝ] TangentSpace I x) (α β γ δ : ℂ) :
      g.curvature₀₄ x p q (α • w + β • z) (γ • w + δ • z) =
        (α * δ - β * γ) * g.curvature₀₄ x p q w z := by
    have hww : g.curvature₀₄ x p q w w = 0 := by
      have hs := g.curvature₀₄_antisymm_last x p q w w
      exact (mul_eq_zero.mp (by linear_combination hs)).resolve_left two_ne_zero
    have hzz : g.curvature₀₄ x p q z z = 0 := by
      have hs := g.curvature₀₄_antisymm_last x p q z z
      exact (mul_eq_zero.mp (by linear_combination hs)).resolve_left two_ne_zero
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hww, hzz, mul_zero, add_zero, zero_add]
    rw [g.curvature₀₄_antisymm_last x p q z w]
    ring
  rw [hfirst u v _ _ a b c d, hlast u v u v a b c d]
  ring

end CurvatureSymmetries

/-! ### 5. Complex Planes, Sectional Curvature, and Constant Curvature -/

section SectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (g : ComplexMetric I M)

/-- Complex Gram discriminant `g(u, u) g(v, v) - g(u, v)^2` of `(u, v)`. -/
@[expose] def complexPlaneDisc (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) : ℂ :=
  g.complexify x u u * g.complexify x v v - (g.complexify x u v) ^ 2

theorem complexPlaneDisc_def (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexPlaneDisc x u v =
      g.complexify x u u * g.complexify x v v - (g.complexify x u v) ^ 2 :=
  rfl

@[simp]
theorem complexPlaneDisc_apply (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexPlaneDisc x u v =
      g.complexify x u u * g.complexify x v v - (g.complexify x u v) ^ 2 :=
  rfl

theorem complexPlaneDisc_comm (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexPlaneDisc x u v = g.complexPlaneDisc x v u := by
  simp only [complexPlaneDisc_apply, g.complexify_comm x v u]
  ring

theorem complexPlaneDisc_self (x : M) (u : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexPlaneDisc x u u = 0 := by
  simp only [complexPlaneDisc_apply, sq, sub_self]

theorem complexPlaneDisc_linear_comb (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) (a b c d : ℂ) :
    g.complexPlaneDisc x (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * g.complexPlaneDisc x u v := by
  simp only [complexPlaneDisc_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, g.complexify_comm x v u]
  ring

/-- A pair `(u, v)` spans a nondegenerate complex `2`-plane when its complex discriminant is
nonzero. -/
@[expose] def IsComplexNonDegeneratePlane (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) : Prop :=
  g.complexPlaneDisc x u v ≠ 0

theorem isComplexNonDegeneratePlane_def (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.IsComplexNonDegeneratePlane x u v ↔ g.complexPlaneDisc x u v ≠ 0 :=
  Iff.rfl

@[simp]
theorem isComplexNonDegeneratePlane_iff (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.IsComplexNonDegeneratePlane x u v ↔
      g.complexify x u u * g.complexify x v v - (g.complexify x u v) ^ 2 ≠ 0 :=
  Iff.rfl

end SectionalCurvature

section SectionalCurvatureInf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ComplexMetric I M)

/-- Complex sectional curvature `K_g(u, v) = R(u, v, u, v) / (g(u, u) g(v, v) - g(u, v)^2)`
(totalized to `0` on degenerate planes via division by zero). -/
@[expose] def sectionalCurvature (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) : ℂ :=
  g.curvature₀₄ x u v u v / g.complexPlaneDisc x u v

theorem sectionalCurvature_def (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.sectionalCurvature x u v = g.curvature₀₄ x u v u v / g.complexPlaneDisc x u v :=
  rfl

theorem sectionalCurvature_apply (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.sectionalCurvature x u v =
      g.complexify x (g.leviCivitaConnection.curvatureTensor x u v v) u /
        (g.complexify x u u * g.complexify x v v - (g.complexify x u v) ^ 2) := by
  rw [sectionalCurvature_def, g.curvature₀₄_self_eval, complexPlaneDisc_apply]

theorem sectionalCurvature_linear_comb (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x)
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    g.sectionalCurvature x (a • u + b • v) (c • u + d • v) =
      g.sectionalCurvature x u v := by
  rw [sectionalCurvature_def, sectionalCurvature_def, g.curvature₀₄_linear_comb,
    g.complexPlaneDisc_linear_comb, mul_div_mul_left _ _ (pow_ne_zero 2 hdet)]

/-- A complex metric has constant sectional curvature `k : ℂ` when `K_g(u, v) = k` on all
nondegenerate complex `2`-planes. -/
@[expose] def IsConstantSectionalCurvature (k : ℂ) : Prop :=
  ∀ (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x),
    g.IsComplexNonDegeneratePlane x u v → g.sectionalCurvature x u v = k

theorem isConstantSectionalCurvature_def (k : ℂ) :
    g.IsConstantSectionalCurvature k ↔
      ∀ (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x),
        g.IsComplexNonDegeneratePlane x u v → g.sectionalCurvature x u v = k :=
  Iff.rfl

@[simp]
theorem isConstantSectionalCurvature_iff (k : ℂ) :
    g.IsConstantSectionalCurvature k ↔
      ∀ (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x),
        g.IsComplexNonDegeneratePlane x u v → g.sectionalCurvature x u v = k :=
  Iff.rfl

end SectionalCurvatureInf

/-! ### 6. Real-Metric Compatibility and Flat Witnesses -/

section RealAndFlat

theorem curvatureTensor_ofNondegenerateMetric_one_tmul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    [CovariantDerivative.ContMDiffCovariantDerivative g₀.leviCivitaConnection ∞]
    (x : M) (u v w : TangentSpace I x) :
    (ofNondegenerateMetric g₀).leviCivitaConnection.curvatureTensor x
        ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] v) ((1 : ℂ) ⊗ₜ[ℝ] w) =
      (1 : ℂ) ⊗ₜ[ℝ] (g₀.leviCivitaConnection.curvatureTensor x u v w) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let X' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y := fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y
  let Y' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y := fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y y
  let Z' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y := fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Z y
  have hX' : ContMDiffComplexVectorField I X' := .one_tmul hX
  have hY' : ContMDiffComplexVectorField I Y' := .one_tmul hY
  have hZ' : ContMDiffComplexVectorField I Z' := .one_tmul hZ
  let cov := (ofNondegenerateMetric g₀).leviCivitaConnection
  have hYZ :
      (fun y ↦ cov Z' y (Y' y)) = fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] g₀.leviCivitaConnection Z y (Y y) :=
    funext fun y ↦ leviCivitaConnection_ofNondegenerateMetric_one_tmul g₀
      (hZ.mdifferentiable (by simp) y) (Y y)
  have hXZ :
      (fun y ↦ cov Z' y (X' y)) = fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] g₀.leviCivitaConnection Z y (X y) :=
    funext fun y ↦ leviCivitaConnection_ofNondegenerateMetric_one_tmul g₀
      (hZ.mdifferentiable (by simp) y) (X y)
  have hcYZ : CMDiff ∞ (T% fun y ↦ g₀.leviCivitaConnection Z y (Y y)) :=
    CovariantDerivative.contMDiff_apply g₀.leviCivitaConnection hY (by simpa using hZ)
  have hcXZ : CMDiff ∞ (T% fun y ↦ g₀.leviCivitaConnection Z y (X y)) :=
    CovariantDerivative.contMDiff_apply g₀.leviCivitaConnection hX (by simpa using hZ)
  rw [cov.curvatureTensor_apply x hX' hY' hZ',
    g₀.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    ComplexConnection.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    hYZ, hXZ,
    leviCivitaConnection_ofNondegenerateMetric_one_tmul g₀ (hcYZ.mdifferentiable (by simp) x) (X x),
    leviCivitaConnection_ofNondegenerateMetric_one_tmul g₀ (hcXZ.mdifferentiable (by simp) x) (Y x),
    TauCeti.complexMlieBracket_one_tmul,
    leviCivitaConnection_ofNondegenerateMetric_one_tmul g₀ (hZ.mdifferentiable (by simp) x)
      (mlieBracket I X Y x)]
  simp only [tmul_sub]

private theorem leviCivitaConnection_eq_zero_of_const {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : ComplexMetric 𝓘(ℝ, V) V)
    (hconst : ∀ x y u v, g x u v = g y u v)
    (w : ℂ ⊗[ℝ] V) (x : V) (v : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x) :
    g.leviCivitaConnection (fun y : V ↦ (w : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) y)) x v = 0 := by
  let C (a : ℂ ⊗[ℝ] V) : Π y : V, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) y := fun _ ↦ a
  have hC (a : ℂ ⊗[ℝ] V) : ContMDiffComplexVectorField 𝓘(ℝ, V) (C a) :=
    ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
        (contDiff_const (c := TauCeti.realPart V a)),
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
        (contDiff_const (c := TauCeti.imaginaryPart V a))⟩
  have hbr (a b : ℂ ⊗[ℝ] V) (y : V) :
      TauCeti.complexMlieBracket 𝓘(ℝ, V) (C a) (C b) y = 0 := by
    apply TauCeti.complexification_ext
    · rw [TauCeti.realPart_complexMlieBracket, map_zero]
      change mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.realPart V a)
          (fun _ ↦ TauCeti.realPart V b) y -
        mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.imaginaryPart V a)
          (fun _ ↦ TauCeti.imaginaryPart V b) y = 0
      rw [mlieBracket_const_model_space (𝕜 := ℝ) (F := V),
        mlieBracket_const_model_space (𝕜 := ℝ) (F := V), sub_self]
    · rw [TauCeti.imaginaryPart_complexMlieBracket, map_zero]
      change mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.realPart V a)
          (fun _ ↦ TauCeti.imaginaryPart V b) y +
        mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.imaginaryPart V a)
          (fun _ ↦ TauCeti.realPart V b) y = 0
      rw [mlieBracket_const_model_space (𝕜 := ℝ) (F := V),
        mlieBracket_const_model_space (𝕜 := ℝ) (F := V), add_zero]
  have hder (a b c : ℂ ⊗[ℝ] V) :
      complexMvfderiv 𝓘(ℝ, V) (fun y ↦ g.complexify y (C a y) (C b y)) x (C c x) = 0 := by
    let B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ := (g 0).toLinearMap₁₂
    have hconstC : (fun y : V ↦ g.complexify y (C a y) (C b y)) =
        fun _ ↦ LinearMap.BilinMap.liftBaseChange ℂ B₀ a b := by
      funext y
      rw [ComplexMetric.complexify_def]
      let gy : (TangentSpace 𝓘(ℝ, V) y) →ₗ[ℝ] (TangentSpace 𝓘(ℝ, V) y) →ₗ[ℝ] ℂ :=
        (g y).toLinearMap₁₂
      have hgy : gy = B₀ := LinearMap.ext₂ fun u v ↦ hconst y 0 u v
      change LinearMap.BilinMap.liftBaseChange ℂ gy a b = _
      rw [hgy]; rfl
    rw [hconstC, complexMvfderiv_const, LinearMap.zero_apply]
  refine (g.complexify_nondegenerate x).1 _ fun z ↦ ?_
  let vV : ℂ ⊗[ℝ] V := v
  let zV : ℂ ⊗[ℝ] V := z
  have h2 := g.two_apply_leviCivitaConnection_eq_complexKoszul
    ((hC vV).isMDiffAt x) ((hC w).isMDiffAt x) ((hC zV).isMDiffAt x)
  have hkos : g.complexKoszul (C vV) (C w) (C zV) x = 0 := by
    rw [complexKoszul_def, hder w zV vV, hder zV vV w, hder vV w zV,
      hbr vV w, hbr w zV, hbr zV vV]
    simp only [map_zero, LinearMap.zero_apply, add_zero, sub_zero]
  rw [hkos] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem curvatureTensor_eq_zero_of_const {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : ComplexMetric 𝓘(ℝ, V) V)
    (hconst : ∀ x y u v, g x u v = g y u v) (x : V) :
    g.leviCivitaConnection.curvatureTensor x = 0 := by
  let cov := g.leviCivitaConnection
  let C (a : ℂ ⊗[ℝ] V) : Π y : V, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) y := fun _ ↦ a
  have hC (a : ℂ ⊗[ℝ] V) : ContMDiffComplexVectorField 𝓘(ℝ, V) (C a) :=
    ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
        (contDiff_const (c := TauCeti.realPart V a)),
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
        (contDiff_const (c := TauCeti.imaginaryPart V a))⟩
  have hbr (a b : ℂ ⊗[ℝ] V) (y : V) :
      TauCeti.complexMlieBracket 𝓘(ℝ, V) (C a) (C b) y = 0 := by
    apply TauCeti.complexification_ext
    · rw [TauCeti.realPart_complexMlieBracket, map_zero]
      change mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.realPart V a)
          (fun _ ↦ TauCeti.realPart V b) y -
        mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.imaginaryPart V a)
          (fun _ ↦ TauCeti.imaginaryPart V b) y = 0
      rw [mlieBracket_const_model_space (𝕜 := ℝ) (F := V),
        mlieBracket_const_model_space (𝕜 := ℝ) (F := V), sub_self]
    · rw [TauCeti.imaginaryPart_complexMlieBracket, map_zero]
      change mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.realPart V a)
          (fun _ ↦ TauCeti.imaginaryPart V b) y +
        mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.imaginaryPart V a)
          (fun _ ↦ TauCeti.realPart V b) y = 0
      rw [mlieBracket_const_model_space (𝕜 := ℝ) (F := V),
        mlieBracket_const_model_space (𝕜 := ℝ) (F := V), add_zero]
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  let uV : ℂ ⊗[ℝ] V := u
  let vV : ℂ ⊗[ℝ] V := v
  let wV : ℂ ⊗[ℝ] V := w
  change cov.curvatureTensor x (C uV x) (C vV x) (C wV x) = 0
  rw [cov.curvatureTensor_apply x (hC uV) (hC vV) (hC wV),
    ComplexConnection.curvatureOperator_apply,
    show (fun y : V ↦ cov (C wV) y (C vV y)) = C 0 from
      funext fun y ↦ leviCivitaConnection_eq_zero_of_const g hconst wV y (C vV y),
    show (fun y : V ↦ cov (C wV) y (C uV y)) = C 0 from
      funext fun y ↦ leviCivitaConnection_eq_zero_of_const g hconst wV y (C uV y),
    hbr uV vV x, map_zero, leviCivitaConnection_eq_zero_of_const g hconst 0 x (C uV x),
    leviCivitaConnection_eq_zero_of_const g hconst 0 x (C vV x)]
  simp

private theorem isConstantSectionalCurvature_zero_of_const {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : ComplexMetric 𝓘(ℝ, V) V)
    (hconst : ∀ x y u v, g x u v = g y u v) :
    g.IsConstantSectionalCurvature 0 := by
  intro x u v _
  rw [sectionalCurvature_apply, curvatureTensor_eq_zero_of_const g hconst x]
  simp

theorem const_curvatureTensor_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℂ) (hsymm : ∀ u v, B u v = B v u)
    (hnd : (LinearMap.BilinMap.liftBaseChange ℂ B.toLinearMap₁₂).Nondegenerate) (x : V) :
    (const B hsymm hnd).leviCivitaConnection.curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_const (const B hsymm hnd)
    (fun x y u v ↦ (const_apply B hsymm hnd x u v).trans (const_apply B hsymm hnd y u v).symm) x

theorem const_isConstantSectionalCurvature_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℂ)
    (hsymm : ∀ u v, B u v = B v u)
    (hnd : (LinearMap.BilinMap.liftBaseChange ℂ B.toLinearMap₁₂).Nondegenerate) :
    (const B hsymm hnd).IsConstantSectionalCurvature 0 :=
  isConstantSectionalCurvature_zero_of_const (const B hsymm hnd)
    (fun x y u v ↦ (const_apply B hsymm hnd x u v).trans (const_apply B hsymm hnd y u v).symm)

theorem minkowski2Witness_isConstantSectionalCurvature_zero :
    minkowski2Witness.IsConstantSectionalCurvature 0 :=
  isConstantSectionalCurvature_zero_of_const minkowski2Witness
    (fun x y u v ↦ (minkowski2Witness_apply x u v).trans (minkowski2Witness_apply y u v).symm)

theorem nonreal2Witness_isConstantSectionalCurvature_zero :
    nonreal2Witness.IsConstantSectionalCurvature 0 :=
  isConstantSectionalCurvature_zero_of_const nonreal2Witness
    (fun x y u v ↦ (nonreal2Witness_apply x u v).trans (nonreal2Witness_apply y u v).symm)

end RealAndFlat

end ComplexMetric

end Manifold

end
