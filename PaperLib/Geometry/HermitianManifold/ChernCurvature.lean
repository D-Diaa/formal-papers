/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.HermitianManifold.HermitianHolomorphicBundles
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Form
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.Two
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Sets.Opens
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis

/-!
# Chern Curvature and the First Chern `(1, 1)`-Form

Under standard Lean axioms, this module develops the Chern curvature theory of finite-rank smooth
Hermitian holomorphic vector bundles `(V, h, hI)` over smooth Hausdorff finite-dimensional complex
manifolds `M` modelled without boundary on `E`:

1. **Chern curvature operator, smooth curvature `2`-form, `(1, 1)`-bidegree, and second Bianchi**:
   pointwise `ℂ`-linear curvature endomorphism `chernCurvatureOp` and smooth bundle-valued `2`-form
   `chernCurvatureForm`, skew-Hermitianness `chernCurvatureOp_skewHermitian`, pure `(1, 1)`-bidegree
   / `J`-invariance `chernCurvatureOp_J_invariant` (from `∂̄_V² = 0` and integrability of
   `ofComplexManifold E M`), and the differential second Bianchi identities
   `secondBianchi_chernCurvature_commutator`, `secondBianchi_chernCurvature`, and
   `exteriorCovariantDerivativeTwo_chernCurvatureForm`.
2. **Real closed first Chern `(1, 1)`-form and Gaussian line-bundle witness**:
   vanishing real part of `tr_ℂ Θ(V, h)` (`re_trace_chernCurvatureOp`), smooth real `(1, 1)`-form
   `firstChernForm` representing `(i / 2π) tr_ℂ Θ(V, h)`, `isRealOneOne_firstChernForm`,
   `d`-closedness `isClosed_firstChernForm` proved from the second Bianchi identity, and the
   explicit Gaussian Hermitian metric `gaussianTrivialLineBundleMetric` (`e^{-|z|²}`) on
   `Bundle.Trivial ℂ ℂ` over `ℂ` whose `firstChernForm` equals `π⁻¹ • complexPlaneKahlerForm` and
   is Kähler (`isKahler_firstChernForm_gaussianTrivialLineBundle`).

## Main declarations

- `HermitianManifold.chernCurvatureOp`, `HermitianManifold.chernCurvatureForm`,
  `HermitianManifold.chernCurvatureOp_skewHermitian`,
  `HermitianManifold.chernCurvatureOp_zero_two_eq_zero`,
  `HermitianManifold.chernCurvatureOp_J_invariant`
- `HermitianManifold.secondBianchi_chernCurvature_commutator`,
  `HermitianManifold.secondBianchi_chernCurvature`,
  `HermitianManifold.exteriorCovariantDerivativeTwo_chernCurvatureForm`
- `HermitianManifold.firstChernForm`, `HermitianManifold.isRealOneOne_firstChernForm`,
  `HermitianManifold.isClosed_firstChernForm`, `HermitianManifold.gaussianTrivialLineBundleMetric`,
  `HermitianManifold.firstChernForm_gaussianTrivialLineBundleMetric`,
  `HermitianManifold.isKahler_firstChernForm_gaussianTrivialLineBundle`
-/

public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Module Set TauCeti
open TopologicalSpace VectorField
open scoped Bundle ComplexConjugate ContDiff InnerProductSpace Manifold Matrix
open scoped TauCeti.ComplexManifold Topology

open SmoothAlmostComplexStructure

namespace HermitianManifold

/-! ### 1. Chern Curvature Operator, Smooth Form, `(1, 1)`-Bidegree, and Second Bianchi -/

section ChernCurvature

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- Pointwise **Chern curvature operator** `Θ(V, h)_x(u, v) : V x →ₗ[ℂ] V x` of the canonical
Chern connection `chernConnection E F V h hI` at `x ∈ M`. -/
def chernCurvatureOp
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] (V x →ₗ[ℂ] V x) :=
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  TauCeti.curvatureComplexOp (chernConnection E F V h hI) x

/-- Definitional formula for `HermitianManifold.chernCurvatureOp`. -/
theorem chernCurvatureOp_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    chernCurvatureOp E F V h hI x =
      (let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) :=
         contMDiffVectorBundle_restrictScalars_real E F V
       TauCeti.curvatureComplexOp (chernConnection E F V h hI) x) := by rfl

/-- Pointwise evaluation of `chernCurvatureOp` agrees with `curvatureTensor` of
`chernConnection`. -/
@[grind =]
theorem chernCurvatureOp_apply
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    chernCurvatureOp E F V h hI x u v w =
      (let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
       let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
       let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) :=
         contMDiffVectorBundle_restrictScalars_real E F V
       (chernConnection E F V h hI).curvatureTensor x u v w) := by
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  exact TauCeti.curvatureComplexOp_apply_of_isComplexConnection
    (isComplexConnection_chernConnection E F V h hI) x u v w

/-- On smooth vector fields `X, Y` and a smooth section `σ`, `chernCurvatureOp` evaluates to
`(chernConnection E F V h hI).curvatureOperator X Y σ x`. -/
theorem chernCurvatureOp_curvatureOperator
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {σ : Π y : M, V y}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hσ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ)) (x : M) :
    chernCurvatureOp E F V h hI x (X x) (Y x) (σ x) =
      (chernConnection E F V h hI).curvatureOperator X Y σ x := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  rw [chernCurvatureOp_apply, (chernConnection E F V h hI).curvatureTensor_apply x hX hY hσ]

/-- Skew-symmetry of `chernCurvatureOp` in its two tangent arguments. -/
theorem chernCurvatureOp_antisymm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    chernCurvatureOp E F V h hI x v u = -chernCurvatureOp E F V h hI x u v := by
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  exact TauCeti.curvatureComplexOp_antisymm (chernConnection E F V h hI) x u v

/-- `chernCurvatureOp` vanishes on repeated tangent vectors. -/
@[simp]
theorem chernCurvatureOp_self
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    chernCurvatureOp E F V h hI x u u = 0 := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  ext w; rw [chernCurvatureOp_apply]; dsimp only
  rw [(chernConnection E F V h hI).curvatureTensor_self]; rfl

/-- Complex-linearity of `chernCurvatureOp` on fibers `V x`. -/
theorem chernCurvatureOp_smul
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (c : ℂ) (w : V x) :
    chernCurvatureOp E F V h hI x u v (c • w) = c • chernCurvatureOp E F V h hI x u v w :=
  (chernCurvatureOp E F V h hI x u v).map_smul c w

/-- Smooth endomorphism-valued **Chern curvature `2`-form** `Θ(V, h)` of `(V, h, hI)`, packaged in
`TauCeti.CurvatureForm 𝓘(ℝ, E) F V`. -/
def chernCurvatureForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    TauCeti.CurvatureForm 𝓘(ℝ, E) F V :=
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  (chernConnection E F V h hI).curvatureForm

/-- Definitional formula for `HermitianManifold.chernCurvatureForm`. -/
theorem chernCurvatureForm_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    chernCurvatureForm E F V h hI =
      (let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
       let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
       let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) :=
         contMDiffVectorBundle_restrictScalars_real E F V
       let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
       (chernConnection E F V h hI).curvatureForm) := by rfl

/-- Ordered-pair evaluation of `chernCurvatureForm` agrees fiberwise with `chernCurvatureOp`. -/
@[grind =]
theorem chernCurvatureForm_eval₂
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    (chernCurvatureForm E F V h hI).eval₂ x u v w =
      chernCurvatureOp E F V h hI x u v w := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  rw [chernCurvatureForm_def, SmoothBundleForm.eval₂_apply,
    (chernConnection E F V h hI).curvatureForm_apply, chernCurvatureOp_apply]
  rfl

/-- **Skew-Hermitianness of the Chern curvature operator**: for all `u, v ∈ T_x M` and
`w₁, w₂ ∈ V x`, `⟨Θ_x(u, v) w₁, w₂⟩_h + ⟨w₁, Θ_x(u, v) w₂⟩_h = 0`. -/
theorem chernCurvatureOp_skewHermitian
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    hermitianInner h hI x (chernCurvatureOp E F V h hI x u v w₁) w₂ +
      hermitianInner h hI x w₁ (chernCurvatureOp E F V h hI x u v w₂) = 0 := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) F ∞ w₁
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) F ∞ w₂
  let cov := chernConnection E F V h hI
  have hf2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 (fun y ↦ hermitianInner h hI y (σ y) (τ y)) x :=
    ((contMDiff_hermitianInner h hI le_rfl hσ hτ).of_le (m := 2) (by simp)).contMDiffAt
  have hcomm := mvfderiv_mlieBracket (𝕜 := ℝ) (I := 𝓘(ℝ, E)) (F := ℂ) (n := 2) hf2
    (by rw [minSmoothness_of_isRCLikeNormedField])
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have hd2 {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A))
      (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% B)) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ hermitianInner h hI z (σ z) (τ z)) y
        (B y)) x (A x) =
      hermitianInner h hI x (cov (fun y ↦ cov σ y (B y)) x (A x)) (τ x) +
        hermitianInner h hI x (cov σ x (B x)) (cov τ x (A x)) +
        (hermitianInner h hI x (cov σ x (A x)) (cov τ x (B x)) +
          hermitianInner h hI x (σ x) (cov (fun y ↦ cov τ y (B y)) x (A x))) := by
    have hBσ := cov.contMDiff_apply hB hσ
    have hBτ := cov.contMDiff_apply hB hτ
    have hfun : (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ hermitianInner h hI z (σ z) (τ z)) y (B y)) =
        (fun y ↦ hermitianInner h hI y (cov σ y (B y)) (τ y)) +
          fun y ↦ hermitianInner h hI y (σ y) (cov τ y (B y)) :=
      funext fun y ↦ mvfderiv_hermitianInner_chernConnection E F V h hI
        (hσ.mdifferentiable (by simp) y) (hτ.mdifferentiable (by simp) y) (B y)
    rw [hfun, mvfderiv_add
      ((contMDiff_hermitianInner h hI le_rfl hBσ hτ).mdifferentiable (by simp) x)
      ((contMDiff_hermitianInner h hI le_rfl hσ hBτ).mdifferentiable (by simp) x),
      add_apply,
      mvfderiv_hermitianInner_chernConnection E F V h hI
        (hBσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x) (A x),
      mvfderiv_hermitianInner_chernConnection E F V h hI
        (hσ.mdifferentiable (by simp) x) (hBτ.mdifferentiable (by simp) x) (A x)]
  rw [mvfderiv_hermitianInner_chernConnection E F V h hI
      (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x)
      (mlieBracket 𝓘(ℝ, E) X Y x),
    hd2 hX hY, hd2 hY hX] at hcomm
  rw [chernCurvatureOp_curvatureOperator E F V h hI hX hY hσ x,
    chernCurvatureOp_curvatureOperator E F V h hI hX hY hτ x,
    curvatureOperator_apply, curvatureOperator_apply,
    hermitianInner_sub_left, hermitianInner_sub_left,
    hermitianInner_sub_right, hermitianInner_sub_right]
  linear_combination -hcomm

/-- Skew-adjointness of `chernCurvatureOp` in equality form. -/
theorem hermitianInner_chernCurvatureOp_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    hermitianInner h hI x (chernCurvatureOp E F V h hI x u v w₁) w₂ =
      -hermitianInner h hI x w₁ (chernCurvatureOp E F V h hI x u v w₂) :=
  eq_neg_of_add_eq_zero_left (chernCurvatureOp_skewHermitian E F V h hI x u v w₁ w₂)

/-- For every `u, v ∈ T_x M` and `w ∈ V x`, `⟨w, i • Θ_x(u, v) w⟩_h` is real (zero imaginary
part). -/
theorem im_hermitianInner_I_smul_chernCurvatureOp_self
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    (hermitianInner h hI x w (Complex.I • chernCurvatureOp E F V h hI x u v w)).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    rw [hermitianInner_smul_right, map_mul, Complex.conj_I, hermitianInner_conj_symm,
      hermitianInner_chernCurvatureOp_left]; ring

/-- Vanishing of the `(0, 2)`-part of `chernCurvatureOp`, proved from `(∇^{Ch})^{0,1} = ∂̄_V` on a
local holomorphic frame and integrability (`nijenhuis = 0`) of `ofComplexManifold E M`. -/
theorem chernCurvatureOp_zero_two_eq_zero
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (chernCurvatureOp E F V h hI x u v -
      chernCurvatureOp E F V h hI x (ofComplexManifold E M x u) (ofComplexManifold E M x v)) +
      Complex.I • (chernCurvatureOp E F V h hI x (ofComplexManifold E M x u) v +
        chernCurvatureOp E F V h hI x u (ofComplexManifold E M x v)) = 0 := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let J := ofComplexManifold E M
  let cov := chernConnection E F V h hI
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  let frame := e.localFrame b
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  have hjX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ J y (X y))) :=
    J.contMDiff_apply (b := id) hX
  have hjY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ J y (Y y))) :=
    J.contMDiff_apply (b := id) hY
  have hbasis_zero (i : Fin (Module.finrank ℂ F)) :
      ((chernCurvatureOp E F V h hI x (X x) (Y x) -
        chernCurvatureOp E F V h hI x (J x (X x)) (J x (Y x))) +
        Complex.I • (chernCurvatureOp E F V h hI x (J x (X x)) (Y x) +
          chernCurvatureOp E F V h hI x (X x) (J x (Y x)))) (frame i x) = 0 := by
    have hfr_real : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame i)) e.baseSet := by
      simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
        (hframe.contMDiffOn i).restrictScalars ℝ
    have hcurv {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
        (hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A))
        (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% B)) :
        chernCurvatureOp E F V h hI x (A x) (B x) (frame i x) =
          cov.curvatureOperator A B (frame i) x := by
      rw [chernCurvatureOp_apply]
      exact cov.curvatureTensor_apply_of_contMDiffOn x e.open_baseSet hx
        hA.contMDiffOn hB.contMDiffOn hfr_real
    have h10_on {y : M} (hy : y ∈ e.baseSet) (w : TangentSpace 𝓘(ℝ, E) y) :
        cov (frame i) y (J y w) = Complex.I • cov (frame i) y w :=
      isOneZeroForm_iff.mp (isOneZeroForm_chernConnection_of_mdifferentiableAt E F V h hI
        ((hframe.contMDiffAt e.open_baseSet hy i).mdifferentiableAt (by simp))) w
    have hzero_on (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y)
        (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z))
        (W : TangentSpace 𝓘(ℝ, E) x) :
        cov (fun y ↦ cov (frame i) y (Z y)) x W +
          Complex.I • cov (fun y ↦ cov (frame i) y (J y (Z y))) x W = 0 := by
      have hCov := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
      have hcov_fr : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] F)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (cov (frame i) y)) e.baseSet :=
        hCov.contMDiff (by simpa using hfr_real)
      have hZσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
          (T% (fun y ↦ cov (frame i) y (Z y))) x :=
        ((hcov_fr.clm_bundle_apply hZ.contMDiffOn).contMDiffAt
          (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
      have hjZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ J y (Z y))) :=
        J.contMDiff_apply (b := id) hZ
      have hjZσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
          (T% (fun y ↦ cov (frame i) y (J y (Z y)))) x :=
        ((hcov_fr.clm_bundle_apply hjZ.contMDiffOn).contMDiffAt
          (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
      have hev : ∀ᶠ y in 𝓝 x,
          (fun y ↦ cov (frame i) y (Z y) + Complex.I • cov (frame i) y (J y (Z y))) y =
            (0 : Π y : M, V y) y := by
        filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
        dsimp only [Pi.zero_apply]
        rw [h10_on hy (Z y), smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
      have hsum_diff : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
          (T% ((fun y ↦ cov (frame i) y (Z y)) +
            Complex.I • fun y ↦ cov (frame i) y (J y (Z y)))) x :=
        mdifferentiableAt_add_section hZσ (hjZσ.const_smul_section Complex.I)
      have h0 := congrArg (fun L ↦ L W)
        ((cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsum_diff
          (mdifferentiableAt_zeroSection ℝ _) Filter.univ_mem hev).trans
          (cov.isCovariantDerivativeOnUniv.zero (x := x) trivial))
      rw [cov.isCovariantDerivativeOnUniv.add hZσ (hjZσ.const_smul_section Complex.I),
        (isComplexConnection_chernConnection E F V h hI).complex_I_smul hjZσ] at h0
      simpa only [add_apply, smul_apply, zero_apply] using h0
    have hnij : mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x -
        mlieBracket 𝓘(ℝ, E) X Y x -
        J x (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) Y x) -
        J x (mlieBracket 𝓘(ℝ, E) X (fun y ↦ J y (Y y)) x) = 0 := by
      have hN := J.nijenhuis_apply (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
      rw [nijenhuis_ofComplexManifold] at hN
      simpa using hN.symm
    have hbr : cov (frame i) x (mlieBracket 𝓘(ℝ, E) X Y x -
          mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x) +
        Complex.I • cov (frame i) x (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) Y x +
          mlieBracket 𝓘(ℝ, E) X (fun y ↦ J y (Y y)) x) = 0 := by
      have hbe : mlieBracket 𝓘(ℝ, E) X Y x -
          mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x =
        -(J x (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) Y x +
          mlieBracket 𝓘(ℝ, E) X (fun y ↦ J y (Y y)) x)) := by
        change _ = -(J.toEndomorphism x _)
        rw [map_add]
        calc mlieBracket 𝓘(ℝ, E) X Y x -
              mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x
            = (mlieBracket 𝓘(ℝ, E) X Y x -
                mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x) +
              (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x -
                mlieBracket 𝓘(ℝ, E) X Y x -
                J.toEndomorphism x (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) Y x) -
                J.toEndomorphism x (mlieBracket 𝓘(ℝ, E) X (fun y ↦ J y (Y y)) x)) := by
              rw [hnij, add_zero]
          _ = -(J.toEndomorphism x (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) Y x) +
                J.toEndomorphism x (mlieBracket 𝓘(ℝ, E) X (fun y ↦ J y (Y y)) x)) := by abel
      rw [hbe, map_neg, h10_on hx, neg_add_cancel]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      hcurv hX hY, hcurv hjX hjY, hcurv hjX hY, hcurv hX hjY, curvatureOperator_apply]
    have hY1 : cov (fun y ↦ cov (frame i) y (Y y)) x (X x) =
        -(Complex.I • cov (fun y ↦ cov (frame i) y (J y (Y y))) x (X x)) :=
      eq_neg_of_add_eq_zero_left (hzero_on Y hY (X x))
    have hY2 : cov (fun y ↦ cov (frame i) y (J y (Y y))) x (J x (X x)) =
        Complex.I • cov (fun y ↦ cov (frame i) y (Y y)) x (J x (X x)) := by
      have h0 := congrArg (Complex.I • ·) (hzero_on Y hY (J x (X x)))
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero,
        ← sub_eq_add_neg, sub_eq_zero] at h0
      exact h0.symm
    have hX1 : cov (fun y ↦ cov (frame i) y (X y)) x (Y x) =
        -(Complex.I • cov (fun y ↦ cov (frame i) y (J y (X y))) x (Y x)) :=
      eq_neg_of_add_eq_zero_left (hzero_on X hX (Y x))
    have hX2 : cov (fun y ↦ cov (frame i) y (J y (X y))) x (J x (Y x)) =
        Complex.I • cov (fun y ↦ cov (frame i) y (X y)) x (J x (Y x)) := by
      have h0 := congrArg (Complex.I • ·) (hzero_on X hX (J x (Y x)))
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero,
        ← sub_eq_add_neg, sub_eq_zero] at h0
      exact h0.symm
    have hmap_sub := (cov (frame i) x).map_sub (mlieBracket 𝓘(ℝ, E) X Y x)
      (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x)
    have hmap_add := (cov (frame i) x).map_add (mlieBracket 𝓘(ℝ, E) (fun y ↦ J y (X y)) Y x)
      (mlieBracket 𝓘(ℝ, E) X (fun y ↦ J y (Y y)) x)
    rw [hmap_sub, hmap_add] at hbr
    rw [hY1, hY2, hX1, hX2]
    dsimp only [J] at hbr ⊢
    simp only [smul_add, smul_sub] at hbr ⊢
    have hneg := congrArg Neg.neg hbr
    rw [neg_zero] at hneg
    rw [← hneg]
    abel
  refine LinearMap.ext fun w ↦ ?_
  rw [← (hframe.toBasisAt hx).sum_repr w, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LinearMap.map_smul, hframe.toBasisAt_coe hx, hbasis_zero i, smul_zero]

/-- **Pure `(1, 1)`-bidegree (`J`-invariance) of the Chern curvature operator**:
`Θ_x(J_x u, J_x v) = Θ_x(u, v)` for all `x ∈ M` and `u, v ∈ T_x M`. -/
theorem chernCurvatureOp_J_invariant
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    chernCurvatureOp E F V h hI x (ofComplexManifold E M x u) (ofComplexManifold E M x v) =
      chernCurvatureOp E F V h hI x u v := by
  let Jx := ofComplexManifold E M x
  let Ω := chernCurvatureOp E F V h hI x
  have hB : Ω (Jx u) v + Ω u (Jx v) = Ω (Jx u) v - Ω (Jx (Jx u)) (Jx v) := by
    have hJJ : Jx (Jx u) = -u := (ofComplexManifold E M).apply_apply x u
    rw [hJJ, map_neg, LinearMap.neg_apply, sub_neg_eq_add]
  have hpair (a b : V x →ₗ[ℂ] V x)
      (ha : ∀ ξ η, hermitianInner h hI x (a ξ) η = -hermitianInner h hI x ξ (a η))
      (hb : ∀ ξ η, hermitianInner h hI x (b ξ) η = -hermitianInner h hI x ξ (b η))
      (hplus : ∀ η, a η + Complex.I • b η = 0) (ξ : V x) : a ξ = 0 ∧ b ξ = 0 := by
    set η := a ξ - Complex.I • b ξ
    have h0 : hermitianInner h hI x (a η + Complex.I • b η) ξ = 0 := by
      rw [hplus η, hermitianInner_zero_left]
    rw [hermitianInner_add_left, hermitianInner_smul_left, Complex.conj_I, ha η ξ, hb η ξ] at h0
    have hself : hermitianInner h hI x η (a ξ - Complex.I • b ξ) = 0 := by
      rw [hermitianInner_sub_right, hermitianInner_smul_right]; linear_combination -h0
    have hη : η = 0 := (hermitianInner_self_eq_zero h hI x η).mp hself
    have ha2 : (2 : ℂ) • a ξ = 0 := by
      rw [show (2 : ℂ) • a ξ = (a ξ + Complex.I • b ξ) + η by simp only [η]; module,
        hplus ξ, hη, add_zero]
    have hb2 : (2 * Complex.I) • b ξ = 0 := by
      rw [show (2 * Complex.I) • b ξ = (a ξ + Complex.I • b ξ) - η by
        simp only [η]; rw [mul_smul]; module, hplus ξ, hη, sub_zero]
    exact ⟨(smul_eq_zero.mp ha2).resolve_left two_ne_zero,
      (smul_eq_zero.mp hb2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)⟩
  have hsub (p q : TangentSpace 𝓘(ℝ, E) x) (ξ η : V x) :
      hermitianInner h hI x ((Ω p q - Ω (Jx p) (Jx q)) ξ) η =
        -hermitianInner h hI x ξ ((Ω p q - Ω (Jx p) (Jx q)) η) := by
    dsimp only [Ω]
    simp only [LinearMap.sub_apply, hermitianInner_sub_left, hermitianInner_sub_right]
    rw [hermitianInner_chernCurvatureOp_left, hermitianInner_chernCurvatureOp_left]; ring
  have h02 := LinearMap.congr_fun (chernCurvatureOp_zero_two_eq_zero E F V h hI x u v)
  have hres := fun ξ ↦ hpair (Ω u v - Ω (Jx u) (Jx v)) (Ω (Jx u) v - Ω (Jx (Jx u)) (Jx v))
    (hsub u v) (hsub (Jx u) v) (fun η ↦ by simpa [← hB, Jx, Ω] using h02 η) ξ
  exact (sub_eq_zero.mp (LinearMap.ext fun ξ ↦ (hres ξ).1)).symm

/-- Anti-commutation `Θ_x(J_x u, v) + Θ_x(u, J_x v) = 0` of the `(1, 1)` Chern curvature
operator with `ofComplexManifold E M`. -/
theorem chernCurvatureOp_J_left_add_J_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    chernCurvatureOp E F V h hI x (ofComplexManifold E M x u) v +
      chernCurvatureOp E F V h hI x u (ofComplexManifold E M x v) = 0 := by
  have h1 := chernCurvatureOp_J_invariant E F V h hI x u (ofComplexManifold E M x v)
  rw [(ofComplexManifold E M).apply_apply x v, map_neg] at h1
  rw [add_comm]
  exact add_eq_zero_iff_eq_neg.mpr h1.symm

/-- Moving `J_x` from the first tangent slot to the second negates `chernCurvatureOp`. -/
theorem chernCurvatureOp_J_left_eq
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    chernCurvatureOp E F V h hI x (ofComplexManifold E M x u) v =
      -chernCurvatureOp E F V h hI x u (ofComplexManifold E M x v) :=
  eq_neg_of_add_eq_zero_left (chernCurvatureOp_J_left_add_J_right E F V h hI x u v)

/-- For every `u ∈ T_x M`, the fiber endomorphism `i • Θ_x(u, J_x u)` is Hermitian with respect to
`hermitianInner h hI x`. -/
theorem hermitianInner_I_smul_chernCurvatureOp_J_symm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    hermitianInner h hI x
        (Complex.I • chernCurvatureOp E F V h hI x u (ofComplexManifold E M x u) w₁) w₂ =
      hermitianInner h hI x w₁
        (Complex.I • chernCurvatureOp E F V h hI x u (ofComplexManifold E M x u) w₂) := by
  rw [hermitianInner_smul_left, Complex.conj_I, hermitianInner_chernCurvatureOp_left,
    hermitianInner_smul_right]; ring

omit [T2Space M] in
/-- **Torsion-independent second Bianchi identity** for `chernConnection E F V h hI`: the cyclic sum
of `[∇^{Ch}_X, R(Y, Z)] σ + R(X, [Y, Z]) σ` vanishes for all smooth vector fields `X, Y, Z` and
smooth sections `σ`. -/
theorem secondBianchi_chernCurvature_commutator
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y} {σ : Π y : M, V y}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hσ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ)) (x : M) :
    let cov := chernConnection E F V h hI
    (cov (cov.curvatureOperator Y Z σ) x (X x) -
        cov.curvatureOperator Y Z (fun y ↦ cov σ y (X y)) x +
        cov.curvatureOperator X (mlieBracket 𝓘(ℝ, E) Y Z) σ x) +
      (cov (cov.curvatureOperator Z X σ) x (Y x) -
        cov.curvatureOperator Z X (fun y ↦ cov σ y (Y y)) x +
        cov.curvatureOperator Y (mlieBracket 𝓘(ℝ, E) Z X) σ x) +
      (cov (cov.curvatureOperator X Y σ) x (Z x) -
        cov.curvatureOperator X Y (fun y ↦ cov σ y (Z y)) x +
        cov.curvatureOperator Z (mlieBracket 𝓘(ℝ, E) X Y) σ x) = 0 := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact (chernConnection E F V h hI).curvatureOperator_commutator_cyclic_eq_zero hX hY hZ hσ x

omit [T2Space M] in
/-- **Differential second Bianchi identity** `(∇_X Θ)(Y, Z) + (∇_Y Θ)(Z, X) + (∇_Z Θ)(X, Y) = 0`
for `chernConnection E F V h hI` with respect to any smooth torsion-free tangent connection
`covT`. -/
theorem secondBianchi_chernCurvature
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    [ContMDiffCovariantDerivative covT ∞] (ht : covT.IsTorsionFree)
    {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y} {σ : Π y : M, V y}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hσ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ)) (x : M) :
    let cov := chernConnection E F V h hI
    (cov (cov.curvatureOperator Y Z σ) x (X x) -
        cov.curvatureOperator (fun y ↦ covT Y y (X y)) Z σ x -
        cov.curvatureOperator Y (fun y ↦ covT Z y (X y)) σ x -
        cov.curvatureOperator Y Z (fun y ↦ cov σ y (X y)) x) +
      (cov (cov.curvatureOperator Z X σ) x (Y x) -
        cov.curvatureOperator (fun y ↦ covT Z y (Y y)) X σ x -
        cov.curvatureOperator Z (fun y ↦ covT X y (Y y)) σ x -
        cov.curvatureOperator Z X (fun y ↦ cov σ y (Y y)) x) +
      (cov (cov.curvatureOperator X Y σ) x (Z x) -
        cov.curvatureOperator (fun y ↦ covT X y (Z y)) Y σ x -
        cov.curvatureOperator X (fun y ↦ covT Y y (Z y)) σ x -
        cov.curvatureOperator X Y (fun y ↦ cov σ y (Z y)) x) = 0 := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact (chernConnection E F V h hI).covariantDerivative_curvatureOperator_cyclic_eq_zero
    covT ht hX hY hZ hσ x

/-- **Exterior covariant Bianchi identity `d_{∇^{Ch}} Θ(V, h) = 0`** on `chernCurvatureForm`. -/
theorem exteriorCovariantDerivativeTwo_chernCurvatureForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)) :
    (let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
     let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
     let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) :=
       contMDiffVectorBundle_restrictScalars_real E F V
     let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
     ((chernConnection E F V h hI).hom (chernConnection E F V h hI)).exteriorCovariantDerivativeTwo
       covT (chernCurvatureForm E F V h hI) = 0) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  exact (chernConnection E F V h hI).exteriorCovariantDerivativeTwo_curvatureForm covT

/-! ### 2. Real Closed First Chern `(1, 1)`-Form and Gaussian Line-Bundle Witness -/

/-- Because `chernCurvatureOp E F V h hI x u v` is skew-Hermitian on `(V x, hermitianInner)`, its
complex trace `LinearMap.trace ℂ (V x)` is purely imaginary (`re = 0`). -/
@[simp]
theorem re_trace_chernCurvatureOp
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x u v)).re = 0 := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (V x) := h.complexInnerProductSpace hI x
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  let b := stdOrthonormalBasis ℂ (V x)
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  have hentry (i : Fin (Module.finrank ℂ (V x))) :
      (LinearMap.toMatrix b.toBasis b.toBasis (chernCurvatureOp E F V h hI x u v) i i).re = 0 := by
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (chernCurvatureOp E F V h hI x u v) i i =
        inner ℂ (b i) (chernCurvatureOp E F V h hI x u v (b i)) := by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [hmat, inner_complexInnerProductSpace_eq_hermitianInner h hI]
    have hsk := chernCurvatureOp_skewHermitian E F V h hI x u v (b i) (b i)
    have hconj := hermitianInner_conj_symm h hI x (b i) (chernCurvatureOp E F V h hI x u v (b i))
    have him : (hermitianInner h hI x (b i) (chernCurvatureOp E F V h hI x u v (b i))).re = 0 := by
      have hre := congrArg Complex.re hsk
      have hcre := congrArg Complex.re hconj
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre hcre
      linarith
    exact him
  rw [Complex.re_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hentry i

/-- Smoothness of `y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (X y) (Y y))` for
smooth tangent vector fields `X, Y`. -/
theorem contMDiff_trace_chernCurvatureOp
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (X y) (Y y))) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let cov := chernConnection E F V h hI
  intro x₀
  let e := trivializationAt F V x₀
  let b := Module.finBasis ℂ F
  let frame := e.localFrame b
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  let coordCLM (i : Fin (Module.finrank ℂ F)) : F →L[ℝ] ℂ :=
    (b.coord i).toContinuousLinearMap.restrictScalars ℝ
  have hterm_smooth (i : Fin (Module.finrank ℂ F)) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ coordCLM i (e ⟨y, cov.curvatureOperator X Y (frame i) y⟩).2) e.baseSet := by
    have hfr_real : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame i)) e.baseSet := by
      simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
        (hframe.contMDiffOn i).restrictScalars ℝ
    have hR : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (T% (cov.curvatureOperator X Y (frame i))) e.baseSet := by
      have hCov := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
      have hD {A : Π y : M, TangentSpace 𝓘(ℝ, E) y} {σ : Π y : M, V y}
          (hA : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A) e.baseSet)
          (hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) e.baseSet) :
          ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ cov σ y (A y))) e.baseSet :=
        (hCov.contMDiff (by simpa using hσ)).clm_bundle_apply hA
      have h1 := hD hX.contMDiffOn (hD hY.contMDiffOn hfr_real)
      have h2 := hD hY.contMDiffOn (hD hX.contMDiffOn hfr_real)
      have h3 := hD (contMDiff_mlieBracket hX hY).contMDiffOn hfr_real
      exact ((h1.sub_section h2).sub_section h3).congr fun y _ ↦
        congrArg (TotalSpace.mk' F y) (curvatureOperator_apply cov X Y (frame i) y)
    exact (coordCLM i).contMDiff.comp_contMDiffOn
      ((e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp hR)
  have hsum := (contMDiffOn_finsetSum fun i (_ : i ∈ Finset.univ) ↦ hterm_smooth i).contMDiffAt
    (e.open_baseSet.mem_nhds hx₀)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
  have hfr_real (i) : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame i)) e.baseSet := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (hframe.contMDiffOn i).restrictScalars ℝ
  rw [LinearMap.trace_eq_matrix_trace ℂ (e.basisAt b hy), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
    show (e.basisAt b hy) i = frame i y from (e.localFrame_apply_of_mem_baseSet b hy).symm,
    chernCurvatureOp_apply,
    cov.curvatureTensor_apply_of_contMDiffOn y e.open_baseSet hy
      hX.contMDiffOn hY.contMDiffOn (hfr_real i),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓘(ℂ, E)) b hy
      (cov.curvatureOperator X Y (frame i))]
  exact e.localFrameCoeff_eq_coeff (I := 𝓘(ℂ, E)) (b := b)
    (s := cov.curvatureOperator X Y (frame i)) hy

private def firstChernBilin
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ
        (fun u v ↦ -(2 * Real.pi)⁻¹ *
          (LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x u v)).im)
        (fun u₁ u₂ v ↦ by simp only [LinearMap.add_apply, map_add, Complex.add_im]; ring)
        (fun c u v ↦ by
          have hsmul : chernCurvatureOp E F V h hI x (c • u) v =
              (c : ℂ) • chernCurvatureOp E F V h hI x u v := by
            ext w; simp only [LinearMap.map_smul, LinearMap.smul_apply, ← algebraMap_smul ℂ c]; rfl
          rw [hsmul, map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, smul_eq_mul]; ring)
        (fun u v₁ v₂ ↦ by simp only [map_add, Complex.add_im]; ring)
        (fun c u v ↦ by
          have hsmul : chernCurvatureOp E F V h hI x u (c • v) =
              (c : ℂ) • chernCurvatureOp E F V h hI x u v := by
            ext w; simp only [LinearMap.map_smul, LinearMap.smul_apply, ← algebraMap_smul ℂ c]; rfl
          rw [hsmul, map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, smul_eq_mul]; ring)))

private def firstChernAlt
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  AlternatingMap.toContinuousAlternatingMap
    (LinearMap.IsAlt.toAlternatingMap
      (show (LinearMap.mk₂ ℝ
        (fun u v ↦ -(2 * Real.pi)⁻¹ *
          (LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x u v)).im)
        (fun _ _ _ ↦ by simp only [LinearMap.add_apply, map_add, Complex.add_im]; ring)
        (fun c u v ↦ by
          have hs : chernCurvatureOp E F V h hI x (c • u) v =
              (c : ℂ) • chernCurvatureOp E F V h hI x u v := by
            ext w; simp only [LinearMap.map_smul, LinearMap.smul_apply, ← algebraMap_smul ℂ c]; rfl
          rw [hs, map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [map_add, Complex.add_im]; ring)
        (fun c u v ↦ by
          have hs : chernCurvatureOp E F V h hI x u (c • v) =
              (c : ℂ) • chernCurvatureOp E F V h hI x u v := by
            ext w; simp only [LinearMap.map_smul, LinearMap.smul_apply, ← algebraMap_smul ℂ c]; rfl
          rw [hs, map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, smul_eq_mul]; ring)).IsAlt from
        fun u ↦ by simp))

/-- Smooth real **first Chern `(1, 1)`-form** `c₁(V, h) = (i / 2π) tr_ℂ Θ(V, h)` of `(V, h, hI)`,
whose ordered-pair evaluation is `-(1 / 2π) Im(tr_ℂ Θ_x(u, v))`. -/
def firstChernForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    SmoothTwoForm 𝓘(ℝ, E) M := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  refine ⟨firstChernAlt E F V h hI, TauCeti.mem_smoothBundleForms.mpr
    ((TauCeti.isSmoothBundleForm_def ∞ _).mpr fun x₀ ↦ ?_)⟩
  have hbilin : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ)
        x (firstChernBilin E F V h hI x)) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro X hX
    apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Y hY
    have htr := Complex.imCLM.contDiff.comp_contMDiff
      (contMDiff_trace_chernCurvatureOp E F V h hI hX hY)
    have hsc := (contMDiff_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ))
      (c := -(2 * Real.pi)⁻¹)).mul htr
    intro y₀
    rw [contMDiffAt_section_iff]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
    exact (hsc y₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [firstChernBilin, mul_inv_rev])
  exact TauCeti.contMDiffAt_continuousAlternatingMap_bundle_of_bilinear
    (E₂ := Bundle.Trivial M ℝ) (hbilin x₀) fun x v ↦ by
      simp [firstChernAlt, firstChernBilin]

/-- Pointwise evaluation of `HermitianManifold.firstChernForm`. -/
@[simp]
theorem firstChernForm_apply
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    (firstChernForm E F V h hI).1 x v =
      -(2 * Real.pi)⁻¹ *
        (LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x (v 0) (v 1))).im := by
  simp [firstChernForm, firstChernAlt]

/-- Ordered-pair evaluation of `firstChernForm`:
`c₁(V, h)_x(u, v) = -(2 * π)⁻¹ * (tr_ℂ Θ_x(u, v)).im = ((i / 2π) * tr_ℂ Θ_x(u, v)).re`. -/
@[grind =]
theorem firstChernForm_eval₂
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (firstChernForm E F V h hI).eval₂ x u v =
      -(2 * Real.pi)⁻¹ * (LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x u v)).im := by
  rw [SmoothBundleForm.eval₂_apply, firstChernForm_apply]; rfl

/-- Complex representation `(i / 2π) * tr_ℂ Θ_x(u, v) = (firstChernForm ... eval₂ x u v : ℂ)`. -/
theorem I_div_two_pi_mul_trace_chernCurvatureOp
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (Complex.I / (2 * Real.pi)) * LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x u v) =
      ((firstChernForm E F V h hI).eval₂ x u v : ℂ) := by
  set z := LinearMap.trace ℂ (V x) (chernCurvatureOp E F V h hI x u v)
  have hz : z = (z.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [re_trace_chernCurvatureOp, Complex.ofReal_zero, zero_add]
  rw [firstChernForm_eval₂, hz]
  apply Complex.ext
  · simp [div_eq_mul_inv]; ring
  · simp [div_eq_mul_inv]

/-- **Real `(1, 1)`-bidegree of `firstChernForm`**: `c₁(V, h)` is a smooth real `(1, 1)`-form on
`M`. -/
theorem isRealOneOne_firstChernForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    (firstChernForm E F V h hI).IsRealOneOne E := by
  rw [SmoothTwoForm.isRealOneOne_iff, SmoothTwoForm.invariant_iff]
  intro x u v
  rw [firstChernForm_eval₂, firstChernForm_eval₂, chernCurvatureOp_J_invariant]

/-- Directional derivative of `tr_ℂ Θ(Y, Z)` along a smooth vector field `X`: in any local frame
`hframe` around `x₀`, `d_X (tr_ℂ Θ(Y, Z))(x₀) = ∑_i e^i([∇^{Ch}_X, R(Y, Z)] e_i)(x₀)`. -/
theorem mvfderiv_trace_chernCurvatureOp
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z))
    {ι : Type*} [Fintype ι] {frame : ι → Π y : M, V y} {U : Set M}
    (hU : IsOpen U) (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    mvfderiv 𝓘(ℝ, E)
        (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Y y) (Z y))) x₀ (X x₀) =
      ∑ i : ι, hframe.coeff i x₀
        ((chernConnection E F V h hI)
          ((chernConnection E F V h hI).curvatureOperator Y Z (frame i)) x₀ (X x₀) -
          chernCurvatureOp E F V h hI x₀ (Y x₀) (Z x₀)
            ((chernConnection E F V h hI) (frame i) x₀ (X x₀))) := by
  classical
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  let cov := chernConnection E F V h hI
  have hfr_real (i : ι) : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame i)) U := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (hframe.contMDiffOn i).restrictScalars ℝ
  let A (k j : ι) (y : M) : ℂ := hframe.coeff k y (cov.curvatureOperator Y Z (frame j) y)
  have hR_smooth (j : ι) : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (T% (cov.curvatureOperator Y Z (frame j))) U := by
    have hCov := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hU
    have hD {A : Π y : M, TangentSpace 𝓘(ℝ, E) y} {σ : Π y : M, V y}
        (hA : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A) U)
        (hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) U) :
        ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ cov σ y (A y))) U :=
      (hCov.contMDiff (by simpa using hσ)).clm_bundle_apply hA
    have h1 := hD hY.contMDiffOn (hD hZ.contMDiffOn (hfr_real j))
    have h2 := hD hZ.contMDiffOn (hD hY.contMDiffOn (hfr_real j))
    have h3 := hD (contMDiff_mlieBracket hY hZ).contMDiffOn (hfr_real j)
    exact ((h1.sub_section h2).sub_section h3).congr fun y _ ↦
      congrArg (TotalSpace.mk' F y) (curvatureOperator_apply cov Y Z (frame j) y)
  have hA_smooth (k j : ι) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (A k j) U := by
    have hgram_eq (y : M) (hy : y ∈ U) :
        A k j y = ∑ i : ι, (holomorphicFrameGramMatrix h hI frame y)⁻¹ k i *
          hermitianInner h hI y (frame i y) (cov.curvatureOperator Y Z (frame j) y) := by
      have hexp := hframe.coeff_sum_eq (cov.curvatureOperator Y Z (frame j)) hy
      have hH_det : IsUnit (holomorphicFrameGramMatrix h hI frame y).det :=
        (det_holomorphicFrameGramMatrix_ne_zero h hI hframe hy).isUnit
      have hH_inv := Matrix.nonsing_inv_mul _ hH_det
      calc A k j y = ∑ m : ι, (1 : Matrix ι ι ℂ) k m * A m j y := by
            simp [Matrix.one_apply]
        _ = ∑ m : ι, (∑ i : ι, (holomorphicFrameGramMatrix h hI frame y)⁻¹ k i *
              holomorphicFrameGramMatrix h hI frame y i m) * A m j y := by
            simp_rw [← Matrix.mul_apply, hH_inv]
        _ = ∑ i : ι, (holomorphicFrameGramMatrix h hI frame y)⁻¹ k i *
              ∑ m : ι, A m j y * hermitianInner h hI y (frame i y) (frame m y) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, holomorphicFrameGramMatrix_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            ring
        _ = ∑ i : ι, (holomorphicFrameGramMatrix h hI frame y)⁻¹ k i *
              hermitianInner h hI y (frame i y) (cov.curvatureOperator Y Z (frame j) y) := by
            refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
            conv_rhs => rw [hexp]
            rw [hermitianInner_sum_right]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hermitianInner_smul_right]
    refine (contMDiffOn_finsetSum fun i _ ↦ ?_).congr fun y hy ↦ hgram_eq y hy
    have hinv := contMDiffOn_inv_holomorphicFrameGramMatrix_entry h hI hframe k i
    have hinn := contMDiffOn_hermitianInner h hI le_rfl (hfr_real i) (hR_smooth j)
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.comp_contMDiffOn
      (hinv.prodMk_space hinn)
  have hA_diff (k j : ι) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (A k j) x₀ :=
    ((hA_smooth k j).contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have htr_eq : (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Y y) (Z y)))
      =ᶠ[𝓝 x₀] fun y ↦ ∑ j : ι, A j j y := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    rw [LinearMap.trace_eq_matrix_trace ℂ (hframe.toBasisAt hy), Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hframe.toBasisAt_coe hy,
      chernCurvatureOp_apply,
      cov.curvatureTensor_apply_of_contMDiffOn y hU hy hY.contMDiffOn hZ.contMDiffOn (hfr_real j),
      ← hframe.coeff_apply_of_mem hy (cov.curvatureOperator Y Z (frame j)) j]
  have hmvf_tr : mvfderiv 𝓘(ℝ, E)
      (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Y y) (Z y))) x₀ (X x₀) =
      ∑ j : ι, mvfderiv 𝓘(ℝ, E) (A j j) x₀ (X x₀) := by
    rw [htr_eq.mvfderiv_eq]
    exact (congrArg (fun L ↦ L (X x₀))
      (TauCeti.mvfderiv_fun_sum (u := Finset.univ) fun j _ ↦ hA_diff j j)).trans
      (sum_apply Finset.univ _ (X x₀))
  have hexp_R (j : ι) : ∀ᶠ y in 𝓝 x₀,
      cov.curvatureOperator Y Z (frame j) y = (∑ k : ι, A k j • frame k) y := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    rw [Finset.sum_apply]
    exact hframe.coeff_sum_eq (cov.curvatureOperator Y Z (frame j)) hy
  have hterm_diff (k j : ι) : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (T% (A k j • frame k)) x₀ := by
    have hsec : A k j • frame k =
        (Complex.reCLM ∘ A k j) • frame k + (Complex.imCLM ∘ A k j) • (Complex.I • frame k) := by
      funext y
      change A k j y • frame k y =
        (A k j y).re • frame k y + (A k j y).im • (Complex.I • frame k y)
      rw [← algebraMap_smul ℂ (A k j y).re, ← algebraMap_smul ℂ (A k j y).im,
        Complex.coe_algebraMap, smul_smul, ← add_smul, Complex.re_add_im]
    have hfk := ((hfr_real k).contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)
    rw [hsec]
    exact mdifferentiableAt_add_section
      ((Complex.reCLM.mdifferentiableAt.comp x₀ (hA_diff k j)).smul_section hfk)
      ((Complex.imCLM.mdifferentiableAt.comp x₀ (hA_diff k j)).smul_section
        (hfk.const_smul_section Complex.I))
  have hcoeff_frame (k j : ι) :
      hframe.coeff j x₀ (frame k x₀) = if k = j then (1 : ℂ) else 0 := by
    rw [hframe.coeff_apply_of_mem hx₀ (frame k) j]
    rw [← hframe.toBasisAt_coe hx₀ k, Basis.repr_self, Finsupp.single_apply]
  have hcov_R (j : ι) :
      hframe.coeff j x₀ (cov (cov.curvatureOperator Y Z (frame j)) x₀ (X x₀)) =
        mvfderiv 𝓘(ℝ, E) (A j j) x₀ (X x₀) +
          ∑ k : ι, A k j x₀ * holomorphicFrameConnectionForm h hI hframe j k x₀ (X x₀) := by
    have hsum_d : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
        (T% (∑ k : ι, A k j • frame k)) x₀ := by
      simpa [Finset.sum_apply] using
        MDifferentiableAt.sum_section (s := Finset.univ) fun k _ ↦ hterm_diff k j
    have hR_d := ((hR_smooth j).contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hR_d hsum_d Filter.univ_mem
        (hexp_R j),
      TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv (mem_univ x₀)
        (fun k _ ↦ hterm_diff k j),
      sum_apply, map_sum]
    have hdiag : (∑ k : ι, mvfderiv 𝓘(ℝ, E) (A k j) x₀ (X x₀) *
        hframe.coeff j x₀ (frame k x₀)) = mvfderiv 𝓘(ℝ, E) (A j j) x₀ (X x₀) := by
      rw [Finset.sum_eq_single j]
      · rw [hcoeff_frame]; simp only [↓reduceIte, mul_one]
      · intro k _ hkj; rw [hcoeff_frame]; simp only [hkj, ↓reduceIte, mul_zero]
      · simp
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk := ((hfr_real k).contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)
    rw [leibniz_complex_chernConnection E F V h hI (hA_diff k j) hfk (X x₀), map_add,
      LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      holomorphicFrameConnectionForm_apply, add_comm]
  have hR_cov (j : ι) :
      hframe.coeff j x₀ (chernCurvatureOp E F V h hI x₀ (Y x₀) (Z x₀)
        (cov (frame j) x₀ (X x₀))) =
        ∑ k : ι, holomorphicFrameConnectionForm h hI hframe k j x₀ (X x₀) * A j k x₀ := by
    rw [chernConnection_frame_eq_sum h hI hframe hx₀ j (X x₀), map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, chernCurvatureOp_apply,
      cov.curvatureTensor_apply_of_contMDiffOn x₀ hU hx₀ hY.contMDiffOn hZ.contMDiffOn
        (hfr_real k)]
  rw [hmvf_tr]
  have hsub (j : ι) : hframe.coeff j x₀
      (cov (cov.curvatureOperator Y Z (frame j)) x₀ (X x₀) -
        chernCurvatureOp E F V h hI x₀ (Y x₀) (Z x₀) (cov (frame j) x₀ (X x₀))) =
      mvfderiv 𝓘(ℝ, E) (A j j) x₀ (X x₀) +
        (∑ k : ι, A k j x₀ * holomorphicFrameConnectionForm h hI hframe j k x₀ (X x₀)) -
        ∑ k : ι, holomorphicFrameConnectionForm h hI hframe k j x₀ (X x₀) * A j k x₀ := by
    rw [map_sub, hcov_R j, hR_cov j]
  have hsum_sub : (∑ i : ι, hframe.coeff i x₀
      (cov (cov.curvatureOperator Y Z (frame i)) x₀ (X x₀) -
        chernCurvatureOp E F V h hI x₀ (Y x₀) (Z x₀) (cov (frame i) x₀ (X x₀)))) =
      ((∑ j : ι, mvfderiv 𝓘(ℝ, E) (A j j) x₀ (X x₀)) +
        ∑ j : ι, ∑ k : ι, A k j x₀ * holomorphicFrameConnectionForm h hI hframe j k x₀ (X x₀)) -
        ∑ j : ι, ∑ k : ι, holomorphicFrameConnectionForm h hI hframe k j x₀ (X x₀) * A j k x₀ := by
    rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcomm : (∑ j : ι, ∑ k : ι,
        A k j x₀ * holomorphicFrameConnectionForm h hI hframe j k x₀ (X x₀)) =
      ∑ j : ι, ∑ k : ι,
        holomorphicFrameConnectionForm h hI hframe k j x₀ (X x₀) * A j k x₀ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum_sub, hcomm, add_sub_cancel_right]

/-- **`d`-closedness of the first Chern `(1, 1)`-form**: `firstChernForm E F V h hI` is closed in
the de Rham complex (`(firstChernForm E F V h hI).IsClosed`), proved directly from the second
Bianchi identity `secondBianchi_chernCurvature_commutator`. -/
theorem isClosed_firstChernForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    (firstChernForm E F V h hI).IsClosed := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro x₀
  ext v
  have hv_eq : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv_eq]
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 0)
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 1)
  obtain ⟨Z, hZ, hZx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 2)
  rw [← hXx, ← hYx, ← hZx,
    SmoothForm.mextDeriv_apply_two (φ := firstChernForm E F V h hI)
      (hX.mdifferentiable (by simp) x₀) (hY.mdifferentiable (by simp) x₀)
      (hZ.mdifferentiable (by simp) x₀)]
  let φ := firstChernForm E F V h hI
  have heval (A B : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
      (fun y ↦ φ.1 y ![A y, B y]) =
        fun y ↦ -(2 * Real.pi)⁻¹ *
          (LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (A y) (B y))).im :=
    funext fun y ↦ (SmoothBundleForm.eval₂_apply φ y (A y) (B y)).symm.trans
      (firstChernForm_eval₂ E F V h hI y (A y) (B y))
  have hmvf {A B C : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A))
      (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% B))
      (hC : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% C)) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ φ.1 y ![B y, C y]) x₀ (A x₀) =
        -(2 * Real.pi)⁻¹ * (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (B y) (C y)))
          x₀ (A x₀)).im := by
    have htr := (contMDiff_trace_chernCurvatureOp E F V h hI hB hC x₀).mdifferentiableAt (by simp)
    have him := Complex.imCLM.mdifferentiableAt.comp x₀ htr
    have hsm := mvfderiv_const_smul him (-(2 * Real.pi)⁻¹)
    rw [heval B C]
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ (-(2 * Real.pi)⁻¹) • ((Complex.imCLM ∘
      fun w ↦ LinearMap.trace ℂ (V w) (chernCurvatureOp E F V h hI w (B w) (C w))) y))
      x₀ (A x₀) = _
    rw [hsm, smul_apply, smul_eq_mul, Complex.imCLM.mvfderiv_comp_apply htr]
    rfl
  rw [hmvf hX hY hZ, hmvf hY hX hZ, hmvf hZ hX hY,
    ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply,
    firstChernForm_eval₂, firstChernForm_eval₂, firstChernForm_eval₂]
  have hswap_XZ : mvfderiv 𝓘(ℝ, E)
      (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (X y) (Z y))) x₀ (Y x₀) =
      -mvfderiv 𝓘(ℝ, E)
        (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Z y) (X y)))
          x₀ (Y x₀) := by
    have hfn : (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (X y) (Z y))) =
        fun y ↦ -LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Z y) (X y)) :=
      funext fun y ↦ by rw [chernCurvatureOp_antisymm E F V h hI y (Z y) (X y), map_neg]
    rw [hfn, mvfderiv_fun_neg]; rfl
  have hbr_swap (a b : TangentSpace 𝓘(ℝ, E) x₀) :
      LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h hI x₀ a b) =
        -LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h hI x₀ b a) := by
    rw [chernCurvatureOp_antisymm E F V h hI x₀ b a, map_neg]
  have hbr_ZX : mlieBracket 𝓘(ℝ, E) X Z x₀ = -mlieBracket 𝓘(ℝ, E) Z X x₀ :=
    mlieBracket_swap_apply (I := 𝓘(ℝ, E)) (V := X) (W := Z) (x := x₀)
  let e := trivializationAt F V x₀
  let b := Module.finBasis ℂ F
  let frame := e.localFrame b
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  have hfr_real (i) : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame i)) e.baseSet := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (hframe.contMDiffOn i).restrictScalars ℝ
  let cov := chernConnection E F V h hI
  have hbianchi_sum :
      (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Y y) (Z y))) x₀ (X x₀) +
        LinearMap.trace ℂ (V x₀)
          (chernCurvatureOp E F V h hI x₀ (X x₀) (mlieBracket 𝓘(ℝ, E) Y Z x₀))) +
      (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (Z y) (X y))) x₀ (Y x₀) +
        LinearMap.trace ℂ (V x₀)
          (chernCurvatureOp E F V h hI x₀ (Y x₀) (mlieBracket 𝓘(ℝ, E) Z X x₀))) +
      (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ LinearMap.trace ℂ (V y) (chernCurvatureOp E F V h hI y (X y) (Y y))) x₀ (Z x₀) +
        LinearMap.trace ℂ (V x₀)
          (chernCurvatureOp E F V h hI x₀ (Z x₀) (mlieBracket 𝓘(ℝ, E) X Y x₀))) = 0 := by
    rw [mvfderiv_trace_chernCurvatureOp E F V h hI hY hZ e.open_baseSet hframe hx₀,
      mvfderiv_trace_chernCurvatureOp E F V h hI hZ hX e.open_baseSet hframe hx₀,
      mvfderiv_trace_chernCurvatureOp E F V h hI hX hY e.open_baseSet hframe hx₀,
      LinearMap.trace_eq_matrix_trace ℂ (hframe.toBasisAt hx₀),
      LinearMap.trace_eq_matrix_trace ℂ (hframe.toBasisAt hx₀),
      LinearMap.trace_eq_matrix_trace ℂ (hframe.toBasisAt hx₀)]
    have hcoeff_vec (i) (a : V x₀) :
        (hframe.toBasisAt hx₀).repr a i = hframe.coeff i x₀ a := by
      let _ := Classical.propDecidable
      let t : Π y : M, V y := fun y ↦ if h : y = x₀ then h ▸ a else 0
      simpa [t] using (hframe.coeff_apply_of_mem hx₀ t i).symm
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      hframe.toBasisAt_coe hx₀, hcoeff_vec, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
      (e.open_baseSet.mem_nhds hx₀)).mem_iff.mp (e.open_baseSet.mem_nhds hx₀)
    let σ : Π y : M, V y := (ρ : M → ℝ) • frame i
    have hσ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ (hfr_real i)
    have hσ_ev : ∀ᶠ y in 𝓝 x₀, σ y = frame i y :=
      ρ.eventuallyEq_one.mono fun y hy ↦ by
        simp only [Pi.one_apply] at hy
        change (ρ : M → ℝ) y • frame i y = _; rw [hy, one_smul]
    have hσx : σ x₀ = frame i x₀ := hσ_ev.self_of_nhds
    have hσ_d : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x₀ :=
      (hσ x₀).mdifferentiableAt (by simp)
    have hfr_d : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (frame i)) x₀ :=
      ((hfr_real i).contMDiffAt (e.open_baseSet.mem_nhds hx₀)).mdifferentiableAt (by simp)
    have hcov_fr : cov (frame i) x₀ = cov σ x₀ :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hfr_d hσ_d Filter.univ_mem
        (hσ_ev.mono fun _ hy ↦ hy.symm)
    have hterm_congr {A B C : Π y : M, TangentSpace 𝓘(ℝ, E) y}
        (hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A))
        (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% B))
        (hC : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% C)) :
        cov (cov.curvatureOperator B C (frame i)) x₀ (A x₀) =
          cov (cov.curvatureOperator B C σ) x₀ (A x₀) ∧
        chernCurvatureOp E F V h hI x₀ (B x₀) (C x₀) (cov (frame i) x₀ (A x₀)) =
          cov.curvatureOperator B C (fun y ↦ cov σ y (A y)) x₀ ∧
        chernCurvatureOp E F V h hI x₀ (A x₀) (mlieBracket 𝓘(ℝ, E) B C x₀) (frame i x₀) =
          cov.curvatureOperator A (mlieBracket 𝓘(ℝ, E) B C) σ x₀ := by
      have hcurv_ev : ∀ᶠ y in 𝓝 x₀,
          cov.curvatureOperator B C (frame i) y = cov.curvatureOperator B C σ y := by
        obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := eventually_nhds_iff.mp hσ_ev
        filter_upwards [hV₀_open.mem_nhds hxV₀] with y hy
        exact cov.curvatureOperator_congr_of_eventuallyEq hB hC hσ
          Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
          (Filter.eventually_of_mem (hV₀_open.mem_nhds hy) fun z hz ↦ (hV₀_sub z hz).symm)
      have hR_fr_d : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
          (T% (cov.curvatureOperator B C (frame i))) x₀ := by
        have hCov := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
        have hD {P : Π y : M, TangentSpace 𝓘(ℝ, E) y} {σ : Π y : M, V y}
            (hP : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% P) e.baseSet)
            (hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) e.baseSet) :
            ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
              (T% (fun y ↦ cov σ y (P y))) e.baseSet :=
          (hCov.contMDiff (by simpa using hσ)).clm_bundle_apply hP
        have h1 := hD hB.contMDiffOn (hD hC.contMDiffOn (hfr_real i))
        have h2 := hD hC.contMDiffOn (hD hB.contMDiffOn (hfr_real i))
        have h3 := hD (contMDiff_mlieBracket hB hC).contMDiffOn (hfr_real i)
        exact ((((h1.sub_section h2).sub_section h3).congr fun y _ ↦
          congrArg (TotalSpace.mk' F y) (curvatureOperator_apply cov B C (frame i) y)).contMDiffAt
          (e.open_baseSet.mem_nhds hx₀)).mdifferentiableAt (by simp)
      have hR_σ_d : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
          (T% (cov.curvatureOperator B C σ)) x₀ :=
        ((cov.contMDiff_curvatureOperator hB hC hσ) x₀).mdifferentiableAt (by simp)
      refine ⟨congrArg (fun L ↦ L (A x₀))
        (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hR_fr_d hR_σ_d Filter.univ_mem
          hcurv_ev), ?_, ?_⟩
      · rw [hcov_fr, ← chernCurvatureOp_curvatureOperator E F V h hI hB hC
          (cov.contMDiff_apply hA hσ) x₀]
      · rw [← hσx]
        exact chernCurvatureOp_curvatureOperator E F V h hI hA (contMDiff_mlieBracket hB hC) hσ x₀
    have hXYZ := hterm_congr hX hY hZ
    have hYZX := hterm_congr hY hZ hX
    have hZXY := hterm_congr hZ hX hY
    have hbi := secondBianchi_chernCurvature_commutator E F V h hI hX hY hZ hσ x₀
    dsimp only [cov] at hbi
    rw [← hXYZ.1, ← hXYZ.2.1, ← hXYZ.2.2, ← hYZX.1, ← hYZX.2.1, ← hYZX.2.2,
      ← hZXY.1, ← hZXY.2.1, ← hZXY.2.2] at hbi
    rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
    have hsum_eq :
        ((cov (cov.curvatureOperator Y Z (frame i)) x₀ (X x₀) -
            chernCurvatureOp E F V h hI x₀ (Y x₀) (Z x₀) (cov (frame i) x₀ (X x₀))) +
          chernCurvatureOp E F V h hI x₀ (X x₀) (mlieBracket 𝓘(ℝ, E) Y Z x₀) (frame i x₀)) +
        ((cov (cov.curvatureOperator Z X (frame i)) x₀ (Y x₀) -
            chernCurvatureOp E F V h hI x₀ (Z x₀) (X x₀) (cov (frame i) x₀ (Y x₀))) +
          chernCurvatureOp E F V h hI x₀ (Y x₀) (mlieBracket 𝓘(ℝ, E) Z X x₀) (frame i x₀)) +
        ((cov (cov.curvatureOperator X Y (frame i)) x₀ (Z x₀) -
            chernCurvatureOp E F V h hI x₀ (X x₀) (Y x₀) (cov (frame i) x₀ (Z x₀))) +
          chernCurvatureOp E F V h hI x₀ (Z x₀) (mlieBracket 𝓘(ℝ, E) X Y x₀) (frame i x₀)) = 0 := by
      convert hbi using 1
    dsimp only [cov] at hsum_eq
    rw [hsum_eq, map_zero]
  have him_sum := congrArg Complex.im hbianchi_sum
  simp only [Complex.add_im, Complex.zero_im] at him_sum
  have hbr_XZ : LinearMap.trace ℂ (V x₀)
      (chernCurvatureOp E F V h hI x₀ (mlieBracket 𝓘(ℝ, E) X Z x₀) (Y x₀)) =
      LinearMap.trace ℂ (V x₀)
        (chernCurvatureOp E F V h hI x₀ (Y x₀) (mlieBracket 𝓘(ℝ, E) Z X x₀)) := by
    rw [hbr_ZX, map_neg, LinearMap.neg_apply,
      chernCurvatureOp_antisymm E F V h hI x₀ (Y x₀) (mlieBracket 𝓘(ℝ, E) Z X x₀), _root_.neg_neg]
  rw [hswap_XZ, Complex.neg_im, hbr_swap (mlieBracket 𝓘(ℝ, E) Y Z x₀) (X x₀),
    hbr_swap (mlieBracket 𝓘(ℝ, E) X Y x₀) (Z x₀), hbr_XZ, Complex.neg_im, Complex.neg_im,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  linear_combination -(2 * Real.pi)⁻¹ * him_sum

section GaussianWitness

/-- Smooth Gaussian weight `z ↦ exp(-|z|²)` on the complex plane `ℂ`. -/
def gaussianWeight : ℂ → ℝ :=
  fun z ↦ Real.exp (-(z.re * z.re + z.im * z.im))

/-- Definitional formula for `HermitianManifold.gaussianWeight`. -/
theorem gaussianWeight_def :
    gaussianWeight = fun z : ℂ ↦ Real.exp (-(z.re * z.re + z.im * z.im)) := by rfl

/-- Pointwise evaluation of `HermitianManifold.gaussianWeight`. -/
@[simp, grind =]
theorem gaussianWeight_apply (z : ℂ) :
    gaussianWeight z = Real.exp (-(z.re * z.re + z.im * z.im)) := by rfl

/-- Strict positivity of `HermitianManifold.gaussianWeight` at every point of `ℂ`. -/
theorem gaussianWeight_pos (z : ℂ) : 0 < gaussianWeight z :=
  Real.exp_pos _

/-- Smoothness (`C^∞`) of `HermitianManifold.gaussianWeight` on `ℂ`. -/
theorem contMDiff_gaussianWeight : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ gaussianWeight :=
  (Real.contDiff_exp.comp
    ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).neg).contMDiff

private def trivialComplexPlaneLineMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (Bundle.Trivial ℂ ℂ) where
  inner _ := innerSL ℝ
  symm _ u v := by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  pos _ _ hv := by rw [innerSL_apply_apply]; exact real_inner_self_pos.mpr hv
  isVonNBounded _ := by
    have hset : {v : ℂ | ((innerSL ℝ) v) v < 1} = Metric.ball 0 1 := by
      ext v
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_lt_one_iff_abs_lt_one, abs_norm]
    rw [hset]
    exact NormedSpace.isVonNBounded_ball ℝ ℂ 1
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := innerSL (𝕜 := ℝ) (E := ℂ))
    ext v w
    simp [hom_trivializationAt_apply, inCoordinates]

/-- The smooth Gaussian Hermitian metric `h(z)(u, w) = e^{-|z|²} Re(ū w)` on the trivial
holomorphic line bundle `Bundle.Trivial ℂ ℂ` over `ℂ`. -/
def gaussianTrivialLineBundleMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (Bundle.Trivial ℂ ℂ) :=
  trivialComplexPlaneLineMetric.rescale gaussianWeight contMDiff_gaussianWeight gaussianWeight_pos

/-- Evaluation of `gaussianTrivialLineBundleMetric`. -/
@[simp, grind =]
theorem gaussianTrivialLineBundleMetric_inner (z u w : ℂ) :
    gaussianTrivialLineBundleMetric.inner z u w = gaussianWeight z * inner ℝ u w := by
  rw [gaussianTrivialLineBundleMetric, ContMDiffRiemannianMetric.rescale_inner]
  dsimp only [trivialComplexPlaneLineMetric]
  rw [innerSL_apply_apply]

/-- `i`-invariance of `gaussianTrivialLineBundleMetric`. -/
theorem gaussianTrivialLineBundleMetric_I_invariant (z u w : ℂ) :
    gaussianTrivialLineBundleMetric.inner z (Complex.I • u) (Complex.I • w) =
      gaussianTrivialLineBundleMetric.inner z u w := by
  simp only [gaussianTrivialLineBundleMetric_inner, Complex.inner, smul_eq_mul, map_mul,
    Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Sesquilinear Hermitian inner product of `gaussianTrivialLineBundleMetric`:
`⟨u, w⟩_h = e^{-|z|²} ū w`. -/
@[simp]
theorem hermitianInner_gaussianTrivialLineBundleMetric (z u w : ℂ) :
    hermitianInner gaussianTrivialLineBundleMetric gaussianTrivialLineBundleMetric_I_invariant
      z u w = (gaussianWeight z : ℂ) * conj u * w := by
  rw [hermitianInner_apply, gaussianTrivialLineBundleMetric_inner,
    gaussianTrivialLineBundleMetric_inner]
  apply Complex.ext
  · simp [Complex.inner, smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring
  · simp [Complex.inner, smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring

/-- Exact Chern curvature operator of `gaussianTrivialLineBundleMetric` on `Bundle.Trivial ℂ ℂ`:
`Θ_z(u, v) w = (-2 i * (dx ∧ dy)(u, v)) • w`. -/
@[simp]
theorem chernCurvatureOp_gaussianTrivialLineBundleMetric
    (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) (w : ℂ) :
    chernCurvatureOp ℂ ℂ (Bundle.Trivial ℂ ℂ) gaussianTrivialLineBundleMetric
      gaussianTrivialLineBundleMetric_I_invariant z u v w =
      (-(2 : ℂ) * Complex.I * (complexPlaneKahlerForm.eval₂ z u v : ℂ)) * w := by
  let h := gaussianTrivialLineBundleMetric
  let hI := gaussianTrivialLineBundleMetric_I_invariant
  let cov := chernConnection ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI
  let frame : Fin 1 → Π y : ℂ, Bundle.Trivial ℂ ℂ y := fun _ _ ↦ (1 : ℂ)
  have hframe_cont : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ∞
      (T% (fun _ : ℂ ↦ (1 : ℂ))) Set.univ := fun y _ ↦
    (contMDiffWithinAt_section_iff (IB := 𝓘(ℂ, ℂ))).2 (contMDiffWithinAt_const (c := (1 : ℂ)))
  have hframe : IsLocalFrameOn 𝓘(ℂ, ℂ) ℂ ∞ frame Set.univ :=
    IsLocalFrameOn.of_finrank_eq_one (Module.finrank_self ℂ) hframe_cont fun _ _ ↦ one_ne_zero
  have H_eq (y : ℂ) :
      holomorphicFrameGramMatrix h hI frame y 0 0 = (gaussianWeight y : ℂ) := by
    rw [holomorphicFrameGramMatrix_apply, hermitianInner_gaussianTrivialLineBundleMetric]
    simp [frame]
  have hdH (y : ℂ) (v₀ : TangentSpace 𝓘(ℝ, ℂ) y) :
      delHolomorphicFrameGramMatrix h hI frame y v₀ 0 0 =
        ((gaussianWeight y : ℂ) * (-conj y * NormedSpace.fromTangentSpace y v₀)) := by
    rw [delHolomorphicFrameGramMatrix_apply]
    have hHfn : (fun w ↦ holomorphicFrameGramMatrix h hI frame w 0 0) =
        fun w ↦ (gaussianWeight w : ℂ) := funext H_eq
    rw [hHfn]
    have hd_norm : HasFDerivAt (fun w : ℂ ↦ -(w.re * w.re + w.im * w.im))
        (-((y.re • Complex.reCLM + y.re • Complex.reCLM) +
          (y.im • Complex.imCLM + y.im • Complex.imCLM))) y :=
      (((Complex.reCLM.hasFDerivAt (x := y)).fun_mul (Complex.reCLM.hasFDerivAt (x := y))).add
        ((Complex.imCLM.hasFDerivAt (x := y)).fun_mul (Complex.imCLM.hasFDerivAt (x := y)))).neg
    have hd_exp : HasFDerivAt gaussianWeight
        (gaussianWeight y • (-((y.re • Complex.reCLM + y.re • Complex.reCLM) +
          (y.im • Complex.imCLM + y.im • Complex.imCLM)))) y := by
      rw [gaussianWeight_def]
      exact (Real.hasDerivAt_exp _).comp_hasFDerivAt y hd_norm
    have hd_c : HasFDerivAt (fun w : ℂ ↦ (gaussianWeight w : ℂ))
        (Complex.ofRealCLM.comp (gaussianWeight y •
          (-((y.re • Complex.reCLM + y.re • Complex.reCLM) +
          (y.im • Complex.imCLM + y.im • Complex.imCLM))))) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y hd_exp
    have hmv (a : TangentSpace 𝓘(ℝ, ℂ) y) :
        mvfderiv 𝓘(ℝ, ℂ) (fun w : ℂ ↦ (gaussianWeight w : ℂ)) y a =
          (gaussianWeight y : ℂ) * (-2 * (y.re * (NormedSpace.fromTangentSpace y a).re +
            y.im * (NormedSpace.fromTangentSpace y a).im)) := by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hd_c.fderiv]
      simp [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    have hJv : NormedSpace.fromTangentSpace y (ofComplexManifold ℂ ℂ y v₀) =
        Complex.I * NormedSpace.fromTangentSpace y v₀ :=
      (NormedSpace.fromTangentSpace_apply y _).trans
        ((ofComplexManifold_apply (E := ℂ) (M := ℂ) y v₀).trans
          (congrArg (Complex.I * ·) (NormedSpace.fromTangentSpace_apply y v₀).symm))
    rw [hmv v₀, hmv (ofComplexManifold ℂ ℂ y v₀), hJv, Complex.real_smul, smul_eq_mul]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    · simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hθ (y : ℂ) (v₀ : TangentSpace 𝓘(ℝ, ℂ) y) :
      holomorphicFrameConnectionForm h hI hframe 0 0 y v₀ =
        -conj y * NormedSpace.fromTangentSpace y v₀ := by
    have hmul := congrFun (congrFun
      (delHolomorphicFrameGramMatrix_eq_mul h hI isOpen_univ hframe (Set.mem_univ y) v₀) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, H_eq y, hdH y v₀] at hmul
    have hne : (gaussianWeight y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gaussianWeight_pos y).ne'
    exact mul_left_cancel₀ hne hmul.symm
  have hcov_one (y : ℂ) (v₀ : TangentSpace 𝓘(ℝ, ℂ) y) :
      cov (fun _ ↦ (1 : ℂ)) y v₀ = -conj y * NormedSpace.fromTangentSpace y v₀ := by
    have hs := chernConnection_frame_eq_sum h hI hframe (Set.mem_univ y) 0 v₀
    rw [Fin.sum_univ_one, hθ y v₀] at hs
    simpa [frame, smul_eq_mul] using hs
  let u₀ : ℂ := NormedSpace.fromTangentSpace z u
  let v₀ : ℂ := NormedSpace.fromTangentSpace z v
  let X : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ u₀
  let Y : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ v₀
  have hX : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hY : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% Y) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have h1 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% (fun _ : ℂ ↦ (1 : ℂ))) := fun y ↦
    (contMDiffAt_section_iff (IB := 𝓘(ℝ, ℂ)) y).2 (contMDiffAt_const (c := (1 : ℂ)))
  have hXz : X z = u := (NormedSpace.fromTangentSpace_apply z u).symm
  have hYz : Y z = v := (NormedSpace.fromTangentSpace_apply z v).symm
  have hR1 : chernCurvatureOp ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI z u v (1 : ℂ) =
      (-(2 : ℂ) * Complex.I * (complexPlaneKahlerForm.eval₂ z u v : ℂ)) := by
    rw [← hXz, ← hYz,
      chernCurvatureOp_curvatureOperator ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI hX hY h1 z,
      curvatureOperator_apply]
    have hbr : mlieBracket 𝓘(ℝ, ℂ) X Y z = 0 :=
      VectorField.mlieBracket_const_model_space u₀ v₀ z
    rw [hbr, map_zero, sub_zero]
    have hcov_fn (a : ℂ) :
        (fun y : ℂ ↦ cov (fun _ ↦ (1 : ℂ)) y ((NormedSpace.fromTangentSpace y).symm a)) =
          fun y : ℂ ↦ -conj y * a :=
      funext fun y ↦ by rw [hcov_one y _, ContinuousLinearEquiv.apply_symm_apply]
    have hderiv (a : ℂ) (b : TangentSpace 𝓘(ℝ, ℂ) z) :
        cov (fun y : ℂ ↦ -conj y * a) z b =
          (-conj (NormedSpace.fromTangentSpace z b) * a) +
            (-conj z * a) * (-conj z * NormedSpace.fromTangentSpace z b) := by
      have hsec : (fun y : ℂ ↦ -conj y * a) = (fun y : ℂ ↦ -conj y * a) • fun _ : ℂ ↦ (1 : ℂ) :=
        funext fun y ↦ by simp [smul_eq_mul]
      have hcdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ ↦ -conj y * a) z := by
        have h1 : ContDiff ℝ ∞ (fun y : ℂ ↦ -conj y * a) := by
          have : (fun y : ℂ ↦ -conj y * a) = fun y ↦ -(Complex.conjCLE y) * a := by
            ext y; simp
          rw [this]
          exact (Complex.conjCLE.contDiff.neg).mul contDiff_const
        exact h1.contMDiff.mdifferentiable (by simp) z
      have h1diff : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          (T% (fun _ : ℂ ↦ (1 : ℂ))) z :=
        (h1 z).mdifferentiableAt (by simp)
      rw [hsec, leibniz_complex_chernConnection ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI hcdiff h1diff b,
        hcov_one z b, smul_eq_mul, smul_eq_mul]
      have hd : mvfderiv 𝓘(ℝ, ℂ) (fun y : ℂ ↦ -conj y * a) z b =
          -conj (NormedSpace.fromTangentSpace z b) * a := by
        let L : ℂ →L[ℝ] ℂ := -(Complex.conjCLE.toContinuousLinearMap.smulRight a)
        have hL : (fun y : ℂ ↦ -conj y * a) = L := funext fun y ↦ by
          simp [L, smul_eq_mul]
        rw [hL, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, L.hasFDerivAt.fderiv]
        simp [L, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
      rw [hd]; ring
    have hX_fn : (fun y : ℂ ↦ cov (fun _ ↦ (1 : ℂ)) y (X y)) = fun y : ℂ ↦ -conj y * u₀ :=
      hcov_fn u₀
    have hY_fn : (fun y : ℂ ↦ cov (fun _ ↦ (1 : ℂ)) y (Y y)) = fun y : ℂ ↦ -conj y * v₀ :=
      hcov_fn v₀
    rw [hY_fn, hX_fn, hderiv v₀ (X z), hderiv u₀ (Y z), complexPlaneKahlerForm_eval₂]
    simp only [X, Y]
    change (-conj u₀ * v₀) + (-conj z * v₀) * (-conj z * u₀) -
      ((-conj v₀ * u₀) + (-conj z * u₀) * (-conj z * v₀)) =
      -(2 : ℂ) * Complex.I * ((u₀.re * v₀.im - u₀.im * v₀.re : ℝ) : ℂ)
    apply Complex.ext
    · simp [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]; ring
    · simp [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]; ring
  rw [← mul_one w, ← smul_eq_mul w 1, chernCurvatureOp_smul, hR1, smul_eq_mul]
  ring

/-- The first Chern `(1, 1)`-form of `gaussianTrivialLineBundleMetric` equals
`Real.pi⁻¹ • complexPlaneKahlerForm`. -/
theorem firstChernForm_gaussianTrivialLineBundleMetric :
    firstChernForm ℂ ℂ (Bundle.Trivial ℂ ℂ) gaussianTrivialLineBundleMetric
        gaussianTrivialLineBundleMetric_I_invariant =
      Real.pi⁻¹ • complexPlaneKahlerForm := by
  ext z v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ← SmoothBundleForm.eval₂_apply, firstChernForm_eval₂, SmoothForm.smul_toRoughForm,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← SmoothBundleForm.eval₂_apply]
  have htr : LinearMap.trace ℂ ℂ
      (chernCurvatureOp ℂ ℂ (Bundle.Trivial ℂ ℂ) gaussianTrivialLineBundleMetric
        gaussianTrivialLineBundleMetric_I_invariant z (v 0) (v 1)) =
      -(2 : ℂ) * Complex.I * (complexPlaneKahlerForm.eval₂ z (v 0) (v 1) : ℂ) := by
    have hlin : chernCurvatureOp ℂ ℂ (Bundle.Trivial ℂ ℂ) gaussianTrivialLineBundleMetric
        gaussianTrivialLineBundleMetric_I_invariant z (v 0) (v 1) =
        (-(2 : ℂ) * Complex.I * (complexPlaneKahlerForm.eval₂ z (v 0) (v 1) : ℂ)) •
          LinearMap.id :=
      LinearMap.ext fun w ↦ by
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
          chernCurvatureOp_gaussianTrivialLineBundleMetric]
    rw [hlin, map_smul, LinearMap.trace_id, Module.finrank_self, smul_eq_mul, Nat.cast_one, mul_one]
  rw [htr]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Strict positivity (Kähler) witness for the first Chern form**: the first Chern `(1, 1)`-form
of the Gaussian Hermitian line bundle `(Bundle.Trivial ℂ ℂ, e^{-|z|²})` over `ℂ` is a genuine
Kähler form (and in particular Hermitian and non-flat). -/
theorem isKahler_firstChernForm_gaussianTrivialLineBundle :
    (firstChernForm ℂ ℂ (Bundle.Trivial ℂ ℂ) gaussianTrivialLineBundleMetric
      gaussianTrivialLineBundleMetric_I_invariant).IsKahler ℂ := by
  rw [firstChernForm_gaussianTrivialLineBundleMetric]
  exact isKahler_complexPlaneKahlerForm.smul_of_pos (inv_pos.mpr Real.pi_pos)

end GaussianWitness
end ChernCurvature
end HermitianManifold
