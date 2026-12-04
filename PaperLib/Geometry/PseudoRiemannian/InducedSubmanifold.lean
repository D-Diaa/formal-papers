/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import PaperLib.Geometry.PseudoRiemannian.ParametricSubmanifold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Induced Submanifold Connections, Gauss/Weingarten, Codazzi, and Gauss Equations

Extrinsic and intrinsic induced-connection calculus for general non-degenerate parametric
immersions $\Psi \colon \mathbb{R}^n \to E_\varepsilon^m$ in arbitrary dimension $n$ and ambient
dimension $m$, together with specializations to adapted pseudo-orthonormal moving frames and
orthogonal coordinate parameterizations.

## Main declarations

- `PaperLib.PseudoEuclidean.ambientDeriv`, `PaperLib.PseudoEuclidean.paramTangentVec`,
  `PaperLib.PseudoEuclidean.tanMetricCoord`, `PaperLib.PseudoEuclidean.tanMetricProj`,
  `PaperLib.PseudoEuclidean.normMetricProj`
- `PaperLib.PseudoEuclidean.paramInducedConn`, `PaperLib.PseudoEuclidean.paramSecondFF`,
  `PaperLib.PseudoEuclidean.paramNormalConn`, `PaperLib.PseudoEuclidean.paramShapeOp`
- `PaperLib.PseudoEuclidean.paramGaussFormula`, `PaperLib.PseudoEuclidean.paramWeingartenFormula`,
  `PaperLib.PseudoEuclidean.signedInner_paramInducedConn_add`,
  `PaperLib.PseudoEuclidean.signedInner_paramSecondFF_eq_signedInner_paramShapeOp`
- `PaperLib.PseudoEuclidean.ambientDeriv_curvature_eq_zero`,
  `PaperLib.PseudoEuclidean.paramInducedConn_sub_swap`,
  `PaperLib.PseudoEuclidean.paramSecondFF_comm`,
  `PaperLib.PseudoEuclidean.signedInner_paramShapeOp_selfAdjoint`
- `PaperLib.PseudoEuclidean.paramSatisfiesCodazziEqAt`,
  `PaperLib.PseudoEuclidean.paramSatisfiesGaussEqAt`
- `PaperLib.PseudoEuclidean.coordFrameVec`, `PaperLib.PseudoEuclidean.tanFrameProj`,
  `PaperLib.PseudoEuclidean.normFrameProj`, `PaperLib.PseudoEuclidean.tanFrameCoord`,
  `PaperLib.PseudoEuclidean.tanMetricProj_eq_tanFrameProj`,
  `PaperLib.PseudoEuclidean.normMetricProj_eq_normFrameProj`,
  `PaperLib.PseudoEuclidean.tanMetricCoord_eq_tanFrameCoord`,
  `PaperLib.PseudoEuclidean.paramSecondFF_coordFrameVec_eq_secondFFVec`,
  `PaperLib.PseudoEuclidean.paramSurfaceGaussCurvature_eq_paramSurfaceGaussCurv`

## References

- B.-Y. Chen, *Pseudo-Riemannian Geometry, $\delta$-Invariants and Applications*, World
  Scientific, 2011. DOI: `10.1142/8003`.
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992.
  DOI: `10.1007/978-1-4757-2201-7`.
- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018. DOI: `10.1007/978-3-319-91755-9`.
-/

public section

open scoped BigOperators Matrix ContDiff
open PseudoEuclidean

namespace PaperLib.PseudoEuclidean

private lemma castAdd_ne_natAdd' {n k : ℕ} (i : Fin n) (r : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd n r := by
  intro hEq
  have hval : (Fin.castAdd k i : ℕ) = (Fin.natAdd n r : ℕ) := congr_arg Fin.val hEq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma hasDerivAt_update_single' {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update y i t) (Pi.single i 1) (y i) := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (y j) :=
      ((hasFDerivAt_id (y j)).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl))
    simpa [Function.update_self, Pi.single_eq_same] using hid
  · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const (y i) (y j)

private lemma coordPartial_eq_fderiv_single' {n m : ℕ} {F : (Fin n → ℝ) → Fin m → ℝ}
    {y : Fin n → ℝ} (hF : DifferentiableAt ℝ F y) (i : Fin n) :
    coordPartial i F y = fderiv ℝ F y (Pi.single i 1) := by
  have hF' : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    simpa [Function.update_eq_self] using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (y i) (hasDerivAt_update_single' y i)).coordPartial_eq

section InducedOps

/-- Ambient directional derivative `∇̄_X F(y) = fderiv ℝ F y (X y)` on `Fin n → ℝ`. -/
@[expose] noncomputable def ambientDeriv {n m : ℕ} (X : (Fin n → ℝ) → Fin n → ℝ)
    (F : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  fderiv ℝ F y (X y)

/-- Pushforward tangent vector `dΨ_y(X(y)) = fderiv ℝ Ψ y (X y)` of a coordinate vector field
`X : (Fin n → ℝ) → Fin n → ℝ` along `Ψ : (Fin n → ℝ) → Fin m → ℝ`. -/
@[expose] noncomputable def paramTangentVec {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  ambientDeriv X Ψ y

/-- Evaluation formula `paramTangentVec Ψ X y = fderiv ℝ Ψ y (X y)`. -/
@[simp, grind =] theorem paramTangentVec_apply {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    paramTangentVec Ψ X y = fderiv ℝ Ψ y (X y) := by rfl

/-- Metric-inverse tangential coordinate pullback of an ambient vector `v : Fin m → ℝ` onto
coordinate vector space `Fin n → ℝ` via `(firstFundForm ε Ψ y)⁻¹`. -/
@[expose] noncomputable def tanMetricCoord {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j * signedInner ε v (coordPartial j Ψ y)

/-- Coordinate evaluation formula for `PaperLib.PseudoEuclidean.tanMetricCoord`. -/
@[grind =] theorem tanMetricCoord_apply {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin n) :
    tanMetricCoord ε Ψ y v i =
      ∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j * signedInner ε v (coordPartial j Ψ y) := by rfl

/-- Tangential projection `dΨ_y (tanMetricCoord ε Ψ y v)` onto `range (fderiv ℝ Ψ y)` for a
non-degenerate immersion `Ψ`. -/
@[expose] noncomputable def tanMetricProj {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (v : Fin m → ℝ) : Fin m → ℝ :=
  fderiv ℝ Ψ y (tanMetricCoord ε Ψ y v)

/-- Normal projection `v - tanMetricProj ε Ψ y v` onto `(range (fderiv ℝ Ψ y))^⊥` for a
non-degenerate immersion `Ψ`. -/
@[expose] noncomputable def normMetricProj {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (v : Fin m → ℝ) : Fin m → ℝ :=
  v - tanMetricProj ε Ψ y v

/-- Induced tangential Levi-Civita connection `∇_X Y` on coordinate vector fields for a
non-degenerate immersion `Ψ : (Fin n → ℝ) → Fin m → ℝ`. -/
@[expose] noncomputable def paramInducedConn {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (X Y : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  tanMetricCoord ε Ψ y (ambientDeriv X (paramTangentVec Ψ Y) y)

/-- Induced normal-valued second fundamental form `h(X, Y)` of a non-degenerate immersion
`Ψ : (Fin n → ℝ) → Fin m → ℝ`. -/
@[expose] noncomputable def paramSecondFF {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X Y : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  normMetricProj ε Ψ y (ambientDeriv X (paramTangentVec Ψ Y) y)

/-- Induced normal bundle connection `∇^⊥_X ξ` on ambient vector fields along `Ψ`. -/
@[expose] noncomputable def paramNormalConn {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (ξ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  normMetricProj ε Ψ y (ambientDeriv X ξ y)

/-- Induced Weingarten shape operator `A_ξ X` on coordinate tangent fields for a non-degenerate
immersion `Ψ : (Fin n → ℝ) → Fin m → ℝ`. -/
@[expose] noncomputable def paramShapeOp {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : (Fin n → ℝ) → Fin m → ℝ) (X : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  -tanMetricCoord ε Ψ y (ambientDeriv X ξ y)

/-- Normalized coordinate basis vector field `y ↦ (D y i)⁻¹ • Pi.single i 1`. -/
@[expose] noncomputable def coordFrameVec {n : ℕ} (D : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  (D y i)⁻¹ • Pi.single i (1 : ℝ)

/-- Coordinate evaluation of `coordFrameVec D i y`. -/
@[simp, grind =] theorem coordFrameVec_apply {n : ℕ} (D : (Fin n → ℝ) → Fin n → ℝ)
    (i : Fin n) (y : Fin n → ℝ) :
    coordFrameVec D i y = (D y i)⁻¹ • Pi.single i (1 : ℝ) := by rfl

/-- Tangential orthogonal projection onto `span{e_0, ..., e_{n-1}}` for `signedInner ε`. -/
@[expose] def tanFrameProj {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (v : Fin (n + k) → ℝ) : Fin (n + k) → ℝ :=
  ∑ j : Fin n,
    (η (Fin.castAdd k j) * signedInner ε v (e (Fin.castAdd k j))) • e (Fin.castAdd k j)

/-- Normal orthogonal projection onto `span{e_n, ..., e_{n+k-1}}` for `signedInner ε`. -/
@[expose] def normFrameProj {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (v : Fin (n + k) → ℝ) : Fin (n + k) → ℝ :=
  ∑ r : Fin k,
    (η (Fin.natAdd n r) * signedInner ε v (e (Fin.natAdd n r))) • e (Fin.natAdd n r)

/-- Coordinate representation of `tanFrameProj ε η (e y) v` in an orthogonal adapted frame with
scale factors `D`. -/
@[expose] noncomputable def tanFrameCoord {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (y : Fin n → ℝ) (v : Fin (n + k) → ℝ) (j : Fin n) : ℝ :=
  (D y j)⁻¹ * η (Fin.castAdd k j) * signedInner ε v (e y (Fin.castAdd k j))

end InducedOps

section MetricProjectionSplitting

/-- Decomposition `v = tanMetricProj ε Ψ y v + normMetricProj ε Ψ y v`. -/
theorem eq_tanMetricProj_add_normMetricProj {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) (v : Fin m → ℝ) :
    v = tanMetricProj ε Ψ y v + normMetricProj ε Ψ y v :=
  (add_sub_cancel (tanMetricProj ε Ψ y v) v).symm

/-- Vanishing of `tanMetricCoord` at `0`. -/
@[simp] theorem tanMetricCoord_zero {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) :
    tanMetricCoord ε Ψ y 0 = 0 := by ext i; simp [tanMetricCoord]

/-- Additivity of `tanMetricCoord`. -/
theorem tanMetricCoord_add {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (u v : Fin m → ℝ) :
    tanMetricCoord ε Ψ y (u + v) = tanMetricCoord ε Ψ y u + tanMetricCoord ε Ψ y v := by
  ext i; simp only [tanMetricCoord_apply, Pi.add_apply, signedInner_add_left, mul_add,
    Finset.sum_add_distrib]

/-- Subtractivity of `tanMetricCoord`. -/
theorem tanMetricCoord_sub {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (u v : Fin m → ℝ) :
    tanMetricCoord ε Ψ y (u - v) = tanMetricCoord ε Ψ y u - tanMetricCoord ε Ψ y v := by
  ext i; simp only [tanMetricCoord_apply, Pi.sub_apply, signedInner_sub_left, mul_sub,
    Finset.sum_sub_distrib]

/-- Negation equivariance of `tanMetricCoord`. -/
theorem tanMetricCoord_neg {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (v : Fin m → ℝ) :
    tanMetricCoord ε Ψ y (-v) = -tanMetricCoord ε Ψ y v := by
  ext i; simp [tanMetricCoord, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `tanMetricCoord`. -/
theorem tanMetricCoord_smul {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (c : ℝ) (v : Fin m → ℝ) :
    tanMetricCoord ε Ψ y (c • v) = c • tanMetricCoord ε Ψ y v := by
  ext i; simp only [tanMetricCoord_apply, Pi.smul_apply, smul_eq_mul, signedInner_smul_left,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vanishing of `tanMetricProj` at `0`. -/
@[simp] theorem tanMetricProj_zero {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) :
    tanMetricProj ε Ψ y 0 = 0 := by simp [tanMetricProj]

/-- Additivity of `tanMetricProj`. -/
theorem tanMetricProj_add {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (u v : Fin m → ℝ) :
    tanMetricProj ε Ψ y (u + v) = tanMetricProj ε Ψ y u + tanMetricProj ε Ψ y v := by
  simp [tanMetricProj, tanMetricCoord_add, map_add]

/-- Subtractivity of `tanMetricProj`. -/
theorem tanMetricProj_sub {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (u v : Fin m → ℝ) :
    tanMetricProj ε Ψ y (u - v) = tanMetricProj ε Ψ y u - tanMetricProj ε Ψ y v := by
  simp [tanMetricProj, tanMetricCoord_sub, map_sub]

/-- Negation equivariance of `tanMetricProj`. -/
theorem tanMetricProj_neg {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (v : Fin m → ℝ) :
    tanMetricProj ε Ψ y (-v) = -tanMetricProj ε Ψ y v := by
  simp [tanMetricProj, tanMetricCoord_neg, map_neg]

/-- Scalar homogeneity of `tanMetricProj`. -/
theorem tanMetricProj_smul {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (c : ℝ) (v : Fin m → ℝ) :
    tanMetricProj ε Ψ y (c • v) = c • tanMetricProj ε Ψ y v := by
  simp [tanMetricProj, tanMetricCoord_smul, map_smul]

/-- Vanishing of `normMetricProj` at `0`. -/
@[simp] theorem normMetricProj_zero {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (y : Fin n → ℝ) :
    normMetricProj ε Ψ y 0 = 0 := by simp [normMetricProj]

/-- Additivity of `normMetricProj`. -/
theorem normMetricProj_add {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (u v : Fin m → ℝ) :
    normMetricProj ε Ψ y (u + v) = normMetricProj ε Ψ y u + normMetricProj ε Ψ y v := by
  simp only [normMetricProj, tanMetricProj_add]; abel

/-- Subtractivity of `normMetricProj`. -/
theorem normMetricProj_sub {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (u v : Fin m → ℝ) :
    normMetricProj ε Ψ y (u - v) = normMetricProj ε Ψ y u - normMetricProj ε Ψ y v := by
  simp only [normMetricProj, tanMetricProj_sub]; abel

/-- Negation equivariance of `normMetricProj`. -/
theorem normMetricProj_neg {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (v : Fin m → ℝ) :
    normMetricProj ε Ψ y (-v) = -normMetricProj ε Ψ y v := by
  simp only [normMetricProj, tanMetricProj_neg]; abel

/-- Scalar homogeneity of `normMetricProj`. -/
theorem normMetricProj_smul {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (c : ℝ) (v : Fin m → ℝ) :
    normMetricProj ε Ψ y (c • v) = c • normMetricProj ε Ψ y v := by
  simp only [normMetricProj, tanMetricProj_smul, smul_sub]

/-- Coordinate partial expansion `dΨ_y(X y) = ∑ i, X_i(y) ∂_i Ψ(y)`. -/
theorem paramTangentVec_eq_sum_coordPartial {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {y : Fin n → ℝ} (hΨ : DifferentiableAt ℝ Ψ y) (X : (Fin n → ℝ) → Fin n → ℝ) :
    paramTangentVec Ψ X y = ∑ i : Fin n, X y i • coordPartial i Ψ y := by
  have hX : X y = ∑ i : Fin n, X y i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ Ψ y (X y) = _
  conv_lhs => rw [hX]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, coordPartial_eq_fderiv_single' hΨ i]

/-- Right additivity of `paramTangentVec`. -/
theorem paramTangentVec_add_right {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X Y : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    paramTangentVec Ψ (X + Y) y = paramTangentVec Ψ X y + paramTangentVec Ψ Y y := by
  simp [paramTangentVec, ambientDeriv, map_add]

/-- Right subtractivity of `paramTangentVec`. -/
theorem paramTangentVec_sub_right {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X Y : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    paramTangentVec Ψ (X - Y) y = paramTangentVec Ψ X y - paramTangentVec Ψ Y y := by
  simp [paramTangentVec, ambientDeriv, map_sub]

/-- Right negation compatibility of `paramTangentVec`. -/
theorem paramTangentVec_neg_right {n m : ℕ} (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    paramTangentVec Ψ (-X) y = -paramTangentVec Ψ X y := by
  simp [paramTangentVec, ambientDeriv, map_neg]

/-- Coordinate partial expansion of the tangential projection `tanMetricProj`. -/
theorem tanMetricProj_eq_sum_coordPartial {n m : ℕ} (ε : Fin m → ℝ)
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ} (hΨ : DifferentiableAt ℝ Ψ y)
    (v : Fin m → ℝ) :
    tanMetricProj ε Ψ y v = ∑ i : Fin n, tanMetricCoord ε Ψ y v i • coordPartial i Ψ y :=
  paramTangentVec_eq_sum_coordPartial hΨ (fun z ↦ tanMetricCoord ε Ψ z v)

/-- Pairing `tanMetricProj ε Ψ y v` with any coordinate tangent vector `∂_k Ψ(y)` agrees with
pairing `v` itself when `Ψ` is differentiable and non-degenerate at `y`. -/
theorem signedInner_tanMetricProj_coordPartial {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (v : Fin m → ℝ) (k : Fin n) :
    signedInner ε (tanMetricProj ε Ψ y v) (coordPartial k Ψ y) =
      signedInner ε v (coordPartial k Ψ y) := by
  rw [tanMetricProj_eq_sum_coordPartial ε hΨ v, signedInner_sum_left]
  simp_rw [signedInner_smul_left]
  have hmul : firstFundForm ε Ψ y * (firstFundForm ε Ψ y)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hnd)
  calc
    ∑ i : Fin n, tanMetricCoord ε Ψ y v i *
        signedInner ε (coordPartial i Ψ y) (coordPartial k Ψ y)
      = ∑ i : Fin n, (∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j *
            signedInner ε v (coordPartial j Ψ y)) * firstFundForm ε Ψ y k i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tanMetricCoord_apply, firstFundForm_apply, signedInner_comm]
    _ = ∑ j : Fin n, (∑ i : Fin n, firstFundForm ε Ψ y k i * (firstFundForm ε Ψ y)⁻¹ i j) *
          signedInner ε v (coordPartial j Ψ y) := by
        calc
          ∑ i : Fin n, (∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j *
                signedInner ε v (coordPartial j Ψ y)) * firstFundForm ε Ψ y k i
            = ∑ i : Fin n, ∑ j : Fin n,
                firstFundForm ε Ψ y k i * (firstFundForm ε Ψ y)⁻¹ i j *
                  signedInner ε v (coordPartial j Ψ y) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin n, ∑ i : Fin n,
                firstFundForm ε Ψ y k i * (firstFundForm ε Ψ y)⁻¹ i j *
                  signedInner ε v (coordPartial j Ψ y) := Finset.sum_comm
          _ = ∑ j : Fin n,
                (∑ i : Fin n, firstFundForm ε Ψ y k i * (firstFundForm ε Ψ y)⁻¹ i j) *
                  signedInner ε v (coordPartial j Ψ y) := by
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n, (if k = j then (1 : ℝ) else 0) * signedInner ε v (coordPartial j Ψ y) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk : (firstFundForm ε Ψ y * (firstFundForm ε Ψ y)⁻¹) k j = (1 : Matrix _ _ _) k j :=
          congrFun (congrFun hmul k) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (· * signedInner ε v (coordPartial j Ψ y)) hk
    _ = signedInner ε v (coordPartial k Ψ y) := by simp

/-- Orthogonality of `normMetricProj ε Ψ y v` to every coordinate tangent vector `∂_k Ψ(y)` when
`Ψ` is differentiable and non-degenerate at `y`. -/
theorem signedInner_normMetricProj_coordPartial {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (v : Fin m → ℝ) (k : Fin n) :
    signedInner ε (normMetricProj ε Ψ y v) (coordPartial k Ψ y) = 0 := by
  rw [normMetricProj, signedInner_sub_left,
    signedInner_tanMetricProj_coordPartial hnd hΨ v k, sub_self]

/-- Orthogonality of `normMetricProj ε Ψ y v` to every tangent pushforward `paramTangentVec Ψ X y`
when `Ψ` is differentiable and non-degenerate at `y`. -/
theorem signedInner_normMetricProj_paramTangentVec {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (v : Fin m → ℝ) (X : (Fin n → ℝ) → Fin n → ℝ) :
    signedInner ε (normMetricProj ε Ψ y v) (paramTangentVec Ψ X y) = 0 := by
  rw [paramTangentVec_eq_sum_coordPartial hΨ, signedInner_sum_right]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [signedInner_smul_right, signedInner_normMetricProj_coordPartial hnd hΨ v k, mul_zero]

/-- Mutual orthogonality of `tanMetricProj` and `normMetricProj`. -/
theorem signedInner_tanMetricProj_normMetricProj {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (u v : Fin m → ℝ) :
    signedInner ε (tanMetricProj ε Ψ y u) (normMetricProj ε Ψ y v) = 0 := by
  rw [signedInner_comm]
  exact signedInner_normMetricProj_paramTangentVec hnd hΨ v (fun z ↦ tanMetricCoord ε Ψ z u)

/-- Left inverse property `tanMetricCoord ε Ψ y (paramTangentVec Ψ X y) = X y` for any
differentiable non-degenerate immersion `Ψ`. -/
theorem tanMetricCoord_paramTangentVec {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) :
    tanMetricCoord ε Ψ y (paramTangentVec Ψ X y) = X y := by
  ext i
  rw [tanMetricCoord_apply, paramTangentVec_eq_sum_coordPartial hΨ]
  have hmul : (firstFundForm ε Ψ y)⁻¹ * firstFundForm ε Ψ y = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hnd)
  calc
    ∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j *
        signedInner ε (∑ k : Fin n, X y k • coordPartial k Ψ y) (coordPartial j Ψ y)
      = ∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j *
          ∑ k : Fin n, X y k * firstFundForm ε Ψ y j k := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
        rw [signedInner_sum_left]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [signedInner_smul_left, firstFundForm_apply, signedInner_comm]
    _ = ∑ k : Fin n, (∑ j : Fin n, (firstFundForm ε Ψ y)⁻¹ i j * firstFundForm ε Ψ y j k) *
          X y k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * X y k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hi : ((firstFundForm ε Ψ y)⁻¹ * firstFundForm ε Ψ y) i k = (1 : Matrix _ _ _) i k :=
          congrFun (congrFun hmul i) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * X y k) hi
    _ = X y i := by simp

/-- Tangential projection fixes every tangent pushforward `paramTangentVec Ψ X y`. -/
theorem tanMetricProj_paramTangentVec {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) :
    tanMetricProj ε Ψ y (paramTangentVec Ψ X y) = paramTangentVec Ψ X y := by
  rw [tanMetricProj, tanMetricCoord_paramTangentVec hnd hΨ X]
  rfl

/-- Normal projection annihilates every tangent pushforward `paramTangentVec Ψ X y`. -/
theorem normMetricProj_paramTangentVec {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) :
    normMetricProj ε Ψ y (paramTangentVec Ψ X y) = 0 := by
  rw [normMetricProj, tanMetricProj_paramTangentVec hnd hΨ X, sub_self]

/-- Vanishing of `tanMetricCoord` on `normMetricProj`. -/
theorem tanMetricCoord_normMetricProj {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y) (v : Fin m → ℝ) :
    tanMetricCoord ε Ψ y (normMetricProj ε Ψ y v) = 0 := by
  ext i
  rw [tanMetricCoord_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [signedInner_normMetricProj_coordPartial hnd hΨ v j, mul_zero]

/-- Kernel property `normMetricProj (tanMetricProj v) = 0`. -/
theorem normMetricProj_tanMetricProj {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y) (v : Fin m → ℝ) :
    normMetricProj ε Ψ y (tanMetricProj ε Ψ y v) = 0 :=
  normMetricProj_paramTangentVec hnd hΨ (fun z ↦ tanMetricCoord ε Ψ z v)

/-- Idempotence `normMetricProj (normMetricProj v) = normMetricProj v`. -/
theorem normMetricProj_idem {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y) (v : Fin m → ℝ) :
    normMetricProj ε Ψ y (normMetricProj ε Ψ y v) = normMetricProj ε Ψ y v := by
  rw [normMetricProj, tanMetricProj, tanMetricCoord_normMetricProj hnd hΨ v, map_zero, sub_zero]

end MetricProjectionSplitting

section GaussWeingartenCodazziGauss

/-- **Gauss formula** for a general parameterized submanifold `Ψ : (Fin n → ℝ) → Fin m → ℝ`:
`∇̄_X (dΨ(Y))(y) = dΨ(∇_X Y)(y) + h(X, Y)(y)`. -/
theorem paramGaussFormula {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (X Y : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    ambientDeriv X (paramTangentVec Ψ Y) y =
      paramTangentVec Ψ (paramInducedConn ε Ψ X Y) y + paramSecondFF ε Ψ X Y y :=
  eq_tanMetricProj_add_normMetricProj ε Ψ y _

/-- **Weingarten formula** for an ambient vector field `ξ` along `Ψ`:
`∇̄_X ξ(y) = -dΨ(A_ξ X)(y) + ∇^⊥_X ξ(y)`. -/
theorem paramWeingartenFormula {n m : ℕ} (ε : Fin m → ℝ) (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : (Fin n → ℝ) → Fin m → ℝ) (X : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    ambientDeriv X ξ y =
      -(paramTangentVec Ψ (paramShapeOp ε Ψ ξ X) y) + paramNormalConn ε Ψ X ξ y := by
  have hneg : paramShapeOp ε Ψ ξ X = -(fun z ↦ tanMetricCoord ε Ψ z (ambientDeriv X ξ z)) := rfl
  rw [hneg, paramTangentVec_neg_right, neg_neg]
  exact eq_tanMetricProj_add_normMetricProj ε Ψ y _

private lemma signedInner_paramTangentVec_of_orth_coordPartial {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ} (hΨ : DifferentiableAt ℝ Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) {v : Fin m → ℝ}
    (hv : ∀ j : Fin n, signedInner ε v (coordPartial j Ψ y) = 0) :
    signedInner ε (paramTangentVec Ψ X y) v = 0 := by
  rw [paramTangentVec_eq_sum_coordPartial hΨ, signedInner_sum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [signedInner_smul_left, signedInner_comm, hv j, mul_zero]

private lemma fderiv_signedInner_eval {n m : ℕ} (ε : Fin m → ℝ)
    {F G : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (v : Fin n → ℝ) :
    fderiv ℝ (fun z ↦ signedInner ε (F z) (G z)) y v =
      signedInner ε (fderiv ℝ F y v) (G y) + signedInner ε (F y) (fderiv ℝ G y v) := by
  have hsum : HasFDerivAt (fun z ↦ signedInner ε (F z) (G z))
      (∑ a : Fin m,
        ε a • (F y a • fderiv ℝ (fun z ↦ G z a) y + G y a • fderiv ℝ (fun z ↦ F z a) y)) y := by
    simp only [signedInner_apply]
    refine HasFDerivAt.fun_sum fun a _ ↦ ?_
    have hFa : HasFDerivAt (fun z ↦ F z a) (fderiv ℝ (fun z ↦ F z a) y) y :=
      (differentiableAt_pi.mp hF a).hasFDerivAt
    have hGa : HasFDerivAt (fun z ↦ G z a) (fderiv ℝ (fun z ↦ G z a) y) y :=
      (differentiableAt_pi.mp hG a).hasFDerivAt
    have hmul := (hFa.mul hGa).const_mul (ε a)
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp
    ring
  have hproj : ∀ H : (Fin n → ℝ) → Fin m → ℝ, DifferentiableAt ℝ H y →
      ∀ a : Fin m, fderiv ℝ (fun z ↦ H z a) y v = fderiv ℝ H y v a := fun H hH a ↦ by
    let proj : (Fin m → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a
    have hcomp : HasFDerivAt (fun z ↦ H z a) (proj.comp (fderiv ℝ H y)) y :=
      proj.hasFDerivAt.comp y hH.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [hsum.fderiv]
  simp only [sum_apply, smul_apply, add_apply, smul_eq_mul, signedInner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hproj F hF a, hproj G hG a]
  ring

/-- **Metric compatibility** of the induced Levi-Civita connection `paramInducedConn`:
`X(⟨dΨ(Y), dΨ(Z)⟩_ε) = ⟨dΨ(∇_X Y), dΨ(Z)⟩_ε + ⟨dΨ(Y), dΨ(∇_X Z)⟩_ε`. -/
theorem signedInner_paramInducedConn_add {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : DifferentiableAt ℝ Y y) (hZ : DifferentiableAt ℝ Z y) :
    fderiv ℝ (fun z ↦ signedInner ε (paramTangentVec Ψ Y z) (paramTangentVec Ψ Z z)) y (X y) =
      signedInner ε (paramTangentVec Ψ (paramInducedConn ε Ψ X Y) y) (paramTangentVec Ψ Z y) +
        signedInner ε (paramTangentVec Ψ Y y)
          (paramTangentVec Ψ (paramInducedConn ε Ψ X Z) y) := by
  have hΨ_at : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdY : DifferentiableAt ℝ (paramTangentVec Ψ Y) y := hfderiv_diff.clm_apply hY
  have hdZ : DifferentiableAt ℝ (paramTangentVec Ψ Z) y := hfderiv_diff.clm_apply hZ
  rw [fderiv_signedInner_eval ε hdY hdZ (X y)]
  change signedInner ε (ambientDeriv X (paramTangentVec Ψ Y) y) (paramTangentVec Ψ Z y) +
      signedInner ε (paramTangentVec Ψ Y y) (ambientDeriv X (paramTangentVec Ψ Z) y) = _
  rw [paramGaussFormula ε Ψ X Y y, paramGaussFormula ε Ψ X Z y,
    signedInner_add_left, signedInner_add_right]
  simp only [paramSecondFF]
  rw [signedInner_normMetricProj_paramTangentVec hnd hΨ_at _ Z,
    signedInner_comm ε (paramTangentVec Ψ Y y) (normMetricProj ε Ψ y _),
    signedInner_normMetricProj_paramTangentVec hnd hΨ_at _ Y, add_zero, add_zero]

/-- **Shape-operator / second fundamental form duality**:
`⟨h(X, Y)(y), ξ(y)⟩_ε = ⟨dΨ(A_ξ X)(y), dΨ(Y)(y)⟩_ε` for every normal field `ξ`. -/
theorem signedInner_paramSecondFF_eq_signedInner_paramShapeOp {n m : ℕ}
    {ε : Fin m → ℝ} {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y)
    {ξ : (Fin n → ℝ) → Fin m → ℝ}
    (hξ_norm : ∀ᶠ z in nhds y, ∀ j : Fin n, signedInner ε (ξ z) (coordPartial j Ψ z) = 0)
    (hξ : DifferentiableAt ℝ ξ y) (X : (Fin n → ℝ) → Fin n → ℝ)
    {Y : (Fin n → ℝ) → Fin n → ℝ} (hY : DifferentiableAt ℝ Y y) :
    signedInner ε (paramSecondFF ε Ψ X Y y) (ξ y) =
      signedInner ε (paramTangentVec Ψ (paramShapeOp ε Ψ ξ X) y)
        (paramTangentVec Ψ Y y) := by
  have hΨ_nhd : ∀ᶠ z in nhds y, DifferentiableAt ℝ Ψ z :=
    (hΨ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by decide)
  have hΨ_at : DifferentiableAt ℝ Ψ y := hΨ_nhd.self_of_nhds
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdΨY : DifferentiableAt ℝ (paramTangentVec Ψ Y) y := hfderiv_diff.clm_apply hY
  have horth_ev : (fun z ↦ signedInner ε (ξ z) (paramTangentVec Ψ Y z)) =ᶠ[nhds y] 0 := by
    filter_upwards [hΨ_nhd, hξ_norm] with z hΨz hξz
    rw [signedInner_comm]
    exact signedInner_paramTangentVec_of_orth_coordPartial hΨz Y hξz
  have hderiv_zero :
      fderiv ℝ (fun z ↦ signedInner ε (ξ z) (paramTangentVec Ψ Y z)) y (X y) = 0 := by
    have h0 : HasFDerivAt (fun z ↦ signedInner ε (ξ z) (paramTangentVec Ψ Y z)) 0 y :=
      (hasFDerivAt_const (𝕜 := ℝ) (E := Fin n → ℝ) (0 : ℝ) y).congr_of_eventuallyEq horth_ev
    rw [h0.fderiv]
    simp
  have hdiff_prod :
      signedInner ε (ambientDeriv X ξ y) (paramTangentVec Ψ Y y) +
        signedInner ε (ambientDeriv X (paramTangentVec Ψ Y) y) (ξ y) = 0 := by
    have hsum := fderiv_signedInner_eval ε hξ hdΨY (X y)
    rw [hderiv_zero] at hsum
    change 0 = signedInner ε (ambientDeriv X ξ y) (paramTangentVec Ψ Y y) +
      signedInner ε (ξ y) (ambientDeriv X (paramTangentVec Ψ Y) y) at hsum
    linarith [signedInner_comm ε (ξ y) (ambientDeriv X (paramTangentVec Ψ Y) y)]
  rw [paramWeingartenFormula ε Ψ ξ X y, paramGaussFormula ε Ψ X Y y,
    signedInner_add_left, signedInner_add_left, signedInner_neg_left] at hdiff_prod
  have hnorm_at := hξ_norm.self_of_nhds
  have h1 : signedInner ε (paramNormalConn ε Ψ X ξ y) (paramTangentVec Ψ Y y) = 0 :=
    signedInner_normMetricProj_paramTangentVec hnd hΨ_at _ Y
  have h2 : signedInner ε (paramTangentVec Ψ (paramInducedConn ε Ψ X Y) y) (ξ y) = 0 :=
    signedInner_paramTangentVec_of_orth_coordPartial hΨ_at _ hnorm_at
  rw [h1, h2, add_zero, zero_add] at hdiff_prod
  linarith

private lemma ambientDeriv_paramTangentVec_eq {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {X Y : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hY : DifferentiableAt ℝ Y y) :
    ambientDeriv X (paramTangentVec Ψ Y) y =
      fderiv ℝ (fderiv ℝ Ψ) y (X y) (Y y) +
        paramTangentVec Ψ (fun z ↦ fderiv ℝ Y z (X z)) y := by
  have hfd : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) y) y :=
    ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hclm := hfd.clm_apply hY.hasFDerivAt
  change fderiv ℝ (fun z ↦ fderiv ℝ Ψ z (Y z)) y (X y) = _
  rw [hclm.fderiv]
  simp [paramTangentVec, ambientDeriv, ContinuousLinearMap.flip_apply, add_comm]

/-- Mixed covariant difference identity `∇̄_X(dΨ(Y)) - ∇̄_Y(dΨ(X)) = dΨ([X, Y])`. -/
theorem ambientDeriv_paramTangentVec_sub_swap {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {X Y : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) :
    ambientDeriv X (paramTangentVec Ψ Y) y - ambientDeriv Y (paramTangentVec Ψ X) y =
      paramTangentVec Ψ (VectorField.lieBracket ℝ X Y) y := by
  rw [ambientDeriv_paramTangentVec_eq hΨ hY, ambientDeriv_paramTangentVec_eq hΨ hX,
    (hΨ.isSymmSndFDerivAt (by simp)).eq (X y) (Y y)]
  have hlie : VectorField.lieBracket ℝ X Y y = fderiv ℝ Y y (X y) - fderiv ℝ X y (Y y) := by
    rw [VectorField.lieBracket_eq]
  change _ - _ = fderiv ℝ Ψ y (VectorField.lieBracket ℝ X Y y)
  simp only [paramTangentVec, ambientDeriv, hlie, map_sub]; abel

/-- **Ambient flatness**: `∇̄_X ∇̄_Y F - ∇̄_Y ∇̄_X F - ∇̄_{[X, Y]} F = 0` for any `C^2` map `F`. -/
theorem ambientDeriv_curvature_eq_zero {n m : ℕ} {F : (Fin n → ℝ) → Fin m → ℝ}
    {X Y : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F y) (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) :
    ambientDeriv X (ambientDeriv Y F) y - ambientDeriv Y (ambientDeriv X F) y -
      ambientDeriv (VectorField.lieBracket ℝ X Y) F y = 0 :=
  sub_eq_zero.mpr (ambientDeriv_paramTangentVec_sub_swap hF hX hY)

/-- Tensoriality of `paramSecondFF`:
`h(X, Y)(y) = normMetricProj ε Ψ y (D^2 Ψ(y)(X y)(Y y))`. -/
theorem paramSecondFF_eq_normMetricProj_sndFDeriv {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) {Y : (Fin n → ℝ) → Fin n → ℝ} (hY : DifferentiableAt ℝ Y y) :
    paramSecondFF ε Ψ X Y y =
      normMetricProj ε Ψ y (fderiv ℝ (fderiv ℝ Ψ) y (X y) (Y y)) := by
  rw [paramSecondFF, ambientDeriv_paramTangentVec_eq hΨ hY, normMetricProj_add,
    normMetricProj_paramTangentVec hnd (hΨ.differentiableAt (by decide)), add_zero]

/-- Left subtractivity of `paramSecondFF` in the first vector field slot. -/
theorem paramSecondFF_sub_left {n m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin n → ℝ) → Fin m → ℝ) (X₁ X₂ Y : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    paramSecondFF ε Ψ (X₁ - X₂) Y y =
      paramSecondFF ε Ψ X₁ Y y - paramSecondFF ε Ψ X₂ Y y := by
  simp only [paramSecondFF, ambientDeriv, Pi.sub_apply, map_sub]
  exact normMetricProj_sub ε Ψ y _ _

/-- **Torsion-freeness** of the induced Levi-Civita connection `paramInducedConn`:
`∇_X Y - ∇_Y X = [X, Y]`. -/
theorem paramInducedConn_sub_swap {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y)
    {X Y : (Fin n → ℝ) → Fin n → ℝ} (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) :
    paramInducedConn ε Ψ X Y y - paramInducedConn ε Ψ Y X y =
      VectorField.lieBracket ℝ X Y y := by
  have hsub : paramInducedConn ε Ψ X Y y - paramInducedConn ε Ψ Y X y =
      tanMetricCoord ε Ψ y
        (ambientDeriv X (paramTangentVec Ψ Y) y - ambientDeriv Y (paramTangentVec Ψ X) y) := by
    rw [tanMetricCoord_sub]; rfl
  rw [hsub, ambientDeriv_paramTangentVec_sub_swap hΨ hX hY,
    tanMetricCoord_paramTangentVec hnd (hΨ.differentiableAt (by decide))]

/-- **Symmetry** of the induced vector-valued second fundamental form: `h(X, Y)(y) = h(Y, X)(y)`. -/
theorem paramSecondFF_comm {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y)
    {X Y : (Fin n → ℝ) → Fin n → ℝ} (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) :
    paramSecondFF ε Ψ X Y y = paramSecondFF ε Ψ Y X y := by
  rw [← sub_eq_zero, paramSecondFF, paramSecondFF, ← normMetricProj_sub,
    ambientDeriv_paramTangentVec_sub_swap hΨ hX hY,
    normMetricProj_paramTangentVec hnd (hΨ.differentiableAt (by decide))]

/-- **Self-adjointness** of the Weingarten shape operator `paramShapeOp` with respect to the
induced metric: `⟨dΨ(A_ξ X), dΨ(Y)⟩_ε = ⟨dΨ(X), dΨ(A_ξ Y)⟩_ε`. -/
theorem signedInner_paramShapeOp_selfAdjoint {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y)
    {ξ : (Fin n → ℝ) → Fin m → ℝ}
    (hξ_norm : ∀ᶠ z in nhds y, ∀ j : Fin n, signedInner ε (ξ z) (coordPartial j Ψ z) = 0)
    (hξ : DifferentiableAt ℝ ξ y) {X Y : (Fin n → ℝ) → Fin n → ℝ}
    (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) :
    signedInner ε (paramTangentVec Ψ (paramShapeOp ε Ψ ξ X) y) (paramTangentVec Ψ Y y) =
      signedInner ε (paramTangentVec Ψ X y) (paramTangentVec Ψ (paramShapeOp ε Ψ ξ Y) y) := by
  rw [← signedInner_paramSecondFF_eq_signedInner_paramShapeOp hnd hΨ hξ_norm hξ X hY,
    signedInner_comm ε (paramTangentVec Ψ X y),
    ← signedInner_paramSecondFF_eq_signedInner_paramShapeOp hnd hΨ hξ_norm hξ Y hX,
    paramSecondFF_comm hnd hΨ hX hY]

private lemma contDiffAt_paramTangentVec_comp {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {Z : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΨ : ContDiffAt ℝ 3 Ψ y) (hZ : ContDiffAt ℝ 2 Z y) :
    ContDiffAt ℝ 2 (paramTangentVec Ψ Z) y :=
  (hΨ.fderiv_right (m := 2) (by norm_num)).clm_apply hZ

private lemma differentiableAt_ambientDeriv_paramTangentVec {n m : ℕ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {Y Z : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΨ : ContDiffAt ℝ 3 Ψ y) (hY : DifferentiableAt ℝ Y y) (hZ : ContDiffAt ℝ 2 Z y) :
    DifferentiableAt ℝ (ambientDeriv Y (paramTangentVec Ψ Z)) y :=
  (((contDiffAt_paramTangentVec_comp hΨ hZ).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply hY

private lemma coordPartial_eventuallyEq_fderiv {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {y : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ y) (j : Fin n) :
    coordPartial j Ψ =ᶠ[nhds y] fun z ↦ fderiv ℝ Ψ z (Pi.single j 1) :=
  ((hΨ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by decide)).mono
    fun z hz ↦ coordPartial_eq_fderiv_single' hz j

private lemma differentiableAt_coordPartial {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {y : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ y) (j : Fin n) :
    DifferentiableAt ℝ (coordPartial j Ψ) y :=
  (((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq (coordPartial_eventuallyEq_fderiv hΨ j)

private lemma differentiableAt_firstFundForm_entry {n m : ℕ} (ε : Fin m → ℝ)
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ y) (i j : Fin n) :
    DifferentiableAt ℝ (fun z ↦ firstFundForm ε Ψ z i j) y := by
  simp only [firstFundForm_apply, signedInner_apply]
  exact DifferentiableAt.fun_sum fun a _ ↦
    (((differentiableAt_pi.mp (differentiableAt_coordPartial hΨ i)) a).const_mul (ε a)).mul
      ((differentiableAt_pi.mp (differentiableAt_coordPartial hΨ j)) a)

private lemma differentiableAt_finset_prod' {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {y : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    DifferentiableAt ℝ (fun z ↦ ∏ i ∈ s, f i z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {A : (Fin n → ℝ) → Matrix α α ℝ} {y : Fin n → ℝ}
    (hA : ∀ i j : α, DifferentiableAt ℝ (fun z ↦ A z i j) y) :
    DifferentiableAt ℝ (fun z ↦ (A z).det) y := by
  simp_rw [Matrix.det_apply]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_finset_prod' Finset.univ fun i _ ↦ hA (σ i) i).const_smul _

private lemma differentiableAt_matrix_adjugate {n m : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} {y : Fin n → ℝ}
    (hA : ∀ i j : Fin m, DifferentiableAt ℝ (fun z ↦ A z i j) y) (i j : Fin m) :
    DifferentiableAt ℝ (fun z ↦ (A z).adjugate i j) y := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableAt_matrix_det fun p q ↦ ?_
  by_cases hp : p = j
  · subst hp; simp [Matrix.updateRow_self]
  · simpa [Matrix.updateRow_ne hp] using hA p q

private lemma differentiableAt_matrix_inv {n m : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} {y : Fin n → ℝ}
    (hA : ∀ i j : Fin m, DifferentiableAt ℝ (fun z ↦ A z i j) y)
    (hdet : (A y).det ≠ 0) (i j : Fin m) :
    DifferentiableAt ℝ (fun z ↦ (A z)⁻¹ i j) y := by
  have hfun : (fun z ↦ (A z)⁻¹ i j) = fun z ↦ (A z).det⁻¹ * (A z).adjugate i j := by
    ext z; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  exact ((differentiableAt_matrix_det hA).inv hdet).mul (differentiableAt_matrix_adjugate hA i j)

private lemma eventually_isNonDegenerateAt {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y) :
    ∀ᶠ z in nhds y, IsNonDegenerateAt ε Ψ z :=
  (differentiableAt_matrix_det
    (differentiableAt_firstFundForm_entry ε hΨ)).continuousAt.eventually_ne hnd

private lemma differentiableAt_tanMetricCoord {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {F : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y) (hF : DifferentiableAt ℝ F y) :
    DifferentiableAt ℝ (fun z ↦ tanMetricCoord ε Ψ z (F z)) y := by
  refine differentiableAt_pi.mpr fun i ↦ ?_
  simp only [tanMetricCoord_apply]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hinv := differentiableAt_matrix_inv (differentiableAt_firstFundForm_entry ε hΨ) hnd i j
  have hj := differentiableAt_coordPartial hΨ j
  have hinn : DifferentiableAt ℝ (fun z ↦ signedInner ε (F z) (coordPartial j Ψ z)) y := by
    simp only [signedInner_apply]
    exact DifferentiableAt.fun_sum fun a _ ↦
      ((differentiableAt_pi.mp hF a).const_mul (ε a)).mul ((differentiableAt_pi.mp hj) a)
  exact hinv.mul hinn

private lemma differentiableAt_normMetricProj {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {F : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 2 Ψ y) (hF : DifferentiableAt ℝ F y) :
    DifferentiableAt ℝ (fun z ↦ normMetricProj ε Ψ z (F z)) y :=
  hF.sub (((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_tanMetricCoord hnd hΨ hF))

private lemma ambientDeriv_twice_paramTangentVec_expand {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 3 Ψ y)
    {X Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : DifferentiableAt ℝ Y y) (hZ : ContDiffAt ℝ 2 Z y) :
    ambientDeriv X (ambientDeriv Y (paramTangentVec Ψ Z)) y =
      paramTangentVec Ψ (paramInducedConn ε Ψ X (paramInducedConn ε Ψ Y Z)) y +
        paramSecondFF ε Ψ X (paramInducedConn ε Ψ Y Z) y -
          paramTangentVec Ψ (paramShapeOp ε Ψ (paramSecondFF ε Ψ Y Z) X) y +
            paramNormalConn ε Ψ X (paramSecondFF ε Ψ Y Z) y := by
  have hΨ2 : ContDiffAt ℝ 2 Ψ y := hΨ.of_le (by norm_num)
  have hgauss_ev : ambientDeriv Y (paramTangentVec Ψ Z) =ᶠ[nhds y]
      paramTangentVec Ψ (paramInducedConn ε Ψ Y Z) + paramSecondFF ε Ψ Y Z :=
    Filter.Eventually.of_forall fun z ↦ paramGaussFormula ε Ψ Y Z z
  have hd_amb := differentiableAt_ambientDeriv_paramTangentVec hΨ hY hZ
  have hd_conn : DifferentiableAt ℝ (paramInducedConn ε Ψ Y Z) y :=
    differentiableAt_tanMetricCoord hnd hΨ2 hd_amb
  have hd_ff : DifferentiableAt ℝ (paramSecondFF ε Ψ Y Z) y :=
    differentiableAt_normMetricProj hnd hΨ2 hd_amb
  have hd_tan : DifferentiableAt ℝ (paramTangentVec Ψ (paramInducedConn ε Ψ Y Z)) y :=
    (hΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply hd_conn
  have hfderiv_eq : fderiv ℝ (ambientDeriv Y (paramTangentVec Ψ Z)) y =
      fderiv ℝ (paramTangentVec Ψ (paramInducedConn ε Ψ Y Z)) y +
        fderiv ℝ (paramSecondFF ε Ψ Y Z) y := by
    rw [hgauss_ev.fderiv_eq, fderiv_add hd_tan hd_ff]
  rw [ambientDeriv, hfderiv_eq, add_apply]
  change ambientDeriv X (paramTangentVec Ψ (paramInducedConn ε Ψ Y Z)) y +
      ambientDeriv X (paramSecondFF ε Ψ Y Z) y = _
  rw [paramGaussFormula ε Ψ X _ y, paramWeingartenFormula ε Ψ _ X y]; abel

/-- **Codazzi equation** for a general non-degenerate `C^3` immersion
`Ψ : (Fin n → ℝ) → E_ε^m`, proved directly from ambient flatness. -/
theorem paramSatisfiesCodazziEqAt {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 3 Ψ y)
    {X Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) (hZ : ContDiffAt ℝ 2 Z y) :
    covDerivSecondFF (paramInducedConn ε Ψ) (paramNormalConn ε Ψ) (paramSecondFF ε Ψ) X Y Z y =
      covDerivSecondFF (paramInducedConn ε Ψ) (paramNormalConn ε Ψ)
        (paramSecondFF ε Ψ) Y X Z y := by
  have hcurv := ambientDeriv_curvature_eq_zero (contDiffAt_paramTangentVec_comp hΨ hZ) hX hY
  have hXY := ambientDeriv_twice_paramTangentVec_expand hnd hΨ hY hZ (X := X)
  have hYX := ambientDeriv_twice_paramTangentVec_expand hnd hΨ hX hZ (X := Y)
  have hΨ_at : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (by decide)
  have hproj0 := congr_arg (normMetricProj ε Ψ y) hcurv
  rw [normMetricProj_zero, normMetricProj_sub, normMetricProj_sub, hXY, hYX,
    paramGaussFormula ε Ψ (VectorField.lieBracket ℝ X Y) Z y] at hproj0
  have hp : ∀ W, normMetricProj ε Ψ y (paramTangentVec Ψ W y) = 0 :=
    fun W ↦ normMetricProj_paramTangentVec hnd hΨ_at W
  have hpn : ∀ X' ξ', normMetricProj ε Ψ y (paramNormalConn ε Ψ X' ξ' y) =
      paramNormalConn ε Ψ X' ξ' y := fun X' ξ' ↦ normMetricProj_idem hnd hΨ_at _
  have hps : ∀ X' Y', normMetricProj ε Ψ y (paramSecondFF ε Ψ X' Y' y) =
      paramSecondFF ε Ψ X' Y' y := fun X' Y' ↦ normMetricProj_idem hnd hΨ_at _
  rw [normMetricProj_add, normMetricProj_sub, normMetricProj_add, hp, hps, hp, hpn,
    normMetricProj_add, normMetricProj_sub, normMetricProj_add, hp, hps, hp, hpn,
    normMetricProj_add, hp, hps] at hproj0
  simp only [zero_add, sub_zero] at hproj0
  have htor : VectorField.lieBracket ℝ X Y y =
      paramInducedConn ε Ψ X Y y - paramInducedConn ε Ψ Y X y :=
    (paramInducedConn_sub_swap hnd (hΨ.of_le (by norm_num)) hX hY).symm
  have hbr_ff : paramSecondFF ε Ψ (VectorField.lieBracket ℝ X Y) Z y =
      paramSecondFF ε Ψ (paramInducedConn ε Ψ X Y) Z y -
        paramSecondFF ε Ψ (paramInducedConn ε Ψ Y X) Z y := by
    simp only [paramSecondFF, ambientDeriv, htor, map_sub]; exact normMetricProj_sub ε Ψ y _ _
  rw [hbr_ff] at hproj0
  rw [covDerivSecondFF_apply, covDerivSecondFF_apply]
  change paramNormalConn ε Ψ X (paramSecondFF ε Ψ Y Z) y -
      paramSecondFF ε Ψ (paramInducedConn ε Ψ X Y) Z y -
      paramSecondFF ε Ψ Y (paramInducedConn ε Ψ X Z) y =
    paramNormalConn ε Ψ Y (paramSecondFF ε Ψ X Z) y -
      paramSecondFF ε Ψ (paramInducedConn ε Ψ Y X) Z y -
      paramSecondFF ε Ψ X (paramInducedConn ε Ψ Y Z) y
  exact sub_eq_zero.mp (by rw [← hproj0]; abel)

/-- **Gauss equation** for a general non-degenerate `C^3` immersion
`Ψ : (Fin n → ℝ) → E_ε^m`, proved directly from ambient flatness and Weingarten duality. -/
theorem paramSatisfiesGaussEqAt {n m : ℕ} {ε : Fin m → ℝ}
    {Ψ : (Fin n → ℝ) → Fin m → ℝ} {y : Fin n → ℝ}
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : ContDiffAt ℝ 3 Ψ y)
    {X Y Z W : (Fin n → ℝ) → Fin n → ℝ}
    (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y)
    (hZ : ContDiffAt ℝ 2 Z y) (hW : DifferentiableAt ℝ W y) :
    signedInner ε
        (paramTangentVec Ψ
          (curvatureTensor (paramInducedConn ε Ψ) (VectorField.lieBracket ℝ) X Y Z) y)
        (paramTangentVec Ψ W y) =
      signedInner ε (paramSecondFF ε Ψ X W y) (paramSecondFF ε Ψ Y Z y) -
        signedInner ε (paramSecondFF ε Ψ X Z y) (paramSecondFF ε Ψ Y W y) := by
  have hcurv := ambientDeriv_curvature_eq_zero (contDiffAt_paramTangentVec_comp hΨ hZ) hX hY
  have hXY := ambientDeriv_twice_paramTangentVec_expand hnd hΨ hY hZ (X := X)
  have hYX := ambientDeriv_twice_paramTangentVec_expand hnd hΨ hX hZ (X := Y)
  have hΨ_at : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (by decide)
  have hpair0 := congr_arg (fun v ↦ signedInner ε v (paramTangentVec Ψ W y)) hcurv
  rw [signedInner_zero_left, signedInner_sub_left, signedInner_sub_left, hXY, hYX,
    paramGaussFormula ε Ψ (VectorField.lieBracket ℝ X Y) Z y] at hpair0
  have hfnorm : ∀ v, signedInner ε (normMetricProj ε Ψ y v) (paramTangentVec Ψ W y) = 0 :=
    fun v ↦ signedInner_normMetricProj_paramTangentVec hnd hΨ_at v W
  have hs1 : ∀ a b c d : Fin m → ℝ,
      signedInner ε (a + b - c + d) (paramTangentVec Ψ W y) =
        signedInner ε a (paramTangentVec Ψ W y) + signedInner ε b (paramTangentVec Ψ W y) -
          signedInner ε c (paramTangentVec Ψ W y) + signedInner ε d (paramTangentVec Ψ W y) :=
    fun a b c d ↦ by rw [signedInner_add_left, signedInner_sub_left, signedInner_add_left]
  rw [hs1, hs1, signedInner_add_left] at hpair0
  have hf_ff : ∀ A B, signedInner ε (paramSecondFF ε Ψ A B y) (paramTangentVec Ψ W y) = 0 :=
    fun A B ↦ hfnorm _
  have hf_nc : ∀ A ξ, signedInner ε (paramNormalConn ε Ψ A ξ y) (paramTangentVec Ψ W y) = 0 :=
    fun A ξ ↦ hfnorm _
  rw [hf_ff, hf_ff, hf_ff, hf_nc, hf_nc] at hpair0
  have hΨ2 : ContDiffAt ℝ 2 Ψ y := hΨ.of_le (by norm_num)
  have hΨ_nhd : ∀ᶠ z in nhds y, DifferentiableAt ℝ Ψ z :=
    (hΨ2.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by decide)
  have hnd_nhd := eventually_isNonDegenerateAt hnd hΨ2
  have hd_ffYZ := differentiableAt_normMetricProj hnd hΨ2
    (differentiableAt_ambientDeriv_paramTangentVec hΨ hY hZ)
  have hd_ffXZ := differentiableAt_normMetricProj hnd hΨ2
    (differentiableAt_ambientDeriv_paramTangentVec hΨ hX hZ)
  have hnorm_ff : ∀ A B,
      ∀ᶠ z in nhds y, ∀ j : Fin n,
        signedInner ε (paramSecondFF ε Ψ A B z) (coordPartial j Ψ z) = 0 := by
    intro A B
    exact (hnd_nhd.and hΨ_nhd).mono fun z ⟨hndz, hΨz⟩ ↦
      signedInner_normMetricProj_coordPartial hndz hΨz _
  have hshape1 :
      signedInner ε (paramTangentVec Ψ (paramShapeOp ε Ψ (paramSecondFF ε Ψ Y Z) X) y)
          (paramTangentVec Ψ W y) =
        signedInner ε (paramSecondFF ε Ψ X W y) (paramSecondFF ε Ψ Y Z y) :=
    (signedInner_paramSecondFF_eq_signedInner_paramShapeOp hnd hΨ2 (hnorm_ff Y Z)
      hd_ffYZ X hW).symm
  have hshape2 :
      signedInner ε (paramTangentVec Ψ (paramShapeOp ε Ψ (paramSecondFF ε Ψ X Z) Y) y)
          (paramTangentVec Ψ W y) =
        signedInner ε (paramSecondFF ε Ψ X Z y) (paramSecondFF ε Ψ Y W y) := by
    rw [← signedInner_paramSecondFF_eq_signedInner_paramShapeOp hnd hΨ2 (hnorm_ff X Z)
        hd_ffXZ Y hW, signedInner_comm]
  have hcurv_eq :
      paramTangentVec Ψ
          (curvatureTensor (paramInducedConn ε Ψ) (VectorField.lieBracket ℝ) X Y Z) y =
        paramTangentVec Ψ (paramInducedConn ε Ψ X (paramInducedConn ε Ψ Y Z)) y -
          paramTangentVec Ψ (paramInducedConn ε Ψ Y (paramInducedConn ε Ψ X Z)) y -
          paramTangentVec Ψ (paramInducedConn ε Ψ (VectorField.lieBracket ℝ X Y) Z) y := by
    rw [curvatureTensor_apply, paramTangentVec_sub_right, paramTangentVec_sub_right]
  rw [hcurv_eq, signedInner_sub_left, signedInner_sub_left]
  linarith

end GaussWeingartenCodazziGauss

section AdaptedFrameSpecializations

/-- Orthogonal splitting `v = tanFrameProj ε η e v + normFrameProj ε η e v` in an adapted frame. -/
theorem eq_tanFrameProj_add_normFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (hε : IsCausalSignVec ε)
    (he : IsPseudoOrthonormalFrame ε η e) (v : Fin (n + k) → ℝ) :
    v = tanFrameProj ε η e v + normFrameProj ε η e v := by
  conv_lhs => rw [eq_sum_dualOneForm_smul hε he v]
  rw [Fin.sum_univ_add, tanFrameProj, normFrameProj]
  simp [dualOneForm_apply]

/-- Orthogonality of tangential frame projections against every normal frame vector. -/
theorem signedInner_tanFrameProj_normal {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (v : Fin (n + k) → ℝ) (r : Fin k) :
    signedInner ε (tanFrameProj ε η e v) (e (Fin.natAdd n r)) = 0 := by
  rw [tanFrameProj, signedInner_sum_left]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [signedInner_smul_left, he.signedInner_of_ne (castAdd_ne_natAdd' j r), mul_zero]

/-- Orthogonality of normal frame projections against every tangent frame vector. -/
theorem signedInner_normFrameProj_tangent {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (v : Fin (n + k) → ℝ) (j : Fin n) :
    signedInner ε (normFrameProj ε η e v) (e (Fin.castAdd k j)) = 0 := by
  rw [normFrameProj, signedInner_sum_left]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [signedInner_smul_left, he.signedInner_of_ne (castAdd_ne_natAdd' j r).symm, mul_zero]

/-- Mutual orthogonality of tangential and normal frame projections. -/
theorem signedInner_tanFrameProj_normFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (u v : Fin (n + k) → ℝ) :
    signedInner ε (tanFrameProj ε η e u) (normFrameProj ε η e v) = 0 := by
  rw [normFrameProj, signedInner_sum_right]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [signedInner_smul_right, signedInner_tanFrameProj_normal he, mul_zero]

/-- Vanishing of `normFrameProj` at `0`. -/
@[simp] theorem normFrameProj_zero {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) : normFrameProj ε η e 0 = 0 := by
  simp [normFrameProj]

/-- Additivity of `normFrameProj`. -/
theorem normFrameProj_add {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (u v : Fin (n + k) → ℝ) :
    normFrameProj ε η e (u + v) = normFrameProj ε η e u + normFrameProj ε η e v := by
  rw [normFrameProj, normFrameProj, normFrameProj, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [signedInner_add_left, mul_add, add_smul]

/-- Subtractivity of `normFrameProj`. -/
theorem normFrameProj_sub {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (u v : Fin (n + k) → ℝ) :
    normFrameProj ε η e (u - v) = normFrameProj ε η e u - normFrameProj ε η e v := by
  rw [normFrameProj, normFrameProj, normFrameProj, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [signedInner_sub_left, mul_sub, sub_smul]

/-- Scalar homogeneity of `normFrameProj`. -/
theorem normFrameProj_smul {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (c : ℝ) (v : Fin (n + k) → ℝ) :
    normFrameProj ε η e (c • v) = c • normFrameProj ε η e v := by
  rw [normFrameProj, normFrameProj, Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [signedInner_smul_left, smul_smul, mul_left_comm]

/-- Kernel property `normFrameProj (tanFrameProj v) = 0`. -/
theorem normFrameProj_tanFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (v : Fin (n + k) → ℝ) :
    normFrameProj ε η e (tanFrameProj ε η e v) = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by rw [signedInner_tanFrameProj_normal he, mul_zero, zero_smul]

/-- Idempotence `normFrameProj (normFrameProj v) = normFrameProj v`. -/
theorem normFrameProj_idem {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (v : Fin (n + k) → ℝ) :
    normFrameProj ε η e (normFrameProj ε η e v) = normFrameProj ε η e v := by
  rw [normFrameProj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [normFrameProj, signedInner_sum_left, Finset.sum_eq_single r]
  · rw [signedInner_smul_left, he.signedInner_self,
      show η (Fin.natAdd n r) * signedInner ε v (e (Fin.natAdd n r)) * η (Fin.natAdd n r) =
        (η (Fin.natAdd n r) * η (Fin.natAdd n r)) * signedInner ε v (e (Fin.natAdd n r)) by ring,
      he.isCausalSignVec.mul_self, one_mul]
  · intro s _ hsr; rw [signedInner_smul_left, he.signedInner_of_ne (by simpa using hsr), mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Vanishing of `tanFrameCoord` on `normFrameProj`. -/
theorem tanFrameCoord_normFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    (D : (Fin n → ℝ) → Fin n → ℝ) {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (he : IsPseudoOrthonormalFrame ε η (e y)) (v : Fin (n + k) → ℝ) :
    tanFrameCoord ε η D e y (normFrameProj ε η (e y) v) = 0 := by
  ext j
  rw [tanFrameCoord, signedInner_normFrameProj_tangent he, mul_zero, Pi.zero_apply]

/-- For any general adapted pseudo-orthonormal frame `e` at a non-degenerate point `y` (not
requiring orthogonal coordinate lines), `tanMetricProj ε Ψ y v = tanFrameProj ε η (e y) v`. -/
theorem tanMetricProj_eq_tanFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {e : Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η e)
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (horth : ∀ (i : Fin n) (r : Fin k), signedInner ε (coordPartial i Ψ y) (e (Fin.natAdd n r)) = 0)
    (v : Fin (n + k) → ℝ) :
    tanMetricProj ε Ψ y v = tanFrameProj ε η e v := by
  let w : Fin (n + k) → ℝ := tanFrameProj ε η e v - tanMetricProj ε Ψ y v
  have horth' : ∀ (i : Fin n) (r : Fin k),
      signedInner ε (e (Fin.natAdd n r)) (coordPartial i Ψ y) = 0 :=
    fun i r ↦ (signedInner_comm _ _ _).trans (horth i r)
  have hnorm_tanM : normFrameProj ε η e (tanMetricProj ε Ψ y v) = 0 := by
    rw [tanMetricProj_eq_sum_coordPartial ε hΨ v]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hs : signedInner ε (∑ i : Fin n, tanMetricCoord ε Ψ y v i • coordPartial i Ψ y)
        (e (Fin.natAdd n r)) = 0 := by
      rw [signedInner_sum_left]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [signedInner_smul_left, horth i r, mul_zero]
    rw [hs, mul_zero, zero_smul]
  have hnorm_w : normFrameProj ε η e w = 0 := by
    rw [normFrameProj_sub, normFrameProj_tanFrameProj he v, hnorm_tanM, sub_zero]
  let c : Fin n → ℝ := fun j ↦ η (Fin.castAdd k j) * signedInner ε w (e (Fin.castAdd k j))
  have hw_exp : w = ∑ j : Fin n, c j • e (Fin.castAdd k j) := by
    conv_lhs => rw [eq_tanFrameProj_add_normFrameProj hε he w, hnorm_w, add_zero]
    rfl
  have hcoord_orth : ∀ i : Fin n, signedInner ε (coordPartial i Ψ y) w = 0 := fun i ↦ by
    have hnf_ci : signedInner ε (normFrameProj ε η e v) (coordPartial i Ψ y) = 0 := by
      rw [normFrameProj, signedInner_sum_left]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [signedInner_smul_left, horth' i r, mul_zero]
    have htf_ci : signedInner ε (tanFrameProj ε η e v) (coordPartial i Ψ y) =
        signedInner ε v (coordPartial i Ψ y) := by
      conv_rhs =>
        rw [eq_tanFrameProj_add_normFrameProj hε he v, signedInner_add_left, hnf_ci, add_zero]
    rw [signedInner_comm, signedInner_sub_left, htf_ci,
      signedInner_tanMetricProj_coordPartial hnd hΨ v i, sub_self]
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ signedInner ε (coordPartial i Ψ y) (e (Fin.castAdd k j))
  have hci_exp : ∀ i : Fin n, coordPartial i Ψ y =
      ∑ j : Fin n, (η (Fin.castAdd k j) * B i j) • e (Fin.castAdd k j) := fun i ↦ by
    have hn : normFrameProj ε η e (coordPartial i Ψ y) = 0 := by
      rw [normFrameProj]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [horth i r, mul_zero, zero_smul]
    conv_lhs => rw [eq_tanFrameProj_add_normFrameProj hε he (coordPartial i Ψ y), hn, add_zero]
    rfl
  have hg_fac : firstFundForm ε Ψ y =
      B * Matrix.diagonal (fun j : Fin n ↦ η (Fin.castAdd k j)) * Bᵀ := by
    ext i l
    rw [firstFundForm_apply, hci_exp i, hci_exp l, signedInner_sum_left]
    have hdiag : (B * Matrix.diagonal (fun j : Fin n ↦ η (Fin.castAdd k j)) * Bᵀ) i l =
        ∑ j : Fin n, η (Fin.castAdd k j) * B i j * B l j := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiag]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [signedInner_sum_right, Finset.sum_eq_single j]
    · rw [signedInner_smul_left, signedInner_smul_right, he.signedInner_self]
      have hsq : η (Fin.castAdd k j) * η (Fin.castAdd k j) = 1 :=
        he.isCausalSignVec.mul_self _
      calc
        η (Fin.castAdd k j) * B i j * (η (Fin.castAdd k j) * B l j * η (Fin.castAdd k j))
          = (η (Fin.castAdd k j) * η (Fin.castAdd k j)) *
              (η (Fin.castAdd k j) * B i j * B l j) := by ring
        _ = η (Fin.castAdd k j) * B i j * B l j := by rw [hsq, one_mul]
    · intro p _ hpj
      rw [signedInner_smul_left, signedInner_smul_right,
        he.signedInner_of_ne (fun h ↦ hpj (Fin.castAdd_inj.mp h).symm), mul_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hB_det : B.det ≠ 0 := by
    have hdet : (firstFundForm ε Ψ y).det ≠ 0 := hnd
    rw [hg_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hdet)
  have hBc : B *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply]
    have hci := hcoord_orth i
    rw [hw_exp, signedInner_sum_right] at hci
    rw [← hci]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [signedInner_smul_right, mul_comm]
  have hc_zero : c = 0 := by
    have hmul : B⁻¹ *ᵥ (B *ᵥ c) = B⁻¹ *ᵥ 0 := congrArg (B⁻¹ *ᵥ ·) hBc
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  have hw_zero : w = 0 := by
    rw [hw_exp]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [show c j = 0 from congrFun hc_zero j, zero_smul]
  exact (sub_eq_zero.mp hw_zero).symm

/-- For any general adapted pseudo-orthonormal frame `e` at a non-degenerate point `y`,
`normMetricProj ε Ψ y v = normFrameProj ε η (e y) v`. -/
theorem normMetricProj_eq_normFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {e : Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η e)
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (horth : ∀ (i : Fin n) (r : Fin k), signedInner ε (coordPartial i Ψ y) (e (Fin.natAdd n r)) = 0)
    (v : Fin (n + k) → ℝ) :
    normMetricProj ε Ψ y v = normFrameProj ε η e v := by
  have h1 : tanMetricProj ε Ψ y v + normMetricProj ε Ψ y v =
      tanFrameProj ε η e v + normFrameProj ε η e v :=
    (eq_tanMetricProj_add_normMetricProj ε Ψ y v).symm.trans
      (eq_tanFrameProj_add_normFrameProj hε he v)
  rw [tanMetricProj_eq_tanFrameProj hε he hnd hΨ horth v] at h1
  exact add_left_cancel h1

/-- Second fundamental form specialization to any adapted pseudo-orthonormal moving frame `e`. -/
theorem paramSecondFF_eq_normFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (horth : ∀ (i : Fin n) (r : Fin k),
      signedInner ε (coordPartial i Ψ y) (e y (Fin.natAdd n r)) = 0)
    (X Y : (Fin n → ℝ) → Fin n → ℝ) :
    paramSecondFF ε Ψ X Y y = normFrameProj ε η (e y) (ambientDeriv X (paramTangentVec Ψ Y) y) :=
  normMetricProj_eq_normFrameProj hε he hnd hΨ horth _

/-- Normal connection specialization to any adapted pseudo-orthonormal moving frame `e`. -/
theorem paramNormalConn_eq_normFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hnd : IsNonDegenerateAt ε Ψ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (horth : ∀ (i : Fin n) (r : Fin k),
      signedInner ε (coordPartial i Ψ y) (e y (Fin.natAdd n r)) = 0)
    (X : (Fin n → ℝ) → Fin n → ℝ) (ξ : (Fin n → ℝ) → Fin (n + k) → ℝ) :
    paramNormalConn ε Ψ X ξ y = normFrameProj ε η (e y) (ambientDeriv X ξ y) :=
  normMetricProj_eq_normFrameProj hε he hnd hΨ horth _

/-- Pushforward of `coordFrameVec D i` along `Ψ` recovers the `i`-th tangent frame vector `e_i`. -/
theorem paramTangentVec_coordFrameVec {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (i : Fin n) :
    paramTangentVec Ψ (coordFrameVec D i) y = e y (Fin.castAdd k i) := by
  rw [paramTangentVec_eq_sum_coordPartial hΨ, Finset.sum_eq_single i]
  · rw [coordFrameVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      hframe.coordPartial_eq i, smul_smul, inv_mul_cancel₀ (hframe.scale_ne_zero i), one_smul]
  · intro j _ hji; simp [coordFrameVec, Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Specialization of `tanMetricCoord` to an orthogonal adapted frame `(D, e)`:
`tanMetricCoord ε Ψ y v = tanFrameCoord ε η D e y v`. -/
theorem tanMetricCoord_eq_tanFrameCoord {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (v : Fin (n + k) → ℝ) :
    tanMetricCoord ε Ψ y v = tanFrameCoord ε η D e y v := by
  have hdiag : firstFundForm ε Ψ y =
      Matrix.diagonal (fun i : Fin n ↦ η (Fin.castAdd k i) * D y i ^ 2) :=
    firstFundForm_eq_diagonal_of_isOrthogonalAdaptedFrameAt hframe
  have hinv : (firstFundForm ε Ψ y)⁻¹ =
      Matrix.diagonal (fun i : Fin n ↦ (η (Fin.castAdd k i) * D y i ^ 2)⁻¹) := by
    rw [hdiag]
    refine Matrix.inv_eq_right_inv (by
      ext i j; by_cases hij : i = j <;>
        simp [hij, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
      simpa [mul_inv_rev, mul_comm, mul_left_comm] using mul_inv_cancel₀
        (mul_ne_zero (hframe.isPseudoOrthonormalFrame.isCausalSignVec.ne_zero (Fin.castAdd k j))
          (pow_ne_zero 2 (hframe.scale_ne_zero j))))
  ext i
  rw [tanMetricCoord_apply, hinv]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, tanFrameCoord, hframe.coordPartial_eq i, signedInner_smul_right]
  have hη := hframe.isPseudoOrthonormalFrame.isCausalSignVec.mul_self (Fin.castAdd k i)
  field_simp [hframe.isPseudoOrthonormalFrame.isCausalSignVec.ne_zero (Fin.castAdd k i),
    hframe.scale_ne_zero i]
  rw [sq, hη, one_mul]

/-- Induced connection specialization in an orthogonal adapted frame `(D, e)`. -/
theorem paramInducedConn_eq_tanFrameCoord {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (X Y : (Fin n → ℝ) → Fin n → ℝ) :
    paramInducedConn ε Ψ X Y y =
      tanFrameCoord ε η D e y (ambientDeriv X (paramTangentVec Ψ Y) y) :=
  tanMetricCoord_eq_tanFrameCoord hframe _

/-- Shape operator specialization in an orthogonal adapted frame `(D, e)`. -/
theorem paramShapeOp_eq_neg_tanFrameCoord {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (ξ : (Fin n → ℝ) → Fin (n + k) → ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) :
    paramShapeOp ε Ψ ξ X y = -tanFrameCoord ε η D e y (ambientDeriv X ξ y) := by
  rw [paramShapeOp, tanMetricCoord_eq_tanFrameCoord hframe]

/-- Pushforward of `tanFrameCoord ε η D e · v` recovers `tanFrameProj ε η (e y) v`. -/
theorem paramTangentVec_tanFrameCoord_eq_tanFrameProj {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (v : Fin (n + k) → ℝ) :
    paramTangentVec Ψ (fun z ↦ tanFrameCoord ε η D e z v) y = tanFrameProj ε η (e y) v := by
  rw [paramTangentVec_eq_sum_coordPartial hΨ, tanFrameProj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tanFrameCoord, hframe.coordPartial_eq j, smul_smul,
    show (D y j)⁻¹ * η (Fin.castAdd k j) * signedInner ε v (e y (Fin.castAdd k j)) * D y j =
      ((D y j)⁻¹ * D y j) * (η (Fin.castAdd k j) * signedInner ε v (e y (Fin.castAdd k j))) by
        ring,
    inv_mul_cancel₀ (hframe.scale_ne_zero j), one_mul]

/-- Left inverse property `tanFrameCoord (paramTangentVec Ψ X y) = X y`. -/
theorem tanFrameCoord_paramTangentVec {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) :
    tanFrameCoord ε η D e y (paramTangentVec Ψ X y) = X y := by
  rw [← tanMetricCoord_eq_tanFrameCoord hframe]
  exact tanMetricCoord_paramTangentVec hframe.isNonDegenerateAt hΨ X

/-- Normal frame projection annihilates every tangential pushforward `paramTangentVec Ψ X y`. -/
theorem normFrameProj_paramTangentVec {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (X : (Fin n → ℝ) → Fin n → ℝ) :
    normFrameProj ε η (e y) (paramTangentVec Ψ X y) = 0 := by
  rw [normFrameProj, paramTangentVec_eq_sum_coordPartial hΨ]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hzero : signedInner ε (∑ i : Fin n, X y i • coordPartial i Ψ y) (e y (Fin.natAdd n r)) =
      0 := by
    rw [signedInner_sum_left]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hframe.coordPartial_eq i, smul_smul, signedInner_smul_left,
        hframe.isPseudoOrthonormalFrame.signedInner_of_ne (castAdd_ne_natAdd' i r), mul_zero]
  rw [hzero, mul_zero, zero_smul]

/-- Evaluating `paramSecondFF` on orthonormal coordinate frame fields `(E_i, E_j)` recovers
`secondFFVec η (e y) (paramSecondFFCoeff ε D e y) i j`. -/
theorem paramSecondFF_coordFrameVec_eq_secondFFVec {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε)
    (hframe : ∀ᶠ z in nhds y, IsOrthogonalAdaptedFrameAt ε η Ψ D e z)
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he : DifferentiableAt ℝ e y) (i j : Fin n) :
    paramSecondFF ε Ψ (coordFrameVec D i) (coordFrameVec D j) y =
      secondFFVec η (e y) (paramSecondFFCoeff ε D e y) i j := by
  have hΨ_nhd : ∀ᶠ z in nhds y, DifferentiableAt ℝ Ψ z :=
    (hΨ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by decide)
  have hev : paramTangentVec Ψ (coordFrameVec D j) =ᶠ[nhds y] fun z ↦ e z (Fin.castAdd k j) :=
    (hframe.and hΨ_nhd).mono fun z ⟨hfz, hΨz⟩ ↦ paramTangentVec_coordFrameVec hfz hΨz j
  have hamb : ambientDeriv (coordFrameVec D i) (paramTangentVec Ψ (coordFrameVec D j)) y =
      frameDirDeriv D i (fun z ↦ e z (Fin.castAdd k j)) y := by
    rw [ambientDeriv, hev.fderiv_eq, coordFrameVec, ContinuousLinearMap.map_smul,
      ← coordPartial_eq_fderiv_single' ((differentiableAt_pi.mp he) (Fin.castAdd k j)) i,
      frameDirDeriv_def]
  have hfat := hframe.self_of_nhds
  have horth_c : ∀ (p : Fin n) (r : Fin k),
      signedInner ε (coordPartial p Ψ y) (e y (Fin.natAdd n r)) = 0 := fun p r ↦ by
    rw [hfat.coordPartial_eq p, signedInner_smul_left,
      hfat.isPseudoOrthonormalFrame.signedInner_of_ne (castAdd_ne_natAdd' p r), mul_zero]
  rw [paramSecondFF_eq_normFrameProj hε hfat.isPseudoOrthonormalFrame hfat.isNonDegenerateAt
    (hΨ.differentiableAt (by decide)) horth_c, hamb, normFrameProj, secondFFVec_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [paramSecondFFCoeff_apply]

private lemma contDiffAt_coordFrameVec {n : ℕ} {D : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hD : ContDiffAt ℝ 2 D y) (i : Fin n) (hD_ne : D y i ≠ 0) :
    ContDiffAt ℝ 2 (coordFrameVec D i) y :=
  (((ContinuousLinearMap.proj i (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)).contDiff.contDiffAt.comp y
    hD).inv hD_ne).smul contDiffAt_const

/-- **Intrinsic-to-extrinsic Gaussian curvature identity** for a surface (`n = 2, k = 2`) in
`E_ε^4`: the Gaussian curvature of the induced Levi-Civita connection `paramInducedConn` along
`(coordFrameVec D 0, coordFrameVec D 1)` equals `paramSurfaceGaussCurv ε η D e y`. -/
theorem paramSurfaceGaussCurvature_eq_paramSurfaceGaussCurv {ε η : Fin 4 → ℝ}
    {Ψ : (Fin 2 → ℝ) → Fin 4 → ℝ} {D : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ} {y : Fin 2 → ℝ}
    (hε : IsCausalSignVec ε)
    (hframe : ∀ᶠ z in nhds y, IsOrthogonalAdaptedFrameAt (n := 2) (k := 2) ε η Ψ D e z)
    (hΨ : ContDiffAt ℝ 3 Ψ y) (hD : ContDiffAt ℝ 2 D y) (he : DifferentiableAt ℝ e y) :
    surfaceGaussianCurvature
        (fun X Y ↦ signedInner ε (paramTangentVec Ψ X y) (paramTangentVec Ψ Y y))
        (curvatureTensor (paramInducedConn ε Ψ) (VectorField.lieBracket ℝ))
        (η 0) (η 1) (coordFrameVec D 0) (coordFrameVec D 1) =
      paramSurfaceGaussCurv ε η D e y := by
  have hD_ne := hframe.self_of_nhds.scale_ne_zero
  have hc0 : ContDiffAt ℝ 2 (coordFrameVec D 0) y := contDiffAt_coordFrameVec hD 0 (hD_ne 0)
  have hc1 : ContDiffAt ℝ 2 (coordFrameVec D 1) y := contDiffAt_coordFrameVec hD 1 (hD_ne 1)
  have hΨ2 : ContDiffAt ℝ 2 Ψ y := hΨ.of_le (by norm_num)
  have hgauss := paramSatisfiesGaussEqAt hframe.self_of_nhds.isNonDegenerateAt hΨ
    (hc0.differentiableAt (by decide)) (hc1.differentiableAt (by decide))
    hc1 (hc0.differentiableAt (by decide))
  rw [surfaceGaussianCurvature_apply]
  change η 0 * η 1 * _ = _
  rw [hgauss, paramSecondFF_coordFrameVec_eq_secondFFVec hε hframe hΨ2 he 0 0,
    paramSecondFF_coordFrameVec_eq_secondFFVec hε hframe hΨ2 he 1 1,
    paramSecondFF_coordFrameVec_eq_secondFFVec hε hframe hΨ2 he 0 1,
    paramSecondFF_coordFrameVec_eq_secondFFVec hε hframe hΨ2 he 1 0]
  have horth := hframe.self_of_nhds.isPseudoOrthonormalFrame
  have pair_ff : ∀ i j p q : Fin 2,
      signedInner ε (secondFFVec (n := 2) (k := 2) η (e y) (paramSecondFFCoeff ε D e y) i j)
          (secondFFVec (n := 2) (k := 2) η (e y) (paramSecondFFCoeff ε D e y) p q) =
        ∑ r : Fin 2, η (Fin.natAdd 2 r) *
          (paramSecondFFCoeff ε D e y i j r * paramSecondFFCoeff ε D e y p q r) :=
    fun i j p q ↦ by
      rw [secondFFVec_def, signedInner_sum_left]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [signedInner_smul_left, signedInner_comm, signedInner_secondFFVec_normal horth]; ring
  have hcomm : secondFFVec (n := 2) (k := 2) η (e y) (paramSecondFFCoeff ε D e y) 0 1 =
      secondFFVec (n := 2) (k := 2) η (e y) (paramSecondFFCoeff ε D e y) 1 0 := by
    rw [← paramSecondFF_coordFrameVec_eq_secondFFVec hε hframe hΨ2 he 0 1,
      ← paramSecondFF_coordFrameVec_eq_secondFFVec hε hframe hΨ2 he 1 0]
    exact paramSecondFF_comm hframe.self_of_nhds.isNonDegenerateAt hΨ2
      (hc0.differentiableAt (by decide)) (hc1.differentiableAt (by decide))
  have hsym : ∀ r : Fin 2, paramSecondFFCoeff (n := 2) (k := 2) ε D e y 1 0 r =
      paramSecondFFCoeff (n := 2) (k := 2) ε D e y 0 1 r := fun r ↦ by
    have hp := congr_arg (fun v ↦ signedInner ε v (e y (Fin.natAdd 2 r))) hcomm.symm
    rwa [signedInner_secondFFVec_normal horth, signedInner_secondFFVec_normal horth] at hp
  have hn0 : Fin.natAdd 2 (0 : Fin 2) = 2 := rfl
  have hn1 : Fin.natAdd 2 (1 : Fin 2) = 3 := rfl
  rw [pair_ff 0 0 1 1, pair_ff 0 1 1 0, Fin.sum_univ_two, Fin.sum_univ_two, hsym 0, hsym 1,
    paramSurfaceGaussCurv_def, hn0, hn1]
  ring

end AdaptedFrameSpecializations

section NonVacuity

private def saddleSurface (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, x 0 * x 1]

private lemma saddleSurface_contDiff : ContDiff ℝ ∞ saddleSurface := by
  refine contDiff_pi.mpr fun a ↦ ?_
  have hc0 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 0 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 1 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  fin_cases a <;> [exact hc0; exact hc1; exact hc0.mul hc1]

private lemma saddleSurface_coordPartial (x : Fin 2 → ℝ) :
    coordPartial 0 saddleSurface x = ![1, 0, x 1] ∧
      coordPartial 1 saddleSurface x = ![0, 1, x 0] := by
  refine ⟨HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_),
      HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)⟩ <;> fin_cases a
  · simpa [saddleSurface] using hasDerivAt_id' (x 0)
  · simpa [saddleSurface] using hasDerivAt_const (x 0) (x 1)
  · simpa [saddleSurface] using (hasDerivAt_id' (x 0)).mul_const (x 1)
  · simpa [saddleSurface] using hasDerivAt_const (x 1) (x 0)
  · simpa [saddleSurface] using hasDerivAt_id' (x 1)
  · simpa [saddleSurface] using (hasDerivAt_id' (x 1)).const_mul (x 0)

/-- Non-vacuity check for a genuinely non-orthogonal immersion `Ψ(u, v) = (u, v, u * v)` in
`E_ε^3` (`σ ∈ {1, -1}`): `g_{01} ≠ 0`, `IsNonDegenerateAt` holds, `paramSecondFF ≠ 0`, and
both Codazzi and Gauss equations hold. -/
private theorem saddleSurface_nonOrthogonal_codazzi_gauss (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let ε : Fin 3 → ℝ := ![1, 1, σ]
    let y : Fin 2 → ℝ := if σ = 1 then ![1, 1] else ![1 / 2, 1 / 2]
    firstFundForm ε saddleSurface y 0 1 ≠ 0 ∧
    IsNonDegenerateAt ε saddleSurface y ∧
    paramSecondFF ε saddleSurface (fun _ ↦ Pi.single 0 1) (fun _ ↦ Pi.single 1 1) y ≠ 0 ∧
    (∀ (X Y Z : (Fin 2 → ℝ) → Fin 2 → ℝ),
      DifferentiableAt ℝ X y → DifferentiableAt ℝ Y y → ContDiffAt ℝ 2 Z y →
      covDerivSecondFF (paramInducedConn ε saddleSurface) (paramNormalConn ε saddleSurface)
          (paramSecondFF ε saddleSurface) X Y Z y =
        covDerivSecondFF (paramInducedConn ε saddleSurface) (paramNormalConn ε saddleSurface)
          (paramSecondFF ε saddleSurface) Y X Z y) ∧
    (∀ (X Y Z W : (Fin 2 → ℝ) → Fin 2 → ℝ),
      DifferentiableAt ℝ X y → DifferentiableAt ℝ Y y → ContDiffAt ℝ 2 Z y →
      DifferentiableAt ℝ W y →
      signedInner ε
          (paramTangentVec saddleSurface
            (curvatureTensor (paramInducedConn ε saddleSurface) (VectorField.lieBracket ℝ) X Y Z)
            y)
          (paramTangentVec saddleSurface W y) =
        signedInner ε (paramSecondFF ε saddleSurface X W y)
            (paramSecondFF ε saddleSurface Y Z y) -
          signedInner ε (paramSecondFF ε saddleSurface X Z y)
            (paramSecondFF ε saddleSurface Y W y)) := by
  intro ε y
  have hΨ : ContDiffAt ℝ 3 saddleSurface y :=
    saddleSurface_contDiff.contDiffAt.of_le (by simp)
  have hΨ_diff : DifferentiableAt ℝ saddleSurface y := hΨ.differentiableAt (by decide)
  have hg01 : firstFundForm ε saddleSurface y 0 1 = σ * (y 0 * y 1) := by
    rw [firstFundForm_apply, (saddleSurface_coordPartial y).1, (saddleSurface_coordPartial y).2,
      signedInner_apply, Fin.sum_univ_three]
    simp [ε]; ring
  have hdet : (firstFundForm ε saddleSurface y).det = 1 + σ * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [Matrix.det_fin_two, firstFundForm_apply, firstFundForm_apply, firstFundForm_apply,
      firstFundForm_apply, (saddleSurface_coordPartial y).1, (saddleSurface_coordPartial y).2]
    simp only [signedInner_apply, Fin.sum_univ_three, ε, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hnd : IsNonDegenerateAt ε saddleSurface y := by
    rw [isNonDegenerateAt_iff, hdet]; rcases hσ with rfl | rfl <;> norm_num [y]
  have hg01_ne : firstFundForm ε saddleSurface y 0 1 ≠ 0 := by
    rw [hg01]; rcases hσ with rfl | rfl <;> norm_num [y]
  have hff_ne :
      paramSecondFF ε saddleSurface (fun _ ↦ Pi.single 0 1) (fun _ ↦ Pi.single 1 1) y ≠ 0 := by
    have hΨ2 : ContDiffAt ℝ 2 saddleSurface y := hΨ.of_le (by norm_num)
    have h1_ev : (fun z ↦ fderiv ℝ saddleSurface z (Pi.single 1 1)) =ᶠ[nhds y]
        fun z ↦ ![0, 1, z 0] :=
      (coordPartial_eventuallyEq_fderiv hΨ2 1).symm.mono fun z hz ↦
        hz.trans (saddleSurface_coordPartial z).2
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ saddleSurface) y :=
      (hΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hupd0 := hasDerivAt_update_single' y 0
    have hcomp1 : HasDerivAt
        (fun t ↦ fderiv ℝ saddleSurface (Function.update y 0 t) (Pi.single 1 1))
        (fderiv ℝ (fun z ↦ fderiv ℝ saddleSurface z (Pi.single 1 1)) y (Pi.single 0 1)) (y 0) :=
      (by simpa [Function.update_eq_self] using
        (hfd_diff.clm_apply (differentiableAt_const _)).hasFDerivAt :
        HasFDerivAt (fun z ↦ fderiv ℝ saddleSurface z (Pi.single 1 1)) _
          (Function.update y 0 (y 0))).comp_hasDerivAt (y 0) hupd0
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ ![0, 1, (Function.update y 0 t) 0])
        ![0, 0, 1] (y 0) :=
      hasDerivAt_pi.mpr fun a ↦ by
        fin_cases a <;> simp [hasDerivAt_const, hasDerivAt_id']
    have hcomp2 : HasDerivAt
        (fun t ↦ fderiv ℝ saddleSurface (Function.update y 0 t) (Pi.single 1 1))
        ![0, 0, 1] (y 0) :=
      hderiv0.congr_of_eventuallyEq <| h1_ev.filter_mono <| by
        simpa using (Function.update_eq_self 0 y ▸ hupd0.continuousAt.tendsto)
    have hsnd : fderiv ℝ (fderiv ℝ saddleSurface) y (Pi.single 0 1) (Pi.single 1 1) =
        ![0, 0, 1] := by
      have hclm := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single 1 (1 : ℝ)) y)
      rw [show fderiv ℝ (fderiv ℝ saddleSurface) y (Pi.single 0 1) (Pi.single 1 1) =
          fderiv ℝ (fun z ↦ fderiv ℝ saddleSurface z (Pi.single 1 1)) y (Pi.single 0 1) by
          rw [hclm.fderiv]; simp, hcomp1.unique hcomp2]
    rw [paramSecondFF_eq_normMetricProj_sndFDeriv hnd hΨ2 _ (differentiableAt_const _), hsnd]
    let nvec : Fin 3 → ℝ := ![-(σ * y 1), -(σ * y 0), 1]
    have htan0 : signedInner ε (tanMetricProj ε saddleSurface y ![0, 0, 1]) nvec = 0 := by
      rw [tanMetricProj_eq_sum_coordPartial ε hΨ_diff, signedInner_sum_left]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [signedInner_smul_left]
        fin_cases i
        · simp [(saddleSurface_coordPartial y).1, signedInner_apply, Fin.sum_univ_three, ε, nvec]
        · simp [(saddleSurface_coordPartial y).2, signedInner_apply, Fin.sum_univ_three, ε, nvec]
    have hpair : signedInner ε (normMetricProj ε saddleSurface y ![0, 0, 1]) nvec = σ := by
      rw [normMetricProj, signedInner_sub_left, htan0, sub_zero]
      simp [signedInner_apply, Fin.sum_univ_three, ε, nvec]
    intro h0
    rw [h0, signedInner_zero_left] at hpair
    rcases hσ with rfl | rfl <;> norm_num at hpair
  refine ⟨hg01_ne, hnd, hff_ne, fun X Y Z hX hY hZ ↦ paramSatisfiesCodazziEqAt hnd hΨ hX hY hZ,
    fun X Y Z W hX hY hZ hW ↦ paramSatisfiesGaussEqAt hnd hΨ hX hY hZ hW⟩

end NonVacuity

end PaperLib.PseudoEuclidean
