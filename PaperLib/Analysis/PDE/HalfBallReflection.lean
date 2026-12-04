/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Ball Odd Reflection for Sobolev Functions and Divergence-Form Operators

This module develops dimension-independent reflection primitives on
`EuclideanSpace ℝ (Fin (m + 1))` (`m : ℕ`) and quasi-measure-preserving criteria on general
finite-dimensional real inner product spaces, supporting boundary regularity for divergence-form
elliptic equations with homogeneous Dirichlet boundary conditions on `{y 0 = 0}`:

1. **Half-space, origin balls, and coordinate-0 reflection**: `halfSpaceOpen`, `originBallOpen`,
   `coordZeroReflect`, and `coordZeroReflectMatrix`.
2. **Reflected coefficients and odd forcing potential**: `reflectMatrixCoeff`,
   `oddReflectScalar`, and `oddReflectPotential`.
3. **Quasi-measure-preserving criteria**: `quasiMeasurePreserving_of_abs_det_fderiv_ge` and
   `quasiMeasurePreserving_linearIsometryEquiv_opens`.
4. **Sobolev `W^{1,2}` / `W^{1,2}_0` odd reflection and integral folding**: `exists_odd_test_w1p0`,
   `exists_odd_reflection_w1p`, `setIntegral_originBall_eq_add_coordZeroReflect`,
   `oddReflectScalar_integral_split`, and `odd_reflection_bilin_split`.

All results are proved under standard Lean axioms.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001. ISBN 978-3-540-41160-4,
  `doi:10.1007/978-3-642-61798-0`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010. ISBN 978-0-8218-4974-3, `doi:10.1090/gsm/019`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### 1. Half-space, origin balls, and coordinate-0 reflection -/

section ReflectionGeometry

/-- The open upper half-space `{y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0}`. -/
def halfSpaceOpen (m : ℕ) : Opens (EuclideanSpace ℝ (Fin (m + 1))) where
  carrier := {y | 0 < y 0}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous

@[simp]
theorem mem_halfSpaceOpen {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))} :
    y ∈ halfSpaceOpen m ↔ 0 < y 0 := Iff.rfl

/-- The open ball `Metric.ball 0 r` in `EuclideanSpace ℝ (Fin (m + 1))` as an `Opens` set. -/
def originBallOpen (m : ℕ) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin (m + 1))) where
  carrier := Metric.ball 0 r
  is_open' := Metric.isOpen_ball

@[simp]
theorem mem_originBallOpen {m : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin (m + 1))} :
    y ∈ originBallOpen m r ↔ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := Iff.rfl

/-- Isometric reflection across `{y 0 = 0}` sending `y 0 ↦ -y 0` and fixing `y i.succ`. -/
def coordZeroReflect (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := WithLp.toLp 2 fun i ↦ if i = 0 then -y 0 else y i
  invFun y := WithLp.toLp 2 fun i ↦ if i = 0 then -y 0 else y i
  left_inv y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  right_inv y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_add' x y := by
    ext i; by_cases hi : i = 0
    · simp [hi]; ring
    · simp [hi]
  map_smul' c y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  norm_map' y := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi]

@[simp]
theorem coordZeroReflect_apply_zero (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    coordZeroReflect m y 0 = -y 0 := by simp [coordZeroReflect]

@[simp]
theorem coordZeroReflect_apply_succ (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    coordZeroReflect m y i.succ = y i.succ := by simp [coordZeroReflect, Fin.succ_ne_zero]

@[simp]
theorem coordZeroReflect_involutive (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    coordZeroReflect m (coordZeroReflect m y) = y := (coordZeroReflect m).symm_apply_apply y

@[simp]
theorem coordZeroReflect_symm (m : ℕ) : (coordZeroReflect m).symm = coordZeroReflect m := by
  ext y i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (coordZeroReflect m).symm y 0 = coordZeroReflect m y 0
    have h : coordZeroReflect m ((coordZeroReflect m).symm y) 0 = y 0 := by
      rw [(coordZeroReflect m).apply_symm_apply]
    rw [coordZeroReflect_apply_zero] at h; rw [coordZeroReflect_apply_zero]; linarith
  · have h : coordZeroReflect m ((coordZeroReflect m).symm y) j.succ = y j.succ := by
      rw [(coordZeroReflect m).apply_symm_apply]
    rw [coordZeroReflect_apply_succ] at h; simpa [coordZeroReflect_apply_succ] using h

theorem coordZeroReflect_eq_self_of_zero {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y 0 = 0) : coordZeroReflect m y = y := by
  ext i; refine Fin.cases (by simp [hy]) (fun j ↦ by simp) i

theorem fderiv_coordZeroReflect (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (coordZeroReflect m) y = (coordZeroReflect m).toContinuousLinearMap :=
  (coordZeroReflect m).fderiv

theorem opNorm_fderiv_coordZeroReflect (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖fderiv ℝ (coordZeroReflect m) y‖ = 1 := by
  rw [fderiv_coordZeroReflect]
  exact (coordZeroReflect m).toLinearIsometry.norm_toContinuousLinearMap

theorem abs_det_fderiv_coordZeroReflect (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    |(fderiv ℝ (coordZeroReflect m) y).det| = 1 := by
  rw [fderiv_coordZeroReflect]
  have hcomp : ((coordZeroReflect m).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘ₗ
      ((coordZeroReflect m).toContinuousLinearMap :
        EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = LinearMap.id := by
    ext z i; simp
  have hdet : ((coordZeroReflect m).toContinuousLinearMap).det ^ 2 = 1 := by
    have h := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at h; simpa [ContinuousLinearMap.det, sq] using h
  rcases sq_eq_one_iff.mp hdet with h1 | h1 <;> simp [h1]

theorem measurePreserving_coordZeroReflect (m : ℕ) :
    MeasurePreserving (coordZeroReflect m) volume volume := (coordZeroReflect m).measurePreserving

theorem volume_coordZeroHyperplane (m : ℕ) :
    volume {y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = 0} = 0 := by
  let ker : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin (m + 1))).toLinearMap
  have hker_ne : ker ≠ ⊤ := fun htop ↦ by
    have h0 : (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 = 0 :=
      (htop ▸ trivial : EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ ker)
    simp at h0
  exact Measure.addHaar_submodule volume ker hker_ne

/-- Diagonal reflection matrix `diag(-1, 1, ..., 1)` representing `coordZeroReflect m`. -/
def coordZeroReflectMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then -1 else 1

theorem toEuclideanCLM_coordZeroReflectMatrix (m : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (m + 1))) (coordZeroReflectMatrix m) =
      (coordZeroReflect m).toContinuousLinearMap := by
  ext y i
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (m + 1))) (coordZeroReflectMatrix m) y) i =
    (coordZeroReflect m y) i
  have hy : y = WithLp.toLp 2 y.ofLp := rfl
  conv_lhs => rw [hy, Matrix.toEuclideanCLM_toLp]
  simp only [coordZeroReflectMatrix, Matrix.mulVec_diagonal]
  refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_ne_zero]) i

theorem coordZeroReflectMatrix_mul_self (m : ℕ) :
    coordZeroReflectMatrix m * coordZeroReflectMatrix m = 1 := by
  simp only [coordZeroReflectMatrix, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]; congr 1; ext i; by_cases hi : i = 0 <;> simp [hi]

theorem coordZeroReflectMatrix_transpose (m : ℕ) :
    (coordZeroReflectMatrix m)ᵀ = coordZeroReflectMatrix m := by simp [coordZeroReflectMatrix]

theorem matrixBilinearForm_conj_coordZeroReflectMatrix {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (η ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    matrixBilinearForm (coordZeroReflectMatrix m * A * coordZeroReflectMatrix m) η ξ =
      matrixBilinearForm A (coordZeroReflect m η) (coordZeroReflect m ξ) := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply]
  have hmat : ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      ((coordZeroReflectMatrix m).mulVec v.ofLp) = (coordZeroReflect m v).ofLp := fun v ↦ by
    ext i; simp only [coordZeroReflectMatrix, Matrix.mulVec_diagonal]
    refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_ne_zero]) i
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmat ξ,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, coordZeroReflectMatrix_transpose, hmat η]

theorem norm_matrixBilinearForm_conj_coordZeroReflectMatrix_sub {m : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ‖matrixBilinearForm (coordZeroReflectMatrix m * A * coordZeroReflectMatrix m) -
        matrixBilinearForm (coordZeroReflectMatrix m * B * coordZeroReflectMatrix m)‖ =
      ‖matrixBilinearForm A - matrixBilinearForm B‖ := by
  have hle' : ∀ (P Q R S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
      (∀ η ξ, (matrixBilinearForm P - matrixBilinearForm Q) η ξ =
        (matrixBilinearForm R - matrixBilinearForm S)
          (coordZeroReflect m η) (coordZeroReflect m ξ)) →
      ‖matrixBilinearForm P - matrixBilinearForm Q‖ ≤
        ‖matrixBilinearForm R - matrixBilinearForm S‖ := fun P Q R S h ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (matrixBilinearForm R - matrixBilinearForm S)) fun η ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    rw [h η ξ, ← (coordZeroReflect m).norm_map η, ← (coordZeroReflect m).norm_map ξ]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  refine le_antisymm (hle' _ _ _ _ fun η ξ ↦ ?_) (hle' _ _ _ _ fun η ξ ↦ ?_)
  · simp only [sub_apply, matrixBilinearForm_conj_coordZeroReflectMatrix]
  · simp only [sub_apply, matrixBilinearForm_conj_coordZeroReflectMatrix,
      coordZeroReflect_involutive]

end ReflectionGeometry

/-! ### 2. Reflected matrix coefficients and odd forcing potential -/

section ReflectedCoefficients

/-- Reflected matrix coefficient field `â`: equal to `a y` for `0 ≤ y 0` and to
`R * a (σ y) * R` for `y 0 < 0`. -/
def reflectMatrixCoeff {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  if 0 ≤ y 0 then a y
  else coordZeroReflectMatrix m * a (coordZeroReflect m y) * coordZeroReflectMatrix m

theorem reflectMatrixCoeff_of_nonneg {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : 0 ≤ y 0) :
    reflectMatrixCoeff a y = a y := by simp [reflectMatrixCoeff, hy]

theorem reflectMatrixCoeff_of_neg {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y 0 < 0) :
    reflectMatrixCoeff a y =
      coordZeroReflectMatrix m * a (coordZeroReflect m y) * coordZeroReflectMatrix m := by
  simp [reflectMatrixCoeff, not_le.mpr hy]

/-- Reflection preserves `(lam, Lam)`-uniform ellipticity on any `coordZeroReflect`-invariant
set `S`. -/
theorem uniformlyEllipticOn_reflectMatrixCoeff {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam : ℝ} (hS_sym : ∀ y ∈ S, coordZeroReflect m y ∈ S)
    (ha : UniformlyEllipticOn S a lam Lam) :
    UniformlyEllipticOn S (reflectMatrixCoeff a) lam Lam := by
  refine UniformlyEllipticOn.of_bounds ha.pos ha.le ?_ ?_
  · intro y hy ξ; by_cases hy0 : 0 ≤ y 0
    · rw [reflectMatrixCoeff_of_nonneg a hy0]; exact ha.lower_bound hy ξ
    · rw [reflectMatrixCoeff_of_neg a (lt_of_not_ge hy0)]
      have hquad : (coordZeroReflectMatrix m * a (coordZeroReflect m y) *
          coordZeroReflectMatrix m).toQuadraticForm' ξ.ofLp =
          (a (coordZeroReflect m y)).toQuadraticForm' (coordZeroReflect m ξ).ofLp := by
        simpa [matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply] using
          matrixBilinearForm_conj_coordZeroReflectMatrix (a (coordZeroReflect m y)) ξ ξ
      rw [hquad, ← (coordZeroReflect m).norm_map ξ]
      exact ha.lower_bound (hS_sym y hy) (coordZeroReflect m ξ)
  · intro y hy η ξ; by_cases hy0 : 0 ≤ y 0
    · rw [reflectMatrixCoeff_of_nonneg a hy0]; exact ha.upper_bound hy η ξ
    · rw [reflectMatrixCoeff_of_neg a (lt_of_not_ge hy0)]
      have hdot : η.ofLp ⬝ᵥ (coordZeroReflectMatrix m * a (coordZeroReflect m y) *
          coordZeroReflectMatrix m).mulVec ξ.ofLp =
          (coordZeroReflect m η).ofLp ⬝ᵥ
            (a (coordZeroReflect m y)).mulVec (coordZeroReflect m ξ).ofLp := by
        simpa [matrixBilinearForm_apply] using
          matrixBilinearForm_conj_coordZeroReflectMatrix (a (coordZeroReflect m y)) η ξ
      rw [hdot, ← (coordZeroReflect m).norm_map η, ← (coordZeroReflect m).norm_map ξ]
      exact ha.upper_bound (hS_sym y hy) (coordZeroReflect m η) (coordZeroReflect m ξ)

/-- Reflected coefficients remain `K`-Lipschitz on `Metric.ball 0 R` when `a` satisfies the
boundary compatibility `R * a z * R = a z` on `{z 0 = 0} ∩ ball 0 R`. -/
theorem lipschitzOnWith_reflectMatrixCoeff {m : ℕ} {R : ℝ} {K : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_lip : LipschitzOnWith K (fun y ↦ matrixBilinearForm (a y)) (Metric.ball 0 R))
    (ha_zero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, y 0 = 0 →
      coordZeroReflectMatrix m * a y * coordZeroReflectMatrix m = a y) :
    LipschitzOnWith K (fun y ↦ matrixBilinearForm (reflectMatrixCoeff a y)) (Metric.ball 0 R) := by
  have hball_sym : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      coordZeroReflect m y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := fun y hy ↦ by
    simpa [Metric.mem_ball, dist_zero_right, (coordZeroReflect m).norm_map y] using hy
  have hneg_pair : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, x 0 ≤ 0 → y 0 ≤ 0 →
      (x 0 = 0 → coordZeroReflectMatrix m * a x * coordZeroReflectMatrix m = a x) →
      (y 0 = 0 → coordZeroReflectMatrix m * a y * coordZeroReflectMatrix m = a y) →
      edist (matrixBilinearForm (reflectMatrixCoeff a x))
          (matrixBilinearForm (reflectMatrixCoeff a y)) ≤ K * edist x y := by
    intro x hx y hy hx0 hy0 hxz hyz
    have hrx : reflectMatrixCoeff a x =
        coordZeroReflectMatrix m * a (coordZeroReflect m x) * coordZeroReflectMatrix m := by
      rcases lt_or_eq_of_le hx0 with hlt | heq
      · exact reflectMatrixCoeff_of_neg a hlt
      · rw [reflectMatrixCoeff_of_nonneg a heq.symm.le,
          coordZeroReflect_eq_self_of_zero heq, hxz heq]
    have hry : reflectMatrixCoeff a y =
        coordZeroReflectMatrix m * a (coordZeroReflect m y) * coordZeroReflectMatrix m := by
      rcases lt_or_eq_of_le hy0 with hlt | heq
      · exact reflectMatrixCoeff_of_neg a hlt
      · rw [reflectMatrixCoeff_of_nonneg a heq.symm.le,
          coordZeroReflect_eq_self_of_zero heq, hyz heq]
    rw [hrx, hry, edist_dist, dist_eq_norm,
      norm_matrixBilinearForm_conj_coordZeroReflectMatrix_sub, ← dist_eq_norm, ← edist_dist,
      ← (coordZeroReflect m).isometry.edist_eq x y]
    exact ha_lip (hball_sym x hx) (hball_sym y hy)
  have hcross : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, x 0 < 0 → 0 ≤ y 0 →
      edist (matrixBilinearForm (reflectMatrixCoeff a x))
          (matrixBilinearForm (reflectMatrixCoeff a y)) ≤ K * edist x y := by
    intro x hx y hy hx0 hy0
    have hden : 0 < y 0 - x 0 := by linarith
    let t : ℝ := y 0 / (y 0 - x 0)
    have ht0 : 0 ≤ t := div_nonneg hy0 hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let z : EuclideanSpace ℝ (Fin (m + 1)) := t • x + (1 - t) • y
    have hz_ball := (convex_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) hx hy ht0
      (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    have hz0 : z 0 = 0 := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hx_ed := hneg_pair x hx z hz_ball hx0.le hz0.le
      (fun h ↦ absurd h hx0.ne) (ha_zero z hz_ball)
    have hy_ed : edist (matrixBilinearForm (reflectMatrixCoeff a z))
        (matrixBilinearForm (reflectMatrixCoeff a y)) ≤ K * edist z y := by
      rw [reflectMatrixCoeff_of_nonneg a hz0.ge, reflectMatrixCoeff_of_nonneg a hy0]
      exact ha_lip hz_ball hy
    have heq_ed : edist x z + edist z y = edist x y := by
      rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      congr 1
      have hxz : x - z = (1 - t) • (x - y) := by simp only [z]; ext i; simp; ring
      have hzy : z - y = t • (x - y) := by simp only [z]; ext i; simp; ring
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hxz, hzy, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]; ring
    exact (edist_triangle _ _ _).trans
      ((add_le_add hx_ed hy_ed).trans (by rw [← mul_add, heq_ed]))
  intro x hx y hy; dsimp only
  by_cases hx0 : 0 ≤ x 0
  · by_cases hy0 : 0 ≤ y 0
    · rw [reflectMatrixCoeff_of_nonneg a hx0, reflectMatrixCoeff_of_nonneg a hy0]
      exact ha_lip hx hy
    · rw [edist_comm, edist_comm x y]; exact hcross y hy x hx (lt_of_not_ge hy0) hx0
  · have hx_neg : x 0 < 0 := lt_of_not_ge hx0
    by_cases hy0 : 0 ≤ y 0
    · exact hcross x hx y hy hx_neg hy0
    · have hy_neg : y 0 < 0 := lt_of_not_ge hy0
      exact hneg_pair x hx y hy hx_neg.le hy_neg.le
        (fun h ↦ absurd h hx_neg.ne) (fun h ↦ absurd h hy_neg.ne)

/-- Odd reflection of a scalar function across `{y 0 = 0}`. -/
def oddReflectScalar {m : ℕ} (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if 0 ≤ y 0 then f y else -f (coordZeroReflect m y)

theorem oddReflectScalar_of_nonneg {m : ℕ} (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : 0 ≤ y 0) :
    oddReflectScalar f y = f y := by simp [oddReflectScalar, hy]

theorem oddReflectScalar_of_neg {m : ℕ} (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y 0 < 0) :
    oddReflectScalar f y = -f (coordZeroReflect m y) := by simp [oddReflectScalar, not_le.mpr hy]

/-- Normal-direction antiderivative potential `G_f` for `oddReflectScalar f`. -/
def oddReflectPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (-(∫ s in (0 : ℝ)..(y 0), oddReflectScalar f (WithLp.toLp 2 (Function.update y.ofLp 0 s)))) •
    EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)

private lemma coordZeroReflect_update_zero {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1)))
    (s : ℝ) :
    coordZeroReflect m (WithLp.toLp 2 (Function.update y.ofLp 0 s)) =
      WithLp.toLp 2 (Function.update y.ofLp 0 (-s)) := by
  ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Function.update, Fin.succ_ne_zero]) i

private lemma norm_update_zero_le_closedBall {m : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) {s : ℝ} (hs : |s| ≤ R) :
    WithLp.toLp 2 (Function.update y.ofLp 0 s) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 2 * R) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy_norm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hsq : ‖WithLp.toLp 2 (Function.update y.ofLp 0 s)‖ ^ 2 ≤ (3 / 2 * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Function.update_self, Real.norm_eq_abs, sq_abs]
    have htail : ∑ i : Fin m, (Function.update y.ofLp 0 s i.succ) ^ 2 ≤ ‖y‖ ^ 2 := by
      have heq : ∑ i : Fin m, (Function.update y.ofLp 0 s i.succ) ^ 2 =
          ∑ i : Fin m, |y.ofLp i.succ| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Function.update, Fin.succ_ne_zero]
      rw [heq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hs2 : s ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_pos hR] using hs)
    have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy_norm.le
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_update_zero_sub_le {m : ℕ}
    (x y : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    ‖WithLp.toLp 2 (Function.update x.ofLp 0 s) - WithLp.toLp 2 (Function.update y.ofLp 0 s)‖ ≤
      ‖x - y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, Function.update_self, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have htail : ∑ i : Fin m, ‖Function.update x.ofLp 0 s i.succ -
      Function.update y.ofLp 0 s i.succ‖ ^ 2 = ∑ i : Fin m, ‖x i.succ - y i.succ‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Function.update, Fin.succ_ne_zero]
  rw [htail]; exact le_add_of_nonneg_left (sq_nonneg _)

private lemma norm_cons_lt_two_mul {m : ℕ} {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : |s| < 3 / 2 * R) {y' : Fin m → ℝ} (hy' : ‖WithLp.toLp 2 y'‖ < R) :
    WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y') ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * R) := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')‖ ^ 2 < (2 * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
    have htail : ∑ i : Fin m, (y' i) ^ 2 = ‖WithLp.toLp 2 y'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hs2 : s ^ 2 < (3 / 2 * R) ^ 2 :=
      sq_lt_sq' (by linarith [abs_lt.mp hs]) (by linarith [abs_lt.mp hs])
    have hy'2 : ‖WithLp.toLp 2 y'‖ ^ 2 < R ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 y')]) hy'
    rw [htail]; nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma line_cons_continuous {m : ℕ} (y' : Fin m → ℝ) :
    Continuous (fun s : ℝ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) := by
  have heq : (fun s : ℝ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) =
      fun s : ℝ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 y') +
        s • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
    ext s i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma intervalIntegrable_oddReflectScalar_update {m : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 (2 * R)))
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)
    {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    IntervalIntegrable
      (fun s ↦ oddReflectScalar f (WithLp.toLp 2 (Function.update y.ofLp 0 s))) volume a b := by
  let g : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦ WithLp.toLp 2 (Function.update y.ofLp 0 s)
  have hg_cont : Continuous g := by
    have heq : g = fun t ↦ WithLp.toLp 2 (Function.update y.ofLp 0 0) +
        t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      ext t i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [g, Function.update, Fin.succ_ne_zero]
    rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hf_cont := hf.continuousOn.comp hg_cont.continuousOn fun s hs ↦
    Metric.closedBall_subset_ball (by linarith)
      (norm_update_zero_le_closedBall hR hy (abs_le.mpr (Set.mem_Icc.mp hs)))
  have hf_neg_cont : ContinuousOn (fun s ↦ -f (coordZeroReflect m (g s))) (Set.Icc (-R) R) := by
    have hsub' : Set.MapsTo (fun s ↦ coordZeroReflect m (g s))
        (Set.Icc (-R) R) (Metric.ball 0 (2 * R)) := fun s hs ↦ by
      change coordZeroReflect m (WithLp.toLp 2 (Function.update y.ofLp 0 s)) ∈ Metric.ball 0 (2 * R)
      rw [coordZeroReflect_update_zero]
      exact Metric.closedBall_subset_ball (by linarith) (norm_update_zero_le_closedBall hR hy
        (by simpa [abs_neg] using abs_le.mpr (Set.mem_Icc.mp hs)))
    exact (hf.continuousOn.comp
      ((coordZeroReflect m).continuous.comp hg_cont).continuousOn hsub').neg
  have hi_0R : IntervalIntegrable (fun s ↦ oddReflectScalar f (g s)) volume 0 R := by
    refine ((hf_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
      hR.le).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (μ := volume) measurableSet_uIoc]
    filter_upwards with s hs; rw [Set.uIoc_of_le hR.le] at hs
    exact (oddReflectScalar_of_nonneg f (by simp [g, hs.1.le])).symm
  have hi_R0 : IntervalIntegrable (fun s ↦ oddReflectScalar f (g s)) volume (-R) 0 := by
    refine ((hf_neg_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
      (by linarith)).congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (μ := volume) measurableSet_uIoc]
    filter_upwards [hne] with s hs0 hs; rw [Set.uIoc_of_le (by linarith)] at hs
    exact (oddReflectScalar_of_neg f (by simp [g, lt_of_le_of_ne hs.2 hs0])).symm
  refine (hi_R0.trans hi_0R).mono_set (Set.uIcc_subset_uIcc ?_ ?_)
  · rw [Set.mem_uIcc]; left; exact abs_le.mp ha
  · rw [Set.mem_uIcc]; left; exact abs_le.mp hb

private def splitCoordEquiv (m : ℕ) :
    ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.trans
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toHomeomorph.toMeasurableEquiv

private lemma splitCoordEquiv_apply (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    splitCoordEquiv m p = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [splitCoordEquiv, MeasurableEquiv.piFinSuccAbove]

private lemma volume_preserving_splitCoordEquiv (m : ℕ) :
    MeasurePreserving (splitCoordEquiv m) (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm

private lemma grad_eq_zero_of_notMem_tsupport {m : ℕ} {R : ℝ}
    (φ : 𝓓(originBallOpen m R, ℝ)) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :
    ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = 0 := by
  have hfv : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) y).fderiv
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y :=
    (φ.contDiff.differentiable (by simp)) y
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1))))
      (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) = 0 := by
    rw [(hdiff.hasGradientAt.hasFDerivAt).unique hdiff.hasFDerivAt, hfv]
  exact (InnerProductSpace.toDual ℝ _).injective (by simpa using hdual)

private lemma continuous_grad_testFunction {m : ℕ} {R : ℝ} (φ : 𝓓(originBallOpen m R, ℝ)) :
    Continuous (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) := by
  have h1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := φ.contDiff.of_le (by simp)
  have hgrad_eq : ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
      fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) := by
    funext y
    have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y :=
      (φ.contDiff.differentiable (by simp)) y
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).injective
      (by simp [(hdiff.hasGradientAt.hasFDerivAt).unique hdiff.hasFDerivAt])
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (h1.continuous_fderiv (by simp))

private lemma hasDerivAt_testFunction_cons {m : ℕ} {R : ℝ}
    (φ : 𝓓(originBallOpen m R, ℝ)) (y' : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun t ↦ φ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')))
      ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')),
        EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)⟫_ℝ s := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) := (φ.contDiff.differentiable (by simp)) _
  have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y'))
      (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) s := by
    have heq : (fun t : ℝ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')) =
        fun t : ℝ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 y') +
          t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      ext t i; refine Fin.cases (by simp) (fun j ↦ by simp) i
    rw [heq]
    simpa using ((hasDerivAt_id s).smul_const
      (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).const_add
      (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 y'))
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hline

private lemma notMem_tsupport_cons_of_norm_ge {m : ℕ} {R : ℝ}
    (φ : 𝓓(originBallOpen m R, ℝ)) {y' : Fin m → ℝ} {s : ℝ}
    (h : R ≤ ‖WithLp.toLp 2 y'‖ ∨ R ≤ |s|) :
    WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y') ∉
      tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
  intro hmem; have hball := φ.tsupport_subset hmem
  rw [SetLike.mem_coe, mem_originBallOpen, Metric.mem_ball, dist_zero_right] at hball
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hball
  have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')‖ ^ 2 < R ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y'))]) hball
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hsq
  simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs] at hsq
  have htail : ∑ i : Fin m, (y' i) ^ 2 = ‖WithLp.toLp 2 y'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [htail] at hsq
  rcases h with hy' | hs
  · have h1 : R ^ 2 ≤ ‖WithLp.toLp 2 y'‖ ^ 2 := sq_le_sq' (by linarith) hy'
    linarith [sq_nonneg s]
  · have h1 : R ^ 2 ≤ s ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_pos hR_pos] using hs)
    linarith [sq_nonneg ‖WithLp.toLp 2 y'‖]

private lemma testFunction_cons_eq_zero_of_norm_ge {m : ℕ} {R : ℝ}
    (φ : 𝓓(originBallOpen m R, ℝ)) {y' : Fin m → ℝ} {s : ℝ}
    (h : R ≤ ‖WithLp.toLp 2 y'‖ ∨ R ≤ |s|) :
    φ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) = 0 :=
  image_eq_zero_of_notMem_tsupport (notMem_tsupport_cons_of_norm_ge φ h)

private lemma integrable_of_continuousOn_tsupport {m : ℕ} {r : ℝ}
    (φ : 𝓓(originBallOpen m r, ℝ)) {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContinuousOn g (tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)))
    (h0 : ∀ y ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), g y = 0) : Integrable g := by
  have h := hg.integrableOn_compact (μ := volume) φ.hasCompactSupport
  rw [← integrable_indicator_iff (μ := volume) φ.hasCompactSupport.isClosed.measurableSet] at h
  have hind : (tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)).indicator g = g := by
    ext y; by_cases hy : y ∈ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    · simp [hy]
    · simp [hy, h0 y hy]
  rwa [← hind]

private lemma integrable_oddReflectScalar_mul_testFunction {m : ℕ} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 (2 * r)))
    (φ : 𝓓(originBallOpen m r, ℝ)) :
    Integrable (fun y ↦ oddReflectScalar f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) := by
  have hi1 := integrable_of_continuousOn_tsupport φ
    (((hf.continuousOn.mono (Metric.ball_subset_ball (by linarith))).mono φ.tsupport_subset).mul
      φ.continuous.continuousOn) fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  have hi2 := integrable_of_continuousOn_tsupport φ
    (((hf.continuousOn.comp (coordZeroReflect m).continuous.continuousOn fun y hy ↦ by
      have hy' : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [Metric.mem_ball, dist_zero_right, (coordZeroReflect m).norm_map]; linarith).mono
      φ.tsupport_subset).neg.mul φ.continuous.continuousOn)
    fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  have hm1 : MeasurableSet {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ y 0} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous).measurableSet
  have hm2 : MeasurableSet {y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 < 0} :=
    (isOpen_lt (EuclideanSpace.proj (0 : Fin (m + 1))).continuous continuous_const).measurableSet
  have heq : (fun y ↦ oddReflectScalar f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) =
      fun y ↦ {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ y 0}.indicator
          (fun y ↦ f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) y +
        {y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 < 0}.indicator
          (fun y ↦ -f (coordZeroReflect m y) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) y := by
    ext y; by_cases hy0 : 0 ≤ y 0
    · simp [oddReflectScalar, hy0, not_lt.mpr hy0]
    · simp [oddReflectScalar, hy0, lt_of_not_ge hy0]
  rw [heq]; exact (hi1.indicator hm1).add (hi2.indicator hm2)

private lemma lipschitzOnWith_oddReflectPotential_of_bounds {m : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 (2 * R)))
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_bound : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 2 * R),
      ‖f y‖ ≤ M)
    {Lnn : ℝ≥0} (hf_lip : LipschitzOnWith Lnn f (Metric.closedBall 0 (3 / 2 * R))) :
    LipschitzOnWith (M.toNNReal + R.toNNReal * Lnn) (oddReflectPotential f) (Metric.ball 0 R) := by
  let KG : ℝ≥0 := M.toNNReal + R.toNNReal * Lnn
  intro x hx y hy
  have hx_norm : |x 0| ≤ R := le_trans (PiLp.norm_apply_le x 0)
    (by simpa [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < R).le
  have hy_norm : |y 0| ≤ R := le_trans (PiLp.norm_apply_le y 0)
    (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < R).le
  let gx : ℝ → ℝ := fun s ↦ oddReflectScalar f (WithLp.toLp 2 (Function.update x.ofLp 0 s))
  let gy : ℝ → ℝ := fun s ↦ oddReflectScalar f (WithLp.toLp 2 (Function.update y.ofLp 0 s))
  have hsplit : (∫ s in (0 : ℝ)..(y 0), gy s) - (∫ s in (0 : ℝ)..(x 0), gx s) =
      (∫ s in (x 0)..(y 0), gx s) + ∫ s in (0 : ℝ)..(y 0), (gy s - gx s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_oddReflectScalar_update hR hf hx
        (by simpa using hR.le : |(0 : ℝ)| ≤ R) hx_norm)
      (intervalIntegrable_oddReflectScalar_update hR hf hx hx_norm hy_norm)
    have h2 := intervalIntegral.integral_sub
      (intervalIntegrable_oddReflectScalar_update hR hf hy
        (by simpa using hR.le : |(0 : ℝ)| ≤ R) hy_norm)
      (intervalIntegrable_oddReflectScalar_update hR hf hx
        (by simpa using hR.le : |(0 : ℝ)| ≤ R) hy_norm)
    rw [h2]; linarith
  have hbound1 : |∫ s in (x 0)..(y 0), gx s| ≤ M * |x 0 - y 0| := by
    have hle : ∀ s ∈ Set.uIoc (x 0) (y 0), ‖gx s‖ ≤ M := fun s hs ↦ by
      have hs_abs : |s| ≤ R := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le.mpr ⟨(neg_le_of_abs_le hx_norm).trans h1,
            h2.trans (le_trans (le_abs_self _) hy_norm)⟩
        · exact abs_le.mpr ⟨(neg_le_of_abs_le hy_norm).trans h1,
            h2.trans (le_trans (le_abs_self _) hx_norm)⟩
      by_cases hs0 : 0 ≤ s
      · simpa [gx, oddReflectScalar, hs0] using
          hM_bound _ (norm_update_zero_le_closedBall hR hx hs_abs)
      · have hmem : coordZeroReflect m (WithLp.toLp 2 (Function.update x.ofLp 0 s)) ∈
            Metric.closedBall 0 (3 / 2 * R) := by
          rw [coordZeroReflect_update_zero]
          exact norm_update_zero_le_closedBall hR hx (by simpa [abs_neg] using hs_abs)
        simpa [gx, oddReflectScalar, hs0] using hM_bound _ hmem
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hbound2 : |∫ s in (0 : ℝ)..(y 0), (gy s - gx s)| ≤ R * (Lnn : ℝ) * ‖x - y‖ := by
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) (y 0), ‖gy s - gx s‖ ≤ (Lnn : ℝ) * ‖x - y‖ := fun s hs ↦ by
      have hs_abs : |s| ≤ R := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le.mpr ⟨by linarith, h2.trans (le_trans (le_abs_self _) hy_norm)⟩
        · exact abs_le.mpr ⟨(neg_le_of_abs_le hy_norm).trans h1, by linarith⟩
      by_cases hs0 : 0 ≤ s
      · have hlip := hf_lip.dist_le_mul _ (norm_update_zero_le_closedBall hR hy hs_abs)
          _ (norm_update_zero_le_closedBall hR hx hs_abs)
        have hnorm : dist (WithLp.toLp 2 (Function.update y.ofLp 0 s))
            (WithLp.toLp 2 (Function.update x.ofLp 0 s)) ≤ ‖x - y‖ := by
          rw [dist_eq_norm, norm_sub_rev]; exact norm_update_zero_sub_le x y s
        rw [show gy s = f (WithLp.toLp 2 (Function.update y.ofLp 0 s)) by
              simp [gy, oddReflectScalar, hs0],
          show gx s = f (WithLp.toLp 2 (Function.update x.ofLp 0 s)) by
              simp [gx, oddReflectScalar, hs0], Real.norm_eq_abs, ← Real.dist_eq]
        exact hlip.trans (mul_le_mul_of_nonneg_left hnorm Lnn.coe_nonneg)
      · have hmx : coordZeroReflect m (WithLp.toLp 2 (Function.update x.ofLp 0 s)) ∈
            Metric.closedBall 0 (3 / 2 * R) := by
          rw [coordZeroReflect_update_zero]
          exact norm_update_zero_le_closedBall hR hx (by simpa [abs_neg] using hs_abs)
        have hmy : coordZeroReflect m (WithLp.toLp 2 (Function.update y.ofLp 0 s)) ∈
            Metric.closedBall 0 (3 / 2 * R) := by
          rw [coordZeroReflect_update_zero]
          exact norm_update_zero_le_closedBall hR hy (by simpa [abs_neg] using hs_abs)
        have hnorm : dist (coordZeroReflect m (WithLp.toLp 2 (Function.update x.ofLp 0 s)))
            (coordZeroReflect m (WithLp.toLp 2 (Function.update y.ofLp 0 s))) ≤ ‖x - y‖ := by
          rw [(coordZeroReflect m).isometry.dist_eq, dist_eq_norm]
          exact norm_update_zero_sub_le x y s
        rw [show gy s = -f (coordZeroReflect m (WithLp.toLp 2 (Function.update y.ofLp 0 s))) by
              simp [gy, oddReflectScalar, hs0],
          show gx s = -f (coordZeroReflect m (WithLp.toLp 2 (Function.update x.ofLp 0 s))) by
              simp [gx, oddReflectScalar, hs0],
          neg_sub_neg, Real.norm_eq_abs, ← Real.dist_eq]
        exact (hf_lip.dist_le_mul _ hmx _ hmy).trans
          (mul_le_mul_of_nonneg_left hnorm Lnn.coe_nonneg)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simp only [Real.norm_eq_abs, sub_zero] at hi
    calc |∫ s in (0 : ℝ)..(y 0), (gy s - gx s)| ≤ (Lnn : ℝ) * ‖x - y‖ * |y 0| := hi
      _ ≤ (Lnn : ℝ) * ‖x - y‖ * R := mul_le_mul_of_nonneg_left hy_norm (by positivity)
      _ = R * (Lnn : ℝ) * ‖x - y‖ := by ring
  have heq_pot : dist (oddReflectPotential f x) (oddReflectPotential f y) =
      |(∫ s in (0 : ℝ)..(y 0), gy s) - (∫ s in (0 : ℝ)..(x 0), gx s)| := by
    rw [dist_eq_norm, oddReflectPotential, oddReflectPotential, ← sub_smul, norm_smul,
      show ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 by
        rw [EuclideanSpace.norm_eq]; simp, mul_one, Real.norm_eq_abs]
    congr 1; ring
  have hdist_le :
      dist (oddReflectPotential f x) (oddReflectPotential f y) ≤ (KG : ℝ) * dist x y := by
    rw [heq_pot, hsplit]
    have hx0y0 : |x 0 - y 0| ≤ dist x y := by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    calc |(∫ s in (x 0)..(y 0), gx s) + ∫ s in (0 : ℝ)..(y 0), (gy s - gx s)|
        ≤ |∫ s in (x 0)..(y 0), gx s| + |∫ s in (0 : ℝ)..(y 0), (gy s - gx s)| := abs_add_le _ _
      _ ≤ M * |x 0 - y 0| + R * (Lnn : ℝ) * ‖x - y‖ := add_le_add hbound1 hbound2
      _ ≤ M * dist x y + R * (Lnn : ℝ) * dist x y := by
          gcongr; exact le_of_eq (dist_eq_norm x y).symm
      _ = (KG : ℝ) * dist x y := by
          simp only [KG, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hM_nn,
            Real.coe_toNNReal _ hR.le]; ring
  rw [edist_dist, edist_dist]
  exact (ENNReal.ofReal_le_ofReal hdist_le).trans_eq
    (by rw [ENNReal.ofReal_mul KG.coe_nonneg, ENNReal.ofReal_coe_nnreal])

private lemma integral_oddReflectPotential_slice_eq {m : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 (2 * R)))
    (φ : 𝓓(originBallOpen m R, ℝ)) {y' : Fin m → ℝ} (hy' : ‖WithLp.toLp 2 y'‖ < R) :
    (∫ s : ℝ, (-(∫ t in (0 : ℝ)..s,
        oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')))) *
        ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')),
          EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)⟫_ℝ) =
      ∫ s : ℝ, oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) := by
  let h : ℝ → ℝ := fun s ↦ φ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y'))
  let h' : ℝ → ℝ := fun s ↦
    ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')),
      EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)⟫_ℝ
  let G0 : ℝ → ℝ := fun s ↦ -(∫ t in (0 : ℝ)..s,
    oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')))
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := fun s ↦ hasDerivAt_testFunction_cons φ y' s
  have hh'_cont : Continuous h' :=
    ((continuous_grad_testFunction φ).comp (line_cons_continuous y')).inner continuous_const
  have hge_of_notMem : ∀ s ∉ Set.Icc (-R) R, R ≤ |s| := fun s hs ↦ by
    by_contra hlt; push Not at hlt; exact hs ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  have hh_supp : ∀ s : ℝ, R ≤ |s| → h s = 0 :=
    fun s hs ↦ testFunction_cons_eq_zero_of_norm_ge φ (Or.inr hs)
  have hh'_supp : ∀ s : ℝ, R ≤ |s| → h' s = 0 := fun s hs ↦ by
    dsimp only [h']
    rw [grad_eq_zero_of_notMem_tsupport φ (notMem_tsupport_cons_of_norm_ge φ (Or.inr hs)),
      inner_zero_left]
  change (∫ s : ℝ, G0 s * h' s) =
    ∫ s : ℝ, oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s
  conv_lhs =>
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun s hs ↦ by rw [hh'_supp s (hge_of_notMem s hs), mul_zero])]
  conv_rhs =>
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun s hs ↦ by rw [hh_supp s (hge_of_notMem s hs), mul_zero])]
  have heq_Ioc : ∀ F : ℝ → ℝ, (∫ s in Set.Icc (-R) R, F s) = ∫ s in (-R)..R, F s := fun F ↦ by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  conv_lhs => rw [heq_Ioc]
  conv_rhs => rw [heq_Ioc]
  let fPos : ℝ → ℝ := fun s ↦ f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y'))
  let fNeg : ℝ → ℝ := fun s ↦ -f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-s) y'))
  have hfPos_cont : ContinuousOn fPos (Set.Ioo (-(3 / 2 * R)) (3 / 2 * R)) :=
    hf.continuousOn.comp (line_cons_continuous y').continuousOn fun s hs ↦
      norm_cons_lt_two_mul hR (abs_lt.mpr hs) hy'
  have hfNeg_cont : ContinuousOn fNeg (Set.Ioo (-(3 / 2 * R)) (3 / 2 * R)) :=
    (hf.continuousOn.comp ((line_cons_continuous y').comp continuous_neg).continuousOn
      fun s hs ↦ norm_cons_lt_two_mul hR (by simpa [abs_neg] using abs_lt.mpr hs) hy').neg
  let GPos : ℝ → ℝ := fun s ↦ -∫ t in (0 : ℝ)..s, fPos t
  let GNeg : ℝ → ℝ := fun s ↦ -∫ t in (0 : ℝ)..s, fNeg t
  have hGPos_deriv : ∀ s ∈ Set.uIcc 0 R, HasDerivAt GPos (-fPos s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hR.le] at hs
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hfPos_cont.mono fun t ht ↦ ⟨by linarith [ht.1],
        by linarith [ht.2, hs.2]⟩).intervalIntegrable_of_Icc hs.1)
      (hfPos_cont.stronglyMeasurableAtFilter isOpen_Ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (hfPos_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩))).neg
  have hGNeg_deriv : ∀ s ∈ Set.uIcc (-R) 0, HasDerivAt GNeg (-fNeg s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hfNeg_cont.mono fun t ht ↦ ⟨by linarith [ht.1, hs.1],
        by linarith [ht.2]⟩).intervalIntegrable_of_Icc hs.2).symm
      (hfNeg_cont.stronglyMeasurableAtFilter isOpen_Ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (hfNeg_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩))).neg
  have hrefl : ∀ t : ℝ, coordZeroReflect m (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')) =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-t) y') := fun t ↦ by
    ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  have hGPos_eq : ∀ s ∈ Set.Icc 0 R, G0 s = GPos s := fun s hs ↦ by
    dsimp only [G0, GPos]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht; rw [Set.uIoc_of_le hs.1] at ht
    exact oddReflectScalar_of_nonneg f (by simp [ht.1.le])
  have hGNeg_eq : ∀ s ∈ Set.Icc (-R) 0, G0 s = GNeg s := fun s hs ↦ by
    dsimp only [G0, GNeg]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht0 ht; rw [Set.uIoc_of_ge hs.2] at ht
    rw [oddReflectScalar_of_neg f (by simp [lt_of_le_of_ne ht.2 ht0]), hrefl]
  have hIBP_pos : ∫ s in (0 : ℝ)..R, GPos s * h' s = ∫ s in (0 : ℝ)..R, fPos s * h s := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hGPos_deriv (fun s _ ↦ hh_deriv s)
      ((hfPos_cont.mono fun t ht ↦ ⟨by linarith [ht.1],
        by linarith [ht.2]⟩).neg.intervalIntegrable_of_Icc hR.le) (hh'_cont.intervalIntegrable 0 R)
    rw [hibp, show GPos 0 = 0 by simp [GPos], hh_supp R (by simp [abs_of_pos hR])]; simp [neg_mul]
  have hIBP_neg : ∫ s in (-R)..0, GNeg s * h' s = ∫ s in (-R)..0, fNeg s * h s := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hGNeg_deriv (fun s _ ↦ hh_deriv s)
      ((hfNeg_cont.mono fun t ht ↦ ⟨by linarith [ht.1],
        by linarith [ht.2]⟩).neg.intervalIntegrable_of_Icc (by linarith))
      (hh'_cont.intervalIntegrable (-R) 0)
    rw [hibp, show GNeg 0 = 0 by simp [GNeg], hh_supp (-R) (by simp [abs_of_pos hR])]
    simp [neg_mul]
  have hae_neg : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-R) 0 → fNeg s * h s =
      oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s := by
    have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs0 hs; rw [Set.uIoc_of_le (by linarith)] at hs
    rw [oddReflectScalar_of_neg f (by simp [lt_of_le_of_ne hs.2 hs0]), hrefl]
  have hae_pos : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 R → fPos s * h s =
      oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s := by
    filter_upwards with s hs; rw [Set.uIoc_of_le hR.le] at hs
    rw [oddReflectScalar_of_nonneg f (by simp [hs.1.le])]
  have hiL1 : IntervalIntegrable (fun s ↦ G0 s * h' s) volume (-R) 0 :=
    ((ContinuousOn.mul (fun s hs ↦ (hGNeg_deriv s
      (by rw [Set.uIcc_of_le (by linarith)]; exact hs)).continuousAt.continuousWithinAt)
      hh'_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)).congr fun s hs ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hs; exact (hGNeg_eq s ⟨hs.1.le, hs.2⟩).symm ▸ rfl
  have hiL2 : IntervalIntegrable (fun s ↦ G0 s * h' s) volume 0 R :=
    ((ContinuousOn.mul (fun s hs ↦ (hGPos_deriv s
      (by rw [Set.uIcc_of_le hR.le]; exact hs)).continuousAt.continuousWithinAt)
      hh'_cont.continuousOn).intervalIntegrable_of_Icc hR.le).congr fun s hs ↦ by
        rw [Set.uIoc_of_le hR.le] at hs; exact (hGPos_eq s ⟨hs.1.le, hs.2⟩).symm ▸ rfl
  have hiR1 : IntervalIntegrable (fun s ↦
      oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s)
      volume (-R) 0 :=
    (((hfNeg_cont.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).mul
      fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc
        (by linarith)).congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hae_neg)
  have hiR2 : IntervalIntegrable (fun s ↦
      oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s) volume 0 R :=
    (((hfPos_cont.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).mul
      fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc
        hR.le).congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hae_pos)
  calc ∫ s in (-R)..R, G0 s * h' s
      = (∫ s in (-R)..0, G0 s * h' s) + ∫ s in (0 : ℝ)..R, G0 s * h' s :=
        (intervalIntegral.integral_add_adjacent_intervals hiL1 hiL2).symm
    _ = (∫ s in (-R)..0, GNeg s * h' s) + ∫ s in (0 : ℝ)..R, GPos s * h' s := by
        congr 1
        · exact intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hs; exact congrArg (· * h' s) (hGNeg_eq s hs)
        · exact intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le hR.le] at hs; exact congrArg (· * h' s) (hGPos_eq s hs)
    _ = (∫ s in (-R)..0, fNeg s * h s) + ∫ s in (0 : ℝ)..R, fPos s * h s := by
        rw [hIBP_neg, hIBP_pos]
    _ = (∫ s in (-R)..0,
          oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s) +
        ∫ s in (0 : ℝ)..R,
          oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s := by
        congr 1 <;> [exact intervalIntegral.integral_congr_ae hae_neg;
          exact intervalIntegral.integral_congr_ae hae_pos]
    _ = ∫ s in (-R)..R,
          oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) * h s :=
        intervalIntegral.integral_add_adjacent_intervals hiR1 hiR2

/-- Existence of a Lipschitz divergence potential `oddReflectPotential f` on `Metric.ball 0 R`
whose weak divergence against any `φ ∈ 𝓓(B_R)` reproduces `oddReflectScalar f`. -/
theorem exists_lipschitzOnWith_oddReflectPotential {m : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 (2 * R))) :
    ∃ KG : ℝ≥0, LipschitzOnWith KG (oddReflectPotential f) (Metric.ball 0 R) ∧
      ∀ φ : 𝓓(originBallOpen m R, ℝ),
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          ⟪oddReflectPotential f y,
            ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          oddReflectScalar f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
  have hsub_cb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 2 * R) ⊆
      Metric.ball 0 (2 * R) := Metric.closedBall_subset_ball (by linarith)
  have hcomp_cb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 2 * R)) :=
    isCompact_closedBall _ _
  obtain ⟨M, hM_bound⟩ := hcomp_cb.exists_bound_of_continuousOn (hf.continuousOn.mono hsub_cb)
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM_bound 0 (Metric.mem_closedBall_self (by positivity)))
  have hf'_cont : ContinuousOn (fderiv ℝ f) (Metric.ball 0 (2 * R)) :=
    (hf.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)).congr
      fun _ hy ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hy).symm
  obtain ⟨L, hL_bound⟩ := hcomp_cb.exists_bound_of_continuousOn (hf'_cont.mono hsub_cb)
  have hf_lip : LipschitzOnWith L.toNNReal f (Metric.closedBall 0 (3 / 2 * R)) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      (3 / 2 * R)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ ((hf.differentiableOn (by simp)) y (hsub_cb hy)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hsub_cb hy)))
      (fun y hy ↦ NNReal.coe_le_coe.mp (by
        rw [Real.coe_toNNReal _ (le_trans (norm_nonneg _) (hL_bound y hy))]
        exact hL_bound y hy))
  have hlip_pot := lipschitzOnWith_oddReflectPotential_of_bounds hR hf hM_nn hM_bound hf_lip
  refine ⟨M.toNNReal + R.toNNReal * L.toNNReal, hlip_pot, fun φ ↦ ?_⟩
  have hsupp := φ.tsupport_subset
  have hgrad_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      ⟪oddReflectPotential f y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ = 0 := fun y hy ↦ by
    rw [grad_eq_zero_of_notMem_tsupport φ fun h ↦ hy (hsupp h), inner_zero_right]
  have hval_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      oddReflectScalar f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = 0 := fun y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp h), mul_zero]
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hgrad_supp,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hval_supp]
  have hLHS_int : Integrable (fun y ↦ ⟪oddReflectPotential f y,
      ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ) :=
    integrable_of_continuousOn_tsupport φ
      ((hlip_pot.continuousOn.mono hsupp).inner (continuous_grad_testFunction φ).continuousOn)
      fun y hy ↦ by simp [grad_eq_zero_of_notMem_tsupport φ hy]
  have hRHS_int := integrable_oddReflectScalar_mul_testFunction hR hf φ
  have hLHS_fub :
      (∫ y, ⟪oddReflectPotential f y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ) =
      ∫ y' : Fin m → ℝ, ∫ s : ℝ,
        (-(∫ t in (0 : ℝ)..s,
            oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')))) *
          ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
              (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')),
            EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)⟫_ℝ := by
    have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        ⟪oddReflectPotential f (splitCoordEquiv m p),
          ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (splitCoordEquiv m p)⟫_ℝ)
        (volume.prod volume) :=
      (volume_preserving_splitCoordEquiv m).integrable_comp_emb
        (splitCoordEquiv m).measurableEmbedding |>.mpr hLHS_int
    have hconv := (volume_preserving_splitCoordEquiv m).integral_comp'
      (g := fun y ↦ ⟪oddReflectPotential f y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ)
    rw [← hconv, MeasureTheory.integral_prod_symm _ hcomp_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    have hupd : ∀ t : ℝ, WithLp.toLp 2 (Function.update (Fin.cons (α := fun _ ↦ ℝ) s y') 0 t) =
        WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y') := fun t ↦ by
      ext i; refine Fin.cases (by simp [Function.update])
        (fun j ↦ by simp [Function.update, Fin.succ_ne_zero]) i
    dsimp only
    rw [splitCoordEquiv_apply, oddReflectPotential, inner_smul_left, real_inner_comm]
    simp only [real_inner_comm, RCLike.conj_to_real, Fin.cons_zero, hupd]
  have hRHS_fub :
      (∫ y, oddReflectScalar f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) =
      ∫ y' : Fin m → ℝ, ∫ s : ℝ,
        oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) := by
    have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        oddReflectScalar f (splitCoordEquiv m p) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (splitCoordEquiv m p)) (volume.prod volume) :=
      (volume_preserving_splitCoordEquiv m).integrable_comp_emb
        (splitCoordEquiv m).measurableEmbedding |>.mpr hRHS_int
    have hconv := (volume_preserving_splitCoordEquiv m).integral_comp'
      (g := fun y ↦ oddReflectScalar f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y)
    rw [← hconv, MeasureTheory.integral_prod_symm _ hcomp_int]
    simp only [splitCoordEquiv_apply]
  rw [hLHS_fub, hRHS_fub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
  by_cases hy' : ‖WithLp.toLp 2 y'‖ < R
  · exact integral_oddReflectPotential_slice_eq hR hf φ hy'
  · push Not at hy'
    have hL0 : ∀ s : ℝ, (-(∫ t in (0 : ℝ)..s,
        oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t y')))) *
        ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')),
          EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)⟫_ℝ = 0 := fun s ↦ by
      rw [grad_eq_zero_of_notMem_tsupport φ (notMem_tsupport_cons_of_norm_ge φ (Or.inl hy')),
        inner_zero_left, mul_zero]
    have hR0 : ∀ s : ℝ,
        oddReflectScalar f (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s y')) = 0 := fun s ↦ by
      rw [testFunction_cons_eq_zero_of_norm_ge φ (Or.inl hy'), mul_zero]
    simp_rw [hL0, hR0]

end ReflectedCoefficients

/-! ### 3. Quasi-measure-preserving criteria on open sets -/

section QuasiMeasurePreserving

/-- An injective differentiable map on an open set `W` into an open set `T` with
`c ≤ |(fderiv ℝ Φ y).det|` (`c > 0`) on `W` is quasi-measure-preserving from `volume.restrict W`
to `volume.restrict T`. -/
theorem quasiMeasurePreserving_of_abs_det_fderiv_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : E → E} {W T : Opens E} {c : ℝ}
    (hΦ_diff : DifferentiableOn ℝ Φ W) (hinj : Set.InjOn Φ W)
    (hmaps : Set.MapsTo Φ W T) (hc : 0 < c)
    (hdet : ∀ y ∈ (W : Set E), c ≤ |(fderiv ℝ Φ y).det|) :
    QuasiMeasurePreserving Φ (volume.restrict W) (volume.restrict T) := by
  have hΦ_meas : AEMeasurable Φ (volume.restrict W) :=
    hΦ_diff.continuousOn.aemeasurable W.isOpen.measurableSet
  refine ⟨hΦ_meas, Measure.AbsolutelyContinuous.mk fun s hs hs_zero ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hΦ_meas hs, Measure.restrict_apply' W.isOpen.measurableSet]
  rw [Measure.restrict_apply hs] at hs_zero
  have hA_meas : MeasurableSet (Φ ⁻¹' s ∩ W) := by
    let g : {y : E // y ∈ (W : Set E)} → E := fun y ↦ Φ y
    have hg_cont : Continuous g :=
      hΦ_diff.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2
    have himg : (Subtype.val '' (g ⁻¹' s) : Set E) = Φ ⁻¹' s ∩ W := by ext y; simp [g, and_comm]
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe W.isOpen.measurableSet).measurableSet_image.mpr
      (hs.preimage hg_cont.measurable)
  have hA_deriv : ∀ y ∈ Φ ⁻¹' s ∩ W, HasFDerivWithinAt Φ (fderiv ℝ Φ y) (Φ ⁻¹' s ∩ W) y :=
    fun y hy ↦ (hΦ_diff.differentiableAt (W.isOpen.mem_nhds hy.2)).hasFDerivAt.hasFDerivWithinAt
  have harea := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    hA_meas hA_deriv (hinj.mono Set.inter_subset_right) (fun _ ↦ 1)
  simp only [mul_one, lintegral_one, Measure.restrict_apply_univ] at harea
  have himg_zero : volume (Φ '' (Φ ⁻¹' s ∩ W)) = 0 :=
    measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact ⟨hy.1, hmaps hy.2⟩) hs_zero
  rw [himg_zero] at harea
  have hbound : ENNReal.ofReal c * volume (Φ ⁻¹' s ∩ W) ≤
      ∫⁻ y in Φ ⁻¹' s ∩ W, ENNReal.ofReal |(fderiv ℝ Φ y).det| ∂volume := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hA_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hdet y hy.2)
  have hmul_zero : ENNReal.ofReal c * volume (Φ ⁻¹' s ∩ W) = 0 :=
    le_antisymm (hbound.trans harea.symm.le) bot_le
  rcases mul_eq_zero.mp hmul_zero with hc0 | hA0
  · exact absurd hc0 (ENNReal.ofReal_pos.mpr hc).ne'
  · exact hA0

/-- A linear isometry equivalence mapping an open set `W` into an open set `T` is
quasi-measure-preserving from `volume.restrict W` to `volume.restrict T`. -/
theorem quasiMeasurePreserving_linearIsometryEquiv_opens {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) {W T : Opens E} (hmaps : Set.MapsTo e W T) :
    QuasiMeasurePreserving e (volume.restrict W) (volume.restrict T) := by
  have he_mp : MeasurePreserving e (volume.restrict (e ⁻¹' T)) (volume.restrict T) :=
    e.measurePreserving.restrict_preimage T.isOpen.measurableSet
  refine ⟨e.continuous.measurable.aemeasurable, Measure.absolutelyContinuous_of_le ?_⟩
  calc
    Measure.map e (volume.restrict W)
      ≤ Measure.map e (volume.restrict (e ⁻¹' T)) :=
        Measure.map_mono (Measure.restrict_mono hmaps.subset_preimage le_rfl)
          e.continuous.measurable
    _ = volume.restrict T := he_mp.map_eq

end QuasiMeasurePreserving

/-! ### 4. Sobolev `W^{1,2}` / `W^{1,2}_0` odd reflection and integral folding -/

section SobolevOddReflection

private lemma hyperplaneReflection_single_zero_eq (m : ℕ) :
    ⇑(TauCeti.hyperplaneReflection (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0) =
      coordZeroReflect m := by
  ext y i
  rw [TauCeti.hyperplaneReflection_apply, sub_zero, EuclideanSpace.inner_single_right]
  have hnorm : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [hnorm]; refine Fin.cases (by simp; ring) (fun j ↦ by simp [Fin.succ_ne_zero]) i

private lemma reflection_span_single_zero_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (ℝ ∙ EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))ᗮ.reflection x =
      coordZeroReflect m x := by
  have h := TauCeti.hyperplaneReflection_eq_reflection_add
    (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 x
  simp only [zero_div, mul_zero, zero_smul, add_zero] at h
  rw [← h, hyperplaneReflection_single_zero_eq m]

private lemma mapsTo_coordZeroReflect_originBall (m : ℕ) (r : ℝ) :
    Set.MapsTo (coordZeroReflect m)
      ((originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _)
      ((originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _) := fun y hy ↦ by
  simpa [mem_originBallOpen, Metric.mem_ball, dist_zero_right, (coordZeroReflect m).norm_map y]
    using hy

private lemma halfBall_subset_originBall (m : ℕ) (r : ℝ) :
    ((originBallOpen m r ⊓ halfSpaceOpen m :
      Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
    ((originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
  SetLike.coe_subset_coe.mpr
    (inf_le_left : originBallOpen m r ⊓ halfSpaceOpen m ≤ originBallOpen m r)

private lemma mapsTo_coordZeroReflect_halfBall (m : ℕ) (r : ℝ) :
    Set.MapsTo (coordZeroReflect m)
      ((originBallOpen m r ⊓ halfSpaceOpen m :
        Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _)
      ((originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _) :=
  (mapsTo_coordZeroReflect_originBall m r).mono_left (halfBall_subset_originBall m r)

/-- Given a test function `φ ∈ 𝓓(B_r)`, its odd reflection across `{y 0 = 0}` restricts to a
zero-trace Sobolev function `ψ0 ∈ W^{1,2}_0(B_r^+)` with the expected value and gradient. -/
theorem exists_odd_test_w1p0 {m : ℕ} {r : ℝ} (φ : 𝓓(originBallOpen m r, ℝ)) :
    ∃ ψ0 : W1p0 volume (originBallOpen m r ⊓ halfSpaceOpen m) 2,
      (⇑(W1p.value (ψ0 : W1p volume (originBallOpen m r ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
        fun y ↦ φ y - φ (coordZeroReflect m y)) ∧
      (⇑(W1p.gradient (ψ0 : W1p volume (originBallOpen m r ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
        fun y ↦ ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y -
          coordZeroReflect m (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (coordZeroReflect m y))) := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hH : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), y ∈ halfSpaceOpen m ↔ 0 < ⟪y, e₀⟫_ℝ :=
    fun y ↦ by simp [mem_halfSpaceOpen, e₀, EuclideanSpace.inner_single_right]
  have hmaps : Set.MapsTo (TauCeti.hyperplaneReflection e₀ 0)
      (originBallOpen m r : Set _) (originBallOpen m r : Set _) := by
    simpa [e₀, hyperplaneReflection_single_zero_eq m] using mapsTo_coordZeroReflect_originBall m r
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let φ0 : W1p0 volume (originBallOpen m r) 2 :=
    ⟨W1p.ofTestFunctionₗ volume (originBallOpen m r) 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let ψ0 : W1p0 volume (originBallOpen m r ⊓ halfSpaceOpen m) 2 :=
    W1p0.restrictSubCompHyperplaneReflectionL hp hH hmaps φ0
  have hcoe : (ψ0 : W1p volume (originBallOpen m r ⊓ halfSpaceOpen m) 2) =
      W1p.restrictL inf_le_left
        ((φ0 : W1p volume (originBallOpen m r) 2) -
          W1p.compHyperplaneReflectionL hp e₀ 0 hmaps
            (φ0 : W1p volume (originBallOpen m r) 2)) :=
    W1p0.coe_restrictSubCompHyperplaneReflectionL hp hH hmaps φ0
  have hqmp := quasiMeasurePreserving_linearIsometryEquiv_opens (coordZeroReflect m)
    (mapsTo_coordZeroReflect_halfBall m r)
  refine ⟨ψ0, ?_, ?_⟩
  · have hval := W1p.value_restrictL_sub_compHyperplaneReflectionL_ae
      (H := halfSpaceOpen m) hp hmaps (φ0 : W1p volume (originBallOpen m r) 2)
    have hφ_ae : ⇑(W1p.value (φ0 : W1p volume (originBallOpen m r) 2)) =ᵐ[volume.restrict
        (originBallOpen m r : Set _)] ⇑φ := W1p.value_ofTestFunctionₗ_ae φ
    have hφ_sub := ae_mono (Measure.restrict_mono (halfBall_subset_originBall m r) le_rfl) hφ_ae
    rw [hcoe]
    filter_upwards [hval, hφ_sub, hqmp.ae hφ_ae] with y hy_val hy1 hy2
    rw [hy_val, hy1]; simp only [e₀, hyperplaneReflection_single_zero_eq m] at hy2 ⊢; rw [hy2]
  · have hgrad := W1p.gradient_restrictL_sub_compHyperplaneReflectionL_ae
      (H := halfSpaceOpen m) hp hmaps (φ0 : W1p volume (originBallOpen m r) 2)
    have hφ_grad_ae : ⇑(W1p.gradient (φ0 : W1p volume (originBallOpen m r) 2)) =ᵐ[volume.restrict
        (originBallOpen m r : Set _)] ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ φ]; exact gradientTestFunctionLp_apply_ae 2 φ
    have hφ_grad_sub :=
      ae_mono (Measure.restrict_mono (halfBall_subset_originBall m r) le_rfl) hφ_grad_ae
    rw [hcoe]
    filter_upwards [hgrad, hφ_grad_sub, hqmp.ae hφ_grad_ae] with y hy_grad hy1 hy2
    rw [hy_grad, hy1]
    simp only [e₀, hyperplaneReflection_single_zero_eq m, reflection_span_single_zero_eq m] at hy2 ⊢
    rw [hy2]

private def oddReflectionUExt {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2 :=
  (W1p0.extendByZeroL
    (le_top : originBallOpen m (4 * r) ⊓ halfSpaceOpen m ≤ ⊤) uPlus :
    W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2)

private lemma oddReflection_top_preimage (m : ℕ) :
    ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _) =
      (coordZeroReflect m).toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _) := by simp

private def oddReflectionURef {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2 :=
  W1p.compAffineIsometryEquivL (coordZeroReflect m).toAffineIsometryEquiv
    (oddReflection_top_preimage m) (oddReflectionUExt uPlus)

private def oddReflectionW {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    W1p volume (originBallOpen m r) 2 :=
  W1p.restrictL (le_top : originBallOpen m r ≤ ⊤)
    (oddReflectionUExt uPlus - oddReflectionURef uPlus)

private lemma oddReflection_uExt_gradient_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ⇑(W1p.gradient (oddReflectionUExt uPlus)) =ᵐ[volume]
      (originBallOpen m (4 * r) ⊓ halfSpaceOpen m : Set _).indicator
        (⇑(W1p.gradient (uPlus :
          W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2))) := by
  let U4 := originBallOpen m (4 * r) ⊓ halfSpaceOpen m
  have h1 := W1p0.gradient_extendByZeroL (le_top : U4 ≤ ⊤) uPlus
  have h2 := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ U4.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : U4 ≤ ⊤)) (W1p.gradient (uPlus : W1p volume U4 2))
  simp only [Opens.coe_top, Measure.restrict_univ] at h2
  change ⇑(W1p.gradient (oddReflectionUExt uPlus)) =ᵐ[volume] _
  rw [show W1p.gradient (oddReflectionUExt uPlus) =
      TauCeti.extendByZeroLpₗᵢ ℝ volume U4.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : U4 ≤ ⊤))
        (W1p.gradient (uPlus : W1p volume U4 2)) from h1]
  exact h2

private lemma oddReflection_uRef_gradient_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ⇑(W1p.gradient (oddReflectionURef uPlus)) =ᵐ[volume]
      fun y ↦ coordZeroReflect m
        (W1p.gradient (oddReflectionUExt uPlus) (coordZeroReflect m y)) := by
  have h := W1p.gradient_compAffineIsometryEquivL_ae (coordZeroReflect m).toAffineIsometryEquiv
    (oddReflection_top_preimage m) (oddReflectionUExt uPlus)
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  change ⇑(W1p.gradient (oddReflectionURef uPlus)) =ᵐ[volume] _
  filter_upwards [h] with y hy; unfold oddReflectionURef; rw [hy]
  change (coordZeroReflect m).symm _ = _; rw [coordZeroReflect_symm]; rfl

private lemma oddReflection_grad_sub_ae {m : ℕ}
    (a b : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2) :
    ⇑(W1p.gradient (a - b)) =ᵐ[volume] fun y ↦ W1p.gradient a y - W1p.gradient b y := by
  have hsub0 := MeasureTheory.Lp.coeFn_sub (W1p.gradient a) (W1p.gradient b)
  simp only [Opens.coe_top, Measure.restrict_univ] at hsub0
  rw [W1p.gradient_sub]; filter_upwards [hsub0] with y hy; exact hy

private lemma oddReflection_w_gradient_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ⇑(W1p.gradient (oddReflectionW uPlus)) =ᵐ[volume.restrict (originBallOpen m r : Set _)]
      fun y ↦ W1p.gradient (oddReflectionUExt uPlus) y -
        W1p.gradient (oddReflectionURef uPlus) y := by
  unfold oddReflectionW
  have hr_ae := W1p.gradient_restrictL_ae (le_top : originBallOpen m r ≤ ⊤)
    (oddReflectionUExt uPlus - oddReflectionURef uPlus)
  have hsub_ae := ae_restrict_of_ae (s := (originBallOpen m r : Set _))
    (oddReflection_grad_sub_ae (oddReflectionUExt uPlus) (oddReflectionURef uPlus))
  filter_upwards [hr_ae, hsub_ae] with y hyW hy_sub; rw [hyW, hy_sub]

private lemma oddReflection_w1p_gradient_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ⇑(W1p.gradient (oddReflectionW uPlus)) =ᵐ[volume.restrict (originBallOpen m r : Set _)]
      fun y ↦
        (originBallOpen m (4 * r) ⊓ halfSpaceOpen m : Set _).indicator
            (⇑(W1p.gradient (uPlus :
              W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2))) y -
          coordZeroReflect m ((originBallOpen m (4 * r) ⊓ halfSpaceOpen m : Set _).indicator
            (⇑(W1p.gradient (uPlus :
              W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)))
            (coordZeroReflect m y)) := by
  have h1 := ae_restrict_of_ae (s := (originBallOpen m r : Set _))
    (oddReflection_uExt_gradient_ae uPlus)
  have h2 := ae_restrict_of_ae (s := (originBallOpen m r : Set _))
    (oddReflection_uRef_gradient_ae uPlus)
  have h3 := ae_restrict_of_ae (s := (originBallOpen m r : Set _))
    ((measurePreserving_coordZeroReflect m).quasiMeasurePreserving.ae
      (oddReflection_uExt_gradient_ae uPlus))
  filter_upwards [oddReflection_w_gradient_ae uPlus, h1, h2, h3] with y hyW hy1 hy2 hy3
  exact hyW.trans (congrArg₂ (· - ·) hy1 (hy2.trans (congrArg (coordZeroReflect m) hy3)))

private lemma oddReflection_w_value_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ⇑(W1p.value (oddReflectionW uPlus)) =ᵐ[volume.restrict (originBallOpen m r : Set _)]
      fun y ↦ W1p.value (oddReflectionUExt uPlus) y -
        W1p.value (oddReflectionURef uPlus) y := by
  have hsub0 := MeasureTheory.Lp.coeFn_sub
    (W1p.value (oddReflectionUExt uPlus)) (W1p.value (oddReflectionURef uPlus))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsub0
  have hsub_ae : ⇑(W1p.value (oddReflectionUExt uPlus - oddReflectionURef uPlus)) =ᵐ[volume]
      fun y ↦ W1p.value (oddReflectionUExt uPlus) y -
        W1p.value (oddReflectionURef uPlus) y := by
    rw [W1p.value_sub]; filter_upwards [hsub0] with y hy; exact hy
  unfold oddReflectionW
  have hr_ae := W1p.value_restrictL_ae (le_top : originBallOpen m r ≤ ⊤)
    (oddReflectionUExt uPlus - oddReflectionURef uPlus)
  filter_upwards [hr_ae, ae_restrict_of_ae hsub_ae] with y hy1 hy2; rw [hy1, hy2]

private lemma oddReflection_uRef_value_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ⇑(W1p.value (oddReflectionURef uPlus)) =ᵐ[volume]
      fun y ↦ W1p.value (oddReflectionUExt uPlus) (coordZeroReflect m y) := by
  have h := W1p.value_compAffineIsometryEquivL_ae (coordZeroReflect m).toAffineIsometryEquiv
    (oddReflection_top_preimage m) (oddReflectionUExt uPlus)
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  change ⇑(W1p.value (oddReflectionURef uPlus)) =ᵐ[volume] _
  filter_upwards [h] with y hy; exact hy

private lemma oddReflection_w1p_odd_ae {m : ℕ} {r : ℝ}
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2) :
    ∀ᵐ y ∂volume.restrict (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
      W1p.value (oddReflectionW uPlus) (coordZeroReflect m y) =
        -W1p.value (oddReflectionW uPlus) y := by
  have hW_val := oddReflection_w_value_ae uPlus
  have hRef_val := oddReflection_uRef_value_ae uPlus
  have hqmp_Ur := quasiMeasurePreserving_linearIsometryEquiv_opens (coordZeroReflect m)
    (mapsTo_coordZeroReflect_originBall m r)
  have hRef_val_refl := (measurePreserving_coordZeroReflect m).quasiMeasurePreserving.ae hRef_val
  filter_upwards [hW_val, hqmp_Ur.ae hW_val, ae_restrict_of_ae hRef_val,
    ae_restrict_of_ae hRef_val_refl] with y hy1 hy2 hy3 hy4
  rw [hy2, hy1, hy3, hy4, coordZeroReflect_involutive]; ring

private lemma oddReflection_w1p_eq_vt_ae {m : ℕ} {r : ℝ} (hr : 0 < r)
    (vt : W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)
    (huPlus_eq_vt : ⇑(W1p.value
        (uPlus : W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
      ⇑(W1p.value vt)) :
    ⇑(W1p.value (oddReflectionW uPlus)) =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
      ⇑(W1p.value vt) := by
  let U4 := originBallOpen m (4 * r) ⊓ halfSpaceOpen m
  let Urp := originBallOpen m r ⊓ halfSpaceOpen m
  have hUrp_le_U4 : Urp ≤ U4 := fun y hy ↦ by
    refine ⟨?_, hy.2⟩
    have hy' : ‖y‖ < r := by
      simpa [SetLike.mem_coe, mem_originBallOpen, Metric.mem_ball, dist_zero_right] using hy.1
    rw [SetLike.mem_coe, mem_originBallOpen, Metric.mem_ball, dist_zero_right]; linarith
  have hW_val_sub := ae_mono (Measure.restrict_mono (halfBall_subset_originBall m r) le_rfl)
    (oddReflection_w_value_ae uPlus)
  have hExt_val_ae : ∀ᵐ y ∂volume.restrict (Urp : Set _),
      W1p.value (oddReflectionUExt uPlus) y = W1p.value (uPlus : W1p volume U4 2) y := by
    have h2 := TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem ℝ U4.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : U4 ≤ ⊤)) (W1p.value (uPlus : W1p volume U4 2))
    simp only [Opens.coe_top, Measure.restrict_univ] at h2
    have h2_sub := ae_restrict_of_ae (s := (Urp : Set _)) h2
    rw [ae_restrict_iff' Urp.isOpen.measurableSet] at h2_sub ⊢
    filter_upwards [h2_sub] with y hy_imp hy_mem
    rw [show W1p.value (oddReflectionUExt uPlus) =
        TauCeti.extendByZeroLpₗᵢ ℝ volume U4.isOpen.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_top : U4 ≤ ⊤))
          (W1p.value (uPlus : W1p volume U4 2)) from
        W1p0.value_extendByZeroL (le_top : U4 ≤ ⊤) uPlus]
    exact hy_imp hy_mem (hUrp_le_U4 hy_mem)
  have hRef_val_zero : ∀ᵐ y ∂volume.restrict (Urp : Set _),
      W1p.value (oddReflectionURef uPlus) y = 0 := by
    have hRef_val := ae_restrict_of_ae (s := (Urp : Set _)) (oddReflection_uRef_value_ae uPlus)
    have hzero_sub := ae_restrict_of_ae (s := (Urp : Set _))
      ((measurePreserving_coordZeroReflect m).quasiMeasurePreserving.ae
        (W1p0.value_extendByZeroL_ae_eq_zero_compl uPlus))
    rw [ae_restrict_iff' Urp.isOpen.measurableSet] at hRef_val hzero_sub ⊢
    filter_upwards [hRef_val, hzero_sub] with y hy1 hy2 hy_mem
    have hnot_mem : coordZeroReflect m y ∉ (U4 : Set _) := fun hmem ↦ by
      have hpos : 0 < (coordZeroReflect m y) 0 := hmem.2
      have hy_pos : 0 < y 0 := hy_mem.2
      rw [coordZeroReflect_apply_zero] at hpos; linarith
    rw [hy1 hy_mem]; exact hy2 hy_mem hnot_mem
  filter_upwards [hW_val_sub, hExt_val_ae, hRef_val_zero, huPlus_eq_vt] with y hy1 hy2 hy3 hy4
  rw [hy1, hy2, hy3, sub_zero, hy4]

/-- Odd reflection of `uPlus ∈ W^{1,2}_0(B_{4r}^+)` agreeing with `vt ∈ W^{1,2}(B_{4r}^+)` on
`B_r^+`, producing `W ∈ W^{1,2}(B_r)` with the reflected indicator gradient formula, oddness a.e.
on `B_r`, and agreement with `vt` a.e. on `B_r^+`. -/
theorem exists_odd_reflection_w1p {m : ℕ} {r : ℝ} (hr : 0 < r)
    (vt : W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)
    (uPlus : W1p0 volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)
    (huPlus_eq_vt : ⇑(W1p.value
        (uPlus : W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
      ⇑(W1p.value vt)) :
    ∃ W : W1p volume (originBallOpen m r) 2,
      (⇑(W1p.gradient W) =ᵐ[volume.restrict
        (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
        fun y ↦
          (originBallOpen m (4 * r) ⊓ halfSpaceOpen m :
              Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator
            (⇑(W1p.gradient
              (uPlus : W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2))) y -
          coordZeroReflect m
            ((originBallOpen m (4 * r) ⊓ halfSpaceOpen m :
                Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator
              (⇑(W1p.gradient
                (uPlus : W1p volume (originBallOpen m (4 * r) ⊓ halfSpaceOpen m) 2)))
              (coordZeroReflect m y))) ∧
      (∀ᵐ y ∂volume.restrict
        (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
        W1p.value W (coordZeroReflect m y) = -W1p.value W y) ∧
      (⇑(W1p.value W) =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
        ⇑(W1p.value vt)) :=
  ⟨oddReflectionW uPlus, oddReflection_w1p_gradient_ae uPlus, oddReflection_w1p_odd_ae uPlus,
    oddReflection_w1p_eq_vt_ae hr vt uPlus huPlus_eq_vt⟩

/-- Folding an integrable function over `originBallOpen m r` onto
`originBallOpen m r ⊓ halfSpaceOpen m` via `coordZeroReflect m`. -/
theorem setIntegral_originBall_eq_add_coordZeroReflect {m : ℕ} {r : ℝ}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : IntegrableOn g (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))) volume) :
    IntegrableOn (fun y ↦ g (coordZeroReflect m y))
      (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1)))) volume ∧
    ∫ y in (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))), g y =
      (∫ y in (originBallOpen m r ⊓ halfSpaceOpen m :
          Opens (EuclideanSpace ℝ (Fin (m + 1)))), g y) +
      ∫ y in (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
        g (coordZeroReflect m y) := by
  let B : Set (EuclideanSpace ℝ (Fin (m + 1))) := originBallOpen m r
  let Bp : Set (EuclideanSpace ℝ (Fin (m + 1))) := (originBallOpen m r ⊓ halfSpaceOpen m : Opens _)
  let Bm : Set (EuclideanSpace ℝ (Fin (m + 1))) := B ∩ {y | y 0 < 0}
  have hmBm : MeasurableSet Bm :=
    (originBallOpen m r).isOpen.measurableSet.inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin (m + 1))).continuous continuous_const).measurableSet
  have hpre : coordZeroReflect m ⁻¹' Bm = Bp := by
    ext y; dsimp only [B, Bp, Bm]
    simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, Opens.mem_inf,
      mem_originBallOpen, mem_halfSpaceOpen, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq, coordZeroReflect_apply_zero, neg_lt_zero, (coordZeroReflect m).norm_map]
  have hmp : MeasurePreserving (coordZeroReflect m) (volume.restrict Bp) (volume.restrict Bm) := by
    simpa [hpre] using (measurePreserving_coordZeroReflect m).restrict_preimage hmBm
  have hgBm : IntegrableOn g Bm volume := hg.mono_set Set.inter_subset_left
  refine ⟨(hmp.integrable_comp_emb (coordZeroReflect m).toHomeomorph.measurableEmbedding).mpr hgBm,
    ?_⟩
  have hUnion : (B : Set _) =ᵐ[volume] (Bp ∪ Bm : Set _) := by
    have hdiff : ((B \ (Bp ∪ Bm)) : Set _) ⊆ {y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = 0} := by
      rintro y ⟨hyB, hynot⟩; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hynot (Or.inr ⟨hyB, hlt⟩)
      · exact hynot (Or.inl ⟨hyB, hgt⟩)
    have hsub : Bp ∪ Bm ⊆ B := by rintro y (hy | hy) <;> exact hy.1
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null hdiff (volume_coordZeroHyperplane m),
      measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp)⟩
  have hdisj : Disjoint Bp Bm := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    have h1 : 0 < y 0 := hy1.2
    have h2 : y 0 < 0 := hy2.2
    linarith
  rw [MeasureTheory.setIntegral_congr_set hUnion,
    MeasureTheory.setIntegral_union hdisj hmBm (hg.mono_set Set.inter_subset_left) hgBm]
  congr 1; exact (hmp.integral_comp (coordZeroReflect m).toHomeomorph.measurableEmbedding g).symm

/-- Integral folding for an oddly reflected `C¹` forcing function against a test function on
`originBallOpen m r`. -/
theorem oddReflectScalar_integral_split {m : ℕ} {r : ℝ} (hr : 0 < r)
    {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf'_cd : ContDiffOn ℝ 1 f' (Metric.ball 0 (2 * r)))
    (φ : 𝓓(originBallOpen m r, ℝ)) :
    ∫ y in (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
      oddReflectScalar f' y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y =
    ∫ y in (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
      f' y * (φ y - φ (coordZeroReflect m y)) := by
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ oddReflectScalar f' y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y
  have hg_int : IntegrableOn g (originBallOpen m r : Opens _) volume :=
    (integrable_oddReflectScalar_mul_testFunction hr hf'_cd φ).integrableOn
  obtain ⟨h_comp_int, hsplit⟩ := setIntegral_originBall_eq_add_coordZeroReflect hg_int
  have h1_int : IntegrableOn g (originBallOpen m r ⊓ halfSpaceOpen m : Opens _) volume :=
    hg_int.mono_set (SetLike.coe_subset_coe.mpr inf_le_left)
  rw [hsplit, ← MeasureTheory.integral_add h1_int h_comp_int]
  refine MeasureTheory.setIntegral_congr_fun
    (originBallOpen m r ⊓ halfSpaceOpen m).isOpen.measurableSet fun y hy ↦ ?_
  have hy_pos : 0 < y 0 := hy.2
  have hy_neg : (coordZeroReflect m y) 0 < 0 := by simpa using hy_pos
  dsimp only [g]
  rw [oddReflectScalar_of_nonneg f' hy_pos.le, oddReflectScalar_of_neg f' hy_neg,
    coordZeroReflect_involutive]; ring

/-- Folding the reflected `matrixBilinearForm` integral from `originBallOpen m r` onto
`originBallOpen m r ⊓ halfSpaceOpen m`. -/
theorem odd_reflection_bilin_split {m : ℕ} {r : ℝ} (hr : 0 < r)
    (a' : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {gW gU gV gPhi0 gPhi :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hgW : gW =ᵐ[volume.restrict (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1))))]
      fun y ↦
        (originBallOpen m (4 * r) ⊓ halfSpaceOpen m :
            Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator gU y -
          coordZeroReflect m
            ((originBallOpen m (4 * r) ⊓ halfSpaceOpen m :
                Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator gU (coordZeroReflect m y)))
    (hgPhi0 : gPhi0 =ᵐ[volume.restrict
        (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1))))] gPhi)
    (hgU : gU =ᵐ[volume.restrict
        (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1))))] gV)
    (hint : IntegrableOn
      (fun y ↦ matrixBilinearForm (reflectMatrixCoeff a' y) (gPhi0 y) (gW y))
      (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))) volume) :
    ∫ y in (originBallOpen m r : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
      matrixBilinearForm (reflectMatrixCoeff a' y) (gPhi0 y) (gW y) =
    ∫ y in (originBallOpen m r ⊓ halfSpaceOpen m : Opens (EuclideanSpace ℝ (Fin (m + 1)))),
      matrixBilinearForm (a' y) (gPhi y - coordZeroReflect m (gPhi (coordZeroReflect m y)))
        (gV y) := by
  obtain ⟨h_comp_int, hsplit⟩ := setIntegral_originBall_eq_add_coordZeroReflect hint
  rw [hsplit, ← MeasureTheory.integral_add (hint.mono_set (halfBall_subset_originBall m r))
    h_comp_int]
  have hqmp := quasiMeasurePreserving_linearIsometryEquiv_opens (coordZeroReflect m)
    (mapsTo_coordZeroReflect_halfBall m r)
  have hgW_pos := ae_mono (Measure.restrict_mono (halfBall_subset_originBall m r) le_rfl) hgW
  have hgPhi0_pos := ae_mono (Measure.restrict_mono (halfBall_subset_originBall m r) le_rfl) hgPhi0
  have hmem_pos : ∀ᵐ y ∂volume.restrict (originBallOpen m r ⊓ halfSpaceOpen m : Opens _),
      y ∈ (originBallOpen m r ⊓ halfSpaceOpen m : Opens _) := by
    rw [ae_restrict_iff' (originBallOpen m r ⊓ halfSpaceOpen m).isOpen.measurableSet]
    exact Filter.Eventually.of_forall fun _ hy ↦ hy
  refine integral_congr_ae ?_
  filter_upwards [hgW_pos, hgPhi0_pos, hgU, hqmp.ae hgW, hqmp.ae hgPhi0, hmem_pos] with
    y hyW hyPhi0 hyU hyW_refl hyPhi0_refl hy_mem
  have hy_pos : 0 < y 0 := hy_mem.2
  have hy_in_4r : y ∈ (originBallOpen m (4 * r) ⊓ halfSpaceOpen m : Set _) := by
    refine ⟨?_, hy_pos⟩
    have hy' : ‖y‖ < r := by
      simpa [SetLike.mem_coe, mem_originBallOpen, Metric.mem_ball, dist_zero_right] using hy_mem.1
    rw [SetLike.mem_coe, mem_originBallOpen, Metric.mem_ball, dist_zero_right]; linarith
  have hy_refl_not_4r : coordZeroReflect m y ∉
      (originBallOpen m (4 * r) ⊓ halfSpaceOpen m : Set _) := fun hmem ↦ by
    have hpos : 0 < (coordZeroReflect m y) 0 := hmem.2
    rw [coordZeroReflect_apply_zero] at hpos; linarith
  have hgW_y : gW y = gV y := by
    rw [hyW, Set.indicator_of_mem hy_in_4r, Set.indicator_of_notMem hy_refl_not_4r, map_zero,
      sub_zero, hyU]
  have hgW_refl_y : gW (coordZeroReflect m y) = -coordZeroReflect m (gV y) := by
    rw [hyW_refl, coordZeroReflect_involutive, Set.indicator_of_notMem hy_refl_not_4r,
      Set.indicator_of_mem hy_in_4r, zero_sub, hyU]
  have hy_refl_neg : (coordZeroReflect m y) 0 < 0 := by simpa using hy_pos
  rw [reflectMatrixCoeff_of_nonneg a' hy_pos.le, reflectMatrixCoeff_of_neg a' hy_refl_neg,
    coordZeroReflect_involutive, hyPhi0, hgW_y, hyPhi0_refl, hgW_refl_y,
    matrixBilinearForm_conj_coordZeroReflectMatrix, map_neg, coordZeroReflect_involutive]
  simp only [map_neg, map_sub, sub_apply]; ring

end SobolevOddReflection

end PaperLib.Analysis.PDE
