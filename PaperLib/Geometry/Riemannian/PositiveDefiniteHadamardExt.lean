/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import TauCeti.Analysis.GradientFlow.GeodesicConvex

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Hadamard Space Structure and Geodesic Convexity on Positive Definite Matrices

This module under standard Lean axioms develops the global nonpositive curvature
($\mathrm{CAT}(0)$ / Hadamard) metric geometry, exponential metric increasing (EMI) inequality,
matrix geometric mean, and geodesic convexity of log-determinant and trace functionals on
`Matrix.PosDefMatrix n`, following R. Bhatia, *Positive Definite Matrices* (Princeton University
Press, 2007), Chapter 6, and M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive
Curvature* (Springer, 1999).

## Main declarations

* `Matrix.PosDefMatrix.dist_geodesic`, `Matrix.PosDefMatrix.geodesic_self`,
  `Matrix.PosDefMatrix.isGeodesicSegment_geodesic`, `Matrix.PosDefMatrix.instIsGeodesicSpace`.
* `Matrix.PosDefMatrix.frobNormSq_le_traceMetric_expFDeriv`,
  `Matrix.PosDefMatrix.frobNorm_cfc_log_sub_le_dist`: differential and integrated EMI bounds.
* `Matrix.PosDefMatrix.geomMean`, `Matrix.PosDefMatrix.dist_geomMean_sq_le`,
  `Matrix.PosDefMatrix.instIsCATZeroSpace`, `Matrix.PosDefMatrix.geomMean_comm`,
  `Matrix.PosDefMatrix.eq_geodesic_of_isGeodesicSegment`: geometric mean, semiparallelogram law,
  `IsCATZeroSpace`, midpoint symmetry, and geodesic segment uniqueness.
* `Matrix.PosDefMatrix.log_det_geodesic`, `Matrix.PosDefMatrix.trace_mul_geodesic_le`,
  `Matrix.PosDefMatrix.trace_mul_inv_geodesic_le`,
  `Matrix.PosDefMatrix.convexAlongGeodesics_trace_mul`,
  `Matrix.PosDefMatrix.convexAlongGeodesics_trace_mul_inv`: geodesic affinity and convexity.
* `Matrix.PosDefMatrix.witness_geomMean_finTwo`,
  `Matrix.PosDefMatrix.witness_frobNormSq_lt_traceMetric_expFDeriv_finTwo`: `2 × 2` witnesses.
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder

namespace Matrix

namespace PosDefMatrix

/-! ### 1. Geodesic segments and geodesic space structure -/

section GeodesicSpace

private lemma isHermitian_smul_real {n : Type*} {H : Matrix n n ℝ} (hH : H.IsHermitian) (r : ℝ) :
    (r • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma transpose_posDef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) : Pᵀ = P := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.isHermitian.eq

private lemma frobNorm_smul_abs {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℝ) :
    frobNorm (c • M) = |c| * frobNorm M := by
  rw [frobNorm_def, frobNorm_def, frobNormSq_def, frobNormSq_def,
    show (∑ i, ∑ j, (c • M) i j ^ 2) = c ^ 2 * ∑ i, ∑ j, M i j ^ 2 by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_mul_exp_smul (H : Matrix n n ℝ) (a b : ℝ) :
    NormedSpace.exp (a • H) * NormedSpace.exp (b • H) = NormedSpace.exp ((a + b) • H) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  exact (NormedSpace.exp_add_smul H a b).symm

private lemma exp_inv_eq_exp_neg (H : Matrix n n ℝ) :
    (NormedSpace.exp H)⁻¹ = NormedSpace.exp (-H) :=
  Matrix.inv_eq_right_inv <| by
    simpa only [one_smul, neg_one_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero] using
      exp_smul_mul_exp_smul H 1 (-1)

private lemma congr_exp_smul {X : Matrix n n ℝ} (hX : X.IsHermitian) (a b : ℝ) :
    congr (NormedSpace.exp (a • X)) (isHermitian_smul_real hX a).posDef_exp.isUnit
      ⟨NormedSpace.exp (b • X), (isHermitian_smul_real hX b).posDef_exp⟩ =
      ⟨NormedSpace.exp ((2 * a + b) • X), (isHermitian_smul_real hX (2 * a + b)).posDef_exp⟩ :=
  PosDefMatrix.ext <| by
    rw [coe_congr, coe_mk, coe_mk, transpose_posDef (isHermitian_smul_real hX a).posDef_exp,
      exp_smul_mul_exp_smul, exp_smul_mul_exp_smul, show a + b + a = 2 * a + b by ring]

private lemma congr_invSqrt_geodesic_coe (P Q : PosDefMatrix n) (t : ℝ) :
    (congr (P.invSqrt : Matrix n n ℝ) P.invSqrt.prop.isUnit (P.geodesic Q t) : Matrix n n ℝ) =
      NormedSpace.exp (t • cfc Real.log
        (congr (P.invSqrt : Matrix n n ℝ) P.invSqrt.prop.isUnit Q : Matrix n n ℝ)) := by
  rw [coe_congr, coe_geodesic, coe_congr, transpose_posDef P.invSqrt.prop, ← coe_sqrt P,
    ← coe_invSqrt P]
  have h1 := invSqrt_mul_sqrt P; have h2 := sqrt_mul_invSqrt P; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P.invSqrt : Matrix n n ℝ) (P.sqrt : Matrix n n ℝ), h1, Matrix.one_mul,
    h2, Matrix.mul_one]

private lemma dist_exp_smul {H : Matrix n n ℝ} (hH : H.IsHermitian) (s t : ℝ) :
    dist (⟨NormedSpace.exp (s • H), (isHermitian_smul_real hH s).posDef_exp⟩ : PosDefMatrix n)
      ⟨NormedSpace.exp (t • H), (isHermitian_smul_real hH t).posDef_exp⟩ =
      |s - t| * frobNorm H := by
  let A := NormedSpace.exp ((-(s / 2)) • H)
  have hA : IsUnit A := (isHermitian_smul_real hH (-(s / 2))).posDef_exp.isUnit
  have hcs : congr A hA ⟨NormedSpace.exp (s • H), (isHermitian_smul_real hH s).posDef_exp⟩ =
      1 := by
    rw [congr_exp_smul hH]; ext : 1; dsimp only
    rw [coe_one, show 2 * -(s / 2) + s = 0 by ring, zero_smul, NormedSpace.exp_zero]
  have hct : congr A hA ⟨NormedSpace.exp (t • H), (isHermitian_smul_real hH t).posDef_exp⟩ =
      ⟨NormedSpace.exp ((t - s) • H), (isHermitian_smul_real hH (t - s)).posDef_exp⟩ := by
    rw [congr_exp_smul hH]; ext : 1; dsimp only; rw [show 2 * -(s / 2) + t = t - s by ring]
  rw [← dist_congr A hA, hcs, hct, dist_comm, dist_one_right_eq_frobNorm, coe_mk,
    (isHermitian_smul_real hH (t - s)).cfc_log_exp, frobNorm_smul_abs, abs_sub_comm]

/-- Distance along `P.geodesic Q` satisfies `dist (P.geodesic Q s) (P.geodesic Q t) =
|s - t| * dist P Q` for all `s, t : ℝ`. -/
theorem dist_geodesic (P Q : PosDefMatrix n) (s t : ℝ) :
    dist (P.geodesic Q s) (P.geodesic Q t) = |s - t| * dist P Q := by
  let A : Matrix n n ℝ := P.invSqrt; have hA : IsUnit A := P.invSqrt.prop.isUnit
  let H : Matrix n n ℝ := cfc Real.log (congr A hA Q : Matrix n n ℝ)
  have hH : H.IsHermitian := cfc_predicate Real.log _
  have hg (r : ℝ) : congr A hA (P.geodesic Q r) =
      ⟨NormedSpace.exp (r • H), (isHermitian_smul_real hH r).posDef_exp⟩ :=
    PosDefMatrix.ext (congr_invSqrt_geodesic_coe P Q r)
  have hdQ : frobNorm H = dist P Q := by
    rw [← dist_one_right_eq_frobNorm (congr A hA Q), ← congr_invSqrt_self P,
      dist_congr A hA Q P, dist_comm]
  rw [← dist_congr A hA (P.geodesic Q s) (P.geodesic Q t), hg s, hg t, dist_exp_smul hH s t, hdQ]

/-- The affine-invariant geodesic from `P` to itself is constant at `P`. -/
@[simp]
theorem geodesic_self (P : PosDefMatrix n) (t : ℝ) : P.geodesic P t = P :=
  dist_eq_zero.mp <| by
    conv_lhs => rhs; rw [← geodesic_zero P P]
    rw [dist_geodesic P P t 0, dist_self, mul_zero]

/-- `P.geodesic Q` is a constant-speed minimizing geodesic segment from `P` to `Q`. -/
theorem isGeodesicSegment_geodesic (P Q : PosDefMatrix n) :
    TauCeti.IsGeodesicSegment (P.geodesic Q) P Q :=
  ⟨geodesic_zero P Q, geodesic_one P Q, fun s _ t _ ↦ dist_geodesic P Q s t⟩

/-- The cone `PosDefMatrix n` with the affine-invariant metric is a geodesic metric space. -/
instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace (PosDefMatrix n) :=
  ⟨fun P Q ↦ ⟨P.geodesic Q, isGeodesicSegment_geodesic P Q⟩⟩

end GeodesicSpace

/-! ### 2. Exponential metric increasing (EMI) inequality -/

section ExponentialMetricIncreasing

private lemma two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv (x : ℝ) : HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := by
    have hneg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg x).exp
    simpa only [g, sub_neg_eq_add] using ((Real.hasDerivAt_exp x).fun_sub hneg).fun_sub
      (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
  have hnonneg (x : ℝ) : 0 ≤ Real.exp x + Real.exp (-x) - 2 := by
    have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
    have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact (show Real.exp x + Real.exp (-x) - 2 =
      (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 by nlinarith) ▸ sq_nonneg _
  have hg0 := monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
    (fun x ↦ (hderiv x).deriv ▸ hnonneg x) hu
  simp only [g, neg_zero, Real.exp_zero, sub_self, mul_zero] at hg0; linarith

private lemma dslope_exp_symm (a b : ℝ) : dslope Real.exp a b = dslope Real.exp b a := by
  by_cases hab : b = a
  · subst hab; rfl
  · have h1 : b - a ≠ 0 := sub_ne_zero.mpr hab
    have h2 : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [dslope_of_ne Real.exp hab, dslope_of_ne Real.exp (Ne.symm hab),
      slope_def_field, slope_def_field]; field_simp; ring

private lemma exp_add_div_two_le_dslope_exp (a b : ℝ) :
    Real.exp ((a + b) / 2) ≤ dslope Real.exp a b := by
  by_cases hab : b = a
  · subst hab; rw [dslope_same, Real.deriv_exp, show (b + b) / 2 = b by ring]
  · wlog hgt : a < b generalizing a b
    · rw [add_comm, dslope_exp_symm]
      exact this b a (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hgt) hab)
    rw [dslope_of_ne Real.exp hab, slope_def_field]
    let m : ℝ := (a + b) / 2; let u : ℝ := (b - a) / 2
    have hu : 0 < u := by positivity
    change Real.exp m ≤ (Real.exp b - Real.exp a) / (b - a)
    have hnum : Real.exp b - Real.exp a = Real.exp m * (Real.exp u - Real.exp (-u)) := by
      rw [show b = m + u by simp [m, u]; ring, show a = m + (-u) by simp [m, u]; ring,
        Real.exp_add, Real.exp_add]; ring
    rw [hnum, show b - a = 2 * u by simp [u]; ring, le_div_iff₀ (by positivity)]
    nlinarith [two_mul_le_exp_sub_exp_neg hu.le, Real.exp_pos m]

private lemma frobInner_le_frobNorm_mul_frobNorm {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (∑ i, ∑ j, A i j * B i j) ≤ frobNorm A * frobNorm B := by
  have houter := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : n ↦ √(∑ j, A i j ^ 2)) (fun i : n ↦ √(∑ j, B i j ^ 2))
  have hsq (X : Matrix n n ℝ) : (∑ i : n, √(∑ j, X i j ^ 2) ^ 2) = frobNormSq X :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsq A, hsq B, ← frobNorm_def, ← frobNorm_def] at houter
  exact (Finset.sum_le_sum fun i _ ↦
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ A i j) (fun j ↦ B i j)).trans houter

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conjStarAlgAut_trace (u : unitary (Matrix n n ℝ)) (A : Matrix n n ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) u A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self u,
    Matrix.one_mul]

private lemma conjStarAlgAut_frobNormSq (u : unitary (Matrix n n ℝ)) (A : Matrix n n ℝ) :
    frobNormSq (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) u A) = frobNormSq A := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) u
  have hstar (X : Matrix n n ℝ) : Xᵀ = star X := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul, hstar, hstar,
    ← map_star e A, ← map_mul e (star A) A]; exact conjStarAlgAut_trace u (star A * A)

private lemma conjStarAlgAut_star_eigenvectorUnitary_exp {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (s : ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hH.eigenvectorUnitary)
        (NormedSpace.exp (s • H)) = diagonal (fun i ↦ Real.exp (s * hH.eigenvalues i)) := by
  open scoped Matrix.Norms.L2Operator in
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hH.eigenvectorUnitary)
  let f : Matrix n n ℝ →A[ℝ] Matrix n n ℝ :=
    { e.toAlgEquiv.toAlgHom with
      cont := e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous }
  have hmap : e (NormedSpace.exp (s • H)) = NormedSpace.exp (e (s • H)) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f f.continuous (s • H) (by
      rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have heH : e (s • H) = diagonal (fun i ↦ s * hH.eigenvalues i) := by
    rw [map_smul, hH.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, heH, Matrix.exp_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]

open scoped Matrix.Norms.L2Operator in
/-- **Differential Exponential Metric Increasing (EMI) inequality** (Bhatia, Theorem 6.1.4): for
symmetric matrices `H` and `Y`, the Frobenius norm squared of `Y` is bounded above by
`traceMetric ⟨exp H, _⟩ (expFDeriv ℝ H Y) (expFDeriv ℝ H Y)`. -/
theorem frobNormSq_le_traceMetric_expFDeriv {H Y : Matrix n n ℝ}
    (hH : H.IsHermitian) (hY : Y.IsHermitian) :
    frobNormSq Y ≤ traceMetric ⟨NormedSpace.exp H, hH.posDef_exp⟩
      (TauCeti.expFDeriv ℝ H Y) (TauCeti.expFDeriv ℝ H Y) := by
  let u : unitary (Matrix n n ℝ) := star hH.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) u; let d : n → ℝ := hH.eigenvalues
  let Y' : Matrix n n ℝ := e Y; let D : Matrix n n ℝ := e (TauCeti.expFDeriv ℝ H Y)
  let E : Matrix n n ℝ := diagonal (fun i ↦ Real.exp (-d i))
  have hY'_symm (i j : n) : Y' j i = Y' i j := by
    have hst : star Y' = Y' := by
      change star (e Y) = e Y; rw [← map_star, show star Y = Y from hY.eq]
    simpa [star_eq_conjTranspose, conjTranspose_apply] using congrFun (congrFun hst i) j
  have hD_apply (i j : n) : D i j = dslope Real.exp (d i) (d j) * Y' i j := by
    simpa [D, Y', e, u, d] using congrFun (congrFun (hH.expFDeriv_eigenbasis Y) i) j
  have hE : e (NormedSpace.exp H)⁻¹ = E := by
    rw [exp_inv_eq_exp_neg]
    simpa [e, u, E, d, neg_one_smul] using conjStarAlgAut_star_eigenvectorUnitary_exp hH (-1)
  have htr : traceMetric ⟨NormedSpace.exp H, hH.posDef_exp⟩
      (TauCeti.expFDeriv ℝ H Y) (TauCeti.expFDeriv ℝ H Y) = (E * D * E * D).trace := by
    rw [traceMetric_def, coe_mk, ← conjStarAlgAut_trace u
      ((NormedSpace.exp H)⁻¹ * TauCeti.expFDeriv ℝ H Y *
        (NormedSpace.exp H)⁻¹ * TauCeti.expFDeriv ℝ H Y)]; simp only [map_mul]
    change (e (NormedSpace.exp H)⁻¹ * D * e (NormedSpace.exp H)⁻¹ * D).trace =
      (E * D * E * D).trace
    rw [hE]
  have hEDE : E * D * E = Matrix.of (fun i j ↦ Real.exp (-d i) * D i j * Real.exp (-d j)) := by
    ext i j; simp [E, diagonal_mul, mul_diagonal]
  have htr_expand : (E * D * E * D).trace =
      ∑ i, ∑ j, Real.exp (-d i) * Real.exp (-d j) * D i j ^ 2 := by
    rw [hEDE]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show D j i = D i j by
      rw [hD_apply j i, hD_apply i j, dslope_exp_symm (d j) (d i), hY'_symm i j]]; ring
  rw [← conjStarAlgAut_frobNormSq u Y, frobNormSq_def, htr, htr_expand]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [hD_apply i j]
  have h1 : 1 ≤ Real.exp (-(d i + d j) / 2) * dslope Real.exp (d i) (d j) := by
    have hexp := mul_le_mul_of_nonneg_left (exp_add_div_two_le_dslope_exp (d i) (d j))
      (Real.exp_pos (-(d i + d j) / 2)).le
    have hprod : Real.exp (-(d i + d j) / 2) * Real.exp ((d i + d j) / 2) = 1 := by
      rw [← Real.exp_add, show -(d i + d j) / 2 + (d i + d j) / 2 = 0 by ring, Real.exp_zero]
    linarith
  have hsq : 1 ≤ Real.exp (-d i) * Real.exp (-d j) * dslope Real.exp (d i) (d j) ^ 2 := by
    have h2 := pow_le_pow_left₀ zero_le_one h1 2
    have hid : (Real.exp (-(d i + d j) / 2) * dslope Real.exp (d i) (d j)) ^ 2 =
        Real.exp (-d i) * Real.exp (-d j) * dslope Real.exp (d i) (d j) ^ 2 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rwa [one_pow, hid] at h2
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Y' i j))
  linarith [show (Real.exp (-d i) * Real.exp (-d j) * dslope Real.exp (d i) (d j) ^ 2) *
    Y' i j ^ 2 = Real.exp (-d i) * Real.exp (-d j) * (dslope Real.exp (d i) (d j) * Y' i j) ^ 2 by
      ring]

/-- **Exponential Metric Increasing (EMI) inequality** (Bhatia, Theorem 6.1.4):
`frobNorm (cfc Real.log P - cfc Real.log Q) ≤ dist P Q` for all `P, Q : PosDefMatrix n`. -/
theorem frobNorm_cfc_log_sub_le_dist (P Q : PosDefMatrix n) :
    frobNorm (cfc Real.log (P : Matrix n n ℝ) - cfc Real.log (Q : Matrix n n ℝ)) ≤ dist P Q := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let H₀ : Matrix n n ℝ := cfc Real.log
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ))
  let γ : ℝ → Matrix n n ℝ := fun s ↦ (P.geodesic Q s : Matrix n n ℝ)
  let g : ℝ → Matrix n n ℝ := fun s ↦ cfc Real.log (γ s)
  have hγ_deriv (t : ℝ) : HasDerivAt γ
      ((P.sqrt : Matrix n n ℝ) * (NormedSpace.exp (t • H₀) * H₀) * (P.sqrt : Matrix n n ℝ)) t :=
    ((hasDerivAt_exp_smul_const H₀ t).const_mul (P.sqrt : Matrix n n ℝ)).mul_const _
  have hlog_diff : DifferentiableOn ℝ (cfc Real.log : Matrix n n ℝ → Matrix n n ℝ)
      {M | M.PosDef} :=
    (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℝ) (k := 1)).differentiableOn one_ne_zero
  have hg_diff (t : ℝ) : DifferentiableAt ℝ g t := by
    rw [← differentiableWithinAt_univ]
    exact DifferentiableWithinAt.comp t (hlog_diff (γ t) (P.geodesic Q t).prop)
      (hγ_deriv t).differentiableAt.differentiableWithinAt (fun s _ ↦ (P.geodesic Q s).prop)
  have hg_herm (t : ℝ) : (g t).IsHermitian := cfc_predicate Real.log (γ t)
  have hderiv_g_herm (t : ℝ) : (deriv g t).IsHermitian := by
    let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := transpose_add, map_smul' := transpose_smul }
    have htr_deriv : HasDerivAt (fun s ↦ (g s)ᵀ) ((deriv g t)ᵀ) t :=
      trCLM.hasFDerivAt.comp_hasDerivAt t (hg_diff t).hasDerivAt
    rw [show (fun s ↦ (g s)ᵀ) = g from funext fun s ↦ by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact (hg_herm s).eq] at htr_deriv
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact htr_deriv.unique (hg_diff t).hasDerivAt
  have hg_speed (t : ℝ) : frobNorm (deriv g t) ≤ dist P Q := by
    have hexp_deriv : HasDerivAt (fun s ↦ NormedSpace.exp (g s))
        (TauCeti.expFDeriv ℝ (g t) (deriv g t)) t :=
      (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (g t)).comp_hasDerivAt t (hg_diff t).hasDerivAt
    rw [show (fun s ↦ NormedSpace.exp (g s)) = γ from
      funext fun s ↦ (P.geodesic Q s).prop.exp_cfc_log] at hexp_deriv
    have hemi := frobNormSq_le_traceMetric_expFDeriv (hg_herm t) (hderiv_g_herm t)
    have hgeod_eq : (⟨NormedSpace.exp (g t), (hg_herm t).posDef_exp⟩ : PosDefMatrix n) =
        P.geodesic Q t := PosDefMatrix.ext (P.geodesic Q t).prop.exp_cfc_log
    rw [hexp_deriv.deriv.symm, hgeod_eq, geodesic_speed P Q t, ← frobNorm_sq] at hemi
    exact (sq_le_sq₀ (frobNorm_nonneg _) dist_nonneg).mp hemi
  let Δ : Matrix n n ℝ := g 1 - g 0; let φ : ℝ → ℝ := fun t ↦ ∑ i, ∑ j, Δ i j * (g t) i j
  have hφ_deriv (t : ℝ) : HasDerivAt φ (∑ i, ∑ j, Δ i j * (deriv g t) i j) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
      have hij : HasDerivAt (fun s ↦ (g s) i j) ((deriv g t) i j) t :=
        ((entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t
          (hg_diff t).hasDerivAt
      simpa only [mul_comm (Δ i j)] using hij.mul_const (Δ i j)
  have hφ_bound : φ 1 - φ 0 ≤ frobNorm Δ * dist P Q := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ
      (fun t ↦ ∑ i, ∑ j, Δ i j * (deriv g t) i j) zero_lt_one
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
    rw [sub_zero, div_one] at hc; rw [← hc]
    exact (frobInner_le_frobNorm_mul_frobNorm Δ (deriv g c)).trans
      (mul_le_mul_of_nonneg_left (hg_speed c) (frobNorm_nonneg Δ))
  have hφ_diff : φ 1 - φ 0 = frobNorm Δ ^ 2 := by
    rw [frobNorm_sq, frobNormSq_def]
    simp only [φ, ← Finset.sum_sub_distrib, ← mul_sub, Δ, Matrix.sub_apply, sq]
  rw [hφ_diff, sq] at hφ_bound
  have hΔ_le : frobNorm Δ ≤ dist P Q := by
    rcases (frobNorm_nonneg Δ).eq_or_lt with h0 | hpos
    · rw [← h0]; exact dist_nonneg
    · exact le_of_mul_le_mul_left hφ_bound hpos
  rwa [show cfc Real.log (P : Matrix n n ℝ) - cfc Real.log (Q : Matrix n n ℝ) = -Δ by
    simp [Δ, g, γ, geodesic_zero, geodesic_one], frobNorm_neg]

end ExponentialMetricIncreasing

/-! ### 3. Matrix geometric mean, semiparallelogram law, and CAT(0) structure -/

section CATZero

private lemma frobNormSq_parallelogram {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobNormSq (A + B) / 2 + frobNormSq (A - B) / 2 = frobNormSq A + frobNormSq B := by
  simp only [frobNormSq_def, ← add_div, ← Finset.sum_add_distrib, Matrix.add_apply,
    Matrix.sub_apply]
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The affine-invariant matrix geometric mean `P # Q := P.geodesic Q (1 / 2)`. -/
def geomMean (P Q : PosDefMatrix n) : PosDefMatrix n := P.geodesic Q (1 / 2)

/-- Definitional unfolding of `Matrix.PosDefMatrix.geomMean`. -/
theorem geomMean_def (P Q : PosDefMatrix n) : P.geomMean Q = P.geodesic Q (1 / 2) := (rfl)

/-- The geometric mean of `P` with itself is `P`. -/
@[simp]
theorem geomMean_self (P : PosDefMatrix n) : P.geomMean P = P := by
  rw [geomMean_def, geodesic_self]

/-- Distance from `P` to `P.geomMean Q` is `dist P Q / 2`. -/
theorem dist_geomMean_left (P Q : PosDefMatrix n) : dist P (P.geomMean Q) = dist P Q / 2 := by
  conv_lhs => lhs; rw [← geodesic_zero P Q]
  rw [geomMean_def, dist_geodesic P Q 0 (1 / 2)]; norm_num; ring

/-- Distance from `P.geomMean Q` to `Q` is `dist P Q / 2`. -/
theorem dist_geomMean_right (P Q : PosDefMatrix n) : dist (P.geomMean Q) Q = dist P Q / 2 := by
  conv_lhs => rhs; rw [← geodesic_one P Q]
  rw [geomMean_def, dist_geodesic P Q (1 / 2) 1]; norm_num; ring

/-- **Semiparallelogram law on `PosDefMatrix n`** (Bhatia, Theorem 6.1.6):
`dist Z (P.geomMean Q) ^ 2 ≤ dist Z P ^ 2 / 2 + dist Z Q ^ 2 / 2 - dist P Q ^ 2 / 4`. -/
theorem dist_geomMean_sq_le (P Q Z : PosDefMatrix n) :
    dist Z (P.geomMean Q) ^ 2 ≤ dist Z P ^ 2 / 2 + dist Z Q ^ 2 / 2 - dist P Q ^ 2 / 4 := by
  let A : Matrix n n ℝ := P.invSqrt; have hA : IsUnit A := P.invSqrt.prop.isUnit
  let Q₁ : PosDefMatrix n := congr A hA Q; let Z₁ : PosDefMatrix n := congr A hA Z
  let H : Matrix n n ℝ := cfc Real.log (Q₁ : Matrix n n ℝ)
  have hH : H.IsHermitian := cfc_predicate Real.log _
  let S : Matrix n n ℝ := (1 / 2 : ℝ) • H; have hS : S.IsHermitian := isHermitian_smul_real hH _
  let B : Matrix n n ℝ := NormedSpace.exp ((-(1 / 2 : ℝ)) • S)
  have hB : IsUnit B := (isHermitian_smul_real hS (-(1 / 2 : ℝ))).posDef_exp.isUnit
  let P₂ : PosDefMatrix n :=
    ⟨NormedSpace.exp ((-1 : ℝ) • S), (isHermitian_smul_real hS (-1)).posDef_exp⟩
  let Q₂ : PosDefMatrix n :=
    ⟨NormedSpace.exp ((1 : ℝ) • S), (isHermitian_smul_real hS 1).posDef_exp⟩
  let Z₂ : PosDefMatrix n := congr B hB Z₁
  have hc_one : congr B hB 1 = P₂ := by
    have h1 : (1 : PosDefMatrix n) =
        ⟨NormedSpace.exp ((0 : ℝ) • S), (isHermitian_smul_real hS 0).posDef_exp⟩ := by
      ext : 1; dsimp only; rw [coe_one, zero_smul, NormedSpace.exp_zero]
    rw [h1, congr_exp_smul hS]; ext : 1; dsimp only [P₂]
    rw [show 2 * -(1 / 2 : ℝ) + 0 = -1 by ring]
  have hc_Q₁ : congr B hB Q₁ = Q₂ := by
    have hQ₁ : Q₁ = ⟨NormedSpace.exp ((2 : ℝ) • S), (isHermitian_smul_real hS 2).posDef_exp⟩ := by
      ext : 1; change (Q₁ : Matrix n n ℝ) = NormedSpace.exp ((2 : ℝ) • S)
      rw [show (2 : ℝ) • S = H by simp [S], Q₁.prop.exp_cfc_log]
    rw [hQ₁, congr_exp_smul hS]; ext : 1; dsimp only [Q₂]
    rw [show 2 * -(1 / 2 : ℝ) + 2 = 1 by ring]
  have hc_gm : congr B hB (congr A hA (P.geomMean Q)) = 1 := by
    have hgmA : congr A hA (P.geomMean Q) = Q₂ := by
      ext : 1; change (congr A hA (P.geomMean Q) : Matrix n n ℝ) = NormedSpace.exp ((1 : ℝ) • S)
      rw [geomMean_def, congr_invSqrt_geodesic_coe, one_smul]
    rw [hgmA, congr_exp_smul hS]; ext : 1; dsimp only
    rw [coe_one, show 2 * -(1 / 2 : ℝ) + 1 = 0 by ring, zero_smul, NormedSpace.exp_zero]
  have hd_gm : dist Z (P.geomMean Q) = frobNorm (cfc Real.log (Z₂ : Matrix n n ℝ)) := by
    rw [← dist_congr A hA Z (P.geomMean Q), ← dist_congr B hB Z₁ (congr A hA (P.geomMean Q)),
      hc_gm, dist_one_right_eq_frobNorm]
  have hd_ZP : frobNormSq (cfc Real.log (Z₂ : Matrix n n ℝ) + S) ≤ dist Z P ^ 2 := by
    have hemi := frobNorm_cfc_log_sub_le_dist Z₂ P₂
    rw [show cfc Real.log (P₂ : Matrix n n ℝ) = -S by
      simpa [P₂] using (isHermitian_smul_real hS (-1)).cfc_log_exp, sub_neg_eq_add] at hemi
    rw [← dist_congr A hA Z P, congr_invSqrt_self P, ← dist_congr B hB Z₁ 1, hc_one,
      ← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) hemi 2
  have hd_ZQ : frobNormSq (cfc Real.log (Z₂ : Matrix n n ℝ) - S) ≤ dist Z Q ^ 2 := by
    have hemi := frobNorm_cfc_log_sub_le_dist Z₂ Q₂
    rw [show cfc Real.log (Q₂ : Matrix n n ℝ) = S by
      simpa [Q₂] using (isHermitian_smul_real hS 1).cfc_log_exp] at hemi
    rw [← dist_congr A hA Z Q, ← dist_congr B hB Z₁ Q₁, hc_Q₁, ← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) hemi 2
  have hd_PQ : dist P Q ^ 2 / 4 = frobNormSq S := by
    have h1 : dist P Q = frobNorm H := by
      rw [← dist_congr A hA P Q, congr_invSqrt_self P, dist_comm, dist_one_right_eq_frobNorm]
    rw [h1, show H = (2 : ℝ) • S by simp [S], frobNorm_smul_abs, abs_of_pos two_pos, mul_pow,
      frobNorm_sq]; ring
  rw [hd_gm, frobNorm_sq, hd_PQ]
  linarith [frobNormSq_parallelogram (cfc Real.log (Z₂ : Matrix n n ℝ)) S]

/-- **Hadamard / $\mathrm{CAT}(0)$ theorem for positive definite matrices**
(Bhatia, Theorem 6.1.6): `PosDefMatrix n` is a $\mathrm{CAT}(0)$ metric space. -/
instance instIsCATZeroSpace : TauCeti.IsCATZeroSpace (PosDefMatrix n) where
  toIsGeodesicSpace := instIsGeodesicSpace
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have hm0 : dist m (x.geomMean y) ^ 2 ≤ 0 := by
      have h := dist_geomMean_sq_le x y m; rw [dist_comm m x, hx, hy] at h; linarith
    rw [dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hm0 (sq_nonneg _)))]
    linarith [dist_geomMean_sq_le x y z]

/-- Commutativity of the matrix geometric mean: `P.geomMean Q = Q.geomMean P`. -/
theorem geomMean_comm (P Q : PosDefMatrix n) : P.geomMean Q = Q.geomMean P := by
  have h := dist_geomMean_sq_le P Q (Q.geomMean P)
  rw [dist_geomMean_right Q P, dist_comm (Q.geomMean P) Q, dist_geomMean_left Q P,
    dist_comm Q P] at h
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))).symm

/-- Every minimizing geodesic segment `γ` from `P` to `Q` agrees on `[0, 1]` with
`P.geodesic Q`. -/
theorem eq_geodesic_of_isGeodesicSegment {γ : ℝ → PosDefMatrix n} {P Q : PosDefMatrix n}
    (hγ : TauCeti.IsGeodesicSegment γ P Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = P.geodesic Q t :=
  hγ.eqOn (isGeodesicSegment_geodesic P Q) ht

end CATZero

/-! ### 4. Geodesic affinity of `log det` and geodesic convexity of trace functionals -/

section GeodesicConvexity

private lemma exp_convex_combo_le (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp ((1 - t) * a + t * b) ≤ (1 - t) * Real.exp a + t * Real.exp b := by
  let m : ℝ := (1 - t) * a + t * b
  have hsub (x : ℝ) : Real.exp m * (1 + (x - m)) ≤ Real.exp x := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - m)) (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h1; linarith
  have hcomb : (1 - t) * (Real.exp m * (1 + (a - m))) +
      t * (Real.exp m * (1 + (b - m))) = Real.exp m := by simp only [m]; ring
  nlinarith [hsub a, hsub b, sub_nonneg.2 ht.2, ht.1]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `P ↦ Real.log P.det` is affine along every geodesic `P.geodesic Q` for all `t : ℝ`. -/
theorem log_det_geodesic (P Q : PosDefMatrix n) (t : ℝ) :
    Real.log (P.geodesic Q t : Matrix n n ℝ).det =
      (1 - t) * Real.log (P : Matrix n n ℝ).det + t * Real.log (Q : Matrix n n ℝ).det := by
  let H : Matrix n n ℝ := cfc Real.log
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ))
  have hlin (s : ℝ) : Real.log (P.geodesic Q s : Matrix n n ℝ).det =
      Real.log (P : Matrix n n ℝ).det + s * H.trace := by
    have hdet : (P.geodesic Q s : Matrix n n ℝ).det =
        (P : Matrix n n ℝ).det * Real.exp (s * H.trace) := by
      rw [coe_geodesic, ← coe_sqrt P, ← coe_invSqrt P, det_mul, det_mul, mul_right_comm,
        ← det_mul, sqrt_mul_sqrt P, Matrix.det_exp, trace_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
    rw [hdet, Real.log_mul P.prop.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h1 := hlin 1; rw [geodesic_one, one_mul] at h1
  rw [hlin t, show H.trace = Real.log (Q : Matrix n n ℝ).det - Real.log (P : Matrix n n ℝ).det by
    linarith]; ring

private lemma trace_mul_conj_exp_smul_le {C A H : Matrix n n ℝ} (hC : C.PosSemidef)
    (hA : Aᵀ = A) (hH : H.IsHermitian) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (C * (A * NormedSpace.exp (t • H) * A)).trace ≤
      (1 - t) * (C * (A * NormedSpace.exp ((0 : ℝ) • H) * A)).trace +
        t * (C * (A * NormedSpace.exp ((1 : ℝ) • H) * A)).trace := by
  let u : unitary (Matrix n n ℝ) := hH.eigenvectorUnitary; let d : n → ℝ := hH.eigenvalues
  let B : Matrix n n ℝ := CFC.sqrt C * A * (u : Matrix n n ℝ)
  have hsqrt_symm : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    open scoped Matrix.Norms.L2Operator in
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg C).isSelfAdjoint).eq
  have hexp_spectral (s : ℝ) : NormedSpace.exp (s • H) =
      (u : Matrix n n ℝ) * diagonal (fun i ↦ Real.exp (s * d i)) * (u : Matrix n n ℝ)ᵀ := by
    have he := conjStarAlgAut_star_eigenvectorUnitary_exp hH s
    rw [Unitary.conjStarAlgAut_star_apply] at he
    have hu_mul : (u : Matrix n n ℝ) * (star u : Matrix n n ℝ) = 1 := Unitary.coe_mul_star_self u
    calc NormedSpace.exp (s • H)
        = ((u : Matrix n n ℝ) * (star u : Matrix n n ℝ)) * NormedSpace.exp (s • H) *
            ((u : Matrix n n ℝ) * (star u : Matrix n n ℝ)) := by
              rw [hu_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (u : Matrix n n ℝ) * ((star u : Matrix n n ℝ) * NormedSpace.exp (s • H) *
            (u : Matrix n n ℝ)) * (star u : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = (u : Matrix n n ℝ) * diagonal (fun i ↦ Real.exp (s * d i)) * (u : Matrix n n ℝ)ᵀ := by
            rw [he, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hval (s : ℝ) : (C * (A * NormedSpace.exp (s • H) * A)).trace =
      ∑ i, (Bᵀ * B) i i * Real.exp (s * d i) := by
    rw [Matrix.trace_mul_comm C, ← hC.trace_sqrt_mul_mul_sqrt, hexp_spectral s]
    have hprod : CFC.sqrt C * (A * ((u : Matrix n n ℝ) * diagonal (fun i ↦ Real.exp (s * d i)) *
        (u : Matrix n n ℝ)ᵀ) * A) * CFC.sqrt C =
        B * diagonal (fun i ↦ Real.exp (s * d i)) * Bᵀ := by
      simp only [B, transpose_mul, hA, hsqrt_symm, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (B * _), ← Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.diag_apply, mul_diagonal]
  rw [hval t, hval 0, hval 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hBii : 0 ≤ (Bᵀ * B) i i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by rw [transpose_apply, ← sq]; positivity
  have hconv : Real.exp (t * d i) ≤ (1 - t) * Real.exp (0 * d i) + t * Real.exp (1 * d i) := by
    simpa only [zero_mul, mul_zero, zero_add, one_mul] using
      exp_convex_combo_le (0 * d i) (1 * d i) ht
  linarith [mul_le_mul_of_nonneg_left hconv hBii]

/-- For positive semidefinite `C`, `P ↦ tr (C * P)` is convex along `P.geodesic Q` on `[0, 1]`
(Bhatia, Theorem 6.1.7). -/
theorem trace_mul_geodesic_le {C : Matrix n n ℝ} (hC : C.PosSemidef) (P Q : PosDefMatrix n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (C * (P.geodesic Q t : Matrix n n ℝ)).trace ≤
      (1 - t) * (C * (P : Matrix n n ℝ)).trace + t * (C * (Q : Matrix n n ℝ)).trace := by
  let H : Matrix n n ℝ := cfc Real.log
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ))
  have h := trace_mul_conj_exp_smul_le hC (transpose_posDef P.sqrt.prop)
    (cfc_predicate Real.log _ : H.IsHermitian) ht
  have hg (s : ℝ) : (P.sqrt : Matrix n n ℝ) * NormedSpace.exp (s • H) * (P.sqrt : Matrix n n ℝ) =
      (P.geodesic Q s : Matrix n n ℝ) := by rw [coe_geodesic, coe_sqrt]; rfl
  rwa [hg t, hg 0, hg 1, geodesic_zero, geodesic_one] at h

/-- For positive semidefinite `C`, `P ↦ tr (C * P⁻¹)` is convex along `P.geodesic Q` on
`[0, 1]`. -/
theorem trace_mul_inv_geodesic_le {C : Matrix n n ℝ} (hC : C.PosSemidef) (P Q : PosDefMatrix n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (C * (P.geodesic Q t : Matrix n n ℝ)⁻¹).trace ≤
      (1 - t) * (C * (P : Matrix n n ℝ)⁻¹).trace + t * (C * (Q : Matrix n n ℝ)⁻¹).trace := by
  let H : Matrix n n ℝ := cfc Real.log
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ))
  have h := trace_mul_conj_exp_smul_le hC (transpose_posDef P.invSqrt.prop)
    ((cfc_predicate Real.log _ : H.IsHermitian).neg) ht
  have hinv (s : ℝ) : (P.invSqrt : Matrix n n ℝ) * NormedSpace.exp (s • (-H)) *
      (P.invSqrt : Matrix n n ℝ) = (P.geodesic Q s : Matrix n n ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv <| by
      rw [coe_geodesic]
      change ((P.sqrt : Matrix n n ℝ) * NormedSpace.exp (s • H) * (P.sqrt : Matrix n n ℝ)) *
        ((P.invSqrt : Matrix n n ℝ) * NormedSpace.exp (s • (-H)) *
          (P.invSqrt : Matrix n n ℝ)) = 1
      have hs := sqrt_mul_invSqrt P; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P.sqrt : Matrix n n ℝ) (P.invSqrt : Matrix n n ℝ), hs,
        Matrix.one_mul, smul_neg, ← neg_smul,
        ← Matrix.mul_assoc (NormedSpace.exp (s • H)) (NormedSpace.exp ((-s) • H)),
        exp_smul_mul_exp_smul H s (-s), add_neg_cancel, zero_smul, NormedSpace.exp_zero,
        Matrix.one_mul, hs]).symm
  rwa [hinv t, hinv 0, hinv 1, geodesic_zero, geodesic_one] at h

/-- For positive semidefinite `C`, `P ↦ ((C * P).trace : EReal)` is `0`-convex along geodesics. -/
theorem convexAlongGeodesics_trace_mul {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    TauCeti.ConvexAlongGeodesics 0
      (fun P : PosDefMatrix n ↦ (((C * (P : Matrix n n ℝ)).trace : ℝ) : EReal)) := by
  rw [TauCeti.convexAlongGeodesics_def]; intro P Q _ _ γ hγ; rw [hγ.convexAlong_iff]; intro t ht
  rw [eq_geodesic_of_isGeodesicSegment hγ ht]
  have h' : (C * (P.geodesic Q t : Matrix n n ℝ)).trace ≤
      (1 - t) * (C * (P : Matrix n n ℝ)).trace + t * (C * (Q : Matrix n n ℝ)).trace -
        0 / 2 * t * (1 - t) * dist P Q ^ 2 := by linarith [trace_mul_geodesic_le hC P Q ht]
  exact_mod_cast h'

/-- For positive semidefinite `C`, `P ↦ ((C * P⁻¹).trace : EReal)` is `0`-convex along
geodesics. -/
theorem convexAlongGeodesics_trace_mul_inv {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    TauCeti.ConvexAlongGeodesics 0
      (fun P : PosDefMatrix n ↦ (((C * (P : Matrix n n ℝ)⁻¹).trace : ℝ) : EReal)) := by
  rw [TauCeti.convexAlongGeodesics_def]; intro P Q _ _ γ hγ; rw [hγ.convexAlong_iff]; intro t ht
  rw [eq_geodesic_of_isGeodesicSegment hγ ht]
  have h' : (C * (P.geodesic Q t : Matrix n n ℝ)⁻¹).trace ≤
      (1 - t) * (C * (P : Matrix n n ℝ)⁻¹).trace + t * (C * (Q : Matrix n n ℝ)⁻¹).trace -
        0 / 2 * t * (1 - t) * dist P Q ^ 2 := by linarith [trace_mul_inv_geodesic_le hC P Q ht]
  exact_mod_cast h'

end GeodesicConvexity

/-! ### 5. Concrete non-identity two-dimensional witnesses -/

section Witnesses

private lemma dist_diag_exp_finTwo (a₁ a₂ b₁ b₂ : ℝ) :
    dist (⟨diagonal ![Real.exp a₁, Real.exp a₂], PosDef.diagonal fun i ↦ by
        fin_cases i <;> exact Real.exp_pos _⟩ : PosDefMatrix (Fin 2))
      ⟨diagonal ![Real.exp b₁, Real.exp b₂], PosDef.diagonal fun i ↦ by
        fin_cases i <;> exact Real.exp_pos _⟩ = √((b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2) := by
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![a₁, a₂]
  let H₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![b₁, b₂]
  have hH₁ : H₁.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  have hH₂ : H₂.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![Real.exp (-(a₁ / 2)), Real.exp (-(a₂ / 2))]
  have hA : IsUnit A := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
    exact mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  have hc₁ : congr A hA ⟨diagonal ![Real.exp a₁, Real.exp a₂], PosDef.diagonal fun i ↦ by
      fin_cases i <;> exact Real.exp_pos _⟩ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, mul_diagonal, ← Real.exp_add] <;> ring
  have hc₂ : (congr A hA ⟨diagonal ![Real.exp b₁, Real.exp b₂], PosDef.diagonal fun i ↦ by
      fin_cases i <;> exact Real.exp_pos _⟩ : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (H₂ - H₁) := by
    have hsub : H₂ - H₁ = diagonal ![b₁ - a₁, b₂ - a₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₁, H₂]
    rw [coe_congr, coe_mk, hsub, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, mul_diagonal, ← Real.exp_eq_exp_ℝ, ← Real.exp_add] <;> ring
  rw [← dist_congr A hA, hc₁, dist_comm, dist_one_right_eq_frobNorm, hc₂,
    (hH₂.sub hH₁).cfc_log_exp, frobNorm_def, frobNormSq_def]; simp [H₁, H₂, Fin.sum_univ_two]

/-- Concrete non-identity `2 × 2` geometric mean witness: for `P = diag(exp 1, exp 2)` and
`Q = diag(exp 7, exp 10)`, `P.geomMean Q = diag(exp 4, exp 6)` with distances `10`, `5`, `5`. -/
theorem witness_geomMean_finTwo :
    let P : PosDefMatrix (Fin 2) := ⟨diagonal ![Real.exp 1, Real.exp 2],
      PosDef.diagonal fun i ↦ by fin_cases i <;> exact Real.exp_pos _⟩
    let Q : PosDefMatrix (Fin 2) := ⟨diagonal ![Real.exp 7, Real.exp 10],
      PosDef.diagonal fun i ↦ by fin_cases i <;> exact Real.exp_pos _⟩
    let M : PosDefMatrix (Fin 2) := ⟨diagonal ![Real.exp 4, Real.exp 6],
      PosDef.diagonal fun i ↦ by fin_cases i <;> exact Real.exp_pos _⟩
    P.geomMean Q = M ∧ dist P Q = 10 ∧ dist P M = 5 ∧ dist M Q = 5 := by
  intro P Q M
  have hdPQ : dist P Q = 10 := by
    rw [dist_diag_exp_finTwo, show (7 - 1 : ℝ) ^ 2 + (10 - 2) ^ 2 = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdPM : dist P M = 5 := by
    rw [dist_diag_exp_finTwo, show (4 - 1 : ℝ) ^ 2 + (6 - 2) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdMQ : dist M Q = 5 := by
    rw [dist_diag_exp_finTwo, show (7 - 4 : ℝ) ^ 2 + (10 - 6) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hgm : P.geomMean Q = M := by
    have h := dist_geomMean_sq_le P Q M; rw [dist_comm M P, hdPM, hdMQ, hdPQ] at h
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))).symm
  exact ⟨hgm, hdPQ, hdPM, hdMQ⟩

open scoped Matrix.Norms.L2Operator in
/-- Strict differential EMI witness on non-commuting `2 × 2` symmetric matrices `H = diag(0, 2)`
and `Y = [[0, 1], [1, 0]]`. -/
theorem witness_frobNormSq_lt_traceMetric_expFDeriv_finTwo :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    have hH : H.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
    H.IsHermitian ∧ Y.IsHermitian ∧ H * Y ≠ Y * H ∧
      frobNormSq Y < traceMetric ⟨NormedSpace.exp H, hH.posDef_exp⟩
        (TauCeti.expFDeriv ℝ H Y) (TauCeti.expFDeriv ℝ H Y) := by
  intro H Y hH
  have hY : Y.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hnc : H * Y ≠ Y * H := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; norm_num [H, Y, diagonal_mul, mul_diagonal] at h01
  have hfrob : frobNormSq Y = 2 := by simp [frobNormSq_def, Fin.sum_univ_two, Y]; norm_num
  have hexp_inv : (NormedSpace.exp H)⁻¹ = diagonal ![1, Real.exp (-2)] := by
    rw [exp_inv_eq_exp_neg, show -H = diagonal (fun i : Fin 2 ↦ (![0, -2] i : ℝ)) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H], Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hdf : TauCeti.expFDeriv ℝ H Y =
      Matrix.of ![![0, (Real.exp 2 - 1) / 2], ![(Real.exp 2 - 1) / 2, 0]] := by
    have hd : TauCeti.expFDeriv ℝ H Y =
        Matrix.of (fun i j ↦ dslope Real.exp (![0, 2] i) (![0, 2] j) * Y i j) := by
      simpa [H] using Matrix.expFDeriv_diagonal (𝕜 := ℝ) ![0, 2] Y
    rw [hd]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, dslope_of_ne, slope_def_field]; ring
  have htr : traceMetric ⟨NormedSpace.exp H, hH.posDef_exp⟩
      (TauCeti.expFDeriv ℝ H Y) (TauCeti.expFDeriv ℝ H Y) =
      2 * (Real.exp (-2) * ((Real.exp 2 - 1) / 2) ^ 2) := by
    rw [traceMetric_def, coe_mk, hexp_inv, hdf]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring
  have hgt1 : 1 < Real.exp (-2) * ((Real.exp 2 - 1) / 2) ^ 2 := by
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; exact hsum
    have hexp_prod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he_neg2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have hid : Real.exp (-2) * ((Real.exp 2 - 1) / 2) ^ 2 =
        ((Real.exp 1 - Real.exp (-1)) / 2) ^ 2 := by
      calc Real.exp (-2) * ((Real.exp 2 - 1) / 2) ^ 2
          = ((Real.exp 1 * (Real.exp 1 * Real.exp (-1)) - Real.exp (-1)) / 2) ^ 2 := by
              rw [he2, he_neg2]; ring
        _ = ((Real.exp 1 - Real.exp (-1)) / 2) ^ 2 := by rw [hexp_prod, mul_one]
    rw [hid]; nlinarith [Real.exp_pos (-1)]
  exact ⟨hH, hY, hnc, by rw [hfrob, htr]; linarith⟩

end Witnesses

end PosDefMatrix

end Matrix
