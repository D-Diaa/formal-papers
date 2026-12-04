/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.MatrixSmoothness

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Cocoercivity and Inverse-Weighted Baillon–Haddad Inequalities

Cocoercivity of gradients for convex `L`-matrix-smooth functions on finite-dimensional Euclidean
spaces, extending the scalar Baillon–Haddad Bregman inequality to positive-definite matrix
curvatures `L : Matrix ι ι ℝ`.

## Main declarations

* `Optimization.norm_grad_sub_sq_le_two_mul_bregman`: scalar Hilbert-space Baillon–Haddad
  Bregman inequality `‖g x - g y‖ ^ 2 ≤ 2 * L * (f x - f y - ⟪g y, x - y⟫)` for convex
  `L`-smooth functions (`0 ≤ L`).
* `Optimization.IsMatrixSmooth.half_weightedNorm_inv_grad_sub_sq_le_bregman`: matrix-weighted
  Baillon–Haddad Bregman inequality `(1 / 2) * ‖g x - g y‖_{L⁻¹} ^ 2 ≤ f x - f y - ⟪g y, x - y⟫`
  for convex `L`-matrix-smooth functions with positive-definite `L`.
* `Optimization.IsMatrixSmooth.weightedNorm_inv_grad_sub_sq_le_inner_grad_sub`: symmetric matrix
  cocoercivity `‖g x - g y‖_{L⁻¹} ^ 2 ≤ ⟪g x - g y, x - y⟫` for convex `L`-matrix-smooth
  functions with positive-definite `L`.
* `Optimization.IsMatrixSmooth.toEuclideanLin_half_weightedNorm_sq`: quadratic witness showing that
  `x ↦ (1 / 2) * ‖x‖_L ^ 2` with gradient `L x` is `L`-matrix-smooth for every positive
  semidefinite matrix `L`.
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder RealInnerProductSpace

namespace Optimization

section HilbertBaillonHaddad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hilbert-space Baillon–Haddad Bregman inequality**: for a convex function `f : E → ℝ` that
is `L`-smooth with gradient `g` (`0 ≤ L`),
`‖g x - g y‖ ^ 2 ≤ 2 * L * (f x - f y - ⟪g y, x - y⟫)` for all `x, y : E`. -/
theorem norm_grad_sub_sq_le_two_mul_bregman {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ univ f) (h : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ 2 * L * (f x - f y - ⟪g y, x - y⟫) := by
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := h.lipschitz x y
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    simp [hlip, ← hL0]
  · set z : E := x - L⁻¹ • (g x - g y)
    have hc : f y + ⟪g y, z - y⟫ ≤ f z :=
      hf.add_inner_le_of_hasFDerivAt (h.hasFDerivAt y) z
    have hq : f z ≤ f x + ⟪g x, z - x⟫ + L / 2 * ‖z - x‖ ^ 2 :=
      h.apply_le_add_inner_add_div_norm_sq x z
    have hzx : z - x = -(L⁻¹ • (g x - g y)) := by simp [z]
    have hzy : z - y = (x - y) - L⁻¹ • (g x - g y) := by simp [z, sub_right_comm]
    have hin1 : ⟪g y, z - y⟫ = ⟪g y, x - y⟫ - L⁻¹ * ⟪g y, g x - g y⟫ := by
      rw [hzy, inner_sub_right, inner_smul_right]
    have hin2 : ⟪g x, z - x⟫ = -L⁻¹ * ⟪g x, g x - g y⟫ := by
      rw [hzx, inner_neg_right, inner_smul_right]
      ring
    have hnorm : ‖z - x‖ ^ 2 = (L⁻¹) ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [hzx, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLpos.le), mul_pow]
    have hdiff : ⟪g x, g x - g y⟫ - ⟪g y, g x - g y⟫ = ‖g x - g y‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hin1] at hc
    rw [hin2, hnorm] at hq
    have hcomb :
        L⁻¹ * (⟪g x, g x - g y⟫ - ⟪g y, g x - g y⟫) -
          L / 2 * ((L⁻¹) ^ 2 * ‖g x - g y‖ ^ 2) ≤ f x - f y - ⟪g y, x - y⟫ := by
      linarith
    rw [hdiff] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * L)
    have hident :
        2 * L * (L⁻¹ * ‖g x - g y‖ ^ 2 - L / 2 * ((L⁻¹) ^ 2 * ‖g x - g y‖ ^ 2)) =
          ‖g x - g y‖ ^ 2 := by
      field_simp [hLpos.ne']
      ring
    linarith

end HilbertBaillonHaddad

section MatrixCocoercivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  have hadj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  calc ⟪u, A.toEuclideanLin v⟫
      = ⟪u, A.toEuclideanLin.adjoint v⟫ := by rw [hadj]
    _ = ⟪A.toEuclideanLin u, v⟫ := LinearMap.adjoint_inner_right _ _ _

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma hasLipschitzGrad_one_precomp_sqrt_inv
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : ConvexOn ℝ univ f) (hL : L.PosDef) (h : IsMatrixSmooth L f g) :
    let Sinv : Matrix ι ι ℝ := (CFC.sqrt L)⁻¹
    TauCeti.HasLipschitzGrad 1 (fun z ↦ f (Sinv.toEuclideanLin z))
      (fun z ↦ Sinv.toEuclideanLin (g (Sinv.toEuclideanLin z))) := by
  intro Sinv
  set S : Matrix ι ι ℝ := CFC.sqrt L
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L)
  have hS_symm : Sᵀ = S := by simpa using hS_psd.isHermitian.eq
  have hS_mul_self : S * S = L := CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg
  have hS_unit : IsUnit S := hL.isStrictlyPositive.isUnit_cfcSqrt L
  have hS_mul_inv : S * Sinv = 1 := by
    dsimp only [Sinv]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.mul_inverse_cancel S hS_unit
  have hSinv_symm : Sinvᵀ = Sinv := by
    dsimp only [Sinv]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm]
  let f1 : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (Sinv.toEuclideanLin z)
  let g1 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ Sinv.toEuclideanLin (g (Sinv.toEuclideanLin z))
  have hf1_conv : ConvexOn ℝ univ f1 := hf.comp_linearMap Sinv.toEuclideanLin
  have hf1_deriv : ∀ z : EuclideanSpace ℝ ι, HasFDerivAt f1 (innerSL ℝ (g1 z)) z := by
    intro z
    have hcomp := (h.hasFDerivAt (Sinv.toEuclideanLin z)).comp z
      Sinv.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap', g1]
    exact inner_toEuclideanLin_symm hSinv_symm (g (Sinv.toEuclideanLin z)) w
  have hf1_quad : ∀ u v : EuclideanSpace ℝ ι,
      f1 u - f1 v - ⟪g1 v, u - v⟫ ≤ (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
    intro u v
    have hsm := h.apply_sub_sub_inner_le (Sinv.toEuclideanLin u) (Sinv.toEuclideanLin v)
    have hsub : Sinv.toEuclideanLin u - Sinv.toEuclideanLin v = Sinv.toEuclideanLin (u - v) :=
      (map_sub Sinv.toEuclideanLin u v).symm
    have hinner : ⟪g1 v, u - v⟫ =
        ⟪g (Sinv.toEuclideanLin v), Sinv.toEuclideanLin u - Sinv.toEuclideanLin v⟫ := by
      rw [hsub]
      exact (inner_toEuclideanLin_symm hSinv_symm (g (Sinv.toEuclideanLin v)) (u - v)).symm
    have hquad_eq :
        dotProduct (Sinv.toEuclideanLin u - Sinv.toEuclideanLin v).ofLp
          (L *ᵥ (Sinv.toEuclideanLin u - Sinv.toEuclideanLin v).ofLp) =
        ‖u - v‖ ^ 2 := by
      set d : EuclideanSpace ℝ ι := u - v
      rw [hsub, ← Matrix.toEuclideanCLM_apply, ← Matrix.inner_toEuclideanCLM]
      simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      calc ⟪Sinv.toEuclideanLin d, L.toEuclideanLin (Sinv.toEuclideanLin d)⟫
          = ⟪Sinv.toEuclideanLin d, (S * S).toEuclideanLin (Sinv.toEuclideanLin d)⟫ := by
              rw [hS_mul_self]
        _ = ⟪Sinv.toEuclideanLin d,
            S.toEuclideanLin (S.toEuclideanLin (Sinv.toEuclideanLin d))⟫ := by
            rw [toEuclideanLin_mul_apply]
        _ = ⟪S.toEuclideanLin (Sinv.toEuclideanLin d),
              S.toEuclideanLin (Sinv.toEuclideanLin d)⟫ :=
              inner_toEuclideanLin_symm hS_symm _ _
        _ = ⟪(S * Sinv).toEuclideanLin d, (S * Sinv).toEuclideanLin d⟫ := by
              rw [toEuclideanLin_mul_apply]
        _ = ⟪d, d⟫ := by rw [hS_mul_inv, toEuclideanLin_one_apply]
        _ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
    rw [← hinner, hquad_eq] at hsm
    exact hsm
  refine ⟨zero_le_one, hf1_deriv, fun u v ↦ ?_⟩
  have hbh : ∀ a b : EuclideanSpace ℝ ι,
      (1 / 2 : ℝ) * ‖g1 b - g1 a‖ ^ 2 ≤ f1 b - f1 a - ⟪g1 a, b - a⟫ := by
    intro a b
    set z : EuclideanSpace ℝ ι := b - (g1 b - g1 a)
    have hc : f1 a + ⟪g1 a, z - a⟫ ≤ f1 z :=
      hf1_conv.add_inner_le_of_hasFDerivAt (hf1_deriv a) z
    have hq : f1 z ≤ f1 b + ⟪g1 b, z - b⟫ + (1 / 2 : ℝ) * ‖z - b‖ ^ 2 := by
      linarith [hf1_quad z b]
    have hzb : z - b = -(g1 b - g1 a) := by simp [z]
    have hza : z - a = (b - a) - (g1 b - g1 a) := by simp [z, sub_right_comm]
    have hin1 : ⟪g1 a, z - a⟫ = ⟪g1 a, b - a⟫ - ⟪g1 a, g1 b - g1 a⟫ := by
      rw [hza, inner_sub_right]
    have hin2 : ⟪g1 b, z - b⟫ = -⟪g1 b, g1 b - g1 a⟫ := by
      rw [hzb, inner_neg_right]
    have hnorm : ‖z - b‖ ^ 2 = ‖g1 b - g1 a‖ ^ 2 := by rw [hzb, norm_neg]
    have hdiff : ⟪g1 b, g1 b - g1 a⟫ - ⟪g1 a, g1 b - g1 a⟫ = ‖g1 b - g1 a‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hin1] at hc
    rw [hin2, hnorm] at hq
    linarith
  have h1 := hbh u v
  have h2 := hbh v u
  rw [norm_sub_rev (g1 v) (g1 u)] at h1
  have hinner_eq : -⟪g1 v, u - v⟫ - ⟪g1 u, v - u⟫ = ⟪g1 u - g1 v, u - v⟫ := by
    have hvu : ⟪g1 u, v - u⟫ = -⟪g1 u, u - v⟫ := by rw [← inner_neg_right, neg_sub]
    rw [hvu, inner_sub_left]
    ring
  have hsum : ‖g1 u - g1 v‖ ^ 2 ≤ ⟪g1 u - g1 v, u - v⟫ := by linarith
  have hcs := hsum.trans (real_inner_le_norm (g1 u - g1 v) (u - v))
  rw [one_mul]
  by_cases hguv : ‖g1 u - g1 v‖ = 0
  · rw [hguv]
    exact norm_nonneg _
  · have hguv_pos : 0 < ‖g1 u - g1 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hguv)
    rw [sq] at hcs
    exact le_of_mul_le_mul_left hcs hguv_pos

/-- **Matrix-weighted Baillon–Haddad Bregman inequality**: for a convex function `f` that is
`L`-matrix-smooth with respect to a positive-definite matrix `L : Matrix ι ι ℝ`,
`(1 / 2) * Matrix.weightedNorm L⁻¹ (g x - g y) ^ 2 ≤ f x - f y - ⟪g y, x - y⟫`. -/
theorem IsMatrixSmooth.half_weightedNorm_inv_grad_sub_sq_le_bregman
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : ConvexOn ℝ univ f) (hL : L.PosDef) (h : IsMatrixSmooth L f g)
    (x y : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * Matrix.weightedNorm L⁻¹ (g x - g y) ^ 2 ≤ f x - f y - ⟪g y, x - y⟫ := by
  set S : Matrix ι ι ℝ := CFC.sqrt L
  set Sinv : Matrix ι ι ℝ := S⁻¹
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L)
  have hS_symm : Sᵀ = S := by simpa using hS_psd.isHermitian.eq
  have hS_mul_self : S * S = L := CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg
  have hS_unit : IsUnit S := hL.isStrictlyPositive.isUnit_cfcSqrt L
  have hSinv_mul : Sinv * S = 1 := by
    dsimp only [Sinv]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.inverse_mul_cancel S hS_unit
  have hSinv_symm : Sinvᵀ = Sinv := by
    dsimp only [Sinv]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm]
  have hSinv_sq : Sinv * Sinv = L⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc Sinv * Sinv * L
        = Sinv * Sinv * (S * S) := by rw [hS_mul_self]
      _ = Sinv * (Sinv * S) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_mul, Matrix.mul_one, hSinv_mul]
  have h1 := hasLipschitzGrad_one_precomp_sqrt_inv hf hL h
  have hf1_conv : ConvexOn ℝ univ (fun z ↦ f (Sinv.toEuclideanLin z)) :=
    hf.comp_linearMap Sinv.toEuclideanLin
  have hbh := norm_grad_sub_sq_le_two_mul_bregman hf1_conv h1
    (S.toEuclideanLin x) (S.toEuclideanLin y)
  have hSx : Sinv.toEuclideanLin (S.toEuclideanLin x) = x := by
    rw [← toEuclideanLin_mul_apply, hSinv_mul, toEuclideanLin_one_apply]
  have hSy : Sinv.toEuclideanLin (S.toEuclideanLin y) = y := by
    rw [← toEuclideanLin_mul_apply, hSinv_mul, toEuclideanLin_one_apply]
  rw [hSx, hSy] at hbh
  have hnorm_eq :
      ‖Sinv.toEuclideanLin (g x) - Sinv.toEuclideanLin (g y)‖ ^ 2 =
        Matrix.weightedNorm L⁻¹ (g x - g y) ^ 2 := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_symm hSinv_symm (g x - g y) (Sinv.toEuclideanLin (g x - g y)),
      ← toEuclideanLin_mul_apply, hSinv_sq,
      Matrix.weightedNorm_sq_of_posSemidef hL.inv.posSemidef]
  have hinner_eq :
      ⟪Sinv.toEuclideanLin (g y), S.toEuclideanLin x - S.toEuclideanLin y⟫ =
        ⟪g y, x - y⟫ := by
    rw [← map_sub,
      ← inner_toEuclideanLin_symm hSinv_symm (g y) (S.toEuclideanLin (x - y)),
      ← toEuclideanLin_mul_apply, hSinv_mul, toEuclideanLin_one_apply]
  rw [hnorm_eq, hinner_eq] at hbh
  linarith

/-- **Matrix cocoercivity**: for a convex function `f` that is `L`-matrix-smooth with respect
to a positive-definite matrix `L : Matrix ι ι ℝ`,
`Matrix.weightedNorm L⁻¹ (g x - g y) ^ 2 ≤ ⟪g x - g y, x - y⟫`. -/
theorem IsMatrixSmooth.weightedNorm_inv_grad_sub_sq_le_inner_grad_sub
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : ConvexOn ℝ univ f) (hL : L.PosDef) (h : IsMatrixSmooth L f g)
    (x y : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm L⁻¹ (g x - g y) ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
  have h1 := h.half_weightedNorm_inv_grad_sub_sq_le_bregman hf hL x y
  have h2 := h.half_weightedNorm_inv_grad_sub_sq_le_bregman hf hL y x
  rw [← neg_sub (g x) (g y), Matrix.weightedNorm_neg] at h2
  have hinner : -⟪g y, x - y⟫ - ⟪g x, y - x⟫ = ⟪g x - g y, x - y⟫ := by
    have hyx : ⟪g x, y - x⟫ = -⟪g x, x - y⟫ := by rw [← inner_neg_right, neg_sub]
    rw [hyx, inner_sub_left]
    ring
  linarith

/-- **Quadratic witness for matrix smoothness**: for any positive semidefinite matrix
`L : Matrix ι ι ℝ`, the quadratic form `x ↦ (1 / 2) * Matrix.weightedNorm L x ^ 2` with
gradient `L.toEuclideanLin` is `L`-matrix-smooth. -/
theorem IsMatrixSmooth.toEuclideanLin_half_weightedNorm_sq
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    IsMatrixSmooth L (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * Matrix.weightedNorm L x ^ 2)
      L.toEuclideanLin := by
  have hL_symm : Lᵀ = L := by simpa using hL.isHermitian.eq
  have hquad : ∀ z : EuclideanSpace ℝ ι,
      (1 / 2 : ℝ) * Matrix.weightedNorm L z ^ 2 = (1 / 2 : ℝ) * ⟪z, L.toEuclideanLin z⟫ := by
    intro z
    rw [Matrix.weightedNorm_sq_of_posSemidef hL]
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hid : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := hasFDerivAt_id x
    have hinner := (hid.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) L).hasFDerivAt).const_mul
      (1 / 2 : ℝ)
    refine (hinner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp only [hquad z, Matrix.toEuclideanCLM_apply])).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    have hsym := inner_toEuclideanLin_symm hL_symm x v
    have hcomm : ⟪v, L.toEuclideanLin x⟫ = ⟪L.toEuclideanLin x, v⟫ := real_inner_comm _ _
    linarith
  · dsimp only
    rw [hquad x, hquad y, ← Matrix.toEuclideanCLM_apply, ← Matrix.inner_toEuclideanCLM]
    simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    have hxy : ⟪x - y, L.toEuclideanLin (x - y)⟫ =
        ⟪x, L.toEuclideanLin x⟫ - ⟪x, L.toEuclideanLin y⟫ -
          ⟪y, L.toEuclideanLin x⟫ + ⟪y, L.toEuclideanLin y⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have hsym : ⟪x, L.toEuclideanLin y⟫ = ⟪L.toEuclideanLin y, x⟫ :=
      real_inner_comm (L.toEuclideanLin y) x
    have hsym2 : ⟪y, L.toEuclideanLin x⟫ = ⟪L.toEuclideanLin y, x⟫ :=
      inner_toEuclideanLin_symm hL_symm y x
    have hy_sub : ⟪L.toEuclideanLin y, x - y⟫ =
        ⟪L.toEuclideanLin y, x⟫ - ⟪L.toEuclideanLin y, y⟫ := inner_sub_right _ _ _
    have hyy : ⟪L.toEuclideanLin y, y⟫ = ⟪y, L.toEuclideanLin y⟫ := real_inner_comm _ _
    linarith

end MatrixCocoercivity

end Optimization

end
