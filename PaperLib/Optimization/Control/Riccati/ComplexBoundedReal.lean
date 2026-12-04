/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Riccati.DiscreteBoundedReal

import Mathlib.Analysis.Matrix.Order

/-!
# Complex Bounded Real KYP Lemma, Kronecker Lifting, and Boundary Sharpness

This module extends the strict discrete-time bounded real Kalman–Yakubovich–Popov (KYP) lemma to
complex state-space realizations via $2n \times 2n$ realification and $J$-invariant averaging,
derives dimension-independent Kronecker state replications over arbitrary (possibly empty) finite
index types `d`, and proves sharpness at unit gain ($\gamma = 1$) on `Fin 1`.

## Main results

* `Matrix.exists_discreteBoundedReal_kyp_complex`: complex discrete-time bounded real KYP lemma
  for Schur-stable realizations with strict unit-circle gain $\gamma < 1$.
* `Matrix.kypBlock_kronecker`: unified `[RCLike 𝕜]` Kronecker lifting of strict discrete-time
  bounded real KYP block LMI solutions by `⊗ₖ (1 : Matrix d d 𝕜)`.
* `Matrix.discreteBoundedReal_kyp_kronecker`: dimension-independent Kronecker lifting of real
  strict discrete-time bounded real KYP solutions by `⊗ₖ (1 : Matrix d d ℝ)`.
* `Matrix.discreteBoundedReal_kyp_complex_kronecker`: dimension-independent Kronecker lifting of
  complex strict discrete-time bounded real KYP solutions by `⊗ₖ (1 : Matrix d d ℂ)`.
* `Matrix.not_discreteBoundedReal_kyp_fin_one_sharpness`: unit-gain (`γ = 1`) sharpness result on
  `Fin 1` showing `(A, B, C, D) = (0, 1, 1, 0)` admits no strict KYP solution.

## References

* A. Rantzer, *On the Kalman–Yakubovich–Popov lemma*, Systems & Control Letters 28 (1996), 7–10.
* G. E. Dullerud and F. Paganini, *A Course in Robust Control Theory: A Convex Approach*,
  Springer (2000).
* K. Zhou, J. C. Doyle, and K. Glover, *Robust and Optimal Control*, Prentice Hall (1996).

## Tags

Kalman-Yakubovich-Popov lemma, bounded real lemma, discrete-time control, realification,
Kronecker product
-/

public section

open Filter
open scoped Kronecker Matrix Topology

namespace Matrix

/-! ### Complex realification, `J`-invariant averaging, and Kronecker lifting -/

section ComplexRealificationHelpers

open scoped ComplexOrder

private lemma psd_of_isSymm_quad {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma psd_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_tr_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma dot_tr_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dot_tr_mul_mulVec {n p : Type*} [Fintype n] [Fintype p]
    (M : Matrix p n ℝ) (x : n → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma rclc_psd_of_re_quad {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {M : Matrix n n 𝕜}
    (hH : M.IsHermitian) (hre : ∀ z : n → 𝕜, 0 ≤ RCLike.re (star z ⬝ᵥ (M *ᵥ z))) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have him : RCLike.im (star z ⬝ᵥ (M *ᵥ z)) = 0 :=
    RCLike.conj_eq_iff_im.mp (by simpa using hH.star_dotProduct_mulVec_comm z z)
  exact RCLike.nonneg_iff.mpr ⟨hre z, him⟩

private lemma rclc_re_star_dotProduct_self {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] (v : r → 𝕜) :
    RCLike.re (star v ⬝ᵥ v) = ∑ i : r, ‖v i‖ ^ 2 := by
  simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

private def realifyMatrix {p q : Type*} (M : Matrix p q ℂ) : Matrix (p ⊕ p) (q ⊕ q) ℝ :=
  fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

private def realifyVec {q : Type*} (v : q → ℂ) : (q ⊕ q) → ℝ :=
  Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im)

private lemma realifyVec_mulVec {p q : Type*} [Fintype q] (M : Matrix p q ℂ) (v : q → ℂ) :
    realifyMatrix M *ᵥ realifyVec v = realifyVec (M *ᵥ v) := by
  ext (i | i) <;>
    simp [realifyMatrix, realifyVec, mulVec, dotProduct, Complex.mul_re, Complex.mul_im,
      sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

private lemma realifyVec_dotProduct_self {q : Type*} [Fintype q] (v : q → ℂ) :
    realifyVec v ⬝ᵥ realifyVec v = ∑ i : q, ‖v i‖ ^ 2 := by
  simp only [realifyVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private lemma realifyMatrix_quad_re {r : Type*} [Fintype r] (M : Matrix r r ℂ) (v : r → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re = realifyVec v ⬝ᵥ (realifyMatrix M *ᵥ realifyVec v) := by
  rw [realifyVec_mulVec]; simp [realifyVec, dotProduct, Complex.mul_re, Finset.sum_add_distrib]

private lemma herm_psd_of_realify_psd {r : Type*} [Finite r] {M : Matrix r r ℂ}
    (hM : M.IsHermitian) (hR : (realifyMatrix M).PosSemidef) : M.PosSemidef := by
  let _ : Fintype r := Fintype.ofFinite r
  exact rclc_psd_of_re_quad hM fun v ↦ by
    change 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re
    rw [realifyMatrix_quad_re M v]
    exact psd_quad_nonneg hR (realifyVec v)

private lemma realifyVec_add {q : Type*} (v w : q → ℂ) :
    realifyVec (v + w) = realifyVec v + realifyVec w := by ext (i | i) <;> simp [realifyVec]

private lemma realifyMatrix_sub {r s : Type*} (M₁ M₂ : Matrix r s ℂ) :
    realifyMatrix (M₁ - M₂) = realifyMatrix M₁ - realifyMatrix M₂ := by
  ext (i | i) (j | j) <;> simp [realifyMatrix, sub_eq_add_neg, add_comm]

private lemma realifyMatrix_one {n : Type*} [DecidableEq n] :
    realifyMatrix (1 : Matrix n n ℂ) = 1 := by
  have hre : (1 : Matrix n n ℂ).map Complex.re = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have him : (1 : Matrix n n ℂ).map Complex.im = 0 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [realifyMatrix, hre, him, neg_zero, fromBlocks_one]

private lemma realifyMatrix_ofReal_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    realifyMatrix ((c : ℂ) • (1 : Matrix n n ℂ)) = c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  have hre : ((c : ℂ) • (1 : Matrix n n ℂ)).map Complex.re = c • 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  have him : ((c : ℂ) • (1 : Matrix n n ℂ)).map Complex.im = 0 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [realifyMatrix, hre, him, neg_zero, ← fromBlocks_one, fromBlocks_smul, smul_zero]

private lemma realifyMatrix_mul {l m n : Type*} [Fintype m]
    (M₁ : Matrix l m ℂ) (M₂ : Matrix m n ℂ) :
    realifyMatrix (M₁ * M₂) = realifyMatrix M₁ * realifyMatrix M₂ := by
  ext (i | i) (j | j) <;>
    simp [realifyMatrix, Matrix.mul_apply, Complex.mul_re, Complex.mul_im, sub_eq_add_neg,
      Finset.sum_add_distrib, neg_add_rev, add_comm]

private lemma realifyMatrix_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (k : ℕ) : realifyMatrix (A ^ k) = (realifyMatrix A) ^ k := by
  induction k with
  | zero => simpa using realifyMatrix_one
  | succ _ ih => rw [pow_succ, realifyMatrix_mul, ih, pow_succ]

private lemma isSchurStable_realifyMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) :
    (realifyMatrix A).IsSchurStable := by
  rw [isSchurStable_iff]
  have hcont : Continuous (realifyMatrix : Matrix n n ℂ → Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      dsimp only [realifyMatrix, fromBlocks, of_apply, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hzero : realifyMatrix (0 : Matrix n n ℂ) = 0 := by
    ext (i | i) (j | j) <;> simp [realifyMatrix]
  exact (hzero ▸ (hcont.tendsto 0).comp hA).congr fun k ↦ realifyMatrix_pow A k

private def realifyJ (r : Type*) [DecidableEq r] : Matrix (r ⊕ r) (r ⊕ r) ℝ :=
  fromBlocks 0 (-1) 1 0

private lemma realifyJ_transpose (r : Type*) [DecidableEq r] : (realifyJ r)ᵀ = -realifyJ r := by
  rw [realifyJ, fromBlocks_transpose, transpose_zero, transpose_neg, transpose_one,
    fromBlocks_neg, neg_zero, neg_neg]

private lemma realifyJ_sq (r : Type*) [Fintype r] [DecidableEq r] :
    realifyJ r * realifyJ r = -1 := by
  rw [realifyJ, fromBlocks_multiply]
  simp only [mul_zero, mul_one, zero_add, mul_neg, neg_zero, add_zero]
  conv_rhs => rw [← fromBlocks_one, fromBlocks_neg, neg_zero]

private lemma realifyJ_transpose_mul (r : Type*) [Fintype r] [DecidableEq r] :
    (realifyJ r)ᵀ * realifyJ r = 1 := by rw [realifyJ_transpose, neg_mul, realifyJ_sq, neg_neg]

private lemma realifyJ_mul_transpose (r : Type*) [Fintype r] [DecidableEq r] :
    realifyJ r * (realifyJ r)ᵀ = 1 := by rw [realifyJ_transpose, mul_neg, realifyJ_sq, neg_neg]

private lemma realifyJ_dot_self {r : Type*} [Fintype r] [DecidableEq r] (v : (r ⊕ r) → ℝ) :
    (realifyJ r *ᵥ v) ⬝ᵥ (realifyJ r *ᵥ v) = v ⬝ᵥ v := by
  rw [← dot_tr_mul_mulVec, realifyJ_transpose_mul, one_mulVec]

private lemma realifyJ_mul_realifyMatrix {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (M : Matrix r s ℂ) :
    realifyJ r * realifyMatrix M = realifyMatrix M * realifyJ s := by
  ext (i | i) (j | j) <;> simp [realifyJ, realifyMatrix, fromBlocks_multiply]

private lemma posSemidef_realifyJ_avg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M.PosSemidef) :
    ((1 / 2 : ℝ) • (M + (realifyJ n)ᵀ * M * realifyJ n)).PosSemidef := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  refine psd_of_isSymm_quad
    ((hsymm.add (isSymm_tr_mul_mul (realifyJ n) hsymm)).smul (1 / 2 : ℝ)) fun v ↦ ?_
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
    dot_tr_mul_mul_mulVec]
  linarith [psd_quad_nonneg hM v, psd_quad_nonneg hM (realifyJ n *ᵥ v)]

private lemma realifyJ_avg_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (XR : Matrix (n ⊕ n) (n ⊕ n) ℝ) (c : ℝ) :
    (1 / 2 : ℝ) • (XR + (realifyJ n)ᵀ * XR * realifyJ n) - c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (1 / 2 : ℝ) • ((XR - c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) +
        (realifyJ n)ᵀ * (XR - c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * realifyJ n) := by
  have hJ : (realifyJ n)ᵀ * (c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * realifyJ n = c • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, realifyJ_transpose_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, hJ, sub_add_sub_comm,
    ← two_smul ℝ (c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)), smul_sub, smul_smul]
  norm_num

private lemma smul_one_sub_realifyJ_avg {n : Type*} [Fintype n] [DecidableEq n]
    (XR : Matrix (n ⊕ n) (n ⊕ n) ℝ) (c : ℝ) :
    c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - (1 / 2 : ℝ) • (XR + (realifyJ n)ᵀ * XR * realifyJ n) =
      (1 / 2 : ℝ) • ((c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - XR) +
        (realifyJ n)ᵀ * (c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - XR) * realifyJ n) := by
  have hJ : (realifyJ n)ᵀ * (c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * realifyJ n = c • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, realifyJ_transpose_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, hJ, sub_add_sub_comm,
    ← two_smul ℝ (c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)), smul_sub, smul_smul]
  norm_num

private lemma exists_hermitian_realify_eq_of_isSymm_comm_realifyJ {n : Type*} [Fintype n]
    [DecidableEq n] {Xavg : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hXavg_symm : Xavg.IsSymm)
    (hXavg_comm : Xavg * realifyJ n = realifyJ n * Xavg) :
    ∃ XC : Matrix n n ℂ, XC.IsHermitian ∧ realifyMatrix XC = Xavg := by
  let S : Matrix n n ℝ := Xavg.toBlocks₁₁
  let K : Matrix n n ℝ := Xavg.toBlocks₂₁
  have hXavg_blocks : Xavg = fromBlocks S (-K) K S := by
    have h00 := congrArg Matrix.toBlocks₁₁ hXavg_comm
    have h10 := congrArg Matrix.toBlocks₂₁ hXavg_comm
    rw [← fromBlocks_toBlocks Xavg] at h00 h10 ⊢
    simp only [realifyJ, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
      zero_add, add_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul,
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁] at h00 h10
    rw [show Xavg.toBlocks₂₂ = S from h10,
      show Xavg.toBlocks₁₂ = -K by dsimp only [K]; rw [← neg_neg Xavg.toBlocks₁₂, h00, neg_neg]]
  have hS_symm : S.IsSymm := by
    have h11 := congrArg Matrix.toBlocks₁₁ hXavg_symm.eq
    rw [hXavg_blocks, fromBlocks_transpose, toBlocks_fromBlocks₁₁] at h11
    exact h11
  have hK_skew : Kᵀ = -K := by
    ext i j
    have h := congrArg (fun M ↦ M (Sum.inl i) (Sum.inr j)) hXavg_symm.eq
    simpa [hXavg_blocks] using h
  refine ⟨S.map Complex.ofReal + Complex.I • K.map Complex.ofReal, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I]
    have hS_c : (S.map Complex.ofReal)ᴴ = S.map Complex.ofReal := by
      ext i j; simp [hS_symm.apply j i]
    have hK_c : (K.map Complex.ofReal)ᴴ = -(K.map Complex.ofReal) := by
      ext i j
      have hk : K j i = -K i j := by simpa using congrArg (fun M ↦ M i j) hK_skew
      simp [hk]
    rw [hS_c, hK_c, smul_neg, neg_smul, neg_neg]
  · rw [hXavg_blocks]; ext (i | i) (j | j) <;> simp [realifyMatrix]

private def mixSign {r : Type*} (s : ℂ) (w : (r ⊕ r) → ℂ) : r → ℂ :=
  fun i ↦ w (Sum.inl i) + s * w (Sum.inr i)

private lemma mixSign_add {r : Type*} (s : ℂ) (v w : (r ⊕ r) → ℂ) :
    mixSign s (v + w) = mixSign s v + mixSign s w := by
  ext i; simp only [mixSign, Pi.add_apply]; ring

private lemma mixSign_sub {r : Type*} (s : ℂ) (v w : (r ⊕ r) → ℂ) :
    mixSign s (v - w) = mixSign s v - mixSign s w := by
  ext i; simp only [mixSign, Pi.sub_apply]; ring

private lemma mixSign_smul {r : Type*} (s c : ℂ) (v : (r ⊕ r) → ℂ) :
    mixSign s (c • v) = c • mixSign s v := by
  ext i; simp only [mixSign, Pi.smul_apply, smul_eq_mul]; ring

private lemma mixSign_I_realifyMatrix_mulVec {r s : Type*} [Fintype s]
    (M : Matrix r s ℂ) (v : (s ⊕ s) → ℂ) :
    mixSign Complex.I ((realifyMatrix M).map Complex.ofRealHom *ᵥ v) =
      M *ᵥ mixSign Complex.I v := by
  ext i
  simp only [mixSign, mulVec, dotProduct, Fintype.sum_sum_type, realifyMatrix, map_apply,
    Complex.ofRealHom_eq_coe, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_neg, Complex.neg_re, Complex.neg_im] <;>
    ring

private lemma mixSign_neg_I_realifyMatrix_mulVec {r s : Type*} [Fintype s]
    (M : Matrix r s ℂ) (v : (s ⊕ s) → ℂ) :
    mixSign (-Complex.I) ((realifyMatrix M).map Complex.ofRealHom *ᵥ v) =
      M.map star *ᵥ mixSign (-Complex.I) v := by
  ext i
  simp only [mixSign, mulVec, dotProduct, Fintype.sum_sum_type, realifyMatrix, map_apply,
    Complex.ofRealHom_eq_coe, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] <;>
    ring

private lemma sum_mixSign_norm_sq {r : Type*} [Fintype r] (w : (r ⊕ r) → ℂ) :
    ∑ i : r, ‖mixSign Complex.I w i‖ ^ 2 + ∑ i : r, ‖mixSign (-Complex.I) w i‖ ^ 2 =
      2 * ∑ j : r ⊕ r, ‖w j‖ ^ 2 := by
  rw [← Finset.sum_add_distrib, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mixSign, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, neg_zero, zero_sub]
  ring

private lemma star_map_star_mulVec {r s : Type*} [Fintype s] (M : Matrix r s ℂ) (v : s → ℂ) :
    star (M.map star *ᵥ v) = M *ᵥ star v := by
  ext i
  simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul, map_apply, star_star, mul_comm]

private lemma realify_transfer_norm_sq_le {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] {A : Matrix n n ℂ} (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0))
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (D : Matrix p m ℂ) {γ : ℝ}
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix A B C D θ *ᵥ u) i‖ ^ 2 ≤ γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2)
    (θ : ℝ) (u : (m ⊕ m) → ℂ) :
    ∑ i : p ⊕ p, ‖(discreteTransferMatrix ((realifyMatrix A).map Complex.ofRealHom)
        ((realifyMatrix B).map Complex.ofRealHom) ((realifyMatrix C).map Complex.ofRealHom)
        ((realifyMatrix D).map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
      γ ^ 2 * ∑ j : m ⊕ m, ‖u j‖ ^ 2 := by
  -- Step 1: Set up the resolvent state `x` and output `y` of the realified transfer matrix.
  let z : ℂ := Complex.exp (Complex.I * θ)
  let ZR := z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - (realifyMatrix A).map Complex.ofRealHom
  let x := ZR⁻¹ *ᵥ ((realifyMatrix B).map Complex.ofRealHom *ᵥ u)
  let y := discreteTransferMatrix ((realifyMatrix A).map Complex.ofRealHom)
    ((realifyMatrix B).map Complex.ofRealHom) ((realifyMatrix C).map Complex.ofRealHom)
    ((realifyMatrix D).map Complex.ofRealHom) θ *ᵥ u
  have hZR_det := (Matrix.isUnit_iff_isUnit_det ZR).mp
    (isUnit_exp_smul_sub_of_isSchurStable (isSchurStable_realifyMatrix hA) θ)
  have hx_eq : ZR *ᵥ x = (realifyMatrix B).map Complex.ofRealHom *ᵥ u := by
    dsimp only [x]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hZR_det, one_mulVec]
  have hy_eq : y = (realifyMatrix C).map Complex.ofRealHom *ᵥ x +
      (realifyMatrix D).map Complex.ofRealHom *ᵥ u := by
    dsimp only [y]; rw [discreteTransferMatrix_def, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  -- Step 2: Project onto the `+I` eigenspace to recover the transfer action at `+θ`.
  have hx_plus : mixSign Complex.I x =
      (z • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ (B *ᵥ mixSign Complex.I u) := by
    have h : (z • (1 : Matrix n n ℂ) - A) *ᵥ mixSign Complex.I x = B *ᵥ mixSign Complex.I u := by
      have h1 := congrArg (mixSign Complex.I) hx_eq
      simp only [ZR, sub_mulVec, smul_mulVec, one_mulVec, mixSign_sub, mixSign_smul,
        mixSign_I_realifyMatrix_mulVec] at h1
      rwa [sub_mulVec, smul_mulVec, one_mulVec]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_exp_smul_sub_of_tendsto_pow_zero hA θ)
    have h2 := congrArg ((z • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at h2
  have hy_plus : mixSign Complex.I y =
      discreteTransferMatrix A B C D θ *ᵥ mixSign Complex.I u := by
    rw [hy_eq, mixSign_add, mixSign_I_realifyMatrix_mulVec, mixSign_I_realifyMatrix_mulVec,
      hx_plus, discreteTransferMatrix_def, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  -- Step 3: Project onto the `-I` eigenspace and conjugate to recover the transfer action at `-θ`.
  have hstar_z : star z = Complex.exp (Complex.I * (-θ : ℝ)) := by
    dsimp only [z]; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
  have hx_minus : star (mixSign (-Complex.I) x) =
      (Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ
        (B *ᵥ star (mixSign (-Complex.I) u)) := by
    have h : (Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - A) *ᵥ
        star (mixSign (-Complex.I) x) = B *ᵥ star (mixSign (-Complex.I) u) := by
      have h1 := congrArg (fun v ↦ star (mixSign (-Complex.I) v)) hx_eq
      simp only [ZR, sub_mulVec, smul_mulVec, one_mulVec, mixSign_sub, mixSign_smul,
        mixSign_neg_I_realifyMatrix_mulVec, star_sub, star_smul, hstar_z,
        star_map_star_mulVec] at h1
      rwa [sub_mulVec, smul_mulVec, one_mulVec]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_exp_smul_sub_of_tendsto_pow_zero hA (-θ))
    have h2 := congrArg
      ((Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at h2
  have hy_minus : star (mixSign (-Complex.I) y) =
      discreteTransferMatrix A B C D (-θ) *ᵥ star (mixSign (-Complex.I) u) := by
    rw [hy_eq, mixSign_add, mixSign_neg_I_realifyMatrix_mulVec, mixSign_neg_I_realifyMatrix_mulVec]
    rw [star_add, star_map_star_mulVec C, star_map_star_mulVec D, hx_minus,
      discreteTransferMatrix_def, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  -- Step 4: Combine both eigenspace bounds via the parallelogram identity `sum_mixSign_norm_sq`.
  have hnorm_y := sum_mixSign_norm_sq y
  have hnorm_u := sum_mixSign_norm_sq u
  have h1 : ∑ i : p, ‖mixSign Complex.I y i‖ ^ 2 ≤
      γ ^ 2 * ∑ j : m, ‖mixSign Complex.I u j‖ ^ 2 := by rw [hy_plus]; exact hG θ _
  have h2 : ∑ i : p, ‖mixSign (-Complex.I) y i‖ ^ 2 ≤
      γ ^ 2 * ∑ j : m, ‖mixSign (-Complex.I) u j‖ ^ 2 := by
    have h2' := hG (-θ) (star (mixSign (-Complex.I) u))
    rw [← hy_minus] at h2'
    simpa only [Pi.star_apply, norm_star] using h2'
  have hadd := add_le_add h1 h2
  rw [← mul_add, hnorm_y, hnorm_u] at hadd
  change ∑ i : p ⊕ p, ‖y i‖ ^ 2 ≤ γ ^ 2 * ∑ j : m ⊕ m, ‖u j‖ ^ 2
  linarith

private lemma kronecker_sub_one {𝕜 r s d : Type*} [Ring 𝕜] [DecidableEq d]
    (M₁ M₂ : Matrix r s 𝕜) :
    (M₁ - M₂) ⊗ₖ (1 : Matrix d d 𝕜) = M₁ ⊗ₖ (1 : Matrix d d 𝕜) - M₂ ⊗ₖ (1 : Matrix d d 𝕜) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [sub_mul]

private lemma kronecker_smul_one_right {𝕜 r d : Type*} [CommRing 𝕜] [DecidableEq r] [DecidableEq d]
    (c : 𝕜) :
    (c • (1 : Matrix r r 𝕜)) ⊗ₖ (1 : Matrix d d 𝕜) = c • (1 : Matrix (r × d) (r × d) 𝕜) := by
  rw [smul_kronecker, one_kronecker_one]

private lemma kronecker_conjTranspose_one {𝕜 r s d : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [DecidableEq d] (M : Matrix r s 𝕜) :
    (M ⊗ₖ (1 : Matrix d d 𝕜))ᴴ = Mᴴ ⊗ₖ (1 : Matrix d d 𝕜) := by
  rw [conjTranspose_kronecker, conjTranspose_one]

private lemma kronecker_mul_one {𝕜 r s t d : Type*} [CommRing 𝕜] [Fintype s] [Fintype d]
    [DecidableEq d] (M₁ : Matrix r s 𝕜) (M₂ : Matrix s t 𝕜) :
    (M₁ * M₂) ⊗ₖ (1 : Matrix d d 𝕜) =
      (M₁ ⊗ₖ (1 : Matrix d d 𝕜)) * (M₂ ⊗ₖ (1 : Matrix d d 𝕜)) := by
  conv_lhs => rw [← Matrix.one_mul (1 : Matrix d d 𝕜)]
  exact mul_kronecker_mul M₁ M₂ (1 : Matrix d d 𝕜) (1 : Matrix d d 𝕜)

private lemma kypBlock_kronecker_aux {𝕜 n m p d : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [DecidableEq m] [Fintype p] [Fintype d]
    [DecidableEq d] {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {C : Matrix p n 𝕜} {D : Matrix p m 𝕜}
    {X : Matrix n n 𝕜} {ε ε₀ M_ub : ℝ}
    (hX_pos : X.PosDef) (hX_lo : (X - (ε₀ : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef)
    (hX_hi : ((M_ub : 𝕜) • (1 : Matrix n n 𝕜) - X).PosSemidef)
    (hkyp : (-(kypBlock A B C D X ε)).PosSemidef) :
    let Id : Matrix d d 𝕜 := 1
    let Xd := X ⊗ₖ Id
    Xd.IsHermitian ∧ Xd.PosDef ∧
      (Xd - (ε₀ : 𝕜) • (1 : Matrix (n × d) (n × d) 𝕜)).PosSemidef ∧
      ((M_ub : 𝕜) • (1 : Matrix (n × d) (n × d) 𝕜) - Xd).PosSemidef ∧
      (-(kypBlock (A ⊗ₖ Id) (B ⊗ₖ Id) (C ⊗ₖ Id) (D ⊗ₖ Id) Xd ε)).PosSemidef := by
  intro Id Xd
  have hXd_pos : Xd.PosDef := hX_pos.kronecker PosDef.one
  have hId_psd : Id.PosSemidef := PosDef.one.posSemidef
  have hXd_lo : (Xd - (ε₀ : 𝕜) • (1 : Matrix (n × d) (n × d) 𝕜)).PosSemidef := by
    rw [← kronecker_smul_one_right (ε₀ : 𝕜), ← kronecker_sub_one]; exact hX_lo.kronecker hId_psd
  have hXd_hi : ((M_ub : 𝕜) • (1 : Matrix (n × d) (n × d) 𝕜) - Xd).PosSemidef := by
    rw [← kronecker_smul_one_right (M_ub : 𝕜), ← kronecker_sub_one]; exact hX_hi.kronecker hId_psd
  have hkron_lmi : (-(kypBlock (A ⊗ₖ Id) (B ⊗ₖ Id) (C ⊗ₖ Id) (D ⊗ₖ Id) Xd ε)).PosSemidef := by
    let e := Equiv.sumProdDistrib n m d
    have hsub_blk : ((-(kypBlock A B C D X ε)) ⊗ₖ Id).submatrix e.symm e.symm = -(fromBlocks
        ((Aᴴ * X * A - X + Cᴴ * C + (ε : 𝕜) • (1 : Matrix n n 𝕜)) ⊗ₖ Id)
        ((Aᴴ * X * B + Cᴴ * D) ⊗ₖ Id) ((Bᴴ * X * A + Dᴴ * C) ⊗ₖ Id)
        ((Bᴴ * X * B + Dᴴ * D - ((1 - ε : ℝ) : 𝕜) • (1 : Matrix m m 𝕜)) ⊗ₖ Id)) := by
      rw [show (-(kypBlock A B C D X ε)) ⊗ₖ Id = -(kypBlock A B C D X ε ⊗ₖ Id) by
        ext ⟨i, k⟩ ⟨j, l⟩; simp, submatrix_neg]
      congr 1
      ext (⟨i, k⟩ | ⟨i, k⟩) (⟨j, l⟩ | ⟨j, l⟩) <;> simp [kypBlock_def, e]
    have hmat_eq : -(kypBlock (A ⊗ₖ Id) (B ⊗ₖ Id) (C ⊗ₖ Id) (D ⊗ₖ Id) Xd ε) =
        ((-(kypBlock A B C D X ε)) ⊗ₖ Id).submatrix e.symm e.symm := by
      rw [hsub_blk, kypBlock_def]
      dsimp only [Id, Xd]
      simp only [kronecker_conjTranspose_one, ← kronecker_mul_one, ← kronecker_smul_one_right,
        ← kronecker_sub_one, ← add_kronecker]
    rw [hmat_eq]; exact (hkyp.kronecker hId_psd).submatrix e.symm
  exact ⟨hXd_pos.isHermitian, hXd_pos, hXd_lo, hXd_hi, hkron_lmi⟩

end ComplexRealificationHelpers

section ComplexAndKronecker

open scoped ComplexOrder

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

/-- **Complex discrete-time bounded real KYP lemma**: if `A : Matrix n n ℂ` satisfies
`A ^ k → 0` and $\sup_\theta \|G(e^{i\theta})\|_2 \le \gamma < 1$, then via $2n \times 2n$
realification and `J`-invariant averaging there exist `ε > 0`, `M_ub ≥ 0`, and a Hermitian
positive-definite matrix `X : Matrix n n ℂ` satisfying `(X - ε • 1).PosSemidef`,
`(M_ub • 1 - X).PosSemidef`, the strict complex KYP block LMI, and trajectory dissipation with
margin `ε`. -/
theorem exists_discreteBoundedReal_kyp_complex {A : Matrix n n ℂ}
    (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0))
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (D : Matrix p m ℂ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix A B C D θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (M_ub : ℝ), 0 ≤ M_ub ∧ ∃ X : Matrix n n ℂ,
      X.IsHermitian ∧ X.PosDef ∧ (X - (ε : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
        ((M_ub : ℂ) • (1 : Matrix n n ℂ) - X).PosSemidef ∧
        (-(fromBlocks
          (Aᴴ * X * A - X + Cᴴ * C + (ε : ℂ) • (1 : Matrix n n ℂ)) (Aᴴ * X * B + Cᴴ * D)
          (Bᴴ * X * A + Dᴴ * C)
          (Bᴴ * X * B + Dᴴ * D - ((1 - ε : ℝ) : ℂ) • (1 : Matrix m m ℂ)))).PosSemidef ∧
        (∀ (x : n → ℂ) (u : m → ℂ),
          (star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - star x ⬝ᵥ (X *ᵥ x) +
              star (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - star u ⬝ᵥ u).re ≤
            -ε * (∑ i : n, ‖x i‖ ^ 2 + ∑ j : m, ‖u j‖ ^ 2)) := by
  classical
  -- Step 1: Apply the real bounded-real KYP lemma to the 2n × 2n realification.
  let AR := realifyMatrix A
  let BR := realifyMatrix B
  let CR := realifyMatrix C
  let DR := realifyMatrix D
  obtain ⟨ε, hε_pos, M_ub, hM_nn, XR, hXR_symm, _, hXR_lo, hXR_hi, _, hXR_traj⟩ :=
    exists_discreteBoundedReal_kyp (isSchurStable_realifyMatrix hA) BR CR DR hγ₀ hγ₁
      (realify_transfer_norm_sq_le hA B C D hG)
  -- Step 2: Average `XR` under conjugation by `J_n` to obtain a `J`-invariant real storage `Xavg`.
  let Jn := realifyJ n
  let Jm := realifyJ m
  let Xavg : Matrix (n ⊕ n) (n ⊕ n) ℝ := (1 / 2 : ℝ) • (XR + Jnᵀ * XR * Jn)
  have hXavg_symm : Xavg.IsSymm :=
    (hXR_symm.add (isSymm_tr_mul_mul Jn hXR_symm)).smul (1 / 2 : ℝ)
  have hXavg_quad : ∀ v : (n ⊕ n) → ℝ,
      v ⬝ᵥ (Xavg *ᵥ v) = (1 / 2 : ℝ) * (v ⬝ᵥ (XR *ᵥ v) + (Jn *ᵥ v) ⬝ᵥ (XR *ᵥ (Jn *ᵥ v))) := by
    intro v
    simp only [Xavg, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [dot_tr_mul_mul_mulVec]
  have hXavg_lo : (Xavg - ε • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).PosSemidef := by
    rw [realifyJ_avg_sub_smul_one XR ε]
    exact posSemidef_realifyJ_avg hXR_lo
  have hXavg_hi : (M_ub • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - Xavg).PosSemidef := by
    rw [smul_one_sub_realifyJ_avg XR M_ub]
    exact posSemidef_realifyJ_avg hXR_hi
  have hXavg_comm : Xavg * Jn = Jn * Xavg := by
    have hconj : Jnᵀ * Xavg * Jn = Xavg := by
      dsimp only [Xavg]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        show Jnᵀ * (Jnᵀ * XR * Jn) * Jn = XR by
          calc Jnᵀ * (Jnᵀ * XR * Jn) * Jn = (Jnᵀ * Jnᵀ) * XR * (Jn * Jn) := by
                simp only [Matrix.mul_assoc]
            _ = (-Jn * -Jn) * XR * (-1) := by rw [realifyJ_transpose, realifyJ_sq]
            _ = (-1) * XR * (-1) := by rw [neg_mul_neg, realifyJ_sq]
            _ = XR := by simp, add_comm]
    calc Xavg * Jn = (Jn * Jnᵀ) * Xavg * Jn := by rw [realifyJ_mul_transpose, Matrix.one_mul]
      _ = Jn * (Jnᵀ * Xavg * Jn) := by simp only [Matrix.mul_assoc]
      _ = Jn * Xavg := by rw [hconj]
  have hXavg_traj : ∀ (x : (n ⊕ n) → ℝ) (u : (m ⊕ m) → ℝ),
      (AR *ᵥ x + BR *ᵥ u) ⬝ᵥ (Xavg *ᵥ (AR *ᵥ x + BR *ᵥ u)) - x ⬝ᵥ (Xavg *ᵥ x) +
        (CR *ᵥ x + DR *ᵥ u) ⬝ᵥ (CR *ᵥ x + DR *ᵥ u) - u ⬝ᵥ u ≤ -ε * (x ⬝ᵥ x + u ⬝ᵥ u) := by
    intro x u
    have h1 := hXR_traj x u
    have h2 := hXR_traj (Jn *ᵥ x) (Jm *ᵥ u)
    have hAJ : AR *ᵥ (Jn *ᵥ x) + BR *ᵥ (Jm *ᵥ u) = Jn *ᵥ (AR *ᵥ x + BR *ᵥ u) := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        realifyJ_mul_realifyMatrix A, realifyJ_mul_realifyMatrix B]
    have hCJ : CR *ᵥ (Jn *ᵥ x) + DR *ᵥ (Jm *ᵥ u) = realifyJ p *ᵥ (CR *ᵥ x + DR *ᵥ u) := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        realifyJ_mul_realifyMatrix C, realifyJ_mul_realifyMatrix D]
    rw [hAJ, hCJ, realifyJ_dot_self, realifyJ_dot_self, realifyJ_dot_self] at h2
    rw [hXavg_quad (AR *ᵥ x + BR *ᵥ u), hXavg_quad x]
    linarith
  -- Step 3: Reconstruct the complex Hermitian storage `XC` from `Xavg`.
  obtain ⟨XC, hXC_herm, hXC_real⟩ :=
    exists_hermitian_realify_eq_of_isSymm_comm_realifyJ hXavg_symm hXavg_comm
  have hXC_lo : (XC - (ε : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    herm_psd_of_realify_psd (hXC_herm.sub (isHermitian_one.smul (Complex.conj_ofReal ε)))
      (by rw [realifyMatrix_sub, realifyMatrix_ofReal_smul_one, hXC_real]; exact hXavg_lo)
  have hXC_hi : ((M_ub : ℂ) • (1 : Matrix n n ℂ) - XC).PosSemidef :=
    herm_psd_of_realify_psd ((isHermitian_one.smul (Complex.conj_ofReal M_ub)).sub hXC_herm)
      (by rw [realifyMatrix_sub, realifyMatrix_ofReal_smul_one, hXC_real]; exact hXavg_hi)
  have hXC_pos : XC.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hXC_herm fun v hv ↦ ?_
    have him : 0 = (star v ⬝ᵥ (XC *ᵥ v)).im :=
      (Complex.conj_eq_iff_im.mp (by simpa using hXC_herm.star_dotProduct_mulVec_comm v v)).symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < realifyVec v ⬝ᵥ realifyVec v := by
      rw [realifyVec_dotProduct_self]
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hq := psd_quad_nonneg hXavg_lo (realifyVec v)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hq
    exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le (mul_pos hε_pos hv_pos)
      (by rw [realifyMatrix_quad_re XC v, hXC_real]; linarith), him⟩
  -- Step 4: Pull the realified dissipation inequality back to `ℂ` and convert to the KYP block LMI.
  have hXC_traj : ∀ (x : n → ℂ) (u : m → ℂ),
      (star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (XC *ᵥ (A *ᵥ x + B *ᵥ u)) - star x ⬝ᵥ (XC *ᵥ x) +
          star (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - star u ⬝ᵥ u).re ≤
        -ε * (∑ i : n, ‖x i‖ ^ 2 + ∑ j : m, ‖u j‖ ^ 2) := fun x u ↦ by
    have hstep := hXavg_traj (realifyVec x) (realifyVec u)
    rw [realifyVec_mulVec A x, realifyVec_mulVec B u, realifyVec_mulVec C x,
      realifyVec_mulVec D u, ← realifyVec_add, ← realifyVec_add,
      ← hXC_real, ← realifyMatrix_quad_re XC (A *ᵥ x + B *ᵥ u),
      ← realifyMatrix_quad_re XC x, realifyVec_dotProduct_self x,
      realifyVec_dotProduct_self (C *ᵥ x + D *ᵥ u), realifyVec_dotProduct_self u] at hstep
    have hC_re : (star (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u)).re =
        ∑ i : p, ‖(C *ᵥ x + D *ᵥ u) i‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        rclc_re_star_dotProduct_self (C *ᵥ x + D *ᵥ u)
    have hu_re : (star u ⬝ᵥ u).re = ∑ j : m, ‖u j‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using rclc_re_star_dotProduct_self u
    rw [Complex.sub_re, Complex.add_re, Complex.sub_re, hC_re, hu_re]
    exact hstep
  exact ⟨ε, hε_pos, M_ub, hM_nn, XC, hXC_herm, hXC_pos, hXC_lo, hXC_hi,
    (kypBlock_posSemidef_iff A B C D hXC_herm ε).mpr hXC_traj, hXC_traj⟩

/-- **Kronecker-lifted real discrete-time bounded real KYP corollary**: lifting a strict KYP
solution `X` of `(A, B, C, D)` by `⊗ₖ (1 : Matrix d d ℝ)` produces a strict KYP solution for
`(A ⊗ₖ 1, B ⊗ₖ 1, C ⊗ₖ 1, D ⊗ₖ 1)` with the same margin `ε` and Loewner bounds
`ε₀ • 1 ⪯ X ⊗ₖ 1 ⪯ M_ub • 1` independently of the index type `d` (including empty `d`). -/
theorem discreteBoundedReal_kyp_kronecker {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {X : Matrix n n ℝ} {ε ε₀ M_ub : ℝ}
    (hX_pos : X.PosDef) (hX_lo : (X - ε₀ • (1 : Matrix n n ℝ)).PosSemidef)
    (hX_hi : (M_ub • (1 : Matrix n n ℝ) - X).PosSemidef)
    (hkyp : (-(fromBlocks
      (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix n n ℝ)) (Aᵀ * X * B + Cᵀ * D)
      (Bᵀ * X * A + Dᵀ * C) (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix m m ℝ)))).PosSemidef) :
    let Id : Matrix d d ℝ := 1
    let Xd := X ⊗ₖ Id
    Xd.IsSymm ∧ Xd.PosDef ∧
      (Xd - ε₀ • (1 : Matrix (n × d) (n × d) ℝ)).PosSemidef ∧
      (M_ub • (1 : Matrix (n × d) (n × d) ℝ) - Xd).PosSemidef ∧
      (-(fromBlocks
        ((A ⊗ₖ Id)ᵀ * Xd * (A ⊗ₖ Id) - Xd + (C ⊗ₖ Id)ᵀ * (C ⊗ₖ Id) +
          ε • (1 : Matrix (n × d) (n × d) ℝ))
        ((A ⊗ₖ Id)ᵀ * Xd * (B ⊗ₖ Id) + (C ⊗ₖ Id)ᵀ * (D ⊗ₖ Id))
        ((B ⊗ₖ Id)ᵀ * Xd * (A ⊗ₖ Id) + (D ⊗ₖ Id)ᵀ * (C ⊗ₖ Id))
        ((B ⊗ₖ Id)ᵀ * Xd * (B ⊗ₖ Id) + (D ⊗ₖ Id)ᵀ * (D ⊗ₖ Id) -
          (1 - ε) • (1 : Matrix (m × d) (m × d) ℝ)))).PosSemidef ∧
      (∀ (x : n × d → ℝ) (u : m × d → ℝ),
        ((A ⊗ₖ Id) *ᵥ x + (B ⊗ₖ Id) *ᵥ u) ⬝ᵥ (Xd *ᵥ ((A ⊗ₖ Id) *ᵥ x + (B ⊗ₖ Id) *ᵥ u)) -
          x ⬝ᵥ (Xd *ᵥ x) +
          ((C ⊗ₖ Id) *ᵥ x + (D ⊗ₖ Id) *ᵥ u) ⬝ᵥ ((C ⊗ₖ Id) *ᵥ x + (D ⊗ₖ Id) *ᵥ u) - u ⬝ᵥ u ≤
          -ε * (x ⬝ᵥ x + u ⬝ᵥ u)) := by
  intro Id Xd
  have hkyp' : (-(kypBlock A B C D X ε)).PosSemidef := by
    simpa [kypBlock_def, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hkyp
  obtain ⟨hXd_herm, hXd_pos, hXd_lo, hXd_hi, hXd_lmi⟩ :=
    kypBlock_kronecker_aux (d := d) hX_pos hX_lo hX_hi hkyp'
  have hXd_symm : Xd.IsSymm := isHermitian_iff_isSymm.mp hXd_herm
  have hXd_lmi' : (-(fromBlocks
      ((A ⊗ₖ Id)ᵀ * Xd * (A ⊗ₖ Id) - Xd + (C ⊗ₖ Id)ᵀ * (C ⊗ₖ Id) +
        ε • (1 : Matrix (n × d) (n × d) ℝ))
      ((A ⊗ₖ Id)ᵀ * Xd * (B ⊗ₖ Id) + (C ⊗ₖ Id)ᵀ * (D ⊗ₖ Id))
      ((B ⊗ₖ Id)ᵀ * Xd * (A ⊗ₖ Id) + (D ⊗ₖ Id)ᵀ * (C ⊗ₖ Id))
      ((B ⊗ₖ Id)ᵀ * Xd * (B ⊗ₖ Id) + (D ⊗ₖ Id)ᵀ * (D ⊗ₖ Id) -
        (1 - ε) • (1 : Matrix (m × d) (m × d) ℝ)))).PosSemidef := by
    simpa [kypBlock_def, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id]
      using hXd_lmi
  exact ⟨hXd_symm, hXd_pos, by simpa using hXd_lo, by simpa using hXd_hi, hXd_lmi',
    (real_kypBlock_posSemidef_iff (A ⊗ₖ Id) (B ⊗ₖ Id) (C ⊗ₖ Id) (D ⊗ₖ Id) hXd_symm ε).mp
      hXd_lmi'⟩

/-- **Kronecker-lifted complex discrete-time bounded real KYP corollary**: lifting a strict
complex KYP solution `X` of `(A, B, C, D)` by `⊗ₖ (1 : Matrix d d ℂ)` produces a strict KYP
solution for `(A ⊗ₖ 1, B ⊗ₖ 1, C ⊗ₖ 1, D ⊗ₖ 1)` with the same margin `ε` and Loewner bounds
independently of `d` (including empty `d`). -/
theorem discreteBoundedReal_kyp_complex_kronecker {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {C : Matrix p n ℂ} {D : Matrix p m ℂ}
    {X : Matrix n n ℂ} {ε ε₀ M_ub : ℝ}
    (hX_pos : X.PosDef) (hX_lo : (X - (ε₀ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hX_hi : ((M_ub : ℂ) • (1 : Matrix n n ℂ) - X).PosSemidef)
    (hkyp : (-(fromBlocks
      (Aᴴ * X * A - X + Cᴴ * C + (ε : ℂ) • (1 : Matrix n n ℂ)) (Aᴴ * X * B + Cᴴ * D)
      (Bᴴ * X * A + Dᴴ * C)
      (Bᴴ * X * B + Dᴴ * D - ((1 - ε : ℝ) : ℂ) • (1 : Matrix m m ℂ)))).PosSemidef) :
    let Id : Matrix d d ℂ := 1
    let Xd := X ⊗ₖ Id
    Xd.IsHermitian ∧ Xd.PosDef ∧
      (Xd - (ε₀ : ℂ) • (1 : Matrix (n × d) (n × d) ℂ)).PosSemidef ∧
      ((M_ub : ℂ) • (1 : Matrix (n × d) (n × d) ℂ) - Xd).PosSemidef ∧
      (-(fromBlocks
        ((A ⊗ₖ Id)ᴴ * Xd * (A ⊗ₖ Id) - Xd + (C ⊗ₖ Id)ᴴ * (C ⊗ₖ Id) +
          (ε : ℂ) • (1 : Matrix (n × d) (n × d) ℂ))
        ((A ⊗ₖ Id)ᴴ * Xd * (B ⊗ₖ Id) + (C ⊗ₖ Id)ᴴ * (D ⊗ₖ Id))
        ((B ⊗ₖ Id)ᴴ * Xd * (A ⊗ₖ Id) + (D ⊗ₖ Id)ᴴ * (C ⊗ₖ Id))
        ((B ⊗ₖ Id)ᴴ * Xd * (B ⊗ₖ Id) + (D ⊗ₖ Id)ᴴ * (D ⊗ₖ Id) -
          ((1 - ε : ℝ) : ℂ) • (1 : Matrix (m × d) (m × d) ℂ)))).PosSemidef ∧
      (∀ (x : n × d → ℂ) (u : m × d → ℂ),
        (star ((A ⊗ₖ Id) *ᵥ x + (B ⊗ₖ Id) *ᵥ u) ⬝ᵥ (Xd *ᵥ ((A ⊗ₖ Id) *ᵥ x + (B ⊗ₖ Id) *ᵥ u)) -
            star x ⬝ᵥ (Xd *ᵥ x) +
            star ((C ⊗ₖ Id) *ᵥ x + (D ⊗ₖ Id) *ᵥ u) ⬝ᵥ ((C ⊗ₖ Id) *ᵥ x + (D ⊗ₖ Id) *ᵥ u) -
            star u ⬝ᵥ u).re ≤
          -ε * (∑ i : n × d, ‖x i‖ ^ 2 + ∑ j : m × d, ‖u j‖ ^ 2)) := by
  intro Id Xd
  obtain ⟨hXd_herm, hXd_pos, hXd_lo, hXd_hi, hXd_lmi⟩ :=
    kypBlock_kronecker_aux (d := d) hX_pos hX_lo hX_hi hkyp
  exact ⟨hXd_herm, hXd_pos, hXd_lo, hXd_hi, hXd_lmi,
    (kypBlock_posSemidef_iff (A ⊗ₖ Id) (B ⊗ₖ Id) (C ⊗ₖ Id) (D ⊗ₖ Id) hXd_herm ε).mp hXd_lmi⟩

end ComplexAndKronecker

/-! ### Concrete `Fin 1` positive witness and boundary sharpness -/

section FinOneWitnesses

private lemma finOne_zero_transfer (c : ℝ) (θ : ℝ) :
    discreteTransferMatrix ((0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom)
        (((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofRealHom))
        ((0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom) θ =
      ((c : ℂ) * Complex.exp (-Complex.I * θ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom = 0 := by ext _ _; simp
  have hinv : (Complex.exp (Complex.I * θ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom)⁻¹ =
      (Complex.exp (-Complex.I * θ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [h0, sub_zero]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.exp_add]
    simp [mul_comm]
  have hB : (1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have hC : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofRealHom = (c : ℂ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [discreteTransferMatrix_def, hinv, hB, hC, h0, add_zero,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]

/-- **Positive `Fin 1` bounded-real witness**: for the scalar delay system `(A, B, C, D) =
(0, 1, 1/2, 0)` on `Fin 1`, `A` is Schur stable, `‖G(e^{iθ})‖_2 ≤ 1/2 < 1` everywhere, and
the explicit storage `X = (1/2) • 1` satisfies the strict KYP inequality and block LMI with
margin `ε = 1/4`. -/
theorem discreteBoundedReal_kyp_fin_one_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let X : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let ε : ℝ := 1 / 4
    A.IsSchurStable ∧
      (∀ (θ : ℝ) (u : Fin 1 → ℂ),
        ∑ i : Fin 1, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
            (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
          (1 / 2 : ℝ) ^ 2 * ∑ j : Fin 1, ‖u j‖ ^ 2) ∧
      X.IsSymm ∧ X.PosDef ∧ (X - ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      (-(fromBlocks
        (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Aᵀ * X * B + Cᵀ * D)
        (Bᵀ * X * A + Dᵀ * C)
        (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).PosSemidef ∧
      (∀ (x u : Fin 1 → ℝ),
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
          (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤ -ε * (x ⬝ᵥ x + u ⬝ᵥ u)) := by
  intro A B C D X ε
  have hX_symm : X.IsSymm := isSymm_one.smul (1 / 2 : ℝ)
  have hX_lo : (X - ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    rw [show X - ε • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      dsimp only [X, ε]; rw [← sub_smul]; norm_num]
    exact (PosDef.one.smul (by norm_num)).posSemidef
  have hG : ∀ (θ : ℝ) (u : Fin 1 → ℂ),
      ∑ i : Fin 1, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 * ∑ j : Fin 1, ‖u j‖ ^ 2 := fun θ u ↦ by
    rw [finOne_zero_transfer (1 / 2 : ℝ) θ, smul_mulVec, one_mulVec]
    have hexp_norm : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
      rw [show -Complex.I * θ = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, norm_mul, norm_div,
      norm_one, Complex.norm_ofNat, hexp_norm, mul_one]
    ring_nf; exact le_rfl
  have htraj : ∀ (x u : Fin 1 → ℝ),
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
        (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤ -ε * (x ⬝ᵥ x + u ⬝ᵥ u) := by
    intro x u
    simp only [A, B, C, D, X, ε, zero_mulVec, zero_add, one_mulVec, smul_mulVec,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, add_zero]
    linarith [show 0 ≤ x ⬝ᵥ x by simpa using dotProduct_self_star_nonneg x,
      show 0 ≤ u ⬝ᵥ u by simpa using dotProduct_self_star_nonneg u]
  exact ⟨isSchurStable_zero, hG, hX_symm, PosDef.one.smul (by norm_num), hX_lo,
    (real_kypBlock_posSemidef_iff A B C D hX_symm ε).mpr htraj, htraj⟩

/-- **Boundary sharpness on `Fin 1`**: for `(A, B, C, D) = (0, 1, 1, 0)`, `A` is Schur stable
and `‖G(e^{iθ})‖_2 ≤ 1` (`γ = 1`), yet NO matrix `X : Matrix (Fin 1) (Fin 1) ℝ` and NO `ε > 0`
can satisfy the strict bounded-real KYP inequality. -/
theorem not_discreteBoundedReal_kyp_fin_one_sharpness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    A.IsSchurStable ∧
      (∀ (θ : ℝ) (u : Fin 1 → ℂ),
        ∑ i : Fin 1, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
            (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
          1 ^ 2 * ∑ j : Fin 1, ‖u j‖ ^ 2) ∧
      ¬ ∃ (ε : ℝ) (X : Matrix (Fin 1) (Fin 1) ℝ), 0 < ε ∧
          ∀ (x u : Fin 1 → ℝ),
            (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
              (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤ -ε * (x ⬝ᵥ x + u ⬝ᵥ u) := by
  intro A B C D
  refine ⟨isSchurStable_zero, fun θ u ↦ ?_, ?_⟩
  · have hG_eq := finOne_zero_transfer 1 θ
    simp only [one_smul, Complex.ofReal_one, one_mul, neg_mul] at hG_eq
    rw [hG_eq, smul_mulVec, one_mulVec]
    have hexp_norm : ‖Complex.exp (-(Complex.I * θ))‖ = 1 := by
      rw [show -(Complex.I * θ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp [hexp_norm]
  · rintro ⟨ε, X, hε, h⟩
    have h1 := h (fun _ ↦ 1) (fun _ ↦ 1)
    simp only [A, B, C, D, zero_mulVec, zero_add, one_mulVec, add_zero, sub_self] at h1
    have hdot : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [dotProduct]
    rw [hdot] at h1; linarith

end FinOneWitnesses

end Matrix
