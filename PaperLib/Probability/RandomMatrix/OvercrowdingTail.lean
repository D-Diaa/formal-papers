/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicCounting
public import PaperLib.Probability.RandomMatrix.NoGapsDelocalization

import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Unconditional Microscopic Singular-Value Overcrowding Tails

This module proves the unconditional (under standard Lean axioms) microscopic singular-value
overcrowding tail and
inverse singular-value upper tail (`\label{thm:rmt-microscopic-distortion}`(i),
`\label{cl:ESY-other-direction}`) for real symmetric sub-Gaussian random matrices `A ~ Sym_n(μ)`.
Combining Rudelson--Vershynin no-gaps approximate-eigenvector delocalization at fraction
`c₁ = 1 / 4` (`PaperLib.Probability.RandomMatrix.NoGapsDelocalization`) with Cauchy interlacing,
Schur-complement diagonal resolvent bounds, sub-Gaussian fiber quadratic-form concentration
(`HasColEntryLaw.measureReal_schurDiag_gt_le`), and Markov's inequality across rows yields
exponential `exp(-c * k)` (hence `exp(-c * √k)`) bounds uniformly across `1 ≤ k ≤ n`.

## Main declarations

* `ProbabilityTheory.HasSymmEntryLaw.measureReal_singularValues_sub_le_exp_neg_mul`,
  `ProbabilityTheory.HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond`:
  unconditional `C * exp(-(c * k))` and `C * exp(-(c * √k))` overcrowding tails (`1 ≤ k ≤ n`).
* `ProbabilityTheory.HasSymmEntryLaw.measureReal_inv_singularValues_ge_uncond`,
  `ProbabilityTheory.HasSymmEntryLaw.measureReal_inv_singularValues_ge_of_pos_dim`:
  unconditional `C * exp(-(c * √k))` upper tails for `σ_{k-1}(A⁻¹)`.
* `ProbabilityTheory.exists_nontrivial_overcrowding_tail_witness`,
  `ProbabilityTheory.rademacher_symm_overcrowding_witness`,
  `ProbabilityTheory.gaussian_symm_overcrowding_witness`,
  `ProbabilityTheory.zero_matrix_overcrowding_counterexample`: witnesses and sharpness.
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Deterministic spectral mass, Cauchy interlacing, and Schur resolvent bounds -/

section DeterministicOvercrowding

open Complex MeasureTheory

private lemma isHermitian_map_ofReal_symm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) : (B.map Complex.ofReal).IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, hB.apply a b]

private lemma mul_sqrt_div_mul_eq {k n : ℕ} (hn : (0 : ℝ) < n) {C : ℝ} (hC : 0 < C) :
    ((k : ℝ) / (C * n)) * Real.sqrt n = k / (C * Real.sqrt n) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  apply mul_right_cancel₀ hsq.ne'
  calc (k : ℝ) / (C * n) * Real.sqrt n * Real.sqrt n
      = (k : ℝ) / (C * n) * (Real.sqrt n * Real.sqrt n) := by ring
    _ = (k : ℝ) / C := by rw [Real.mul_self_sqrt hn.le]; field_simp [hn.ne', hC.ne']
    _ = (k : ℝ) / (C * Real.sqrt n) * Real.sqrt n := by field_simp [hsq.ne', hC.ne']

private lemma card_eigenvalues_abs_lt_eq_card_singularValues_lt {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (t : ℝ) :
    (Finset.filter (fun a : Fin n ↦
        |(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues a| < t) Finset.univ).card =
      (Finset.filter (fun i : Fin n ↦ M.toEuclideanLin.singularValues i < t)
        Finset.univ).card := by
  rw [← hM.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt t]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩) <;>
  · rw [Finset.mem_filter] at *
    exact ⟨Finset.mem_univ _, by simpa [e, Matrix.IsHermitian.eigenvalues] using ‹_ ∧ _›.2⟩

private lemma eigenvectorUnitary_col_props {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (a : Fin n) :
    let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    let U : Matrix (Fin n) (Fin n) ℝ := hMH.eigenvectorUnitary
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ U i a)
    ‖u‖ = 1 ∧
      ‖(M - (hMH.eigenvalues a) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u‖ = 0 := by
  intro hMH U u
  have hUtU : star U * U = 1 := Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hcol_sq : ∑ i : Fin n, (U i a) ^ 2 = 1 := by
    have hdiag := congrFun (congrFun hUtU a) a
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply,
      Matrix.one_apply_eq] at hdiag
    simpa only [sq] using hdiag
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [u, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hcol_sq
    nlinarith [norm_nonneg u]
  have hMU : M * U = U * Matrix.diagonal hMH.eigenvalues := by
    have hspec := hMH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
    change M = U * Matrix.diagonal hMH.eigenvalues * star U at hspec
    calc M * U = U * Matrix.diagonal hMH.eigenvalues * (star U * U) := by
          (conv_lhs => rw [hspec]); simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hMH.eigenvalues := by rw [hUtU, Matrix.mul_one]
  have hshift_zero :
      (M - (hMH.eigenvalues a) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u = 0 := by
    apply WithLp.ofLp_injective 2; ext i
    have hentry := congrFun (congrFun hMU i) a
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hentry
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, WithLp.ofLp_zero, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      u, WithLp.ofLp_toLp]
    change (∑ j : Fin n, M i j * U j a) - hMH.eigenvalues a * U i a = 0; linarith
  exact ⟨hu_norm, by rw [hshift_zero, norm_zero]⟩

private lemma im_scaled_resolvent_diag_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {η : ℝ} (hη : 0 < η) (i : Fin n) :
    let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    let U : Matrix (Fin n) (Fin n) ℝ := hMH.eigenvectorUnitary
    let H : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt n)⁻¹ • M
    ((((H.map Complex.ofReal) -
        (((η : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)))⁻¹) i i).im =
      ∑ a : Fin n,
        (U i a) ^ 2 * (η / (((Real.sqrt n)⁻¹ * hMH.eigenvalues a) ^ 2 + η ^ 2)) := by
  intro hMH U H
  let Uℂ : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  let Utℂ : Matrix (Fin n) (Fin n) ℂ := (star U).map Complex.ofReal
  have hmap_mul (X Y : Matrix (Fin n) (Fin n) ℝ) :
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
    ext a b; simp [Matrix.mul_apply]
  have hU_Ut : Uℂ * Utℂ = 1 := by
    rw [← hmap_mul, show U * star U = 1 from Unitary.coe_mul_star_self hMH.eigenvectorUnitary]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hUt_U : Utℂ * Uℂ = 1 := by
    rw [← hmap_mul, show star U * U = 1 from Unitary.coe_star_mul_self hMH.eigenvectorUnitary]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  let μe : Fin n → ℝ := fun a ↦ (Real.sqrt n)⁻¹ * hMH.eigenvalues a
  have hH_eq : H = U * Matrix.diagonal μe * star U := by
    have hspec := hMH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
    change M = U * Matrix.diagonal hMH.eigenvalues * star U at hspec
    calc H = (Real.sqrt n)⁻¹ • (U * Matrix.diagonal hMH.eigenvalues * star U) :=
          congrArg ((Real.sqrt n)⁻¹ • ·) hspec
      _ = U * Matrix.diagonal μe * star U := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2
          ext a b; by_cases hab : a = b <;> simp [hab, μe]
  have hH_map : H.map Complex.ofReal = Uℂ * Matrix.diagonal (fun a ↦ (μe a : ℂ)) * Utℂ := by
    rw [hH_eq, hmap_mul, hmap_mul]; congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  let z : ℂ := (η : ℂ) * Complex.I
  have hne (a : Fin n) : (μe a : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [z, hη.ne'] at this
  have hres : (H.map Complex.ofReal - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      Uℂ * Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹) * Utℂ := by
    refine Matrix.inv_eq_right_inv ?_
    have hz1 : z • (1 : Matrix (Fin n) (Fin n) ℂ) = Uℂ * Matrix.diagonal (fun _ ↦ z) * Utℂ := by
      rw [show Matrix.diagonal (fun _ : Fin n ↦ z) = z • 1 by
        ext a b; by_cases hab : a = b <;> simp [hab],
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_Ut]
    rw [hH_map, hz1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    calc Uℂ * Matrix.diagonal (fun a ↦ (μe a : ℂ) - z) * Utℂ *
            (Uℂ * Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹) * Utℂ)
        = Uℂ * (Matrix.diagonal (fun a ↦ (μe a : ℂ) - z) *
            Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹)) * Utℂ := by
          have h1 : Uℂ * Matrix.diagonal (fun a ↦ (μe a : ℂ) - z) * Utℂ *
              (Uℂ * Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹) * Utℂ) =
              Uℂ * Matrix.diagonal (fun a ↦ (μe a : ℂ) - z) * (Utℂ * Uℂ) *
                Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹) * Utℂ := by
            simp only [Matrix.mul_assoc]
          rw [h1, hUt_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd1 : (Matrix.diagonal fun a : Fin n ↦
              ((μe a : ℂ) - z) * ((μe a : ℂ) - z)⁻¹) = 1 := by
            convert Matrix.diagonal_one using 2; ext a; exact mul_inv_cancel₀ (hne a)
          rw [hd1, Matrix.mul_one, hU_Ut]
  change ((H.map Complex.ofReal - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ i i).im = _
  rw [hres]
  have hentry : (Uℂ * Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹) * Utℂ) i i =
      ∑ a : Fin n, (((U i a) ^ 2 : ℝ) : ℂ) * ((μe a : ℂ) - z)⁻¹ := by
    rw [show Uℂ * Matrix.diagonal (fun a ↦ ((μe a : ℂ) - z)⁻¹) =
        Matrix.of fun r a ↦ Uℂ r a * ((μe a : ℂ) - z)⁻¹ by
        ext r a; simp [Matrix.mul_diagonal], Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.of_apply, Uℂ, Utℂ, Matrix.map_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply]; push_cast; ring
  rw [hentry, Complex.im_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.im_ofReal_mul]; congr 1
  have him : ((μe a : ℂ) - z).im = -η := by simp [z]
  have hnsq : Complex.normSq ((μe a : ℂ) - z) = μe a ^ 2 + η ^ 2 := by
    rw [Complex.normSq_apply, show ((μe a : ℂ) - z).re = μe a by simp [z], him]; ring
  rw [Complex.inv_im, him, hnsq, neg_neg]

private lemma norm_resolvent_diag_le_inv_add_im_schur {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hH : H.IsSymm) (i : Fin (d + 1))
    {η : ℝ} (hη : 0 < η) :
    let z : ℂ := (η : ℂ) * Complex.I
    let G := ((H.map Complex.ofReal) - z • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))⁻¹
    let G_min := (((H.submatrix i.succAbove i.succAbove).map Complex.ofReal) -
      z • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹
    let Q_i : ℂ := star (fun j : Fin d ↦ (H (i.succAbove j) i : ℂ)) ⬝ᵥ
      (G_min *ᵥ fun j : Fin d ↦ (H (i.succAbove j) i : ℂ))
    0 ≤ Q_i.im ∧ ‖G i i‖ ≤ (η + Q_i.im)⁻¹ := by
  intro z G G_min Q_i
  have hH_herm : (H.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_symm hH
  let B_ℂ : Matrix (Fin d) (Fin d) ℂ := (H.submatrix i.succAbove i.succAbove).map Complex.ofReal
  have hB_herm : B_ℂ.IsHermitian := isHermitian_map_ofReal_symm (hH.submatrix _)
  have hunit : IsUnit (B_ℂ - z • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    hB_herm.isUnit_sub_smul_one_of_im_ne_zero (by simp [z, hη.ne'])
  let v : Fin d → ℂ := fun j ↦ (H (i.succAbove j) i : ℂ)
  let u : Fin d → ℂ := G_min *ᵥ v
  have hv_eq : v = (B_ℂ - z • 1) *ᵥ u := by
    dsimp only [u, G_min, B_ℂ]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hQ_im : 0 ≤ Q_i.im := by
    have hQ_eq : Q_i = star ((B_ℂ - z • 1) *ᵥ u) ⬝ᵥ u := by change star v ⬝ᵥ u = _; rw [hv_eq]
    have hself_im : (star (B_ℂ *ᵥ u) ⬝ᵥ u).im = 0 := by
      have hconj : star (star (B_ℂ *ᵥ u) ⬝ᵥ u) = star (B_ℂ *ᵥ u) ⬝ᵥ u := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have h := congrFun (congrFun hB_herm.eq b) a; simp only [Matrix.conjTranspose_apply] at h
        rw [h]; ring
      have him := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hnorm_im : (star (z • u) ⬝ᵥ u).im = -η * ∑ j : Fin d, ‖u j‖ ^ 2 := by
      simp only [z, dotProduct, Pi.smul_apply, Pi.star_apply, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, smul_eq_mul, Complex.im_sum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hu2 : (starRingEnd ℂ) (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_assoc, hu2, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
      rw [show ((η : ℂ) * -Complex.I).im = -η by simp]
    have hsub_dot : star ((B_ℂ - z • 1) *ᵥ u) ⬝ᵥ u = star (B_ℂ *ᵥ u) ⬝ᵥ u - star (z • u) ⬝ᵥ u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, star_sub, sub_dotProduct]
    rw [hQ_eq, hsub_dot, Complex.sub_im, hself_im, hnorm_im]
    linarith [mul_nonneg hη.le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖u j‖)]
  have hs := submatrix_succAbove_resolvent_eq (H.map Complex.ofReal) hH_herm
    (z := z) (by simpa [z] using hη) i
  have hmap_sub : (H.submatrix i.succAbove i.succAbove).map Complex.ofReal =
      (H.map Complex.ofReal).submatrix i.succAbove i.succAbove := rfl
  have hfluct_eq : (H.map Complex.ofReal).schurFluctuation 1 z i =
      (H i i : ℂ) - Q_i + (((d + 1 : ℕ) : ℂ)⁻¹) * G.trace := by
    rw [Matrix.schurFluctuation_def, Fintype.card_fin]
    have hq_sub : Q_i = star (fun a : {a // a ≠ i} ↦ (H.map Complex.ofReal) a.1 i) ⬝ᵥ
        ((((H.map Complex.ofReal).submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
          z • 1)⁻¹ *ᵥ fun a : {a // a ≠ i} ↦ (H.map Complex.ofReal) a.1 i) := by
      dsimp only [Q_i, G_min]; rw [hmap_sub]; exact hs.2
    rw [← hq_sub]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Matrix.map_apply, G]; ring
  have hGii_eq : G i i = ((H i i : ℂ) - z - Q_i)⁻¹ := by
    have h1 := hH_herm.inv_sub_smul_one_apply_self_eq_schurFluctuation 1
      (z := z) (by simp [z, hη.ne']) i
    rw [Fintype.card_fin, NNReal.coe_one, Complex.ofReal_one, one_mul] at h1
    change G i i = ((H.map Complex.ofReal).schurFluctuation 1 z i - z -
      (((d + 1 : ℕ) : ℂ)⁻¹) * G.trace)⁻¹ at h1
    rw [h1, hfluct_eq]; congr 1; ring
  refine ⟨hQ_im, ?_⟩
  rw [hGii_eq, norm_inv]
  refine inv_anti₀ (by linarith) ?_
  have him : η + Q_i.im = |((H i i : ℂ) - z - Q_i).im| := by
    rw [show ((H i i : ℂ) - z - Q_i).im = -(η + Q_i.im) by simp [z]; ring, abs_neg,
      abs_of_pos (by linarith)]
  exact him.trans_le (Complex.abs_im_le_norm _)

private lemma card_minor_singularValues_lt_ge {d k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ d + 1)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hM : M.IsSymm) {C_thr : ℝ} (hC1 : 1 ≤ C_thr)
    (hsing : M.toEuclideanLin.singularValues ((d + 1) - k) ≤
      k / (C_thr * Real.sqrt (d + 1 : ℕ))) (i : Fin (d + 1)) :
    let n : ℕ := d + 1
    let η : ℝ := (k : ℝ) / (C_thr * n)
    let s : ℝ := 2 * η
    (n : ℝ) * s / 32 ≤
      ((Finset.filter (fun j : Fin d ↦
        ((Real.sqrt n)⁻¹ • M.submatrix i.succAbove i.succAbove).toEuclideanLin.singularValues j < s)
        Finset.univ).card : ℝ) := by
  intro n η s
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C_thr := zero_lt_one.trans_le hC1
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let H : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt n)⁻¹ • M
  have hH_symm : H.IsSymm := by ext a b; simp [H, hM.apply a b]
  have hη_sqrt : η * Real.sqrt n = k / (C_thr * Real.sqrt n) := mul_sqrt_div_mul_eq hn_pos hC_pos
  have hsv_H : H.toEuclideanLin.singularValues (n - k) < s := by
    rw [show H.toEuclideanLin = (Real.sqrt n)⁻¹ • M.toEuclideanLin from map_smul _ _ _,
      LinearMap.singularValues_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hle := mul_le_mul_of_nonneg_left (hsing.trans_eq hη_sqrt.symm)
      (inv_nonneg.mpr hsqrt_pos.le)
    rw [← mul_assoc, mul_comm (Real.sqrt n)⁻¹ η, mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne',
      mul_one] at hle
    exact hle.trans_lt (by dsimp only [s]; linarith)
  set cH : ℕ := (Finset.filter (fun j : Fin n ↦ H.toEuclideanLin.singularValues j < s)
    Finset.univ).card
  have hk_H : k ≤ cH := (Matrix.singularValues_sub_lt_iff_le_card (by omega) hkn H s).mp hsv_H
  have hinter := hH_symm.card_singularValues_lt_le_succAbove_add_one i s
  have hsub_eq : H.submatrix i.succAbove i.succAbove =
      (Real.sqrt n)⁻¹ • M.submatrix i.succAbove i.succAbove := by ext a b; rfl
  rw [hsub_eq] at hinter
  set cMin : ℕ := (Finset.filter (fun j : Fin d ↦
    ((Real.sqrt n)⁻¹ • M.submatrix i.succAbove i.succAbove).toEuclideanLin.singularValues j < s)
    Finset.univ).card
  have hcH_le : cH ≤ cMin + 1 := hinter
  have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (cMin : ℝ) := Nat.cast_le.mpr (by omega)
  have hns_eq : (n : ℝ) * s / 32 = (k : ℝ) / (16 * C_thr) := by
    dsimp only [s, η]; field_simp [hn_pos.ne', hC_pos.ne']; ring
  have hk2_r : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk2
  have hkm1_r : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hle1 : (k : ℝ) / (16 * C_thr) ≤ (k : ℝ) / 16 :=
    div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
  linarith

private lemma card_large_schurDiag_ge_three_quarters {d k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ d + 1) {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hM : M.IsSymm)
    {c₂ C_op C_thr : ℝ} (hc₂ : 0 < c₂) (hCop : 0 < C_op) (hC1 : 1 ≤ C_thr)
    (hC_op : 2 / C_op ≤ C_thr) (hC_c4 : 4096 / (c₂ * (1 / 4 : ℝ)) ^ 12 ≤ C_thr)
    (hsing : M.toEuclideanLin.singularValues ((d + 1) - k) ≤
      k / (C_thr * Real.sqrt (d + 1 : ℕ)))
    (hdeloc : ¬ ∃ (v : EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ) (J : Finset (Fin (d + 1))),
      ‖v‖ = 1 ∧ |lam| ≤ C_op * Real.sqrt (d + 1 : ℕ) ∧
      ‖(M - lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).toEuclideanLin v‖ ≤
        (c₂ * (1 / 4 : ℝ)) ^ 7 * Real.sqrt (d + 1 : ℕ) ∧
      (1 / 4 : ℝ) * (d + 1 : ℕ) ≤ (J.card : ℝ) ∧
      ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * (1 / 4 : ℝ)) ^ 12) :
    let n : ℕ := d + 1
    let η : ℝ := (k : ℝ) / (C_thr * n)
    let s : ℝ := 2 * η
    (3 / 4 : ℝ) * n ≤
      ((Finset.filter (fun i : Fin n ↦
        128 * (s / η) <
          (η + (star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * M (i.succAbove j) i : ℝ) : ℂ)) ⬝ᵥ
            ((((((Real.sqrt n)⁻¹ • M.submatrix i.succAbove i.succAbove).map Complex.ofReal) -
              (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
              fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * M (i.succAbove j) i : ℝ) : ℂ))).im)⁻¹)
        Finset.univ).card : ℝ) := by
  intro n η s
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C_thr := zero_lt_one.trans_le hC1
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let H : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt n)⁻¹ • M
  have hH_symm : H.IsSymm := by ext a b; simp [H, hM.apply a b]
  have hη_sqrt : η * Real.sqrt n = k / (C_thr * Real.sqrt n) := mul_sqrt_div_mul_eq hn_pos hC_pos
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin n) (Fin n) ℝ := hMH.eigenvectorUnitary
  let c₄ : ℝ := (c₂ * (1 / 4 : ℝ)) ^ 12
  have hc₄_pos : 0 < c₄ := by dsimp only [c₄]; positivity
  let t : ℝ := (3 / 2 : ℝ) * (k / (C_thr * Real.sqrt n))
  have ht_gt : k / (C_thr * Real.sqrt n) < t := by
    dsimp only [t]; linarith [show 0 < k / (C_thr * Real.sqrt n) by positivity]
  have ht_op : t ≤ C_op * Real.sqrt n := by
    have hkn_r : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    have h1 : (k : ℝ) / (C_thr * Real.sqrt n) ≤ Real.sqrt n / C_thr := by
      rw [div_le_div_iff₀ (mul_pos hC_pos hsqrt_pos) hC_pos]
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    have h2 : (3 / 2 : ℝ) / C_thr ≤ C_op := by
      rw [div_le_iff₀ hC_pos]; linarith [(div_le_iff₀ hCop).mp hC_op]
    calc t ≤ (3 / 2 : ℝ) * (Real.sqrt n / C_thr) := by dsimp only [t]; gcongr
      _ = ((3 / 2 : ℝ) / C_thr) * Real.sqrt n := by ring
      _ ≤ C_op * Real.sqrt n := mul_le_mul_of_nonneg_right h2 hsqrt_pos.le
  let S_low : Finset (Fin n) := Finset.filter (fun a : Fin n ↦ |hMH.eigenvalues a| < t) Finset.univ
  have hS_card : k ≤ S_low.card := by
    dsimp only [S_low]; rw [card_eigenvalues_abs_lt_eq_card_singularValues_lt hM t]
    exact (Matrix.singularValues_sub_lt_iff_le_card (by omega) hkn M t).mp (hsing.trans_lt ht_gt)
  let w : Fin n → ℝ := fun i ↦ ∑ a ∈ S_low, (U i a) ^ 2
  have hw_sub (J : Finset (Fin n)) (hJ : (1 / 4 : ℝ) * n ≤ (J.card : ℝ)) :
      c₄ * k ≤ ∑ j ∈ J, w j := by
    have ha_ge (a : Fin n) (ha : a ∈ S_low) : c₄ ≤ ∑ j ∈ J, (U j a) ^ 2 := by
      by_contra hlt; push Not at hlt
      obtain ⟨hu_norm, hu_eig⟩ := eigenvectorUnitary_col_props hM a
      exact hdeloc ⟨WithLp.toLp 2 (fun i ↦ U i a), hMH.eigenvalues a, J, hu_norm,
        (Finset.mem_filter.mp ha).2.le.trans ht_op, hu_eig.trans_le (by positivity), hJ, hlt⟩
    calc c₄ * k ≤ c₄ * (S_low.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_card) hc₄_pos.le
      _ = ∑ _a ∈ S_low, c₄ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S_low, ∑ j ∈ J, (U j a) ^ 2 := Finset.sum_le_sum ha_ge
      _ = ∑ j ∈ J, w j := Finset.sum_comm
  let Heavy : Finset (Fin n) :=
    Finset.filter (fun i : Fin n ↦ (c₄ / 2) * (k : ℝ) / n ≤ w i) Finset.univ
  have hHeavy_card : (3 / 4 : ℝ) * n ≤ (Heavy.card : ℝ) := by
    by_contra hlt; push Not at hlt
    let J : Finset (Fin n) := Heavyᶜ
    have hJ_gt : (1 / 4 : ℝ) * n < (J.card : ℝ) := by
      have hsum : (Heavy.card : ℝ) + (J.card : ℝ) = n := by
        exact_mod_cast (Finset.card_add_card_compl Heavy).trans (Fintype.card_fin n)
      linarith
    have hJ_ne : J.Nonempty := Finset.card_pos.mp
      ((Nat.cast_pos (α := ℝ)).mp ((by positivity : 0 < (1 / 4 : ℝ) * n).trans hJ_gt))
    have hhi : ∑ j ∈ J, w j < ∑ _j ∈ J, ((c₄ / 2) * (k : ℝ) / n) :=
      Finset.sum_lt_sum_of_nonempty hJ_ne fun j hj ↦ by simpa [Heavy] using Finset.mem_compl.mp hj
    rw [Finset.sum_const, nsmul_eq_mul] at hhi
    have hJ_le_n : (J.card : ℝ) ≤ n := by
      exact_mod_cast J.card_le_univ.trans_eq (Fintype.card_fin n)
    have hup : (J.card : ℝ) * ((c₄ / 2) * (k : ℝ) / n) ≤ (c₄ / 2) * k :=
      (mul_le_mul_of_nonneg_right hJ_le_n (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
    linarith [hw_sub J hJ_gt.le, mul_pos hc₄_pos hk_pos]
  refine hHeavy_card.trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
  simp only [Heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  let G := ((H.map Complex.ofReal) -
    (((η : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)))⁻¹
  have him_ge : w i / (4 * η) ≤ (G i i).im := by
    change _ ≤ ((((H.map Complex.ofReal) - (((η : ℂ) * Complex.I) • 1))⁻¹) i i).im
    rw [im_scaled_resolvent_diag_eq hM hη_pos i]
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := S_low) fun a ↦ by positivity)
    rw [show w i / (4 * η) = ∑ a ∈ S_low, (U i a) ^ 2 * (1 / (4 * η)) by
      dsimp only [w]; rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have ha_lt : |hMH.eigenvalues a| < (3 / 2 : ℝ) * (η * Real.sqrt n) := by
      have h1 := (Finset.mem_filter.mp ha).2; dsimp only [t] at h1; rwa [← hη_sqrt] at h1
    have hμ_abs : |(Real.sqrt n)⁻¹ * hMH.eigenvalues a| < (3 / 2 : ℝ) * η := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
      exact (mul_lt_mul_of_pos_left ha_lt (inv_pos.mpr hsqrt_pos)).trans_eq
        (by field_simp [hsqrt_pos.ne'])
    have hμ_sq : ((Real.sqrt n)⁻¹ * hMH.eigenvalues a) ^ 2 ≤ 3 * η ^ 2 := by
      have h1 := pow_lt_pow_left₀ hμ_abs (abs_nonneg _) two_ne_zero; rw [sq_abs] at h1; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hw_div : 512 ≤ w i / (4 * η) := by
    have h1 : (c₄ / 2 * (k : ℝ) / n) / (4 * η) = c₄ * C_thr / 8 := by
      dsimp only [η]; field_simp [hn_pos.ne', hk_pos.ne', hC_pos.ne']; ring
    have h2 : 4096 ≤ c₄ * C_thr := by linarith [(div_le_iff₀ hc₄_pos).mp hC_c4]
    exact (by rw [h1]; linarith : (512 : ℝ) ≤ (c₄ / 2 * (k : ℝ) / n) / (4 * η)).trans
      (div_le_div_of_nonneg_right hi (by positivity))
  have hG_norm : 512 ≤ ‖G i i‖ :=
    (hw_div.trans him_ge).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hschur := (norm_resolvent_diag_le_inv_add_im_schur hH_symm i hη_pos).2
  have hsub_H : H.submatrix i.succAbove i.succAbove =
      (Real.sqrt n)⁻¹ • M.submatrix i.succAbove i.succAbove := by ext a b; rfl
  have hcol_H : (fun j : Fin d ↦ (H (i.succAbove j) i : ℂ)) =
      fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * M (i.succAbove j) i : ℝ) : ℂ) := by ext j; simp [H]
  change ‖G i i‖ ≤ _ at hschur; rw [hsub_H, hcol_H] at hschur
  have h256 : 128 * (s / η) = 256 := by dsimp only [s]; field_simp [hη_pos.ne']; norm_num
  linarith

end DeterministicOvercrowding

/-! ### 2. Single-row Schur conditioning and Markov row aggregation -/

section ProbabilisticRowBound

open Complex MeasureTheory

private lemma measurable_matrix_entry_fin {d : ℕ} {α : Type*} [MeasurableSpace α] (a b : Fin d) :
    Measurable (fun M : Matrix (Fin d) (Fin d) α ↦ M a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private lemma measurable_inv_matrix_complex_fin {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private def minorLowEvent (d n : ℕ) (s : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {y | y.IsSymm ∧ (n : ℝ) * s / 32 ≤
    ((Finset.filter (fun j : Fin d ↦
      ((Real.sqrt n)⁻¹ • y).toEuclideanLin.singularValues j < s) Finset.univ).card : ℝ)}

private def schurDiagLargePair (d n : ℕ) (η s : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :=
  {p | 128 * (s / η) <
    (η + (star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
      ((((((Real.sqrt n)⁻¹ • p.1).map Complex.ofReal) -
        (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
        fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ))).im)⁻¹}

private def rowSchurBad {Ω : Type*} {d : ℕ}
    (A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η s : ℝ) (i : Fin (d + 1)) : Set Ω :=
  {ω | (A ω).submatrix i.succAbove i.succAbove ∈ minorLowEvent d (d + 1) s ∧
    ((A ω).submatrix i.succAbove i.succAbove, fun j : Fin d ↦ A ω (i.succAbove j) i) ∈
      schurDiagLargePair d (d + 1) η s}

private lemma measurableSet_minorLowEvent (d n : ℕ) (s : ℝ) :
    MeasurableSet (minorLowEvent d n s) := by
  have hsym : MeasurableSet {y : Matrix (Fin d) (Fin d) ℝ | y.IsSymm} := by
    rw [show {y : Matrix (Fin d) (Fin d) ℝ | y.IsSymm} = ⋂ a : Fin d, ⋂ b : Fin d,
        {y : Matrix (Fin d) (Fin d) ℝ | y a b = y b a} from by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h a b ↦ (h.apply a b).symm, fun h ↦ by ext a b; exact (h a b).symm⟩]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_eq_fun (measurable_matrix_entry_fin a b) (measurable_matrix_entry_fin b a)
  have hcard_eq : (fun y : Matrix (Fin d) (Fin d) ℝ ↦
      ((Finset.filter (fun j : Fin d ↦
        ((Real.sqrt n)⁻¹ • y).toEuclideanLin.singularValues j < s) Finset.univ).card : ℝ)) =
      fun y ↦ ∑ j : Fin d,
        if ((Real.sqrt n)⁻¹ • y).toEuclideanLin.singularValues j < s then (1 : ℝ) else 0 := by
    ext y; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_meas : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦
      ((Finset.filter (fun j : Fin d ↦
        ((Real.sqrt n)⁻¹ • y).toEuclideanLin.singularValues j < s) Finset.univ).card : ℝ)) := by
    rw [hcard_eq]
    have hsmul : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt n)⁻¹ • y) :=
      measurable_id.const_smul (Real.sqrt n)⁻¹
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hsv := (Matrix.measurable_singularValues_apply j.val).comp hsmul
    exact measurable_const.ite (measurableSet_lt hsv measurable_const) measurable_const
  exact hsym.inter (measurableSet_le measurable_const hcard_meas)

private lemma measurableSet_schurDiagLargePair (d n : ℕ) (η s : ℝ) :
    MeasurableSet (schurDiagLargePair d n η s) := by
  have hinv : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      ((((Real.sqrt n)⁻¹ • p.1).map Complex.ofReal) -
        (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) :=
    measurable_inv_matrix_complex_fin.comp ((measurable_pi_iff.mpr fun a ↦
      measurable_pi_iff.mpr fun b ↦ Complex.continuous_ofReal.measurable.comp
        ((measurable_matrix_entry_fin a b).comp
          (measurable_fst.const_smul (Real.sqrt n)⁻¹))).sub measurable_const)
  have hv (j : Fin d) : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
  have hdot : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
        ((((((Real.sqrt n)⁻¹ • p.1).map Complex.ofReal) -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
          fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (continuous_star.measurable.comp (hv a)).mul
        (Finset.measurable_sum Finset.univ fun b _ ↦
          ((measurable_matrix_entry_fin a b).comp hinv).mul (hv b))
  exact measurableSet_lt measurable_const
    ((measurable_const.add (Complex.continuous_im.measurable.comp hdot)).inv)

private lemma measurableSet_rowSchurBad {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hA : HasSymmEntryLaw A μ P) (η s : ℝ) (i : Fin (d + 1)) :
    MeasurableSet (rowSchurBad A η s i) := by
  obtain ⟨hY, hZ, _⟩ := hA.submatrix_principal i
  exact (hY.measurable (measurableSet_minorLowEvent d (d + 1) s)).inter
    ((hY.measurable.prodMk hZ.measurable) (measurableSet_schurDiagLargePair d (d + 1) η s))

private lemma measureReal_rowSchurBad_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {η s : ℝ} (hη : 0 < η) (hηs : η ≤ s) (hns : 32 ≤ ((d + 1 : ℕ) : ℝ) * s)
    (i : Fin (d + 1)) :
    P.real (rowSchurBad A η s i) ≤
      2 * Real.exp (-(1 / (132096 * (32 * B ^ 2) ^ 2)) * (((d + 1 : ℕ) : ℝ) * s)) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  obtain ⟨hY_law, hZ_law, hind⟩ := hA.submatrix_principal i
  refine hind.measureReal_inter_le hY_law.measurable hZ_law.measurable
    (measurableSet_minorLowEvent d (d + 1) s) (measurableSet_schurDiagLargePair d (d + 1) η s)
    (by positivity) fun y hy ↦ ?_
  have hy_symm : ((Real.sqrt (d + 1 : ℕ))⁻¹ • y).IsSymm := by ext a b; simp [hy.1.apply a b]
  exact HasColEntryLaw.measureReal_schurDiag_gt_le (n := d + 1) (by omega) hZ_law hμ hy_symm
    hη hηs hns hy.2

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ S, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, g i ω) P ∧
      (∫ ω, (∑ i ∈ S, g i ω) ∂P) = ∑ i ∈ S, ∫ ω, g i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨integrable_zero Ω ℝ P, integral_zero Ω ℝ⟩
  | insert a s ha ih =>
    have ha_int : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [show (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω from
      funext fun ω ↦ Finset.sum_insert ha, Finset.sum_insert ha, ← hs_eq]
    exact ⟨ha_int.add hs_int, integral_add ha_int hs_int⟩

private lemma measureReal_many_rowSchurBad_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {η s : ℝ} (hη : 0 < η) (hηs : η ≤ s) (hns : 32 ≤ ((d + 1 : ℕ) : ℝ) * s) :
    P.real {ω | (3 / 4 : ℝ) * (d + 1 : ℕ) ≤
        ∑ i : Fin (d + 1), (rowSchurBad A η s i).indicator (fun _ ↦ (1 : ℝ)) ω} ≤
      (8 / 3 : ℝ) *
        Real.exp (-(1 / (132096 * (32 * B ^ 2) ^ 2)) * (((d + 1 : ℕ) : ℝ) * s)) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  let n : ℕ := d + 1
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; positivity
  let b : ℝ := 2 * Real.exp (-(1 / (132096 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * s))
  let g : Fin n → Ω → ℝ := fun i ω ↦ (rowSchurBad A η s i).indicator (fun _ ↦ (1 : ℝ)) ω
  let f : Ω → ℝ := fun ω ↦ ∑ i : Fin n, g i ω
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_rowSchurBad hA η s i)
  have hf_nn (ω : Ω) : 0 ≤ f ω := Finset.sum_nonneg fun i _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  obtain ⟨hf_int, hf_sum_eq⟩ := integrable_and_integral_finset_sum Finset.univ g fun i _ ↦
    (integrable_const (1 : ℝ) (μ := P)).indicator (measurableSet_rowSchurBad hA η s i)
  let Many : Set Ω := {ω | (3 / 4 : ℝ) * n ≤ f ω}
  have hMany_meas : MeasurableSet Many := measurableSet_le measurable_const hf_meas
  have hpt (ω : Ω) : Many.indicator (fun _ ↦ (3 / 4 : ℝ) * n) ω ≤ f ω := by
    by_cases hω : ω ∈ Many
    · rw [Set.indicator_of_mem hω]; exact hω
    · rw [Set.indicator_of_notMem hω]; exact hf_nn ω
  have hmarkov : ((3 / 4 : ℝ) * n) * P.real Many ≤ ∫ ω, f ω ∂P := by
    have hm := integral_mono ((integrable_const ((3 / 4 : ℝ) * n) (μ := P)).indicator hMany_meas)
      hf_int hpt
    rwa [integral_indicator_const _ hMany_meas, smul_eq_mul, mul_comm] at hm
  have hint_sum : ∫ ω, f ω ∂P ≤ (n : ℝ) * b := by
    dsimp only [f]; rw [hf_sum_eq]
    have hle : ∑ i : Fin n, ∫ ω, g i ω ∂P ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ by
      dsimp only [g]
      rw [integral_indicator_const (1 : ℝ) (measurableSet_rowSchurBad hA η s i), smul_eq_mul,
        mul_one]
      exact measureReal_rowSchurBad_le hA hμ hη hηs hns i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
  refine ((le_div_iff₀' (by positivity)).mpr (hmarkov.trans hint_sum)).trans_eq ?_
  dsimp only [b, n]; field_simp [hn_pos.ne']; ring

end ProbabilisticRowBound

/-! ### 3. Unconditional overcrowding and inverse singular-value tail theorems -/

section UnconditionalOvercrowding

open MeasureTheory

/-- **Unconditional exponential singular-value overcrowding tail**: for every sub-Gaussian
parameter `B > 0`, there exist constants `C > 0` and `c > 0` depending only on `B` such that for
every `A ~ Sym_n(μ)` (`μ ∈ Γ_B`) and every `1 ≤ k ≤ n`,
`ℙ(σ_{n - k}(A) ≤ k / (C √n)) ≤ C exp(-c k)`. -/
theorem HasSymmEntryLaw.measureReal_singularValues_sub_le_exp_neg_mul {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B → 1 ≤ k → k ≤ n →
      P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (C * Real.sqrt n)} ≤
        C * Real.exp (-(c * k)) := by
  obtain ⟨c₀, hc₀, _, c₂, hc₂, C_op, hCop, hng_all⟩ :=
    exists_noGaps_approx_eigenvector_delocalization_all hB
  obtain ⟨n₀, _, hng⟩ := hng_all (1 / 4 : ℝ) ⟨by norm_num, by norm_num⟩
  let c₄ : ℝ := (c₂ * (1 / 4 : ℝ)) ^ 12
  have hc₄_pos : 0 < c₄ := by dsimp only [c₄]; positivity
  let C_thr : ℝ := max 1 (max (2 / C_op) (4096 / c₄))
  have hC1 : 1 ≤ C_thr := le_max_left _ _
  have hC_pos : 0 < C_thr := zero_lt_one.trans_le hC1
  have hC_op : 2 / C_op ≤ C_thr := (le_max_left _ _).trans (le_max_right _ _)
  have hC_c4 : 4096 / c₄ ≤ C_thr := (le_max_right _ _).trans (le_max_right _ _)
  let K₀ : ℝ := max (max (n₀ : ℝ) 2) (16 * C_thr)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let c_hw : ℝ := 1 / (132096 * (32 * B ^ 2) ^ 2)
  have hc_hw_pos : 0 < c_hw := by dsimp only [c_hw]; positivity
  let c_ng : ℝ := min c₀ (1 / 4 : ℝ)
  have hc_ng_pos : 0 < c_ng := lt_min hc₀ (by norm_num)
  let c : ℝ := min c_ng (2 * c_hw / C_thr)
  have hc_pos : 0 < c := lt_min hc_ng_pos (by positivity)
  let C : ℝ := max C_thr (4 * Real.exp (c * K₀))
  have hC_out_pos : 0 < C := lt_of_lt_of_le hC_pos (le_max_left _ _)
  refine ⟨C, hC_out_pos, c, hc_pos, fun {Ω} _ {n k} {A μ P} hA hμ hk1 hkn ↦ ?_⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  by_cases hk_lt : (k : ℝ) < K₀
  · have hprob_le : P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤
        k / (C * Real.sqrt n)} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by simp [Measure.real, measure_univ])
    have hexp_ge : 1 ≤ Real.exp (c * K₀) * Real.exp (-(c * k)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    have h14 : Real.exp (c * K₀) ≤ C :=
      (by linarith [Real.exp_pos (c * K₀)] : Real.exp (c * K₀) ≤ 4 * Real.exp (c * K₀)).trans
        (le_max_right _ _)
    exact hprob_le.trans (hexp_ge.trans (mul_le_mul_of_nonneg_right h14 (Real.exp_pos _).le))
  · push Not at hk_lt
    have hk2 : 2 ≤ k := by
      exact_mod_cast (((le_max_right _ _).trans (le_max_left _ _)).trans hk_lt : (2 : ℝ) ≤ k)
    have hn₀_le : n₀ ≤ n := by
      exact_mod_cast ((((le_max_left _ _).trans (le_max_left _ _)).trans hk_lt).trans
        (Nat.cast_le.mpr hkn) : (n₀ : ℝ) ≤ n)
    have hn2 : 2 ≤ n := hk2.trans hkn
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hn_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (d + 1 : ℕ) := Real.sqrt_pos.mpr hn_pos
    let η : ℝ := (k : ℝ) / (C_thr * (d + 1 : ℕ))
    let s : ℝ := 2 * η
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hηs : η ≤ s := by dsimp only [s]; linarith
    have hns_eq : ((d + 1 : ℕ) : ℝ) * s = 2 * (k : ℝ) / C_thr := by
      dsimp only [s, η]; field_simp [hn_pos.ne', hC_pos.ne']
    have hns32 : 32 ≤ ((d + 1 : ℕ) : ℝ) * s := by
      rw [hns_eq, le_div_iff₀ hC_pos]; linarith [(le_max_right _ _).trans hk_lt]
    let NoGapsBad : Set Ω :=
      {ω | ∃ (v : EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ) (J : Finset (Fin (d + 1))),
        ‖v‖ = 1 ∧ |lam| ≤ C_op * Real.sqrt (d + 1 : ℕ) ∧
        ‖(A ω - lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).toEuclideanLin v‖ ≤
          (c₂ * (1 / 4 : ℝ)) ^ 7 * Real.sqrt (d + 1 : ℕ) ∧
        (1 / 4 : ℝ) * (d + 1 : ℕ) ≤ (J.card : ℝ) ∧
        ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * (1 / 4 : ℝ)) ^ 12}
    let ManyRowBad : Set Ω :=
      {ω | (3 / 4 : ℝ) * (d + 1 : ℕ) ≤
        ∑ i : Fin (d + 1), (rowSchurBad A η s i).indicator (fun _ ↦ (1 : ℝ)) ω}
    have hsub : {ω | (A ω).toEuclideanLin.singularValues ((d + 1) - k) ≤
        k / (C * Real.sqrt (d + 1 : ℕ))} ⊆ NoGapsBad ∪ ManyRowBad := fun ω hω ↦ by
      by_cases hbad : ω ∈ NoGapsBad
      · exact Or.inl hbad
      · refine Or.inr ?_
        have hsing_thr : (A ω).toEuclideanLin.singularValues ((d + 1) - k) ≤
            k / (C_thr * Real.sqrt (d + 1 : ℕ)) :=
          hω.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg k) (mul_pos hC_pos hsqrt_pos)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt_pos.le))
        have hcard_bad := card_large_schurDiag_ge_three_quarters hk2 hkn
          (hA.isSymm ω) hc₂ hCop hC1 hC_op hC_c4 hsing_thr hbad
        let S_bad := Finset.filter (fun i : Fin (d + 1) ↦
          128 * (s / η) <
            (η + (star (fun j : Fin d ↦
                (((Real.sqrt (d + 1 : ℕ))⁻¹ * A ω (i.succAbove j) i : ℝ) : ℂ)) ⬝ᵥ
              ((((((Real.sqrt (d + 1 : ℕ))⁻¹ • (A ω).submatrix i.succAbove i.succAbove).map
                Complex.ofReal) - (((η : ℂ) * Complex.I) • 1))⁻¹) *ᵥ
                fun j : Fin d ↦
                  (((Real.sqrt (d + 1 : ℕ))⁻¹ * A ω (i.succAbove j) i : ℝ) : ℂ))).im)⁻¹)
          Finset.univ
        refine hcard_bad.trans ?_
        calc (S_bad.card : ℝ) = ∑ _i ∈ S_bad, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ S_bad, (rowSchurBad A η s i).indicator (fun _ ↦ (1 : ℝ)) ω :=
              Finset.sum_le_sum fun i hi ↦ by
                have hmem : ω ∈ rowSchurBad A η s i := ⟨⟨(hA.isSymm ω).submatrix _,
                  card_minor_singularValues_lt_ge hk2 hkn (hA.isSymm ω) hC1 hsing_thr i⟩,
                  (Finset.mem_filter.mp hi).2⟩
                rw [Set.indicator_of_mem hmem]
          _ ≤ ∑ i : Fin (d + 1), (rowSchurBad A η s i).indicator (fun _ ↦ (1 : ℝ)) ω :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦
                Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hP_ng : P.real NoGapsBad ≤ Real.exp (-(c * k)) := by
      refine (hng P (d + 1) hn₀_le A hA hμ).trans (Real.exp_le_exp.mpr ?_)
      have h1 : c * k ≤ c_ng * (d + 1 : ℕ) :=
        mul_le_mul (min_le_left _ _) (Nat.cast_le.mpr hkn) (Nat.cast_nonneg k) hc_ng_pos.le
      dsimp only [c_ng] at h1; linarith
    have hP_row : P.real ManyRowBad ≤ (8 / 3 : ℝ) * Real.exp (-(c * k)) := by
      refine (measureReal_many_rowSchurBad_le hA hμ hη_pos hηs hns32).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [hns_eq]
      have h2 : c * k ≤ (2 * c_hw / C_thr) * k :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)
      have hrw : -(1 / (132096 * (32 * B ^ 2) ^ 2)) * (2 * (k : ℝ) / C_thr) =
          -((2 * c_hw / C_thr) * k) := by dsimp only [c_hw]; ring
      linarith
    have h4_le_C : 4 ≤ C :=
      (by linarith [Real.one_le_exp (by positivity : 0 ≤ c * K₀)] :
        (4 : ℝ) ≤ 4 * Real.exp (c * K₀)).trans (le_max_right _ _)
    calc P.real {ω | (A ω).toEuclideanLin.singularValues ((d + 1) - k) ≤
            k / (C * Real.sqrt (d + 1 : ℕ))}
        ≤ P.real NoGapsBad + P.real ManyRowBad :=
          (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
      _ ≤ Real.exp (-(c * k)) + (8 / 3 : ℝ) * Real.exp (-(c * k)) := add_le_add hP_ng hP_row
      _ ≤ 4 * Real.exp (-(c * k)) := by linarith [Real.exp_pos (-(c * k))]
      _ ≤ C * Real.exp (-(c * k)) := mul_le_mul_of_nonneg_right h4_le_C (Real.exp_pos _).le

/-- **Unconditional microscopic singular-value overcrowding tail
(`\label{thm:rmt-microscopic-distortion}`(i))**: for every `B > 0`, there exist `C > 0` and
`c > 0` depending only on `B` such that for every `A ~ Sym_n(μ)` (`μ ∈ Γ_B`) and `1 ≤ k ≤ n`,
`ℙ(σ_{n - k}(A) ≤ k / (C √n)) ≤ C exp(-c √k)`. -/
theorem HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B → 1 ≤ k → k ≤ n →
      P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (C * Real.sqrt n)} ≤
        C * Real.exp (-(c * Real.sqrt k)) := by
  obtain ⟨C, hC_pos, c, hc_pos, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_le_exp_neg_mul hB
  refine ⟨C, hC_pos, c, hc_pos, fun {Ω} _ {n k} {A μ P} hA hμ hk1 hkn ↦
    (hbd hA hμ hk1 hkn).trans ?_⟩
  have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hsqrt_le : Real.sqrt k ≤ k := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, by nlinarith⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le))) hC_pos.le

private lemma inv_singularValues_ge_subset_singularValues_sub_le {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {C : ℝ} (hC : 0 < C) {Ω : Type*} (A : Ω → Matrix (Fin n) (Fin n) ℝ) :
    {ω | C * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ⊆
      {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (C * Real.sqrt n)} := by
  intro ω hω
  change C * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) at hω
  change (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (C * Real.sqrt n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hinv_pos : 0 < ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) :=
    lt_of_lt_of_le (by positivity) hω
  have hunit : IsUnit (A ω) := by
    by_contra hnu
    have hdet : ¬ IsUnit (A ω).det := fun hd ↦ hnu ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    have hinv0 : (A ω)⁻¹ = 0 := by rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
    have h0 : ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) = 0 := by
      rw [hinv0, map_zero, LinearMap.singularValues_zero]; rfl
    linarith
  let i : Fin n := ⟨k - 1, by omega⟩
  have hirev : (i.rev : ℕ) = n - k := by simp only [i, Fin.val_rev]; omega
  have hprod : ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) *
      (A ω).toEuclideanLin.singularValues (n - k) = 1 := by
    rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, Matrix.singularValues_inv_apply hunit i, hirev]
    have hsv_pos : 0 < (A ω).toEuclideanLin.singularValues (n - k) := by
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle ((A ω).toEuclideanLin.singularValues_nonneg (n - k))
      rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, Matrix.singularValues_inv_apply hunit i, hirev,
        h0, inv_zero] at hinv_pos
      linarith
    exact inv_mul_cancel₀ hsv_pos.ne'
  have h1 := mul_le_mul_of_nonneg_right hω ((A ω).toEuclideanLin.singularValues_nonneg (n - k))
  rw [hprod, div_mul_eq_mul_div, div_le_iff₀ hk_pos, one_mul] at h1
  rw [le_div_iff₀ (mul_pos hC hsqrt_pos)]; linarith

/-- **Unconditional inverse singular-value upper tail (`\label{cl:ESY-other-direction}`)** for
`1 ≤ k ≤ n`: for every `B > 0`, there exist `C > 0` and `c > 0` depending only on `B` such that
for every `A ~ Sym_n(μ)` (`μ ∈ Γ_B`) and `1 ≤ k ≤ n`,
`ℙ(σ_{k - 1}(A⁻¹) ≥ C √n / k) ≤ C exp(-c √k)`. -/
theorem HasSymmEntryLaw.measureReal_inv_singularValues_ge_uncond {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B → 1 ≤ k → k ≤ n →
      P.real {ω | C * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ≤
        C * Real.exp (-(c * Real.sqrt k)) := by
  obtain ⟨C, hC_pos, c, hc_pos, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond hB
  refine ⟨C, hC_pos, c, hc_pos, fun {Ω} _ {n k} {A μ P} hA hμ hk1 hkn ↦ ?_⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  exact (measureReal_mono (inv_singularValues_ge_subset_singularValues_sub_le hk1 hkn hC_pos A)
    (measure_ne_top P _)).trans (hbd hA hμ hk1 hkn)

/-- **Unrestricted-`k` inverse singular-value upper tail (`\label{cl:ESY-other-direction}`)**: for
every `B > 0`, there exist `C > 0` and `c > 0` depending only on `B` such that for all `n ≥ 1`,
all `k ≥ 1` (including `k > n`), and every `A ~ Sym_n(μ)` (`μ ∈ Γ_B`),
`ℙ(σ_{k - 1}(A⁻¹) ≥ C √n / k) ≤ C exp(-c √k)`. -/
theorem HasSymmEntryLaw.measureReal_inv_singularValues_ge_of_pos_dim {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B → 1 ≤ n → 1 ≤ k →
      P.real {ω | C * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ≤
        C * Real.exp (-(c * Real.sqrt k)) := by
  obtain ⟨C, hC_pos, c, hc_pos, hbd⟩ :=
    HasSymmEntryLaw.measureReal_inv_singularValues_ge_uncond hB
  refine ⟨C, hC_pos, c, hc_pos, fun {Ω} _ {n k} {A μ P} hA hμ hn1 hk1 ↦ ?_⟩
  by_cases hkn : k ≤ n
  · exact hbd hA hμ hk1 hkn
  · have hempty :
        {ω : Ω | C * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hsv0 : ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) = 0 := by
        refine ((A ω)⁻¹).toEuclideanLin.singularValues_of_finrank_le ?_
        rw [finrank_euclideanSpace_fin]; omega
      rw [hsv0]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      positivity
    rw [hempty, measureReal_empty]; positivity

end UnconditionalOvercrowding

/-! ### 4. `[Nontrivial]` witnesses and hypothesis-sharpness counterexample -/

section WitnessesAndSharpness

open MeasureTheory TauCeti.Probability

private lemma mul_exp_neg_sqrt_lt_inv_of_ceil {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hε : 0 < ε) {k : ℕ}
    (hk : Nat.ceil (((Real.log (max (C / ε) 1) + 1) / c) ^ 2) ≤ k) :
    C * Real.exp (-(c * Real.sqrt k)) < ε := by
  let C_hi : ℝ := max (C / ε) 1
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlog_nn : 0 ≤ Real.log C_hi := Real.log_nonneg (le_max_right _ _)
  have hceil : ((Real.log C_hi + 1) / c) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hsqrt_k : (Real.log C_hi + 1) / c ≤ Real.sqrt k := by
    have h1 := Real.sqrt_le_sqrt hceil; rwa [Real.sqrt_sq (by positivity)] at h1
  have hck : Real.log C_hi + 1 ≤ c * Real.sqrt k := by linarith [(div_le_iff₀ hc).mp hsqrt_k]
  have hC_le : C ≤ ε * C_hi := by
    linarith [(div_le_iff₀ hε).mp (le_max_left (C / ε) 1 : C / ε ≤ C_hi)]
  calc C * Real.exp (-(c * Real.sqrt k))
      ≤ (ε * C_hi) * Real.exp (-(Real.log C_hi + 1)) :=
        mul_le_mul hC_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = ε * Real.exp (-1) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hC_hi_pos]
        field_simp [hC_hi_pos.ne']
    _ < ε * 1 := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by norm_num)) hε
    _ = ε := mul_one ε

/-- **Active `[Nontrivial]` positive witness for microscopic singular-value overcrowding**: on a
`[Nontrivial]` Rademacher product probability space carrying `A ~ Sym_n(rademacherMeasure)` with
strict interior index `1 < k < n`, both `k / (C √n) < σ_{n - k}(A)` and
`σ_{k - 1}(A⁻¹) < C √n / k` hold simultaneously with probability strictly exceeding `1 / 2`. -/
theorem exists_nontrivial_overcrowding_tail_witness :
    ∃ (n k : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (A : Ω → Matrix (Fin n) (Fin n) ℝ) (C : ℝ),
      1 < k ∧ k < n ∧ 0 < C ∧ HasSymmEntryLaw A rademacherMeasure P ∧
      (1 / 2 : ℝ) < P.real {ω | k / (C * Real.sqrt n) <
          (A ω).toEuclideanLin.singularValues (n - k) ∧
        ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) < C * Real.sqrt n / k} := by
  obtain ⟨C, hC_pos, c, hc_pos, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond (B := 1) one_pos
  let k : ℕ := max 2 (Nat.ceil (((Real.log (max (C / (1 / 2 : ℝ)) 1) + 1) / c) ^ 2))
  let n : ℕ := 2 * k
  have hk1 : 1 ≤ k := (by omega : 1 ≤ 2).trans (le_max_left _ _)
  have hkn : k ≤ n := by omega
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let Ω := UT → ℝ
  let P : Measure Ω := Measure.pi fun _ : UT ↦ rademacherMeasure
  have hnt : Nontrivial Ω := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦
    zero_ne_one (congrFun h ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)⟩
  have hA := hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := n) rademacherMeasure
  let Bad : Set Ω := {ω | (symmMatrixOfUpperTri ω).toEuclideanLin.singularValues (n - k) ≤
    k / (C * Real.sqrt n)}
  have hBad_lt : P.real Bad < 1 / 2 :=
    (hbd hA isSubgaussianUnitVar_rademacherMeasure hk1 hkn).trans_lt
      (mul_exp_neg_sqrt_lt_inv_of_ceil hC_pos hc_pos (by norm_num) (le_max_right 2 _))
  refine ⟨n, k, Ω, inferInstance, hnt, P, inferInstance, symmMatrixOfUpperTri, C,
    lt_of_lt_of_le one_lt_two (le_max_left _ _), by omega, hC_pos, hA, ?_⟩
  let Good : Set Ω := {ω | k / (C * Real.sqrt n) <
      (symmMatrixOfUpperTri ω).toEuclideanLin.singularValues (n - k) ∧
    ((symmMatrixOfUpperTri ω)⁻¹).toEuclideanLin.singularValues (k - 1) < C * Real.sqrt n / k}
  have huniv : (Set.univ : Set Ω) ⊆ Bad ∪ Good := fun ω _ ↦ by
    by_cases h : ω ∈ Bad
    · exact Or.inl h
    · refine Or.inr ⟨not_le.mp h, lt_of_not_ge fun hge ↦ h ?_⟩
      exact inv_singularValues_ge_subset_singularValues_sub_le hk1 hkn hC_pos
        symmMatrixOfUpperTri hge
  have hsum := (probReal_univ (μ := P) ▸ measureReal_mono huniv (measure_ne_top P _)).trans
    (measureReal_union_le Bad Good)
  linarith

/-- Positive Rademacher product-space witness (`B = 1`) for the unconditional microscopic
overcrowding bound across all dimensions `1 ≤ k ≤ n`. -/
theorem rademacher_symm_overcrowding_witness :
    ∃ C > 0, ∃ c > 0, ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      (Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ rademacherMeasure).real
        {u | (symmMatrixOfUpperTri u).toEuclideanLin.singularValues (n - k) ≤
          k / (C * Real.sqrt n)} ≤ C * Real.exp (-(c * Real.sqrt k)) := by
  obtain ⟨C, hC, c, hc, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond (B := 1) one_pos
  exact ⟨C, hC, c, hc, fun hk1 hkn ↦
    hbd (hasSymmEntryLaw_symmMatrixOfUpperTri_pi rademacherMeasure)
      isSubgaussianUnitVar_rademacherMeasure hk1 hkn⟩

/-- Positive standard Gaussian product-space witness (`B = 2`) for the unconditional microscopic
overcrowding bound across all dimensions `1 ≤ k ≤ n`. -/
theorem gaussian_symm_overcrowding_witness :
    ∃ C > 0, ∃ c > 0, ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      (Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ gaussianReal 0 1).real
        {u | (symmMatrixOfUpperTri u).toEuclideanLin.singularValues (n - k) ≤
          k / (C * Real.sqrt n)} ≤ C * Real.exp (-(c * Real.sqrt k)) := by
  obtain ⟨C, hC, c, hc, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond (B := 2) two_pos
  exact ⟨C, hC, c, hc, fun hk1 hkn ↦
    hbd (hasSymmEntryLaw_symmMatrixOfUpperTri_pi (gaussianReal 0 1))
      isSubgaussianUnitVar_gaussianReal_zero_one hk1 hkn⟩

/-- **Unit-variance sharpness counterexample**: the centered sub-Gaussian degenerate ensemble
`A = 0` (`μ = δ_0`, which satisfies `HasSymmEntryLaw`, `IsSubgaussianMomentBounded id μ 1`, and
`∫ x dμ = 0`, failing only unit variance `∫ x² dμ = 1` in `IsSubgaussianUnitVar`) violates the
overcrowding bound `C exp(-c √k)` for every `C > 0` and `c > 0`. -/
theorem zero_matrix_overcrowding_counterexample {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, k ≤ n →
      let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ (Measure.dirac (0 : ℝ))
      C * Real.exp (-(c * Real.sqrt k)) <
        P.real {u | (symmMatrixOfUpperTri u).toEuclideanLin.singularValues (n - k) ≤
          k / (C * Real.sqrt n)} := by
  let k : ℕ := max 1 (Nat.ceil (((Real.log (max (C / 1) 1) + 1) / c) ^ 2))
  have hk1 : 1 ≤ k := le_max_left _ _
  refine ⟨k, hk1, fun n hkn ↦ ?_⟩
  intro P; have : IsProbabilityMeasure P := inferInstance
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let E0 : Set (UT → ℝ) := Set.univ.pi fun _ : UT ↦ ({0} : Set ℝ)
  have hE0_prob : P.real E0 = 1 := by
    have hp : P E0 = 1 := by rw [Measure.pi_pi]; exact Finset.prod_eq_one fun _ _ ↦ by simp
    simp [Measure.real, hp]
  have hsub : E0 ⊆ {u | (symmMatrixOfUpperTri u).toEuclideanLin.singularValues (n - k) ≤
      k / (C * Real.sqrt n)} := fun u hu ↦ by
    have hu0 : symmMatrixOfUpperTri u = 0 := by
      ext i j; by_cases hij : i ≤ j
      · rw [symmMatrixOfUpperTri_apply_of_le u hij, Matrix.zero_apply]
        exact Set.mem_singleton_iff.mp (hu ⟨(i, j), hij⟩ trivial)
      · have hji : j ≤ i := le_of_not_ge hij
        have hsym : symmMatrixOfUpperTri u j i = symmMatrixOfUpperTri u i j :=
          (isSymm_symmMatrixOfUpperTri u).apply i j
        rw [← hsym, symmMatrixOfUpperTri_apply_of_le u hji, Matrix.zero_apply]
        exact Set.mem_singleton_iff.mp (hu ⟨(j, i), hji⟩ trivial)
    change (symmMatrixOfUpperTri u).toEuclideanLin.singularValues (n - k) ≤ k / (C * Real.sqrt n)
    rw [hu0]; simp only [map_zero, LinearMap.singularValues_zero]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn); positivity
  exact (mul_exp_neg_sqrt_lt_inv_of_ceil hC hc one_pos (le_max_right 1 _)).trans_le
    (hE0_prob ▸ measureReal_mono hsub (measure_ne_top P _))

end WitnessesAndSharpness

end ProbabilityTheory

end
