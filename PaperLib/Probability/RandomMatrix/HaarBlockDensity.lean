/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.HaarBlockProjection

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Probability.RandomMatrix.HaarBlockLaw
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gamma Quotient Bounds and Meckes's Sub-Gaussian Frobenius Tail Bounds

Under standard Lean axioms, this module builds on
`PaperLib.Probability.RandomMatrix.HaarBlockProjection` and
`PaperLib.Probability.RandomMatrix.HaarBlockLaw` to establish multivariate Gamma quotient bounds,
a spectral determinant-to-exponential-trace inequality, and Meckes's sub-Gaussian Frobenius norm
tail bounds for principal blocks of Haar orthogonal and row-orthonormal Stiefel matrices.

## Main definitions

- `TauCeti.Probability.frobeniusNormSq`: squared Frobenius norm `∑ i, ∑ j, (A i j) ^ 2` of a real
  `m × k` matrix.

## Main results

- `TauCeti.Probability.abs_log_multivariateGamma_div_sub_le`: Binet–Stirling logarithmic bound on
  `Γ_m(N / 2) / Γ_m((N - k) / 2)`.
- `TauCeti.Probability.det_one_sub_posSemidef_le_exp_neg_trace`: spectral bound
  `(1 - X).det ≤ Real.exp (-X.trace)` for positive-semidefinite `X` with `‖toEuclideanCLM X‖ < 1`.
- `TauCeti.Probability.measureReal_sqrt_mul_frobenius_norm_gt_le`,
  `TauCeti.Probability.measureReal_sqrt_mul_frobenius_norm_gt_le_orthogonalHaarProb`,
  `TauCeti.Probability.measureReal_sqrt_mul_sqrt_sum_sq_gt_le`,
  `TauCeti.Probability.measureReal_sqrt_mul_sqrt_sum_sq_gt_le_orthogonalHaarProb`: Meckes's
  sub-Gaussian Frobenius tail bounds under Stiefel and orthogonal Haar probability measures.
- `TauCeti.Probability.haarBlockPDFReal_four_one_one`,
  `TauCeti.Probability.haarBlockDensity_tail_witness_six_one_one`: explicit density evaluation and
  non-vacuity tail witnesses.

## References

- E. S. Meckes, *The Random Matrix Theory of the Classical Compact Groups*, Cambridge University
  Press, 2019, doi:10.1017/9781108303453.
- T. Jiang, *How many entries of a typical orthogonal matrix can be approximated by independent
  normals*, Ann. Probab. **34** (2006), 1497–1529, doi:10.1214/009117906000000205.
- K. Życzkowski and H.-J. Sommers, *Truncations of random unitary matrices*, J. Phys. A **33**
  (2000), 2045–2057, doi:10.1088/0305-4470/33/10/307.
- R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982,
  doi:10.1002/9780470316559.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace TauCeti.Probability

/-! ### 1. Multivariate Gamma Quotient and Determinant-Trace Bounds -/

section TailBounds

private lemma abs_log_gamma_ratio_term_le {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hN : 2 * (m + k + 1) ≤ N) (i : Fin m) :
    |Real.log (Real.Gamma (((N : ℝ) - (i : ℝ)) / 2)) -
        Real.log (Real.Gamma (((N : ℝ) - (k : ℝ) - (i : ℝ)) / 2)) -
        ((k : ℝ) / 2) * Real.log ((N : ℝ) / 2)| ≤
      3 * ((k : ℝ) * ((m : ℝ) + (k : ℝ))) / (N : ℝ) := by
  set w₀ : ℝ := (N : ℝ) / 2
  set w₁ : ℝ := ((N : ℝ) - (i : ℝ)) / 2
  set w₂ : ℝ := ((N : ℝ) - (k : ℝ) - (i : ℝ)) / 2
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hi_lt : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  have hN_real : 2 * ((m : ℝ) + (k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hw₀_pos : 0 < w₀ := by dsimp only [w₀]; linarith
  have hw₂_gt : (N : ℝ) / 4 < w₂ := by dsimp only [w₂]; linarith
  have hw₂_pos : 0 < w₂ := by linarith
  have hw₂_le_w₁ : w₂ ≤ w₁ := by dsimp only [w₁, w₂]; linarith
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hw₂_pos hw₂_le_w₁
  have hw₁_le_w₀ : w₁ ≤ w₀ := by dsimp only [w₀, w₁]; linarith
  have hN4_w₁ : (N : ℝ) ≤ 4 * w₁ := by dsimp only [w₁]; linarith
  have hw_diff : w₁ - w₂ = (k : ℝ) / 2 := by dsimp only [w₁, w₂]; ring
  -- Step 1: Decompose the Binet–Stirling representation of `log (Γ(w₁) / Γ(w₂))`.
  rw [Real.log_Gamma_eq_binetMu hw₁_pos, Real.log_Gamma_eq_binetMu hw₂_pos]
  have hdecomp :
      ((w₁ - 1 / 2) * Real.log w₁ - w₁ + Real.log (2 * Real.pi) / 2 + Real.binetMu w₁) -
        ((w₂ - 1 / 2) * Real.log w₂ - w₂ + Real.log (2 * Real.pi) / 2 + Real.binetMu w₂) -
        ((k : ℝ) / 2) * Real.log w₀ =
      ((k : ℝ) / 2) * Real.log (w₁ / w₀) +
        ((w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2) +
        (Real.binetMu w₁ - Real.binetMu w₂) := by
    rw [Real.log_div hw₁_pos.ne' hw₀_pos.ne', Real.log_div hw₁_pos.ne' hw₂_pos.ne']
    linear_combination (Real.log w₁) * hw_diff - hw_diff
  rw [hdecomp]
  -- Step 2: Bound the three Binet–Stirling terms individually by `k (m + k) / N`.
  have hterm1 : |((k : ℝ) / 2) * Real.log (w₁ / w₀)| ≤
      (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) := by
    have hratio_pos : 0 < w₁ / w₀ := div_pos hw₁_pos hw₀_pos
    have hlog_le : Real.log (w₁ / w₀) ≤ 0 :=
      Real.log_nonpos hratio_pos.le ((div_le_one hw₀_pos).mpr hw₁_le_w₀)
    have hlog_ge : 1 - w₀ / w₁ ≤ Real.log (w₁ / w₀) := by
      simpa [inv_div] using Real.one_sub_inv_le_log_of_pos hratio_pos
    have habs_log : |Real.log (w₁ / w₀)| ≤ (i : ℝ) / (2 * w₁) := by
      rw [abs_of_nonpos hlog_le]
      have h1 : w₀ / w₁ - 1 = (i : ℝ) / (2 * w₁) := by
        dsimp only [w₀, w₁]; field_simp [(by linarith : (N : ℝ) - (i : ℝ) ≠ 0)]; ring
      linarith
    have hdiv_le : (i : ℝ) / (2 * w₁) ≤ 2 * (m : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith : 0 < 2 * w₁) hN_pos]; nlinarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((k : ℝ) / 2) * |Real.log (w₁ / w₀)|
        ≤ ((k : ℝ) / 2) * (2 * (m : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (habs_log.trans hdiv_le) (by positivity)
      _ = (k : ℝ) * (m : ℝ) / (N : ℝ) := by ring
      _ ≤ (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            hN_pos.le
  have hterm2 : |(w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2| ≤
      (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) := by
    have hratio_pos : 0 < w₁ / w₂ := div_pos hw₁_pos hw₂_pos
    have hw₂_half : 0 ≤ w₂ - 1 / 2 := by dsimp only [w₂]; linarith
    have hupper : (w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2 ≤ 0 := by
      have hlog_ub : Real.log (w₁ / w₂) ≤ (k : ℝ) / (2 * w₂) := by
        have h1 := Real.log_le_sub_one_of_pos hratio_pos
        have h2 : w₁ / w₂ - 1 = (k : ℝ) / (2 * w₂) := by
          dsimp only [w₁, w₂]
          field_simp [(by linarith : (N : ℝ) - (k : ℝ) - (i : ℝ) ≠ 0)]
          ring
        linarith
      have hmul_ub := mul_le_mul_of_nonneg_left hlog_ub hw₂_half
      have hsimp : (w₂ - 1 / 2) * ((k : ℝ) / (2 * w₂)) - (k : ℝ) / 2 = -(k : ℝ) / (4 * w₂) := by
        field_simp [hw₂_pos.ne']; ring
      have hneg : -(k : ℝ) / (4 * w₂) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
      linarith
    have hlower : -((k : ℝ) * ((k : ℝ) + 1) / (4 * w₁)) ≤
        (w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2 := by
      have hlog_lb : (k : ℝ) / (2 * w₁) ≤ Real.log (w₁ / w₂) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hratio_pos
        have h2 : 1 - (w₁ / w₂)⁻¹ = (k : ℝ) / (2 * w₁) := by
          rw [inv_div]; dsimp only [w₁, w₂]
          field_simp [(by linarith : (N : ℝ) - (i : ℝ) ≠ 0)]; ring
        linarith
      have hmul_lb := mul_le_mul_of_nonneg_left hlog_lb hw₂_half
      have hsimp : (w₂ - 1 / 2) * ((k : ℝ) / (2 * w₁)) - (k : ℝ) / 2 =
          -((k : ℝ) * ((k : ℝ) + 1) / (4 * w₁)) := by
        have h2w : 2 * w₂ - 2 * w₁ = -(k : ℝ) := by linarith
        field_simp [hw₁_pos.ne']; linear_combination (k : ℝ) * h2w
      linarith
    rw [abs_of_nonpos hupper]
    calc -((w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2)
        ≤ (k : ℝ) * ((k : ℝ) + 1) / (4 * w₁) := by linarith
      _ ≤ (k : ℝ) * ((k : ℝ) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hN_pos hN4_w₁
      _ ≤ (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            hN_pos.le
  have hterm3 : |Real.binetMu w₁ - Real.binetMu w₂| ≤
      (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) := by
    have hb1_pos := Real.binetMu_pos hw₁_pos
    have hb2_pos := Real.binetMu_pos hw₂_pos
    have hb1_lt := Real.binetMu_lt_inv_twelve_mul hw₁_pos
    have hb2_lt := Real.binetMu_lt_inv_twelve_mul hw₂_pos
    have habs : |Real.binetMu w₁ - Real.binetMu w₂| ≤ 1 / (12 * w₂) := by
      rw [abs_sub_le_iff]
      have h12 : 1 / (12 * w₁) ≤ 1 / (12 * w₂) := by gcongr
      constructor <;> linarith
    have h12w : 1 / (12 * w₂) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith
    have h1mk : (1 : ℝ) ≤ (k : ℝ) * ((m : ℝ) + (k : ℝ)) := by nlinarith
    exact (habs.trans h12w).trans (div_le_div_of_nonneg_right h1mk hN_pos.le)
  -- Step 3: Combine the three term bounds via the triangle inequality.
  calc |((k : ℝ) / 2) * Real.log (w₁ / w₀) +
          ((w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2) +
          (Real.binetMu w₁ - Real.binetMu w₂)|
      ≤ |((k : ℝ) / 2) * Real.log (w₁ / w₀)| +
          |(w₂ - 1 / 2) * Real.log (w₁ / w₂) - (k : ℝ) / 2| +
          |Real.binetMu w₁ - Real.binetMu w₂| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) +
          (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) +
          (k : ℝ) * ((m : ℝ) + (k : ℝ)) / (N : ℝ) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = 3 * ((k : ℝ) * ((m : ℝ) + (k : ℝ))) / (N : ℝ) := by ring

/-- **Binet–Stirling multivariate Gamma quotient bound**: for `2 * (m + k + 1) ≤ N`,
`|log (Γ_m(N/2) / Γ_m((N-k)/2)) - (m k / 2) log (N/2)| ≤ 3 m k (m + k) / N`. -/
theorem abs_log_multivariateGamma_div_sub_le {N m k : ℕ} (hN : 2 * (m + k + 1) ≤ N) :
    |Real.log (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
        TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) -
      ((m : ℝ) * (k : ℝ) / 2) * Real.log ((N : ℝ) / 2)| ≤
      3 * ((m : ℝ) * (k : ℝ) * ((m : ℝ) + (k : ℝ))) / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hdiv_eq : TauCeti.multivariateGamma m ((N : ℝ) / 2) /
      TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2) =
      ∏ i : Fin m, (Real.Gamma (((N : ℝ) - (i : ℝ)) / 2) /
        Real.Gamma (((N : ℝ) - (k : ℝ) - (i : ℝ)) / 2)) := by
    rw [TauCeti.multivariateGamma_div_multivariateGamma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 2 <;> ring
  have hw_pos : ∀ i : Fin m,
      0 < ((N : ℝ) - (i : ℝ)) / 2 ∧ 0 < ((N : ℝ) - (k : ℝ) - (i : ℝ)) / 2 := fun i ↦ by
    have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    have : 2 * ((m : ℝ) + (k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN
    constructor <;> linarith
  have hpos_term : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Real.Gamma (((N : ℝ) - (i : ℝ)) / 2) /
        Real.Gamma (((N : ℝ) - (k : ℝ) - (i : ℝ)) / 2) ≠ 0 := fun i _ ↦
    div_ne_zero (Real.Gamma_pos_of_pos (hw_pos i).1).ne'
      (Real.Gamma_pos_of_pos (hw_pos i).2).ne'
  rw [hdiv_eq, Real.log_prod hpos_term]
  have hsum_target : ((m : ℝ) * (k : ℝ) / 2) * Real.log ((N : ℝ) / 2) =
      ∑ _i : Fin m, ((k : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum_target, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin m, |Real.log (Real.Gamma (((N : ℝ) - (i : ℝ)) / 2) /
          Real.Gamma (((N : ℝ) - (k : ℝ) - (i : ℝ)) / 2)) -
          ((k : ℝ) / 2) * Real.log ((N : ℝ) / 2)|
      ≤ ∑ _i : Fin m, 3 * ((k : ℝ) * ((m : ℝ) + (k : ℝ))) / (N : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.log_div (Real.Gamma_pos_of_pos (hw_pos i).1).ne'
            (Real.Gamma_pos_of_pos (hw_pos i).2).ne']
          exact abs_log_gamma_ratio_term_le hm hk hN i
    _ = 3 * ((m : ℝ) * (k : ℝ) * ((m : ℝ) + (k : ℝ))) / (N : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Spectral determinant-to-exponential-trace bound**: for any positive-semidefinite real
`m × m` matrix `X` with `‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ < 1`, `0 < (1 - X).det` and
`(1 - X).det ≤ Real.exp (-X.trace)`. -/
theorem det_one_sub_posSemidef_le_exp_neg_trace {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.PosSemidef) (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ < 1) :
    0 < (1 - X).det ∧ (1 - X).det ≤ Real.exp (-X.trace) := by
  have hdet_eq : (1 - X).det = ∏ j : Fin m, (1 - hX.isHermitian.eigenvalues j) := by
    simpa using hX.isHermitian.det_one_sub_smul (1 : ℝ)
  have htrace_eq : X.trace = ∑ j : Fin m, hX.isHermitian.eigenvalues j := by
    simpa using hX.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
  have heig_lt : ∀ j : Fin m, hX.isHermitian.eigenvalues j < 1 := fun j ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ = ‖hX.isHermitian.eigenvalues‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM, hX.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    have hle : ‖hX.isHermitian.eigenvalues j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ := by
      rw [hnorm_eq]; exact norm_le_pi_norm _ j
    rw [Real.norm_of_nonneg (hX.eigenvalues_nonneg j)] at hle
    exact lt_of_le_of_lt hle hnorm
  refine ⟨?_, ?_⟩
  · rw [hdet_eq]; exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (heig_lt j)
  · rw [hdet_eq, htrace_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun j _ ↦ sub_nonneg.mpr (heig_lt j).le)
      (fun j _ ↦ Real.one_sub_le_exp_neg (hX.isHermitian.eigenvalues j))

/-! ### 2. Squared Frobenius Norm and Meckes's Sub-Gaussian Frobenius Tail Bounds -/

/-- Squared Frobenius norm `∑ i, ∑ j, (A i j) ^ 2` of a real `m × k` matrix. -/
@[expose] def frobeniusNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2

/-- Definitional unfolding of `TauCeti.Probability.frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 := rfl

/-- Entrywise expansion of `TauCeti.Probability.frobeniusNormSq`. -/
@[simp, grind =]
theorem frobeniusNormSq_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 := rfl

/-- Nonnegativity of `TauCeti.Probability.frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace identity `frobeniusNormSq A = (A * Aᵀ).trace`. -/
theorem frobeniusNormSq_eq_trace_mul_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq A = (A * Aᵀ).trace := by
  simp [frobeniusNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `‖A‖ = Real.sqrt (frobeniusNormSq A)`. -/
theorem frobenius_norm_eq_sqrt_frobeniusNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ‖A‖ = Real.sqrt (frobeniusNormSq A) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [frobeniusNormSq]

private lemma lintegral_exp_neg_mul_trace_mul_transpose {m k : ℕ} {c : ℝ} (hc : 0 < c) :
    (∫⁻ A : Matrix (Fin m) (Fin k) ℝ, ENNReal.ofReal (Real.exp (-c * (A * Aᵀ).trace)) ∂volume) =
      ENNReal.ofReal ((Real.pi / c) ^ (((m : ℝ) * (k : ℝ)) / 2)) := by
  -- Step 1: Identify matrix Lebesgue measure with `EuclideanSpace ℝ (Fin k × Fin m)`.
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin k) (α := ℝ) 2
  have he : MeasurePreserving e volume volume := TauCeti.volume_preserving_matrixVecMeasurableEquiv
  have he_norm : ∀ A : Matrix (Fin m) (Fin k) ℝ, ‖e A‖ ^ 2 = (A * Aᵀ).trace := fun A ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    simp [e, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  have hmeas_x : Measurable (fun x : EuclideanSpace ℝ (Fin k × Fin m) ↦
      ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) := by
    fun_prop
  have h1 : (∫⁻ A : Matrix (Fin m) (Fin k) ℝ,
        ENNReal.ofReal (Real.exp (-c * (A * Aᵀ).trace)) ∂volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin k × Fin m),
        ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) ∂volume := by
    rw [show (fun A : Matrix (Fin m) (Fin k) ℝ ↦ ENNReal.ofReal (Real.exp (-c * (A * Aᵀ).trace))) =
        fun A ↦ (fun x : EuclideanSpace ℝ (Fin k × Fin m) ↦
          ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) (e A) from funext fun A ↦ by simp [he_norm A],
      ← lintegral_map hmeas_x e.measurable, he.map_eq]
  -- Step 2: Evaluate the normalized Gaussian integral via `stdGaussian` and homothety scaling.
  let r : ℝ := (Real.sqrt (2 * c))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr_sq : r ^ 2 = (2 * c)⁻¹ := by dsimp only [r]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k × Fin m)) = m * k := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hmap_hom : (volume : Measure (EuclideanSpace ℝ (Fin k × Fin m))).map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin k × Fin m)) r) =
      ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2)) • volume := by
    rw [Measure.map_addHaar_homothety volume 0 hr_pos.ne', hfinrank]
    congr 2
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr_pos (m * k)))]
    dsimp only [r]
    rw [inv_pow, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((2 * c) ^ ((1 : ℝ) / 2)) (m * k), ← Real.rpow_mul (by positivity)]
    push_cast; ring_nf
  have hstd_one : (∫⁻ y : EuclideanSpace ℝ (Fin k × Fin m),
      ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) ∂volume) =
      ENNReal.ofReal ((2 * Real.pi) ^ (((m : ℝ) * (k : ℝ)) / 2)) := by
    have huniv : stdGaussian (EuclideanSpace ℝ (Fin k × Fin m)) Set.univ = 1 := measure_univ
    rw [stdGaussian_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      at huniv
    have hcard : -(Fintype.card (Fin k × Fin m) : ℝ) / 2 = -(((m : ℝ) * (k : ℝ)) / 2) := by
      simp [mul_comm]; ring
    simp_rw [hcard] at huniv
    have hmeas_y : Measurable (fun y : EuclideanSpace ℝ (Fin k × Fin m) ↦
        ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2))) := by
      fun_prop
    have hmult : (∫⁻ y : EuclideanSpace ℝ (Fin k × Fin m),
        ENNReal.ofReal ((2 * Real.pi) ^ (-(((m : ℝ) * (k : ℝ)) / 2)) *
          Real.exp (-‖y‖ ^ 2 / 2)) ∂volume) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(((m : ℝ) * (k : ℝ)) / 2))) *
          ∫⁻ y : EuclideanSpace ℝ (Fin k × Fin m),
            ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) ∂volume := by
      rw [← lintegral_const_mul _ hmeas_y]
      exact lintegral_congr_ae (ae_of_all _ fun y ↦
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _))
    rw [hmult] at huniv
    have hpow_pos : 0 < (2 * Real.pi) ^ (((m : ℝ) * (k : ℝ)) / 2) := by positivity
    have hinv_cancel : ENNReal.ofReal ((2 * Real.pi) ^ (((m : ℝ) * (k : ℝ)) / 2)) *
        ENNReal.ofReal ((2 * Real.pi) ^ (-(((m : ℝ) * (k : ℝ)) / 2))) = 1 := by
      rw [← ENNReal.ofReal_mul hpow_pos.le, ← Real.rpow_add (by positivity),
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc (∫⁻ y : EuclideanSpace ℝ (Fin k × Fin m),
            ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) ∂volume)
        = ENNReal.ofReal ((2 * Real.pi) ^ (((m : ℝ) * (k : ℝ)) / 2)) *
            (ENNReal.ofReal ((2 * Real.pi) ^ (-(((m : ℝ) * (k : ℝ)) / 2))) *
              ∫⁻ y : EuclideanSpace ℝ (Fin k × Fin m),
                ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) ∂volume) := by
            rw [← mul_assoc, hinv_cancel, one_mul]
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (((m : ℝ) * (k : ℝ)) / 2)) := by rw [huniv, mul_one]
  -- Step 3: Pull back `y ↦ r • y` and solve for the `c`-scaled Gaussian integral.
  have hhom_int : (∫⁻ y : EuclideanSpace ℝ (Fin k × Fin m),
      ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) ∂volume) =
      ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2)) *
        ∫⁻ x : EuclideanSpace ℝ (Fin k × Fin m),
          ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) ∂volume := by
    let hom := AffineMap.homothety (0 : EuclideanSpace ℝ (Fin k × Fin m)) r
    have hcomp : (fun y : EuclideanSpace ℝ (Fin k × Fin m) ↦
        ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2))) =
        fun y ↦ (fun x : EuclideanSpace ℝ (Fin k × Fin m) ↦
          ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) (hom y) := funext fun y ↦ by
      have hact : -c * ‖hom y‖ ^ 2 = -‖y‖ ^ 2 / 2 := by
        simp only [hom, AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
          norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow, hr_sq]
        field_simp [hc.ne']
      simp [hact]
    rw [hcomp, ← lintegral_map hmeas_x hom.continuous_of_finiteDimensional.measurable,
      hmap_hom, lintegral_smul_measure, smul_eq_mul]
  rw [hstd_one] at hhom_int
  have h2c_pos : 0 < (2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2) := by positivity
  have h2c_inv : ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2))⁻¹ *
      ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h2c_pos.le), inv_mul_cancel₀ h2c_pos.ne',
      ENNReal.ofReal_one]
  rw [h1]
  calc (∫⁻ x : EuclideanSpace ℝ (Fin k × Fin m),
          ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) ∂volume)
      = ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2))⁻¹ *
          (ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2)) *
            ∫⁻ x : EuclideanSpace ℝ (Fin k × Fin m),
              ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) ∂volume) := by
          rw [← mul_assoc, h2c_inv, one_mul]
    _ = ENNReal.ofReal ((2 * c) ^ (((m : ℝ) * (k : ℝ)) / 2))⁻¹ *
          ENNReal.ofReal ((2 * Real.pi) ^ (((m : ℝ) * (k : ℝ)) / 2)) := by rw [← hhom_int]
    _ = ENNReal.ofReal ((Real.pi / c) ^ (((m : ℝ) * (k : ℝ)) / 2)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h2c_pos.le),
            ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
          congr 2; field_simp [hc.ne']

private lemma haarBlock_const_mul_gauss_le {N m k : ℕ} (hN : 2 * (m + k + 1) ≤ N) :
    (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
      (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
        TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2))) *
      ((Real.pi / ((N : ℝ) / 8)) ^ (((m : ℝ) * (k : ℝ)) / 2)) ≤
      Real.exp (3 * ((m : ℝ) * (k : ℝ))) := by
  have hm : m ≤ N := by omega
  have hmk : m + k ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_r : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
  have hmk_r : (m : ℝ) + (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmk
  have hmN_lt : ((m : ℝ) - 1) / 2 < (N : ℝ) / 2 := by linarith
  have hmNk_lt : ((m : ℝ) - 1) / 2 < ((N : ℝ) - (k : ℝ)) / 2 := by linarith
  have hgauss_vol : (Real.pi / ((N : ℝ) / 8)) ^ (((m : ℝ) * (k : ℝ)) / 2) =
      Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
        ((2 : ℝ) ^ (m * k) * ((N : ℝ) / 2) ^ (-(((m : ℝ) * (k : ℝ)) / 2))) := by
    have hpi_eq : Real.pi / ((N : ℝ) / 8) = Real.pi * ((4 : ℝ) * ((N : ℝ) / 2)⁻¹) := by
      field_simp [hN_pos.ne']; ring
    rw [hpi_eq, Real.mul_rpow Real.pi_pos.le (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have h4 : (4 : ℝ) ^ (((m : ℝ) * (k : ℝ)) / 2) = (2 : ℝ) ^ (m * k) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
        show (2 : ℝ) * (((m : ℝ) * (k : ℝ)) / 2) = ((m * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [h4]
  have hpi_ne : Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hC_gauss : (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
      (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
        TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2))) *
      ((Real.pi / ((N : ℝ) / 8)) ^ (((m : ℝ) * (k : ℝ)) / 2)) =
      (2 : ℝ) ^ (m * k) *
        ((TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          ((N : ℝ) / 2) ^ (-(((m : ℝ) * (k : ℝ)) / 2))) := by
    rw [hgauss_vol]; field_simp [hpi_ne]
  have hgam_pos : 0 < TauCeti.multivariateGamma m ((N : ℝ) / 2) /
      TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2) :=
    div_pos (TauCeti.multivariateGamma_pos hmN_lt) (TauCeti.multivariateGamma_pos hmNk_lt)
  have hgam_le : (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
      TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
      ((N : ℝ) / 2) ^ (-(((m : ℝ) * (k : ℝ)) / 2)) ≤
      Real.exp ((3 / 2 : ℝ) * ((m : ℝ) * (k : ℝ))) := by
    have hlog_eq : (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
        TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
        ((N : ℝ) / 2) ^ (-(((m : ℝ) * (k : ℝ)) / 2)) =
        Real.exp (Real.log (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) -
          ((m : ℝ) * (k : ℝ) / 2) * Real.log ((N : ℝ) / 2)) := by
      rw [Real.exp_sub, Real.exp_log hgam_pos, Real.rpow_def_of_pos (by positivity)]
      conv_rhs => rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [hlog_eq]
    refine Real.exp_le_exp.mpr ?_
    have habs := (le_abs_self _).trans (abs_log_multivariateGamma_div_sub_le hN)
    have hN' : 2 * ((m : ℝ) + (k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN
    have hmk_le : (m : ℝ) + (k : ℝ) ≤ (N : ℝ) / 2 := by linarith
    calc Real.log (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) -
            ((m : ℝ) * (k : ℝ) / 2) * Real.log ((N : ℝ) / 2)
        ≤ 3 * ((m : ℝ) * (k : ℝ) * ((m : ℝ) + (k : ℝ))) / (N : ℝ) := habs
      _ ≤ 3 * ((m : ℝ) * (k : ℝ) * ((N : ℝ) / 2)) / (N : ℝ) := by gcongr
      _ = (3 / 2 : ℝ) * ((m : ℝ) * (k : ℝ)) := by field_simp [hN_pos.ne']
  have h2_le : (2 : ℝ) ^ (m * k) ≤ Real.exp ((m : ℝ) * (k : ℝ)) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m * k)), Real.exp_le_exp, Real.log_pow]
    push_cast
    exact (mul_le_mul_of_nonneg_left hlog2
      (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k))).trans_eq (mul_one _)
  rw [hC_gauss]
  have hmk_nn : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ) := by positivity
  calc (2 : ℝ) ^ (m * k) *
        ((TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          ((N : ℝ) / 2) ^ (-(((m : ℝ) * (k : ℝ)) / 2)))
      ≤ Real.exp ((m : ℝ) * (k : ℝ)) * Real.exp ((3 / 2 : ℝ) * ((m : ℝ) * (k : ℝ))) :=
        mul_le_mul h2_le hgam_le (by positivity) (Real.exp_nonneg _)
    _ = Real.exp ((5 / 2 : ℝ) * ((m : ℝ) * (k : ℝ))) := by
        rw [← Real.exp_add, show (m : ℝ) * (k : ℝ) + 3 / 2 * ((m : ℝ) * (k : ℝ)) =
          (5 / 2 : ℝ) * ((m : ℝ) * (k : ℝ)) by ring]
    _ ≤ Real.exp (3 * ((m : ℝ) * (k : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)

private lemma haarBlockPDF_tail_pointwise {N m k : ℕ} (hN : 2 * (m + k + 1) ≤ N)
    {R : ℝ} (hR0 : 0 ≤ R) (A : Matrix (Fin m) (Fin k) ℝ) :
    {A : Matrix (Fin m) (Fin k) ℝ | R < Real.sqrt N * Real.sqrt (frobeniusNormSq A)}.indicator
      (haarBlockPDF N m k) A ≤
      ENNReal.ofReal (Real.exp (- R ^ 2 / 16) *
        (TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2))) *
        Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace)) := by
  have hmk : m + k ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_r : 2 * ((m : ℝ) + (k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN
  set C_const : ℝ := TauCeti.multivariateGamma m ((N : ℝ) / 2) /
    (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
      TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2))
  have hmN_lt : ((m : ℝ) - 1) / 2 < (N : ℝ) / 2 := by linarith
  have hmNk_lt : ((m : ℝ) - 1) / 2 < ((N : ℝ) - (k : ℝ)) / 2 := by linarith
  have hC_pos : 0 < C_const :=
    div_pos (TauCeti.multivariateGamma_pos hmN_lt)
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (TauCeti.multivariateGamma_pos hmNk_lt))
  by_cases hA : A ∈ {A : Matrix (Fin m) (Fin k) ℝ |
      R < Real.sqrt N * Real.sqrt (frobeniusNormSq A)}
  · rw [Set.indicator_of_mem hA, haarBlockPDF_def]
    by_cases hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1
    · rw [haarBlockPDFReal_of_norm_lt hmk hnorm]
      refine ENNReal.ofReal_le_ofReal ?_
      -- Step 1: Bound `det(1 - A Aᵀ)^((N - k - m - 1)/2) ≤ exp(-(N/4) tr(A Aᵀ))`.
      obtain ⟨hdet_pos, hdet_le⟩ :=
        det_one_sub_posSemidef_le_exp_neg_trace (posSemidef_mul_transpose_self A) hnorm
      have htr_nn : 0 ≤ (A * Aᵀ).trace := by
        rw [← frobeniusNormSq_eq_trace_mul_transpose]; exact frobeniusNormSq_nonneg A
      have hdet_le_one : (1 - A * Aᵀ).det ≤ 1 :=
        hdet_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr htr_nn))
      have hexp_ge : (N : ℝ) / 4 ≤ ((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2 := by linarith
      have hdet_pow : (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2) ≤
          Real.exp (-((N : ℝ) / 4) * (A * Aᵀ).trace) := by
        calc (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2)
            ≤ (1 - A * Aᵀ).det ^ ((N : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_ge hdet_pos hdet_le_one hexp_ge
          _ ≤ (Real.exp (-(A * Aᵀ).trace)) ^ ((N : ℝ) / 4) :=
              Real.rpow_le_rpow hdet_pos.le hdet_le (by positivity)
          _ = Real.exp (-((N : ℝ) / 4) * (A * Aᵀ).trace) := by
              rw [← Real.exp_mul]; congr 1; ring
      -- Step 2: Peel off half the Gaussian exponent on `N tr(A Aᵀ) > R^2`.
      have hR_sq : R ^ 2 ≤ (N : ℝ) * (A * Aᵀ).trace := by
        have hsq : R ^ 2 < (Real.sqrt N * Real.sqrt (frobeniusNormSq A)) ^ 2 :=
          pow_lt_pow_left₀ hA hR0 two_ne_zero
        rw [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (frobeniusNormSq_nonneg A),
          frobeniusNormSq_eq_trace_mul_transpose] at hsq
        exact hsq.le
      have htail_exp : Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace) ≤ Real.exp (- R ^ 2 / 16) :=
        Real.exp_le_exp.mpr (by linarith [sq_nonneg R])
      have hsplit_exp : Real.exp (-((N : ℝ) / 4) * (A * Aᵀ).trace) =
          Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace) *
            Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace) := by
        rw [← Real.exp_add]; congr 1; ring
      calc C_const * (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2)
          ≤ C_const * Real.exp (-((N : ℝ) / 4) * (A * Aᵀ).trace) :=
            mul_le_mul_of_nonneg_left hdet_pow hC_pos.le
        _ = C_const * (Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace) *
              Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace)) := by rw [hsplit_exp]
        _ ≤ C_const * (Real.exp (- R ^ 2 / 16) *
              Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right htail_exp (Real.exp_nonneg _)) hC_pos.le
        _ = Real.exp (- R ^ 2 / 16) * C_const *
              Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace) := by ring
    · rw [haarBlockPDFReal_of_not_norm_lt (fun h ↦ hnorm h.2), ENNReal.ofReal_zero]; exact bot_le
  · rw [Set.indicator_of_notMem hA]; exact bot_le

private lemma measurableSet_sqrt_mul_sum_sq_gt (N m k : ℕ) (R : ℝ) :
    MeasurableSet {A : Matrix (Fin m) (Fin k) ℝ |
      R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2)} := by
  have hcont : Continuous fun A : Matrix (Fin m) (Fin k) ℝ ↦
      Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2) := by
    fun_prop
  exact measurableSet_lt measurable_const hcont.measurable

/-- **Meckes's sub-Gaussian Frobenius tail bound (Stiefel form, explicit sum-of-squares)**:
for `2 * (m + k + 1) ≤ N` and `R ≥ 0` with `4 * (m * k) ≤ R ^ 2`, under
`Matrix.stiefelRowHaarProb m N hm`, the probability that
`Real.sqrt N * Real.sqrt (∑ i, ∑ j, (Matrix.leftColsBlock k hk V i j) ^ 2) > R` is at most
`Real.exp (3 * (m * k) - R ^ 2 / 16)`. -/
theorem measureReal_sqrt_mul_sqrt_sum_sq_gt_le {N m k : ℕ} (hN : 2 * (m + k + 1) ≤ N)
    {R : ℝ} (hR0 : 0 ≤ R) (_hR : 4 * ((m : ℝ) * (k : ℝ)) ≤ R ^ 2) :
    let hm : m ≤ N := by omega
    let hk : k ≤ N := by omega
    (Matrix.stiefelRowHaarProb m N hm).real
      {V : Matrix (Fin m) (Fin N) ℝ |
        R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k,
          (Matrix.leftColsBlock k hk V i j) ^ 2)} ≤
      Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16) := by
  intro hm hk
  have hmk : m + k ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_r : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
  have hmk_r : (m : ℝ) + (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmk
  set E₀ : Set (Matrix (Fin m) (Fin k) ℝ) :=
    {A | R < Real.sqrt N * Real.sqrt (frobeniusNormSq A)}
  have hE₀_meas : MeasurableSet E₀ := measurableSet_sqrt_mul_sum_sq_gt N m k R
  have hpre : {V : Matrix (Fin m) (Fin N) ℝ |
      R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k,
        (Matrix.leftColsBlock k hk V i j) ^ 2)} =
      (Matrix.leftColsBlock k hk) ⁻¹' E₀ := rfl
  -- Step 1: Push the tail event to `haarBlockPDF` on `m × k` matrices via Jiang's density law.
  rw [Measure.real, hpre, ← Measure.map_apply (Matrix.measurable_leftColsBlock k hk) hE₀_meas,
    map_leftColsBlock_stiefelRowHaarProb hmk, withDensity_apply _ hE₀_meas,
    ← lintegral_indicator hE₀_meas]
  set C_const : ℝ := TauCeti.multivariateGamma m ((N : ℝ) / 2) /
    (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
      TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2))
  have hmN_lt : ((m : ℝ) - 1) / 2 < (N : ℝ) / 2 := by linarith
  have hmNk_lt : ((m : ℝ) - 1) / 2 < ((N : ℝ) - (k : ℝ)) / 2 := by linarith
  have hC_pos : 0 < C_const :=
    div_pos (TauCeti.multivariateGamma_pos hmN_lt)
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (TauCeti.multivariateGamma_pos hmNk_lt))
  have hmeas_dom : Measurable (fun A : Matrix (Fin m) (Fin k) ℝ ↦
      ENNReal.ofReal (Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace))) :=
    ((Continuous.matrix_trace (continuous_id.matrix_mul
      (Continuous.matrix_transpose continuous_id))).const_mul _).rexp.measurable.ennreal_ofReal
  -- Step 2: Dominate by the Gaussian kernel and evaluate the full-space Gaussian integral.
  have hint_le : (∫⁻ A : Matrix (Fin m) (Fin k) ℝ, E₀.indicator (haarBlockPDF N m k) A ∂volume) ≤
      ENNReal.ofReal (Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16)) := by
    calc (∫⁻ A : Matrix (Fin m) (Fin k) ℝ, E₀.indicator (haarBlockPDF N m k) A ∂volume)
        ≤ ∫⁻ A : Matrix (Fin m) (Fin k) ℝ,
            ENNReal.ofReal (Real.exp (- R ^ 2 / 16) * C_const) *
              ENNReal.ofReal (Real.exp (-((N : ℝ) / 8) * (A * Aᵀ).trace)) ∂volume := by
          refine lintegral_mono fun A ↦ (haarBlockPDF_tail_pointwise hN hR0 A).trans_eq ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hC_pos.le)]
      _ = ENNReal.ofReal (Real.exp (- R ^ 2 / 16) * C_const *
            ((Real.pi / ((N : ℝ) / 8)) ^ (((m : ℝ) * (k : ℝ)) / 2))) := by
          rw [lintegral_const_mul _ hmeas_dom,
            lintegral_exp_neg_mul_trace_mul_transpose (div_pos hN_pos (by norm_num)),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hC_pos.le)]
      _ ≤ ENNReal.ofReal (Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.exp (- R ^ 2 / 16) * C_const *
                (Real.pi / ((N : ℝ) / 8)) ^ (((m : ℝ) * (k : ℝ)) / 2)
              = Real.exp (- R ^ 2 / 16) *
                  (C_const * (Real.pi / ((N : ℝ) / 8)) ^ (((m : ℝ) * (k : ℝ)) / 2)) := by ring
            _ ≤ Real.exp (- R ^ 2 / 16) * Real.exp (3 * ((m : ℝ) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left (haarBlock_const_mul_gauss_le hN) (Real.exp_nonneg _)
            _ = Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16) := by
                rw [← Real.exp_add]; congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hint_le

/-- **Meckes's sub-Gaussian Frobenius tail bound (Orthogonal form, explicit sum-of-squares)**:
for `2 * (m + k + 1) ≤ N` and `R ≥ 0` with `4 * (m * k) ≤ R ^ 2`, under
`MeasureTheory.orthogonalHaarProbMeasure N`, the probability that
`Real.sqrt N * Real.sqrt (∑ i, ∑ j, (Matrix.upperLeftBlock m k hm hk g.1 i j) ^ 2) > R` is at
most `Real.exp (3 * (m * k) - R ^ 2 / 16)`. -/
theorem measureReal_sqrt_mul_sqrt_sum_sq_gt_le_orthogonalHaarProb {N m k : ℕ}
    (hN : 2 * (m + k + 1) ≤ N) {R : ℝ} (hR0 : 0 ≤ R) (hR : 4 * ((m : ℝ) * (k : ℝ)) ≤ R ^ 2) :
    let hm : m ≤ N := by omega
    let hk : k ≤ N := by omega
    (MeasureTheory.orthogonalHaarProbMeasure N).real
      {g : Matrix.orthogonalGroup (Fin N) ℝ |
        R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k,
          (Matrix.upperLeftBlock m k hm hk g.1 i j) ^ 2)} ≤
      Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16) := by
  intro hm hk
  set E₀ : Set (Matrix (Fin m) (Fin k) ℝ) :=
    {A | R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2)}
  have hE₀_meas : MeasurableSet E₀ := measurableSet_sqrt_mul_sum_sq_gt N m k R
  have hmeas_ul : Measurable (fun g : Matrix.orthogonalGroup (Fin N) ℝ ↦
      Matrix.upperLeftBlock m k hm hk g.1) :=
    (Matrix.measurable_upperLeftBlock m k hm hk).comp measurable_subtype_coe
  have hreal_eq : (MeasureTheory.orthogonalHaarProbMeasure N).real
      {g : Matrix.orthogonalGroup (Fin N) ℝ |
        R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k,
          (Matrix.upperLeftBlock m k hm hk g.1 i j) ^ 2)} =
      (Matrix.stiefelRowHaarProb m N hm).real
        {V : Matrix (Fin m) (Fin N) ℝ |
          R < Real.sqrt N * Real.sqrt (∑ i : Fin m, ∑ j : Fin k,
            (Matrix.leftColsBlock k hk V i j) ^ 2)} := by
    change (MeasureTheory.orthogonalHaarProbMeasure N).real
        ((fun g : Matrix.orthogonalGroup (Fin N) ℝ ↦
          Matrix.upperLeftBlock m k hm hk g.1) ⁻¹' E₀) =
      (Matrix.stiefelRowHaarProb m N hm).real ((Matrix.leftColsBlock k hk) ⁻¹' E₀)
    rw [Measure.real, Measure.real, ← Measure.map_apply hmeas_ul hE₀_meas,
      ← Measure.map_apply (Matrix.measurable_leftColsBlock k hk) hE₀_meas,
      Matrix.map_leftColsBlock_stiefelRowHaarProb_eq_map_upperLeftBlock_orthogonalHaarProb hm hk]
  rw [hreal_eq]
  exact measureReal_sqrt_mul_sqrt_sum_sq_gt_le hN hR0 hR

open scoped Matrix.Norms.Frobenius in
/-- **Meckes's sub-Gaussian Frobenius tail bound (Stiefel form)**: for `2 * (m + k + 1) ≤ N` and
`R ≥ 0` with `4 * (m * k) ≤ R ^ 2`, under `Matrix.stiefelRowHaarProb m N hm`,
`ℙ(√N ‖leftColsBlock k hk V‖_F > R) ≤ exp(3 m k - R² / 16)`. -/
theorem measureReal_sqrt_mul_frobenius_norm_gt_le {N m k : ℕ} (hN : 2 * (m + k + 1) ≤ N)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : 4 * ((m : ℝ) * (k : ℝ)) ≤ R ^ 2) :
    let hm : m ≤ N := by omega
    let hk : k ≤ N := by omega
    (Matrix.stiefelRowHaarProb m N hm).real
      {V : Matrix (Fin m) (Fin N) ℝ |
        R < Real.sqrt N * ‖Matrix.leftColsBlock k hk V‖} ≤
      Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16) := by
  intro hm hk
  simp_rw [frobenius_norm_eq_sqrt_frobeniusNormSq, frobeniusNormSq_apply]
  exact measureReal_sqrt_mul_sqrt_sum_sq_gt_le hN hR0 hR

open scoped Matrix.Norms.Frobenius in
/-- **Meckes's sub-Gaussian Frobenius tail bound (Orthogonal form)**: for `2 * (m + k + 1) ≤ N` and
`R ≥ 0` with `4 * (m * k) ≤ R ^ 2`, under `MeasureTheory.orthogonalHaarProbMeasure N`,
`ℙ(√N ‖upperLeftBlock m k hm hk g.1‖_F > R) ≤ exp(3 m k - R² / 16)`. -/
theorem measureReal_sqrt_mul_frobenius_norm_gt_le_orthogonalHaarProb {N m k : ℕ}
    (hN : 2 * (m + k + 1) ≤ N) {R : ℝ} (hR0 : 0 ≤ R) (hR : 4 * ((m : ℝ) * (k : ℝ)) ≤ R ^ 2) :
    let hm : m ≤ N := by omega
    let hk : k ≤ N := by omega
    (MeasureTheory.orthogonalHaarProbMeasure N).real
      {g : Matrix.orthogonalGroup (Fin N) ℝ |
        R < Real.sqrt N * ‖Matrix.upperLeftBlock m k hm hk g.1‖} ≤
      Real.exp (3 * ((m : ℝ) * (k : ℝ)) - R ^ 2 / 16) := by
  intro hm hk
  simp_rw [frobenius_norm_eq_sqrt_frobeniusNormSq, frobeniusNormSq_apply]
  exact measureReal_sqrt_mul_sqrt_sum_sq_gt_le_orthogonalHaarProb hN hR0 hR

end TailBounds

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness at `N = 4, m = 1, k = 1`: for any `1 × 1` matrix `A` with `|A 0 0| < 1`,
`haarBlockPDFReal 4 1 1 A = (2 / Real.pi) * Real.sqrt (1 - (A 0 0) ^ 2)`. -/
theorem haarBlockPDFReal_four_one_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : |A 0 0| < 1) :
    haarBlockPDFReal 4 1 1 A = (2 / Real.pi) * Real.sqrt (1 - (A 0 0) ^ 2) := by
  have h1m : (1 : Matrix (Fin 1) (Fin 1) ℝ) - A * Aᵀ =
      Matrix.of fun _ _ ↦ 1 - (A 0 0) ^ 2 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, sq]
  have hpos_val : 0 < 1 - (A 0 0) ^ 2 := by
    have hsq : (A 0 0) ^ 2 < 1 := by nlinarith [abs_lt.mp hA]
    linarith
  have hposDef : (1 - A * Aᵀ).PosDef := by
    rw [h1m]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i; fin_cases j; simp) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hdot : star x ⬝ᵥ (Matrix.of fun _ _ : Fin 1 ↦ 1 - (A 0 0) ^ 2) *ᵥ x =
        (1 - (A 0 0) ^ 2) * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, sq]; ring
    rw [hdot]; exact mul_pos hpos_val (sq_pos_iff.mpr hx0)
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1 :=
    (posDef_one_sub_mul_transpose_iff_norm_lt_one A).mp hposDef
  rw [haarBlockPDFReal_of_norm_lt (by omega) hnorm]
  have hG2 : TauCeti.multivariateGamma 1 ((4 : ℕ) / 2 : ℝ) = 1 := by
    norm_num [TauCeti.multivariateGamma_one, Real.Gamma_two]
  have hG32 : TauCeti.multivariateGamma 1 ((((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) =
      Real.sqrt Real.pi / 2 := by
    rw [show ((((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
      TauCeti.multivariateGamma_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hdet : (1 - A * Aᵀ).det = 1 - (A 0 0) ^ 2 := by
    rw [h1m, Matrix.det_fin_one, Matrix.of_apply]
  rw [hG2, hG32, hdet]
  have hpi_sq : Real.pi ^ ((((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / 2) = Real.sqrt Real.pi := by
    norm_num [Real.sqrt_eq_rpow]
  have hpow_half : (1 - (A 0 0) ^ 2) ^ ((((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2) =
      Real.sqrt (1 - (A 0 0) ^ 2) := by
    norm_num [Real.sqrt_eq_rpow]
  rw [hpi_sq, hpow_half]
  field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [Real.sq_sqrt Real.pi_pos.le]

open scoped Matrix.Norms.Frobenius in
/-- Non-vacuity witness at `N = 6, m = 1, k = 1` for the multivariate Gamma quotient bound and
Meckes's sub-Gaussian Frobenius tail bound on both `Matrix.stiefelRowHaarProb 1 6` and
`MeasureTheory.orthogonalHaarProbMeasure 6`. -/
theorem haarBlockDensity_tail_witness_six_one_one :
    |Real.log (TauCeti.multivariateGamma 1 ((6 : ℝ) / 2) /
        TauCeti.multivariateGamma 1 (((6 : ℝ) - (1 : ℝ)) / 2)) -
      ((1 : ℝ) * (1 : ℝ) / 2) * Real.log ((6 : ℝ) / 2)| ≤ 1 ∧
    (Matrix.stiefelRowHaarProb 1 6 (by omega)).real
      {V : Matrix (Fin 1) (Fin 6) ℝ |
        8 < Real.sqrt 6 * ‖Matrix.leftColsBlock 1 (by omega) V‖} ≤ Real.exp (-1) ∧
    (MeasureTheory.orthogonalHaarProbMeasure 6).real
      {g : Matrix.orthogonalGroup (Fin 6) ℝ |
        8 < Real.sqrt 6 * ‖Matrix.upperLeftBlock 1 1 (by omega) (by omega) g.1‖} ≤
      Real.exp (-1) := by
  have hN : 2 * (1 + 1 + 1) ≤ 6 := by omega
  have hR0 : (0 : ℝ) ≤ 8 := by norm_num
  have hR : 4 * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ≤ (8 : ℝ) ^ 2 := by norm_num
  have hgam := abs_log_multivariateGamma_div_sub_le (N := 6) (m := 1) (k := 1) hN
  have hstief := measureReal_sqrt_mul_frobenius_norm_gt_le (N := 6) (m := 1) (k := 1) hN hR0 hR
  have horth := measureReal_sqrt_mul_frobenius_norm_gt_le_orthogonalHaarProb
    (N := 6) (m := 1) (k := 1) hN hR0 hR
  norm_num at hgam hstief horth ⊢
  exact ⟨hgam, hstief, horth⟩

end Witnesses

end TauCeti.Probability
