/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.BipartiteWishartClt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Wishart.Transforms

/-!
# High-Dimensional Bipartite Wishart Total Variation CLT (`n ≫ d²`)

This module proves the high-dimensional bipartite Wishart-to-Ginibre total variation central limit
theorem of Brennan, Bresler, and Huang (2021, Theorem 2.6) unconditionally under standard Lean
axioms: for sequences `d, n : ℕ → ℕ` with `1 ≤ d m`, `1 ≤ n m`, and `(d m) ^ 2 / n m → 0`, the
bipartite Wishart cross-product law `bipartiteWishartProdLaw (n m) (d m)` converges to
`ginibreReal (d m) (d m)` in normalized total variation distance `probTvDist`.

## Main results

* `PaperLib.ProbabilityTheory.probTvDist_bipartiteWishartProdLaw_ginibreReal_le`: explicit
  non-asymptotic total variation bound parameterized by any truncation radius `η ∈ (0, 1 / 4]`.
* `PaperLib.ProbabilityTheory.bbh_bipartite_wishart_to_ginibre_tv_clt`: unconditional proof that
  `probTvDist (bipartiteWishartProdLaw (n m) (d m)) (ginibreReal (d m) (d m)) → 0` whenever
  `1 ≤ d m`, `1 ≤ n m`, and `((d m : ℝ) ^ 2) / (n m : ℝ) → 0`.

## References

* M. Brennan, G. Bresler, and B. Huang, *De Finetti-Style Results for Wishart Matrices:
  Combinatorial Structure and Phase Transitions*, arXiv:2103.14011 (2021), Theorem 2.6.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Logarithmic, Spectral, and Frobenius Bounds -/

private lemma neg_log_one_sub_le_add_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  let φ : ℝ → ℝ := fun x ↦ x + x ^ 2 + Real.log (1 - x)
  have hderiv : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt φ (x * (1 - 2 * x) / (1 - x)) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2) (1 + 2 * x) x := by
      simpa using (hasDerivAt_id x).fun_add (hasDerivAt_pow 2 x)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      (by simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x) :
        HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x).log h1x.ne'
    refine (hd1.fun_add hd2).congr_deriv ?_; field_simp [h1x.ne']; ring
  have hge : 0 ≤ φ u := by
    have hcont : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ContinuousAt φ x :=
      fun x hx ↦ (hderiv x hx).continuousAt
    have hdiff : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), DifferentiableAt ℝ φ x :=
      fun x hx ↦ (hderiv x hx).differentiableAt
    rcases le_total 0 u with h0 | h0
    · have hmono : MonotoneOn φ (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x hx ↦ (hcont x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousWithinAt)
        (fun x hx ↦ (hdiff x ⟨by linarith [(interior_subset hx).1],
          by linarith [(interior_subset hx).2]⟩).differentiableWithinAt)
        (fun x hx ↦ by
          have hxi := interior_subset hx
          rw [(hderiv x ⟨by linarith [hxi.1], by linarith [hxi.2]⟩).deriv]
          exact div_nonneg (mul_nonneg hxi.1 (by linarith [hxi.2])) (by linarith [hxi.2]))
      simpa [φ] using hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    · have hanti : AntitoneOn φ (Icc u 0) := antitoneOn_of_deriv_nonpos (convex_Icc u 0)
        (fun x hx ↦ (hcont x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousWithinAt)
        (fun x hx ↦ (hdiff x ⟨by linarith [(interior_subset hx).1],
          by linarith [(interior_subset hx).2]⟩).differentiableWithinAt)
        (fun x hx ↦ by
          have hxi := interior_subset hx
          rw [(hderiv x ⟨by linarith [hxi.1], by linarith [hxi.2]⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hxi.2 (by linarith [hxi.2])) (by linarith [hxi.2]))
      simpa [φ] using hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp only [φ] at hge; linarith

private lemma log_one_add_ge_sub_half_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hderiv : ∀ x ∈ Icc (0 : ℝ) u, HasDerivAt ψ (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [id_eq] using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hd2 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := by
      simpa using (hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)
    refine (hd1.fun_sub hd2).congr_deriv ?_; field_simp [h1x.ne']; ring
  have hmono : MonotoneOn ψ (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x (interior_subset hx)).deriv]
      exact div_nonneg (sq_nonneg _) (by linarith [(interior_subset hx).1]))
  have hge : 0 ≤ ψ u := by simpa [ψ] using hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [ψ] at hge; linarith

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma abs_eigenvalues_le_l2_opNorm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) (j : Fin d) :
    |hB.eigenvalues j| ≤ ‖B‖ := by
  let v := hB.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 j
  have heig : Matrix.toEuclideanCLM (𝕜 := ℝ) B v = hB.eigenvalues j • v := by
    rw [Matrix.toEuclideanCLM_apply]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.toEuclideanLin_eigenvectorBasis j
  calc |hB.eigenvalues j|
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B v‖ := by
        rw [heig, norm_smul, Real.norm_eq_abs, hv, mul_one]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖v‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v
    _ = ‖B‖ := by rw [hv, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

private lemma l2_opNorm_le_of_isHermitian {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → |⟪x, B.toEuclideanLin x⟫| ≤ M) :
    ‖B‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  let b := hB.eigenvectorBasis
  have hx_repr : x = ∑ j : Fin d, ⟪b j, x⟫ • b j := (b.sum_repr' x).symm
  have hBx : Matrix.toEuclideanCLM (𝕜 := ℝ) B x =
      ∑ j : Fin d, (hB.eigenvalues j * ⟪b j, x⟫) • b j := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.toEuclideanCLM_apply]
    have he : B.toEuclideanLin (b j) = hB.eigenvalues j • b j := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.toEuclideanLin_eigenvectorBasis j
    rw [he, smul_smul, mul_comm]
  have hnorm_Bx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ^ 2 =
      ∑ j : Fin d, (hB.eigenvalues j) ^ 2 * ⟪b j, x⟫ ^ 2 := by
    rw [hBx, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [conj_trivial]; ring
  have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin d, ⟪b j, x⟫ ^ 2 := by
    conv_lhs => rw [hx_repr]
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [conj_trivial]; ring
  have heig_le : ∀ j : Fin d, (hB.eigenvalues j) ^ 2 ≤ M ^ 2 := fun j ↦ by
    have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
    have hq := hquad (b j) hbj
    have he : B.toEuclideanLin (b j) = hB.eigenvalues j • b j := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.toEuclideanLin_eigenvectorBasis j
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hbj, one_pow, mul_one] at hq
    nlinarith [abs_nonneg (hB.eigenvalues j), sq_abs (hB.eigenvalues j)]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [hnorm_Bx, mul_pow, hnorm_x, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig_le j) (sq_nonneg _)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hM (norm_nonneg x))] at hrt

private lemma l2_opNorm_le_two_mul_net {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 1)
    (hN_cov : IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (N : Set _))
    {t : ℝ} (ht : 0 ≤ t) (hbound : ∀ v ∈ N, |⟪v, B.toEuclideanLin v⟫| ≤ t) : ‖B‖ ≤ 2 * t := by
  have hle : ‖B‖ ≤ t + (1 / 2 : ℝ) * ‖B‖ := by
    refine l2_opNorm_le_of_isHermitian hB (by positivity) fun x hx ↦ ?_
    obtain ⟨v, hv_mem, hv_edist⟩ := hN_cov (by simpa [mem_sphere_zero_iff_norm] : x ∈ sphere 0 1)
    have hv_norm : ‖v‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hN_sub hv_mem
    have hdist : ‖x - v‖ ≤ 1 / 4 := by
      have hd_le : dist x v ≤ ((1 / 4 : ℝ≥0) : ℝ) := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ≥0)),
          ← edist_dist, ENNReal.ofReal_coe_nnreal]; exact hv_edist
      simpa [dist_eq_norm] using hd_le
    have hdecomp : ⟪x, B.toEuclideanLin x⟫ =
        ⟪v, B.toEuclideanLin v⟫ + ⟪x - v, B.toEuclideanLin x⟫ +
          ⟪v, B.toEuclideanLin (x - v)⟫ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have hbilin : ∀ a b : EuclideanSpace ℝ (Fin d),
        |⟪a, B.toEuclideanLin b⟫| ≤ ‖a‖ * (‖B‖ * ‖b‖) := fun a b ↦ by
      have h1 : |⟪a, B.toEuclideanLin b⟫| ≤ ‖a‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B b‖ := by
        rw [Matrix.toEuclideanCLM_apply]; exact abs_real_inner_le_norm _ _
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm b
    have hterm1 : |⟪x - v, B.toEuclideanLin x⟫| ≤ (1 / 4 : ℝ) * ‖B‖ := by
      have h := hbilin (x - v) x; rw [hx, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg B))
    have hterm2 : |⟪v, B.toEuclideanLin (x - v)⟫| ≤ (1 / 4 : ℝ) * ‖B‖ := by
      have h := hbilin v (x - v); rw [hv_norm, one_mul, mul_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg B))
    have hv_bd := hbound v hv_mem
    calc |⟪x, B.toEuclideanLin x⟫|
        ≤ |⟪v, B.toEuclideanLin v⟫ + ⟪x - v, B.toEuclideanLin x⟫| +
            |⟪v, B.toEuclideanLin (x - v)⟫| := by rw [hdecomp]; exact abs_add_le _ _
      _ ≤ (|⟪v, B.toEuclideanLin v⟫| + |⟪x - v, B.toEuclideanLin x⟫|) +
            |⟪v, B.toEuclideanLin (x - v)⟫| := by gcongr; exact abs_add_le _ _
      _ ≤ t + (1 / 2 : ℝ) * ‖B‖ := by linarith
  linarith

private lemma neg_log_det_one_sub_hermitian_le {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) (hnorm : ‖B‖ ≤ 1 / 2) :
    (1 - B).PosDef ∧ -Real.log (1 - B).det ≤ B.trace + (B ^ 2).trace := by
  have heig : ∀ j : Fin d, |hB.eigenvalues j| ≤ 1 / 2 := fun j ↦
    (abs_eigenvalues_le_l2_opNorm hB j).trans hnorm
  have hpd : (1 - B).PosDef := by
    simpa only [one_smul] using (hB.posDef_one_sub_smul_iff (1 : ℝ)).mpr fun j ↦ by
      linarith [(abs_le.mp (heig j)).2]
  refine ⟨hpd, ?_⟩
  have hdet : (1 - B).det = ∏ j : Fin d, (1 - hB.eigenvalues j) := by
    simpa only [one_smul, one_mul, RCLike.ofReal_real_eq_id, id_eq] using
      hB.det_one_sub_smul (1 : ℝ)
  rw [hdet, Real.log_prod fun j _ ↦ (by linarith [(abs_le.mp (heig j)).2] :
      0 < 1 - hB.eigenvalues j).ne', ← Finset.sum_neg_distrib]
  have htr1 : B.trace = ∑ j : Fin d, hB.eigenvalues j := by
    simpa using hB.trace_pow_eq_sum_eigenvalues_pow 1
  have htr2 : (B ^ 2).trace = ∑ j : Fin d, hB.eigenvalues j ^ 2 := by
    simpa using hB.trace_pow_eq_sum_eigenvalues_pow 2
  rw [htr1, htr2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ neg_log_one_sub_le_add_sq (heig j)

private lemma frobSq_eq_trace_mul_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (M * Mᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobSq_mul_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    ((M * N) * (M * N)ᵀ).trace ≤ ‖M‖ ^ 2 * (N * Nᵀ).trace := by
  rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Finset.sum_comm,
    Finset.sum_comm (f := fun i j ↦ N i j ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let col : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ N i j
  have h1 : ∑ i : Fin d, (M * N) i j ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M col‖ ^ 2 := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h2 : ∑ i : Fin d, N i j ^ 2 = ‖col‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [h1, h2, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm col

private lemma trace_sq_hermitian_le_card_mul_opNorm_sq {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) :
    (B ^ 2).trace ≤ (d : ℝ) * ‖B‖ ^ 2 := by
  have htr2 : (B ^ 2).trace = ∑ j : Fin d, hB.eigenvalues j ^ 2 := by
    simpa using hB.trace_pow_eq_sum_eigenvalues_pow 2
  rw [htr2]
  calc ∑ j : Fin d, hB.eigenvalues j ^ 2
      ≤ ∑ _j : Fin d, ‖B‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := abs_eigenvalues_le_l2_opNorm hB j
        nlinarith [abs_nonneg (hB.eigenvalues j), sq_abs (hB.eigenvalues j)]
    _ = (d : ℝ) * ‖B‖ ^ 2 := by simp

private lemma inv_sub_one_add_inv_posDef {d : ℕ} {Δ₁ Δ₂ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ₁ : Δ₁.IsHermitian) (hΔ₂ : Δ₂.IsHermitian)
    (hn₁ : ‖Δ₁‖ ≤ 1 / 4) (hn₂ : ‖Δ₂‖ ≤ 1 / 4) :
    (1 + Δ₁).PosDef ∧ (1 + Δ₂).PosDef ∧ ((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1).PosDef := by
  have hpd_aux : ∀ {Δ : Matrix (Fin d) (Fin d) ℝ}, Δ.IsHermitian → ‖Δ‖ ≤ 1 / 4 →
      (1 + Δ).PosDef ∧
        ∀ x : EuclideanSpace ℝ (Fin d), (4 / 5 : ℝ) * ‖x‖ ^ 2 ≤
          ⟪x, (1 + Δ)⁻¹.toEuclideanLin x⟫ := by
    intro Δ hΔ hn
    have hpd : (1 + Δ).PosDef := by
      have h := (hΔ.posDef_one_sub_smul_iff (-1 : ℝ)).mpr fun j ↦ by
        have := (abs_le.mp ((abs_eigenvalues_le_l2_opNorm hΔ j).trans hn)).1
        linarith
      simpa [sub_neg_eq_add] using h
    refine ⟨hpd, fun x ↦ ?_⟩
    set S := 1 + Δ
    have hS_herm : S.IsHermitian := hpd.isHermitian
    have hS_eig_le : ∀ j : Fin d, hS_herm.eigenvalues j ≤ 5 / 4 := fun j ↦ by
      have hle : hS_herm.eigenvalues j ≤ ‖S‖ :=
        (le_abs_self _).trans (abs_eigenvalues_le_l2_opNorm hS_herm j)
      have hnormS : ‖S‖ ≤ 5 / 4 := by
        calc ‖1 + Δ‖ ≤ ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖Δ‖ := norm_add_le _ _
          _ ≤ 1 + 1 / 4 := by
            have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
              rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
            linarith
          _ = 5 / 4 := by norm_num
      exact hle.trans hnormS
    have hquad_inv : ⟪x, S⁻¹.toEuclideanLin x⟫ =
        ∑ j : Fin d, (hS_herm.eigenvalues j)⁻¹ * ⟪hS_herm.eigenvectorBasis j, x⟫ ^ 2 := by
      let b := hS_herm.eigenvectorBasis
      have hx_repr : x = ∑ j : Fin d, ⟪b j, x⟫ • b j := (b.sum_repr' x).symm
      have hSinv_bj : ∀ j : Fin d,
          S⁻¹.toEuclideanLin (b j) = (hS_herm.eigenvalues j)⁻¹ • b j := fun j ↦ by
        have hpos := hpd.eigenvalues_pos j
        have he := hS_herm.toEuclideanLin_eigenvectorBasis j
        simp only [RCLike.ofReal_real_eq_id, id_eq] at he
        have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) S ((hS_herm.eigenvalues j)⁻¹ • b j) = b j := by
          rw [map_smul, Matrix.toEuclideanCLM_apply, he, smul_smul,
            inv_mul_cancel₀ hpos.ne', one_smul]
        calc S⁻¹.toEuclideanLin (b j)
            = Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
                (Matrix.toEuclideanCLM (𝕜 := ℝ) S ((hS_herm.eigenvalues j)⁻¹ • b j)) := by
              rw [h1, Matrix.toEuclideanCLM_apply]
          _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (S⁻¹ * S) ((hS_herm.eigenvalues j)⁻¹ • b j) := by
              rw [map_mul, mul_apply_eq_comp]
          _ = (hS_herm.eigenvalues j)⁻¹ • b j := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'),
                map_one, one_apply_eq_self]
      conv_lhs => rw [hx_repr]
      rw [map_sum]
      simp_rw [map_smul, hSinv_bj, smul_smul]
      rw [b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [conj_trivial]; ring
    have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin d, ⟪hS_herm.eigenvectorBasis j, x⟫ ^ 2 := by
      conv_lhs => rw [(hS_herm.eigenvectorBasis.sum_repr' x).symm]
      rw [← real_inner_self_eq_norm_sq, hS_herm.eigenvectorBasis.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [conj_trivial]; ring
    rw [hquad_inv, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hinv_ge : (4 / 5 : ℝ) ≤ (hS_herm.eigenvalues j)⁻¹ := by
      have hpos := hpd.eigenvalues_pos j
      rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hpos (hS_eig_le j)
    exact mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg _)
  obtain ⟨hpd1, hlb1⟩ := hpd_aux hΔ₁ hn₁
  obtain ⟨hpd2, hlb2⟩ := hpd_aux hΔ₂ hn₂
  refine ⟨hpd1, hpd2, ?_⟩
  have hM_herm : ((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1).IsHermitian :=
    (hpd1.inv.isHermitian.add hpd2.inv.isHermitian).sub Matrix.isHermitian_one
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦
    hv (by ext i; exact congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) h)
  have hdot : star v ⬝ᵥ (((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1) *ᵥ v) =
      ⟪x, (1 + Δ₁)⁻¹.toEuclideanLin x⟫ + ⟪x, (1 + Δ₂)⁻¹.toEuclideanLin x⟫ - ‖x‖ ^ 2 := by
    have h1 := Matrix.inner_toEuclideanCLM ((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1) x x
    rw [Matrix.toEuclideanCLM_apply] at h1
    have hstar : star v ⬝ᵥ (((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1) *ᵥ v) =
        ⟪x, ((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1).toEuclideanLin x⟫ := by
      simpa [x, dotProduct_comm] using h1.symm
    rw [hstar, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      toEuclideanLin_one_apply, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
  rw [hdot]
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  linarith [hlb1 x, hlb2 x]

private lemma mul_inv_add_inv_sub_one_mul {d : ℕ} {Δ₁ Δ₂ : Matrix (Fin d) (Fin d) ℝ}
    (h1 : (1 + Δ₁).PosDef) (h2 : (1 + Δ₂).PosDef) :
    (1 + Δ₁) * ((1 + Δ₁)⁻¹ + (1 + Δ₂)⁻¹ - 1) * (1 + Δ₂) = 1 - Δ₁ * Δ₂ := by
  have hi1 : (1 + Δ₁) * (1 + Δ₁)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h1.det_pos.ne')
  have hi2 : (1 + Δ₂)⁻¹ * (1 + Δ₂) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h2.det_pos.ne')
  set S₁ := 1 + Δ₁
  set S₂ := 1 + Δ₂
  calc S₁ * (S₁⁻¹ + S₂⁻¹ - 1) * S₂
      = (S₁ * S₁⁻¹) * S₂ + S₁ * (S₂⁻¹ * S₂) - S₁ * S₂ := by noncomm_ring
    _ = S₂ + S₁ - S₁ * S₂ := by rw [hi1, hi2, Matrix.one_mul, Matrix.mul_one]
    _ = 1 - Δ₁ * Δ₂ := by dsimp only [S₁, S₂]; noncomm_ring

private lemma det_one_sub_mul_rpow_le {d : ℕ} {Δ₁ Δ₂ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ₁ : Δ₁.IsHermitian) (hΔ₂ : Δ₂.IsHermitian)
    {η : ℝ} (hη : η ≤ 1 / 4) (hn₁ : ‖Δ₁‖ ≤ η) (hn₂ : ‖Δ₂‖ ≤ η) :
    0 < (1 - Δ₁ * Δ₂).det ∧ (1 - Δ₁ * Δ₂).det ^ (-(d : ℝ) / 2) ≤
      Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4 + ((d : ℝ) / 2) * (Δ₁ * Δ₂).trace) := by
  obtain ⟨hpd1, hpd2, hpdM⟩ := inv_sub_one_add_inv_posDef hΔ₁ hΔ₂ (hn₁.trans hη) (hn₂.trans hη)
  have hprod_eq := mul_inv_add_inv_sub_one_mul hpd1 hpd2
  have hdet_pos : 0 < (1 - Δ₁ * Δ₂).det := by
    rw [← hprod_eq, Matrix.det_mul, Matrix.det_mul]
    exact mul_pos (mul_pos hpd1.det_pos hpdM.det_pos) hpd2.det_pos
  refine ⟨hdet_pos, ?_⟩
  set A : Matrix (Fin d) (Fin d) ℝ := Δ₁ * Δ₂
  set H : Matrix (Fin d) (Fin d) ℝ := A + Aᵀ - A * Aᵀ
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; dsimp only [H]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose]; abel
  have hA_norm : ‖A‖ ≤ 1 / 16 := (Matrix.l2_opNorm_mul Δ₁ Δ₂).trans
    ((mul_le_mul (hn₁.trans hη) (hn₂.trans hη) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hAt_norm : ‖Aᵀ‖ ≤ 1 / 16 := by
    have hAt : Aᵀ = Δ₂ * Δ₁ := by
      dsimp only [A]; rw [Matrix.transpose_mul,
        show Δ₁ᵀ = Δ₁ by simpa [Matrix.IsHermitian] using hΔ₁.eq,
        show Δ₂ᵀ = Δ₂ by simpa [Matrix.IsHermitian] using hΔ₂.eq]
    rw [hAt]; exact (Matrix.l2_opNorm_mul Δ₂ Δ₁).trans
      ((mul_le_mul (hn₂.trans hη) (hn₁.trans hη) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hH_norm : ‖H‖ ≤ 1 / 2 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (Matrix.l2_opNorm_mul _ _)).trans
      (by nlinarith [hA_norm, hAt_norm, norm_nonneg A, norm_nonneg Aᵀ]))
  have hdet_sq : (1 - A).det ^ 2 = (1 - H).det := by
    have hmat : (1 - A) * (1 - A)ᵀ = 1 - H := by
      dsimp only [H]; simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]; abel
    calc (1 - A).det ^ 2 = (1 - A).det * (1 - A)ᵀ.det := by rw [sq, Matrix.det_transpose]
      _ = ((1 - A) * (1 - A)ᵀ).det := (Matrix.det_mul _ _).symm
      _ = (1 - H).det := by rw [hmat]
  have hlogH := (neg_log_det_one_sub_hermitian_le hH_herm hH_norm).2
  have htrH : H.trace ≤ 2 * A.trace := by
    dsimp only [H]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose, frobSq_eq_trace_mul_transpose]
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hA_frob : (A * Aᵀ).trace ≤ (d : ℝ) * η ^ 4 := by
    have hΔ2_sq : (Δ₂ * Δ₂ᵀ).trace = (Δ₂ ^ 2).trace := by
      rw [sq, show Δ₂ᵀ = Δ₂ by simpa [Matrix.IsHermitian] using hΔ₂.eq]
    have hΔ2_nn : 0 ≤ (Δ₂ ^ 2).trace := by
      rw [← hΔ2_sq, frobSq_eq_trace_mul_transpose]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (A * Aᵀ).trace ≤ ‖Δ₁‖ ^ 2 * (Δ₂ ^ 2).trace := by rw [← hΔ2_sq]; exact frobSq_mul_le Δ₁ Δ₂
      _ ≤ η ^ 2 * ((d : ℝ) * ‖Δ₂‖ ^ 2) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn₁ 2)
            (trace_sq_hermitian_le_card_mul_opNorm_sq hΔ₂) hΔ2_nn (sq_nonneg η)
      _ ≤ η ^ 2 * ((d : ℝ) * η ^ 2) := by gcongr
      _ = (d : ℝ) * η ^ 4 := by ring
  have hH_sq : (H ^ 2).trace ≤ 9 * (A * Aᵀ).trace := by
    have hHH : (H ^ 2).trace = (H * Hᵀ).trace := by
      rw [sq, show Hᵀ = H by simpa [Matrix.IsHermitian] using hH_herm.eq]
    rw [hHH, frobSq_eq_trace_mul_transpose]
    have hpt : ∀ i j : Fin d, H i j ^ 2 ≤ 3 * (A i j ^ 2 + Aᵀ i j ^ 2 + (A * Aᵀ) i j ^ 2) :=
      fun i j ↦ by
        change (A i j + Aᵀ i j - (A * Aᵀ) i j) ^ 2 ≤ _
        nlinarith [sq_nonneg (A i j - Aᵀ i j), sq_nonneg (A i j + (A * Aᵀ) i j),
          sq_nonneg (Aᵀ i j + (A * Aᵀ) i j)]
    have hsum1 : ∑ i : Fin d, ∑ j : Fin d, Aᵀ i j ^ 2 = (A * Aᵀ).trace := by
      rw [frobSq_eq_trace_mul_transpose, Finset.sum_comm]; rfl
    have hsum2 : ∑ i : Fin d, ∑ j : Fin d, (A * Aᵀ) i j ^ 2 ≤ (A * Aᵀ).trace := by
      rw [← frobSq_eq_trace_mul_transpose]
      have h1 := (frobSq_mul_le A Aᵀ).trans_eq (by rw [Matrix.transpose_transpose,
        Matrix.trace_mul_comm])
      have hnn : 0 ≤ (A * Aᵀ).trace := by
        rw [frobSq_eq_trace_mul_transpose]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hA2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [hA_norm, norm_nonneg A]
      nlinarith
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt i j
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at h3
    rw [← frobSq_eq_trace_mul_transpose A, hsum1] at h3; linarith
  have hneg_logA : -Real.log (1 - A).det ≤ A.trace + (9 / 2 : ℝ) * (d : ℝ) * η ^ 4 := by
    have h2 : 2 * (-Real.log (1 - A).det) = -Real.log (1 - H).det := by
      rw [← hdet_sq, Real.log_pow]; push_cast; ring
    linarith [h2, hlogH, htrH, hH_sq, hA_frob]
  rw [Real.rpow_def_of_pos hdet_pos]; apply Real.exp_le_exp.mpr
  rw [show Real.log (1 - A).det * (-(d : ℝ) / 2) = ((d : ℝ) / 2) * (-Real.log (1 - A).det) by ring]
  nlinarith [hneg_logA, Nat.cast_nonneg (α := ℝ) d]

/-! ### 2. Chi-Squared Tail Bound and `1 / 4`-Net Operator-Norm Concentration -/

private lemma chiSquared_two_sided_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 2) :
    (chiSquaredMeasure (n : ℝ)).real {y : ℝ | t < |y / (n : ℝ) - 1|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 8) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprob : IsProbabilityMeasure (chiSquaredMeasure (n : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  let s1 : Set ℝ := {y : ℝ | (n : ℝ) * (1 + t) ≤ y}
  let s2 : Set ℝ := {y : ℝ | -((n : ℝ) * (1 - t)) ≤ -y}
  have hsub : {y : ℝ | t < |y / (n : ℝ) - 1|} ⊆ s1 ∪ s2 := by
    intro y hy; simp only [Set.mem_ofPred_eq, lt_abs] at hy
    simp only [Set.mem_union, Set.mem_ofPred_eq, s1, s2]
    rcases hy with h | h
    · left; have := (lt_div_iff₀ hn_pos).mp (by linarith : 1 + t < y / (n : ℝ)); linarith
    · right; have := (div_lt_iff₀ hn_pos).mp (by linarith : y / (n : ℝ) < 1 - t); linarith
  have h1 : (chiSquaredMeasure (n : ℝ)).real s1 ≤ Real.exp (-(n : ℝ) * t ^ 2 / 8) := by
    have hint : Integrable (fun y : ℝ ↦ Real.exp ((t / 4) * y)) (chiSquaredMeasure (n : ℝ)) := by
      change t / 4 ∈ integrableExpSet id (chiSquaredMeasure (n : ℝ))
      rw [integrableExpSet_id_chiSquaredMeasure hn_pos]; simp only [Set.mem_Iio]; linarith
    have hmark := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure (n : ℝ)) (X := id)
      ((n : ℝ) * (1 + t)) (by linarith : 0 ≤ t / 4) hint
    rw [mgf_id_chiSquaredMeasure hn_pos.le (by linarith),
      Real.rpow_def_of_pos (by linarith : 0 < 1 - 2 * (t / 4)), ← Real.exp_add] at hmark
    refine hmark.trans (Real.exp_le_exp.mpr ?_)
    have hlog := neg_log_one_sub_le_add_sq (u := t / 2)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [show 1 - 2 * (t / 4) = 1 - t / 2 by ring,
      show -(t / 4) * ((n : ℝ) * (1 + t)) + Real.log (1 - t / 2) * -((n : ℝ) / 2) =
        (n : ℝ) * (-(t / 4) * (1 + t) + (1 / 2) * (-Real.log (1 - t / 2))) by ring,
      show -(n : ℝ) * t ^ 2 / 8 = (n : ℝ) * (-(t ^ 2 / 8)) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hlog]) hn_pos.le
  have h2 : (chiSquaredMeasure (n : ℝ)).real s2 ≤ Real.exp (-(n : ℝ) * t ^ 2 / 8) := by
    have hint : Integrable (fun y : ℝ ↦ Real.exp ((t / 4) * (-y))) (chiSquaredMeasure (n : ℝ)) := by
      have hmem : -(t / 4) ∈ integrableExpSet id (chiSquaredMeasure (n : ℝ)) := by
        rw [integrableExpSet_id_chiSquaredMeasure hn_pos]; simp only [Set.mem_Iio]; linarith
      simpa [integrableExpSet, mul_neg, neg_mul] using hmem
    have hmark := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure (n : ℝ)) (X := fun y : ℝ ↦ -y)
      (-((n : ℝ) * (1 - t))) (by linarith : 0 ≤ t / 4) hint
    have hmgf_neg : mgf (fun y : ℝ ↦ -y) (chiSquaredMeasure (n : ℝ)) (t / 4) =
        (1 + t / 2) ^ (-((n : ℝ) / 2)) := by
      have heq : mgf (fun y : ℝ ↦ -y) (chiSquaredMeasure (n : ℝ)) (t / 4) =
          mgf id (chiSquaredMeasure (n : ℝ)) (-(t / 4)) := by
        simp only [mgf, id_eq]; congr 1; funext y; congr 1; ring
      rw [heq, mgf_id_chiSquaredMeasure hn_pos.le (by linarith)]; congr 1; ring
    rw [hmgf_neg, Real.rpow_def_of_pos (by linarith : 0 < 1 + t / 2), ← Real.exp_add] at hmark
    refine hmark.trans (Real.exp_le_exp.mpr ?_)
    have hlog := log_one_add_ge_sub_half_sq (u := t / 2) (by linarith)
    rw [show -(t / 4) * -((n : ℝ) * (1 - t)) + Real.log (1 + t / 2) * -((n : ℝ) / 2) =
        (n : ℝ) * ((t / 4) * (1 - t) - (1 / 2) * Real.log (1 + t / 2)) by ring,
      show -(n : ℝ) * t ^ 2 / 8 = (n : ℝ) * (-(t ^ 2 / 8)) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hlog]) hn_pos.le
  exact (measureReal_mono hsub).trans ((measureReal_union_le s1 s2).trans (by linarith))

private def empCovDev (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • (Xᵀ * X) - 1

private lemma isHermitian_empCovDev (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) :
    (empCovDev n d X).IsHermitian := by
  rw [empCovDev, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one]

private lemma measurable_empCovDev (n d : ℕ) : Measurable (empCovDev n d) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
    simp only [empCovDev, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    exact (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
      Matrix.measurable_apply.mul Matrix.measurable_apply)).sub measurable_const

private lemma map_quadForm_ginibreReal_eq_chiSquared {n d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    (ginibreReal n d).map (fun X : Matrix (Fin n) (Fin d) ℝ ↦
        ⟪v, (Xᵀ * X).toEuclideanLin v⟫) = chiSquaredMeasure (n : ℝ) := by
  let rows : Matrix (Fin n) (Fin d) ℝ → Fin n → EuclideanSpace ℝ (Fin d) :=
    fun X r ↦ WithLp.toLp 2 (X r)
  have hrows_meas : Measurable rows :=
    measurable_pi_iff.mpr fun _ ↦
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hrows_mp : MeasurePreserving rows (ginibreReal n d)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    let entry : Matrix (Fin n) (Fin d) ℝ → Fin n × Fin d → ℝ := fun X p ↦ X p.1 p.2
    have hentry_meas : Measurable entry := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
    have htoMat_meas : Measurable fun z : Fin n × Fin d → ℝ ↦ Matrix.of fun i j ↦ z (i, j) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hentry_mp : MeasurePreserving entry (ginibreReal n d)
        (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1) := by
      refine ⟨hentry_meas, ?_⟩
      rw [ginibreReal_eq_map_pi n d, Measure.map_map hentry_meas htoMat_meas]
      have hid : (entry ∘ fun z : Fin n × Fin d → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) = id := by
        funext z; ext ⟨i, j⟩; rfl
      rw [hid, Measure.map_id]
    let e : (Fin n × Fin d) ≃ (r : Fin n) × Fin d :=
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun q ↦ (q.1, q.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hreidx := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin d ↦ gaussianReal 0 1)
      e.symm).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm)
    have hcurry := (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin n) (_ : Fin d) ↦ gaussianReal 0 1)).comp hreidx
    have hpi : MeasurePreserving (fun (y : Fin n → Fin d → ℝ) r ↦ WithLp.toLp 2 (y r))
        (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      refine measurePreserving_pi _ _ fun _ ↦ ⟨by fun_prop, ?_⟩
      rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
    exact ((hpi.comp hcurry).comp hentry_mp).congr hrows_meas (ae_of_all _ fun _ ↦ by ext r j; rfl)
  have hinner_mp : MeasurePreserving (fun (Y : Fin n → EuclideanSpace ℝ (Fin d)) r ↦ ⟪v, Y r⟫)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    refine measurePreserving_pi _ _ fun _ ↦ ⟨by fun_prop, ?_⟩
    rw [map_inner_multivariateGaussian 0 v Matrix.PosSemidef.one, toEuclideanLin_one_apply,
      real_inner_self_eq_norm_sq, hv]
    simp
  have hcomp : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ ⟪v, (Xᵀ * X).toEuclideanLin v⟫) =
      (fun z : Fin n → ℝ ↦ ∑ r : Fin n, z r ^ 2) ∘
        (fun Y : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun r ↦ ⟪v, Y r⟫) ∘ rows := by
    funext X
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp only [Function.comp_apply, rows, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, sq]
    calc ∑ i : Fin d, v i * ∑ j : Fin d, (∑ r : Fin n, X r i * X r j) * v j
        = ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin n, (v i * X r i) * (v j * X r j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin n, ∑ i : Fin d, ∑ j : Fin d, (v i * X r i) * (v j * X r j) := by
          rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = ∑ r : Fin n, (∑ i : Fin d, X r i * v i) * (∑ j : Fin d, X r j * v j) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_meas : Measurable fun z : Fin n → ℝ ↦ ∑ r : Fin n, z r ^ 2 :=
    Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2
  rw [hcomp, ← Measure.map_map hsum_meas (hinner_mp.measurable.comp hrows_mp.measurable),
    ← Measure.map_map hinner_mp.measurable hrows_mp.measurable, hrows_mp.map_eq, hinner_mp.map_eq]
  simpa using map_sum_sq_pi_gaussianReal (ι := Fin n) 1

private lemma ginibreReal_opNorm_empCovDev_tail {n d : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) :
    (ginibreReal n d).real {X : Matrix (Fin n) (Fin d) ℝ | η < ‖empCovDev n d X‖} ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * η ^ 2 / 32) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
      (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
  have hcard9 : (N.card : ℝ) ≤ (9 : ℝ) ^ d := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    have h9 : (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 := by norm_num
    rwa [hfin, h9] at hN_card
  have hsub : {X : Matrix (Fin n) (Fin d) ℝ | η < ‖empCovDev n d X‖} ⊆
      ⋃ v ∈ N,
        {X : Matrix (Fin n) (Fin d) ℝ | η / 2 < |⟪v, (empCovDev n d X).toEuclideanLin v⟫|} := by
    intro X hX; simp only [Set.mem_ofPred_eq] at hX; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hall; push Not at hall
    have hle := l2_opNorm_le_two_mul_net (isHermitian_empCovDev n d X) hN_sub hN_cov
      (div_nonneg hη0 zero_le_two) hall
    linarith
  have hpt : ∀ v ∈ N,
      (ginibreReal n d).real
        {X : Matrix (Fin n) (Fin d) ℝ | η / 2 < |⟪v, (empCovDev n d X).toEuclideanLin v⟫|} ≤
      2 * Real.exp (-(n : ℝ) * η ^ 2 / 32) := by
    intro v hv
    have hv1 : ‖v‖ = 1 := by
      have := hN_sub hv
      simpa [mem_sphere_zero_iff_norm] using this
    have hquad_eq : ∀ X : Matrix (Fin n) (Fin d) ℝ,
        ⟪v, (empCovDev n d X).toEuclideanLin v⟫ =
          ⟪v, (Xᵀ * X).toEuclideanLin v⟫ / (n : ℝ) - 1 := fun X ↦ by
      rw [empCovDev, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_one_apply, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv1, one_pow, div_eq_inv_mul]
    have hpre :
        {X : Matrix (Fin n) (Fin d) ℝ | η / 2 < |⟪v, (empCovDev n d X).toEuclideanLin v⟫|} =
        (fun X : Matrix (Fin n) (Fin d) ℝ ↦ ⟪v, (Xᵀ * X).toEuclideanLin v⟫) ⁻¹'
          {y : ℝ | η / 2 < |y / (n : ℝ) - 1|} := by
      ext X; simp [hquad_eq X]
    have hmeas_q : Measurable fun X : Matrix (Fin n) (Fin d) ℝ ↦
        ⟪v, (Xᵀ * X).toEuclideanLin v⟫ := by
      have heq : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ ⟪v, (Xᵀ * X).toEuclideanLin v⟫) =
          fun X ↦ ∑ i : Fin d, ∑ j : Fin d, v i * (∑ r : Fin n, X r i * X r j) * v j := by
        funext X
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
        (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
          Matrix.measurable_apply.mul Matrix.measurable_apply)).mul measurable_const
    have hs_meas : MeasurableSet {y : ℝ | η / 2 < |y / (n : ℝ) - 1|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [hpre, ← map_measureReal_apply hmeas_q hs_meas,
      map_quadForm_ginibreReal_eq_chiSquared v hv1]
    exact (chiSquared_two_sided_tail hn (div_nonneg hη0 zero_le_two) (by linarith)).trans_eq
      (by congr 2; ring)
  calc (ginibreReal n d).real {X : Matrix (Fin n) (Fin d) ℝ | η < ‖empCovDev n d X‖}
      ≤ (ginibreReal n d).real
          (⋃ v ∈ N, {X | η / 2 < |⟪v, (empCovDev n d X).toEuclideanLin v⟫|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ N, (ginibreReal n d).real
          {X | η / 2 < |⟪v, (empCovDev n d X).toEuclideanLin v⟫|} :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ _v ∈ N, 2 * Real.exp (-(n : ℝ) * η ^ 2 / 32) := Finset.sum_le_sum hpt
    _ = (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * η ^ 2 / 32)) := by simp
    _ ≤ (9 : ℝ) ^ d * (2 * Real.exp (-(n : ℝ) * η ^ 2 / 32)) :=
        mul_le_mul_of_nonneg_right hcard9 (by positivity)
    _ = 2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * η ^ 2 / 32) := by ring

/-! ### 3. Truncated Second-Moment (`χ²`) Bound via Wishart MGF -/

private def colEquiv (d : ℕ) : Matrix (Fin d) (Fin d) ℝ ≃ᵐ (Fin d → EuclideanSpace ℝ (Fin d)) where
  toFun M j := WithLp.toLp 2 fun i ↦ M i j
  invFun c := Matrix.of fun i j ↦ c j i
  left_inv M := by ext i j; rfl
  right_inv c := by ext j i; rfl
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply j))

private def colRatio (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let S := (n : ℝ)⁻¹ • (Xᵀ * X)
  S.det ^ (-1 / 2 : ℝ) * Real.exp (-⟪w, (S⁻¹ - 1).toEuclideanLin w⟫ / 2)

private lemma colRatio_nonneg (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ colRatio n d X w := by
  dsimp only [colRatio]
  have hS : ((n : ℝ)⁻¹ • (Xᵀ * X)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self X).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact mul_nonneg (Real.rpow_nonneg hS.det_nonneg _) (Real.exp_nonneg _)

private lemma measurable_colRatio_uncurry (n d : ℕ) :
    Measurable fun p : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      colRatio n d p.1 p.2 := by
  dsimp only [colRatio]
  have hS : Measurable fun X : Matrix (Fin n) (Fin d) ℝ ↦ (n : ℝ)⁻¹ • (Xᵀ * X) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        Matrix.measurable_apply.mul Matrix.measurable_apply)
  have hdet : Measurable fun X : Matrix (Fin n) (Fin d) ℝ ↦ ((n : ℝ)⁻¹ • (Xᵀ * X)).det :=
    continuous_id.matrix_det.measurable.comp hS
  have hSinv : Measurable fun X : Matrix (Fin n) (Fin d) ℝ ↦ ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ :=
    measurable_matrix_inv.comp hS
  have hquad : Measurable fun p : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.2, (((n : ℝ)⁻¹ • (p.1ᵀ * p.1))⁻¹ - 1).toEuclideanLin p.2⟫ := by
    have heq : (fun p : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        ⟪p.2, (((n : ℝ)⁻¹ • (p.1ᵀ * p.1))⁻¹ - 1).toEuclideanLin p.2⟫) =
        fun p ↦ ∑ i : Fin d, ∑ j : Fin d,
          p.2 i * ((((n : ℝ)⁻¹ • (p.1ᵀ * p.1))⁻¹ - 1) i j) * p.2 j := by
      funext ⟨X, w⟩
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    have hw : ∀ k : Fin d,
        Measurable fun p : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 k :=
      fun k ↦ (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have hM : Measurable fun p : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        (((n : ℝ)⁻¹ • (p.1ᵀ * p.1))⁻¹ - 1) i j :=
      (Matrix.measurable_apply.comp (hSinv.comp measurable_fst)).sub measurable_const
    exact ((hw i).mul hM).mul (hw j)
  exact ((hdet.comp measurable_fst).pow_const _).mul
    (Real.measurable_exp.comp (hquad.neg.div_const 2))

private lemma measurable_colRatio_right (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable fun w : EuclideanSpace ℝ (Fin d) ↦ colRatio n d X w := by
  unfold colRatio
  have hlin : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      (((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ - 1).toEuclideanLin w :=
    (((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ - 1).toEuclideanLin.continuous_of_finiteDimensional
  exact (continuous_const.mul (Real.continuous_exp.comp
    (((continuous_id.inner hlin).neg).div_const 2))).measurable

private lemma multivariateGaussian_eq_withDensity_colRatio {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hS : ((n : ℝ)⁻¹ • (Xᵀ * X)).PosDef) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ)⁻¹ • (Xᵀ * X)) =
      (multivariateGaussian 0 1).withDensity fun w ↦ ENNReal.ofReal (colRatio n d X w) := by
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by
    rw [← Matrix.mul_one (1⁻¹),
      Matrix.nonsing_inv_mul _ (by rw [Matrix.det_one]; exact isUnit_one)]
  rw [multivariateGaussian_eq_withDensity hS, multivariateGaussian_eq_withDensity Matrix.PosDef.one,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF 0 1)
      (measurable_colRatio_right n d X).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [Pi.mul_apply, multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 1 w)]
  congr 1
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only [colRatio]
  simp only [sub_zero, Matrix.det_one, hinv1, toEuclideanLin_one_apply, Real.one_rpow, mul_one]
  have hexp : Real.exp (-⟪w, (((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹).toEuclideanLin w⟫ / 2) =
      Real.exp (-⟪w, w⟫ / 2) *
        Real.exp (-⟪w, ((((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ - 1)).toEuclideanLin w⟫ / 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, inner_sub_right]
    ring
  rw [hexp]; ring

private lemma lintegral_colRatio_mul_eq_det_rpow {n d : ℕ}
    {X₁ X₂ : Matrix (Fin n) (Fin d) ℝ}
    (hn₁ : ‖empCovDev n d X₁‖ ≤ 1 / 4) (hn₂ : ‖empCovDev n d X₂‖ ≤ 1 / 4) :
    ∫⁻ w : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (colRatio n d X₁ w * colRatio n d X₂ w) ∂multivariateGaussian 0 1 =
      ENNReal.ofReal ((1 - empCovDev n d X₁ * empCovDev n d X₂).det ^ (-1 / 2 : ℝ)) := by
  set Δ₁ := empCovDev n d X₁
  set Δ₂ := empCovDev n d X₂
  have hS₁_eq : (n : ℝ)⁻¹ • (X₁ᵀ * X₁) = 1 + Δ₁ := by dsimp only [Δ₁, empCovDev]; abel
  have hS₂_eq : (n : ℝ)⁻¹ • (X₂ᵀ * X₂) = 1 + Δ₂ := by dsimp only [Δ₂, empCovDev]; abel
  obtain ⟨hpd1, hpd2, hpdM⟩ :=
    inv_sub_one_add_inv_posDef (isHermitian_empCovDev n d X₁) (isHermitian_empCovDev n d X₂)
      hn₁ hn₂
  set S₁ := 1 + Δ₁; set S₂ := 1 + Δ₂; set M := S₁⁻¹ + S₂⁻¹ - 1
  have hprod_eq : S₁ * M * S₂ = 1 - Δ₁ * Δ₂ := mul_inv_add_inv_sub_one_mul hpd1 hpd2
  have hc_eq : S₁.det ^ (-1 / 2 : ℝ) * S₂.det ^ (-1 / 2 : ℝ) * M.det ^ (-1 / 2 : ℝ) =
      (1 - Δ₁ * Δ₂).det ^ (-1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hpd1.det_pos.le hpd2.det_pos.le,
      ← Real.mul_rpow (mul_pos hpd1.det_pos hpd2.det_pos).le hpdM.det_pos.le,
      ← hprod_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm S₁.det S₂.det M.det]
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by
    rw [← Matrix.mul_one (1⁻¹), Matrix.nonsing_inv_mul _ (by rw [Matrix.det_one]; exact isUnit_one)]
  have hMinv_inv : (M⁻¹)⁻¹ = M :=
    Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hpdM.det_pos.ne')
  have hMinv_det : (M⁻¹).det ^ (-1 / 2 : ℝ) * M.det ^ (-1 / 2 : ℝ) = 1 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      ← Real.mul_rpow (inv_nonneg.mpr hpdM.det_pos.le) hpdM.det_pos.le,
      inv_mul_cancel₀ hpdM.det_pos.ne', Real.one_rpow]
  have hmeas_prod : Measurable fun w : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (colRatio n d X₁ w * colRatio n d X₂ w) :=
    ((measurable_colRatio_right n d X₁).mul (measurable_colRatio_right n d X₂)).ennreal_ofReal
  rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF 0 1) hmeas_prod]
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
      multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin d)) 1 w *
          ENNReal.ofReal (colRatio n d X₁ w * colRatio n d X₂ w) =
        ENNReal.ofReal ((1 - Δ₁ * Δ₂).det ^ (-1 / 2 : ℝ)) *
          multivariateGaussianPDF 0 M⁻¹ w := fun w ↦ by
    simp only [multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 1 w),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by
        rw [← hprod_eq, Matrix.det_mul, Matrix.det_mul]
        exact (mul_pos (mul_pos hpd1.det_pos hpdM.det_pos) hpd2.det_pos).le) _)]
    congr 1; rw [← hc_eq, multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only [colRatio]; rw [hS₁_eq, hS₂_eq]
    simp only [sub_zero, Matrix.det_one, hinv1, toEuclideanLin_one_apply,
      Real.one_rpow, mul_one, hMinv_inv]
    have hexp_eq : Real.exp (-⟪w, w⟫ / 2) *
        (Real.exp (-⟪w, (S₁⁻¹ - 1).toEuclideanLin w⟫ / 2) *
          Real.exp (-⟪w, (S₂⁻¹ - 1).toEuclideanLin w⟫ / 2)) =
        Real.exp (-⟪w, M.toEuclideanLin w⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [M]
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
        toEuclideanLin_one_apply, inner_sub_right, inner_add_right]; ring
    linear_combination
      ((2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (S₁.det ^ (-1 / 2 : ℝ) * S₂.det ^ (-1 / 2 : ℝ))) * hexp_eq +
      (-((2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (S₁.det ^ (-1 / 2 : ℝ) * S₂.det ^ (-1 / 2 : ℝ)) *
        Real.exp (-⟪w, M.toEuclideanLin w⟫ / 2))) * hMinv_det
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_multivariateGaussianPDF 0 M⁻¹)]
  have htot : ∫⁻ w, multivariateGaussianPDF 0 M⁻¹ w ∂volume = 1 := by
    have hprob := (inferInstance : IsProbabilityMeasure (multivariateGaussian 0 M⁻¹)).measure_univ
    rwa [multivariateGaussian_eq_withDensity hpdM.inv, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hprob
  rw [htot, mul_one]

private lemma lintegral_exp_wishart_trace_le {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {Δ₂ : Matrix (Fin d) (Fin d) ℝ} (hΔ₂ : Δ₂.IsHermitian) {η : ℝ}
    (hη : η ≤ 1 / 4) (hn₂ : ‖Δ₂‖ ≤ η) :
    ∫⁻ X : Matrix (Fin n) (Fin d) ℝ,
        ENNReal.ofReal (Real.exp (((d : ℝ) / 2) * (empCovDev n d X * Δ₂).trace))
      ∂ginibreReal n d ≤
      ENNReal.ofReal (Real.exp ((d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Θ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    ⟨Δ₂, Matrix.isHermitian_iff_isSelfAdjoint.mp hΔ₂⟩
  have hB_herm : (((d : ℝ) / (n : ℝ)) • Δ₂).IsHermitian := hΔ₂.smul (IsSelfAdjoint.all _)
  have hdn_le1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
  have hB_norm : ‖((d : ℝ) / (n : ℝ)) • Δ₂‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul hdn_le1 (hn₂.trans hη) (norm_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨hpdB, hlogB⟩ := neg_log_det_one_sub_hermitian_le hB_herm hB_norm
  have h2t : 2 * ((d : ℝ) / (2 * (n : ℝ))) = (d : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := CFC.sqrt_one
  have hpd_pencil : (1 - (2 * ((d : ℝ) / (2 * (n : ℝ)))) •
      (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (Θ : Matrix (Fin d) (Fin d) ℝ) *
        CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))).PosDef := by
    simpa only [hsqrt1, Matrix.one_mul, Matrix.mul_one, h2t, Θ] using hpdB
  have hwish_map : (ginibreReal n d).map (empCovDev n d) =
      (wishartGramMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)).map
        fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (n : ℝ)⁻¹ • (A : Matrix (Fin d) (Fin d) ℝ) - 1 := by
    have hsc : Measurable fun M : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ • M :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_const.mul Matrix.measurable_apply
    have hinv_n : (Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
    have h1 : (rescaledWishartLaw n d).map (fun M ↦ (Real.sqrt (n : ℝ))⁻¹ • M) =
        (ginibreReal n d).map (empCovDev n d) := by
      have hmeas_rw : Measurable fun X : Matrix (Fin n) (Fin d) ℝ ↦
          (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
          simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
            Matrix.transpose_apply, smul_eq_mul]
          exact measurable_const.mul ((Finset.measurable_sum _ fun _ _ ↦
            Matrix.measurable_apply.mul Matrix.measurable_apply).sub measurable_const)
      rw [← (hasLaw_rescaledWishart_ginibreReal n d).map_eq, Measure.map_map hsc hmeas_rw]
      congr 1; funext X
      simp only [Function.comp_apply, empCovDev, smul_sub, smul_smul, ← mul_inv,
        Real.mul_self_sqrt hn_pos.le, hinv_n, one_smul]
    have h2 : (rescaledWishartLaw n d).map (fun M ↦ (Real.sqrt (n : ℝ))⁻¹ • M) =
        (wishartGramMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)).map
          fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
            (n : ℝ)⁻¹ • (A : Matrix (Fin d) (Fin d) ℝ) - 1 := by
      have hmW : Measurable fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (Real.sqrt (n : ℝ))⁻¹ •
            ((W : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
        ((continuous_const_smul _).comp (continuous_subtype_val.sub continuous_const)).measurable
      rw [rescaledWishartLaw_eq_map_wishartGramMeasure, Measure.map_map hsc hmW]
      congr 1; funext A
      simp only [Function.comp_apply, smul_sub, smul_smul, ← mul_inv,
        Real.mul_self_sqrt hn_pos.le, hinv_n, one_smul]
    exact h1.symm.trans h2
  have hmeas_tr : Measurable fun M : Matrix (Fin d) (Fin d) ℝ ↦
      ENNReal.ofReal (Real.exp (((d : ℝ) / 2) * (M * Δ₂).trace)) := by
    refine (Real.measurable_exp.comp (measurable_const.mul ?_)).ennreal_ofReal
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      Matrix.measurable_apply.mul measurable_const
  have hmeas_w : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (n : ℝ)⁻¹ • (A : Matrix (Fin d) (Fin d) ℝ) - 1 :=
    ((continuous_const_smul _).comp continuous_subtype_val).sub continuous_const |>.measurable
  have hlin_eq : ∫⁻ X : Matrix (Fin n) (Fin d) ℝ,
      ENNReal.ofReal (Real.exp (((d : ℝ) / 2) * (empCovDev n d X * Δ₂).trace)) ∂ginibreReal n d =
      ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * Δ₂.trace)) *
        ∫⁻ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
          ENNReal.ofReal (Real.exp (((d : ℝ) / (2 * (n : ℝ))) *
            ((Θ : Matrix (Fin d) (Fin d) ℝ) * (A : Matrix (Fin d) (Fin d) ℝ)).trace))
        ∂wishartGramMeasure n 1 := by
    rw [← lintegral_map hmeas_tr (measurable_empCovDev n d), hwish_map,
      lintegral_map hmeas_tr hmeas_w,
      ← lintegral_const_mul _ (by
        refine (Real.measurable_exp.comp (measurable_const.mul ?_)).ennreal_ofReal
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
          measurable_const.mul (Matrix.measurable_apply.comp continuous_subtype_val.measurable))]
    refine lintegral_congr fun A ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (A : Matrix (Fin d) (Fin d) ℝ) Δ₂]
    dsimp only [Θ]
    field_simp [hn_pos.ne']
    ring
  have hint_mgf : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        Real.exp (((d : ℝ) / (2 * (n : ℝ))) *
          ((Θ : Matrix (Fin d) (Fin d) ℝ) * (A : Matrix (Fin d) (Fin d) ℝ)).trace))
      (wishartGramMeasure n 1) :=
    (mem_integrableExpSet_trace_mul_wishartGramMeasure_iff hn 1 _).mpr hpd_pencil
  have hmgf_val : ∫⁻ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
      ENNReal.ofReal (Real.exp (((d : ℝ) / (2 * (n : ℝ))) *
        ((Θ : Matrix (Fin d) (Fin d) ℝ) * (A : Matrix (Fin d) (Fin d) ℝ)).trace))
      ∂wishartGramMeasure n 1 =
      ENNReal.ofReal ((1 - ((d : ℝ) / (n : ℝ)) • Δ₂).det ^ (-(n : ℝ) / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_mgf (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    have hm := mgf_trace_mul_wishartGramMeasure n Matrix.PosSemidef.one hpd_pencil
    simpa only [mgf, h2t, Matrix.mul_one, Θ] using hm
  rw [hlin_eq, hmgf_val, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos hpdB.det_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htrB : (((d : ℝ) / (n : ℝ)) • Δ₂).trace = ((d : ℝ) / (n : ℝ)) * Δ₂.trace := by
    rw [Matrix.trace_smul, smul_eq_mul]
  have htrB2 : ((((d : ℝ) / (n : ℝ)) • Δ₂) ^ 2).trace =
      ((d : ℝ) / (n : ℝ)) ^ 2 * (Δ₂ ^ 2).trace := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq, Matrix.trace_smul, smul_eq_mul]
  rw [htrB, htrB2] at hlogB
  have hΔ2_sq : (Δ₂ ^ 2).trace ≤ (d : ℝ) * η ^ 2 :=
    (trace_sq_hermitian_le_card_mul_opNorm_sq hΔ₂).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn₂ 2) (Nat.cast_nonneg d))
  have hmul_log : Real.log (1 - ((d : ℝ) / (n : ℝ)) • Δ₂).det * (-(n : ℝ) / 2) =
      ((n : ℝ) / 2) * (-Real.log (1 - ((d : ℝ) / (n : ℝ)) • Δ₂).det) := by ring
  rw [hmul_log]
  have h1 : ((n : ℝ) / 2) * (-Real.log (1 - ((d : ℝ) / (n : ℝ)) • Δ₂).det) ≤
      ((n : ℝ) / 2) * (((d : ℝ) / (n : ℝ)) * Δ₂.trace +
        ((d : ℝ) / (n : ℝ)) ^ 2 * ((d : ℝ) * η ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hn_pos.le zero_le_two)
    exact hlogB.trans (add_le_add_right (mul_le_mul_of_nonneg_left hΔ2_sq (sq_nonneg _)) _)
  have halg : -((d : ℝ) / 2) * Δ₂.trace +
      ((n : ℝ) / 2) * (((d : ℝ) / (n : ℝ)) * Δ₂.trace +
        ((d : ℝ) / (n : ℝ)) ^ 2 * ((d : ℝ) * η ^ 2)) =
      (d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2 := by
    field_simp [hn_pos.ne']; ring
  linarith

private lemma probTvDist_withDensity_le_half_sqrt_sub_one {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {L : α → ℝ≥0∞} (hL_meas : Measurable L)
    (hprob : IsProbabilityMeasure (Q.withDensity L))
    {M : ℝ} (hM : 1 ≤ M) (hsq : ∫⁻ z, L z ^ 2 ∂Q ≤ ENNReal.ofReal M) :
    probTvDist (Q.withDensity L) Q ≤ (1 / 2 : ℝ) * Real.sqrt (M - 1) := by
  have hae_fin : ∀ᵐ z ∂Q, L z ≠ ∞ := by
    filter_upwards [ae_lt_top (hL_meas.pow_const 2) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsq)]
      with z hz htop; rw [htop] at hz; simp at hz
  let f : α → ℝ := fun z ↦ (L z).toReal
  have hf_meas : Measurable f := ENNReal.measurable_toReal.comp hL_meas
  have hf_nn : ∀ z, 0 ≤ f z := fun _ ↦ ENNReal.toReal_nonneg
  have hwd_eq : Q.withDensity L = Q.withDensity fun z ↦ ENNReal.ofReal (f z) :=
    withDensity_congr_ae (hae_fin.mono fun _ hz ↦ (ENNReal.ofReal_toReal hz).symm)
  have hf_lint : ∫⁻ z, ENNReal.ofReal (f z) ∂Q = 1 := by
    have h1 := hprob.measure_univ
    rwa [hwd_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hf_int : Integrable f Q := (lintegral_ofReal_ne_top_iff_integrable
    hf_meas.aestronglyMeasurable (ae_of_all _ hf_nn)).mp (by rw [hf_lint]; exact ENNReal.one_ne_top)
  have hf_mean : ∫ z, f z ∂Q = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)
    rw [hf_lint] at hof
    simpa [ENNReal.toReal_ofReal (integral_nonneg hf_nn)] using congrArg ENNReal.toReal hof
  have hf2_lint : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂Q ≤ ENNReal.ofReal M := by
    refine (lintegral_congr_ae (hae_fin.mono fun z hz ↦ ?_)).trans_le hsq
    rw [ENNReal.ofReal_pow (hf_nn z), ENNReal.ofReal_toReal hz]
  have hf2_int : Integrable (fun z ↦ f z ^ 2) Q :=
    (lintegral_ofReal_ne_top_iff_integrable (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf2_lint)
  have hf2_le : ∫ z, f z ^ 2 ∂Q ≤ M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2_int (ae_of_all _ fun _ ↦ sq_nonneg _)] at hf2_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hf2_lint
  have hsub_int : Integrable (fun z ↦ f z ^ 2 - 2 * f z) Q := hf2_int.sub (hf_int.const_mul 2)
  have heq_sub2 : (fun z ↦ (f z - 1) ^ 2) = fun z ↦ (f z ^ 2 - 2 * f z) + 1 := by funext z; ring
  have hsub2_int : Integrable (fun z ↦ (f z - 1) ^ 2) Q :=
    heq_sub2 ▸ hsub_int.add (integrable_const 1)
  have hsub2_val : ∫ z, (f z - 1) ^ 2 ∂Q = (∫ z, f z ^ 2 ∂Q) - 1 := by
    rw [heq_sub2, integral_add hsub_int (integrable_const 1),
      integral_sub hf2_int (hf_int.const_mul 2), integral_const_mul, hf_mean,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hcs : (∫ z, |f z - 1| ∂Q) ^ 2 ≤ M - 1 := by
    set c := ∫ z, |f z - 1| ∂Q
    have hnn : 0 ≤ ∫ z, (|f z - 1| - c) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
    have habs_int : Integrable (fun z ↦ |f z - 1|) Q := (hf_int.sub (integrable_const 1)).abs
    have h12_int : Integrable (fun z ↦ (f z - 1) ^ 2 - 2 * c * |f z - 1|) Q :=
      hsub2_int.sub (habs_int.const_mul (2 * c))
    have hexp : (fun z ↦ (|f z - 1| - c) ^ 2) =
        fun z ↦ ((f z - 1) ^ 2 - 2 * c * |f z - 1|) + c ^ 2 := by
      funext z; rw [sub_sq, sq_abs]; ring
    rw [hexp, integral_add h12_int (integrable_const _),
      integral_sub hsub2_int (habs_int.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hsub2_val] at hnn
    dsimp only [c] at hnn ⊢; nlinarith
  have htv : probTvDist (Q.withDensity L) Q = (∫ z, |f z - 1| ∂Q) / 2 := by
    rw [hwd_eq]; conv_lhs => rw [show Q = Q.withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ) by simp]
    simpa using probTvDist_withDensity_eq_half_integral_abs_sub Q hf_meas measurable_const hf_nn
      (fun _ ↦ zero_le_one) hf_int (integrable_const 1)
  have hrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)] at hrt; linarith

private def bipartiteRatio (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin d → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ j : Fin d, colRatio n d X (z j))

private lemma measurable_bipartiteRatio (n d : ℕ) :
    Measurable (Function.uncurry (bipartiteRatio n d)) :=
  (Finset.measurable_prod _ fun j _ ↦ (measurable_colRatio_uncurry n d).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal

private lemma measurable_bipartiteRatio_left (n d : ℕ) (z : Fin d → EuclideanSpace ℝ (Fin d)) :
    Measurable fun X : Matrix (Fin n) (Fin d) ℝ ↦ bipartiteRatio n d X z :=
  (measurable_bipartiteRatio n d).of_uncurry_right

private lemma measurable_bipartiteRatio_swap_mul (n d : ℕ) :
    Measurable (Function.uncurry fun (z : Fin d → EuclideanSpace ℝ (Fin d))
      (p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ) ↦
        bipartiteRatio n d p.1 z * bipartiteRatio n d p.2 z) := by
  have heq : (Function.uncurry fun (z : Fin d → EuclideanSpace ℝ (Fin d))
        (p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ) ↦
          bipartiteRatio n d p.1 z * bipartiteRatio n d p.2 z) =
      (Function.uncurry (bipartiteRatio n d) ∘ fun q ↦ (q.2.1, q.1)) *
        (Function.uncurry (bipartiteRatio n d) ∘ fun q ↦ (q.2.2, q.1)) := by
    funext ⟨z, X₁, X₂⟩; rfl
  rw [heq]
  exact ((measurable_bipartiteRatio n d).comp
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
    ((measurable_bipartiteRatio n d).comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

private lemma lintegral_prod_colRatio_mul_eq {n d : ℕ} {η : ℝ} (hη : η ≤ 1 / 4)
    {X₁ X₂ : Matrix (Fin n) (Fin d) ℝ}
    (hX₁ : ‖empCovDev n d X₁‖ ≤ η) (hX₂ : ‖empCovDev n d X₂‖ ≤ η) :
    ∫⁻ z : Fin d → EuclideanSpace ℝ (Fin d),
        bipartiteRatio n d X₁ z * bipartiteRatio n d X₂ z
      ∂(Measure.pi fun _ : Fin d ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal ((1 - empCovDev n d X₁ * empCovDev n d X₂).det ^ (-(d : ℝ) / 2)) := by
  have hfac : ∀ z : Fin d → EuclideanSpace ℝ (Fin d),
      bipartiteRatio n d X₁ z * bipartiteRatio n d X₂ z =
        ∏ j : Fin d, ENNReal.ofReal (colRatio n d X₁ (z j) * colRatio n d X₂ (z j)) := fun z ↦ by
    dsimp only [bipartiteRatio]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ colRatio_nonneg n d X₁ _),
      ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        mul_nonneg (colRatio_nonneg n d X₁ _) (colRatio_nonneg n d X₂ _)]
  have hm : Measurable fun w : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (colRatio n d X₁ w * colRatio n d X₂ w) :=
    ((measurable_colRatio_right n d X₁).mul (measurable_colRatio_right n d X₂)).ennreal_ofReal
  simp_rw [hfac]
  rw [TauCeti.lintegral_fintype_prod_eq_prod
    (fun _ : Fin d ↦ multivariateGaussian 0 1) (fun _ ↦ hm)]
  simp_rw [lintegral_colRatio_mul_eq_det_rpow (hX₁.trans hη) (hX₂.trans hη),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_pos := (det_one_sub_mul_rpow_le (isHermitian_empCovDev n d X₁)
    (isHermitian_empCovDev n d X₂) hη hX₁ hX₂).1
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hdet_pos.le _),
    ← Real.rpow_natCast _ d, ← Real.rpow_mul hdet_pos.le]
  congr 2; ring

private lemma lintegral_det_one_sub_mul_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {η : ℝ} (hη : η ≤ 1 / 4) {pBad : ℝ} (hp : pBad < 1)
    (hE_meas : MeasurableSet {X : Matrix (Fin n) (Fin d) ℝ | ‖empCovDev n d X‖ ≤ η})
    (hE_ge : 1 - pBad ≤ (ginibreReal n d).real {X | ‖empCovDev n d X‖ ≤ η}) :
    ∫⁻ p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ,
        ENNReal.ofReal ((1 - empCovDev n d p.1 * empCovDev n d p.2).det ^ (-(d : ℝ) / 2))
      ∂((ginibreReal n d)[|{X : Matrix (Fin n) (Fin d) ℝ | ‖empCovDev n d X‖ ≤ η}].prod
        (ginibreReal n d)[|{X : Matrix (Fin n) (Fin d) ℝ | ‖empCovDev n d X‖ ≤ η}]) ≤
      ENNReal.ofReal ((1 - pBad)⁻¹ * Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4 +
        (d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2)) := by
  have hn1 : 1 ≤ n := hd.trans hdn
  let μ : Measure (Matrix (Fin n) (Fin d) ℝ) := ginibreReal n d
  let E : Set (Matrix (Fin n) (Fin d) ℝ) := {X | ‖empCovDev n d X‖ ≤ η}
  let μE : Measure (Matrix (Fin n) (Fin d) ℝ) := μ[|E]
  have hE_ne : μ E ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < μ.real E := by linarith
    rw [Measure.real, h0, ENNReal.toReal_zero] at this; exact lt_irrefl _ this
  have : IsProbabilityMeasure μE := cond_isProbabilityMeasure hE_ne
  have hae_E : ∀ᵐ X ∂μE, X ∈ E := by
    rw [ae_iff]; dsimp only [μE]; rw [cond_apply hE_meas,
      show E ∩ {a | a ∉ E} = ∅ by ext x; simp, measure_empty, mul_zero]
  have hdet_bd : ∀ᵐ p ∂(μE.prod μE),
      ENNReal.ofReal ((1 - empCovDev n d p.1 * empCovDev n d p.2).det ^ (-(d : ℝ) / 2)) ≤
        ENNReal.ofReal (Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4)) *
          ENNReal.ofReal (Real.exp (((d : ℝ) / 2) *
            (empCovDev n d p.1 * empCovDev n d p.2).trace)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_E).and
      (Measure.quasiMeasurePreserving_snd.ae hae_E)] with ⟨X₁, X₂⟩ ⟨hX₁, hX₂⟩
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (det_one_sub_mul_rpow_le
      (isHermitian_empCovDev n d X₁) (isHermitian_empCovDev n d X₂) hη hX₁ hX₂).2
  have htr_meas : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ ↦
      ENNReal.ofReal (Real.exp (((d : ℝ) / 2) *
        (empCovDev n d p.1 * empCovDev n d p.2).trace))) := by
    refine (Real.measurable_exp.comp (measurable_const.mul ?_)).ennreal_ofReal
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      (Matrix.measurable_apply.comp ((measurable_empCovDev n d).comp measurable_fst)).mul
        (Matrix.measurable_apply.comp ((measurable_empCovDev n d).comp measurable_snd))
  have hμE_le : μE ≤ (μ E)⁻¹ • μ := fun s ↦ by
    dsimp only [μE]; rw [smul_apply, smul_eq_mul, cond_apply hE_meas]
    exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) zero_le
  have hinv_le : (μ E)⁻¹ ≤ ENNReal.ofReal (1 - pBad)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by linarith : 0 < 1 - pBad)]
    refine ENNReal.inv_le_inv.mpr ?_
    rw [← ofReal_measureReal (measure_ne_top μ E)]; exact ENNReal.ofReal_le_ofReal hE_ge
  refine (lintegral_mono_ae hdet_bd).trans ?_
  rw [lintegral_const_mul _ htr_meas, lintegral_prod_symm _ htr_meas.aemeasurable]
  have hmid : (∫⁻ X₂, ∫⁻ X₁, ENNReal.ofReal (Real.exp (((d : ℝ) / 2) *
        (empCovDev n d X₁ * empCovDev n d X₂).trace)) ∂μE ∂μE) ≤
      ENNReal.ofReal (1 - pBad)⁻¹ *
        ENNReal.ofReal (Real.exp ((d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2)) := by
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [hae_E] with X₂ hX₂
    have hstep1 : ∫⁻ X₁, ENNReal.ofReal (Real.exp (((d : ℝ) / 2) *
        (empCovDev n d X₁ * empCovDev n d X₂).trace)) ∂μE ≤
        (μ E)⁻¹ * ∫⁻ X₁, ENNReal.ofReal (Real.exp (((d : ℝ) / 2) *
          (empCovDev n d X₁ * empCovDev n d X₂).trace)) ∂μ := by
      rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' hμE_le le_rfl
    exact hstep1.trans (mul_le_mul' hinv_le
      (lintegral_exp_wishart_trace_le hn1 hdn (isHermitian_empCovDev n d X₂) hη hX₂))
  refine (mul_le_mul_of_nonneg_left hmid zero_le).trans_eq ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp _)), mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
  congr 1; rw [Real.exp_add]

private lemma lintegral_sq_bipartite_likelihood_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {η : ℝ} (hη : η ≤ 1 / 4) {pBad : ℝ} (hp : pBad < 1)
    (hE_meas : MeasurableSet {X : Matrix (Fin n) (Fin d) ℝ | ‖empCovDev n d X‖ ≤ η})
    (hE_ge : 1 - pBad ≤ (ginibreReal n d).real {X | ‖empCovDev n d X‖ ≤ η}) :
    ∫⁻ z : Fin d → EuclideanSpace ℝ (Fin d),
        (∫⁻ X, bipartiteRatio n d X z
          ∂(ginibreReal n d)[|{X : Matrix (Fin n) (Fin d) ℝ | ‖empCovDev n d X‖ ≤ η}]) ^ 2
      ∂(Measure.pi fun _ : Fin d ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ENNReal.ofReal ((1 - pBad)⁻¹ * Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4 +
        (d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2)) := by
  let E : Set (Matrix (Fin n) (Fin d) ℝ) := {X | ‖empCovDev n d X‖ ≤ η}
  let μE : Measure (Matrix (Fin n) (Fin d) ℝ) := (ginibreReal n d)[|E]
  let Qcol : Measure (Fin d → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin d ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1
  have hE_ne : ginibreReal n d E ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < (ginibreReal n d).real E := by linarith
    rw [Measure.real, h0, ENNReal.toReal_zero] at this; exact lt_irrefl _ this
  have : IsProbabilityMeasure μE := cond_isProbabilityMeasure hE_ne
  have hae_E : ∀ᵐ X ∂μE, X ∈ E := by
    rw [ae_iff]; dsimp only [μE]; rw [cond_apply hE_meas,
      show E ∩ {a | a ∉ E} = ∅ by ext x; simp, measure_empty, mul_zero]
  have hL2_eq : ∀ z, (∫⁻ X, bipartiteRatio n d X z ∂μE) ^ 2 =
      ∫⁻ p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ,
        bipartiteRatio n d p.1 z * bipartiteRatio n d p.2 z ∂(μE.prod μE) := fun z ↦ by
    rw [sq, lintegral_prod_mul (measurable_bipartiteRatio_left n d z).aemeasurable
      (measurable_bipartiteRatio_left n d z).aemeasurable]
  change ∫⁻ z, (∫⁻ X, bipartiteRatio n d X z ∂μE) ^ 2 ∂Qcol ≤ _
  simp_rw [hL2_eq]
  have hinner_eq : (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ ↦
      ∫⁻ z, bipartiteRatio n d p.1 z * bipartiteRatio n d p.2 z ∂Qcol) =ᵐ[μE.prod μE]
      fun p ↦ ENNReal.ofReal ((1 - empCovDev n d p.1 * empCovDev n d p.2).det ^ (-(d : ℝ) / 2)) :=
    ((Measure.quasiMeasurePreserving_fst.ae hae_E).and
      (Measure.quasiMeasurePreserving_snd.ae hae_E)).mono fun ⟨_, _⟩ ⟨hX₁, hX₂⟩ ↦
        lintegral_prod_colRatio_mul_eq hη hX₁ hX₂
  rw [lintegral_lintegral_swap (μ := Qcol) (ν := μE.prod μE)
    (measurable_bipartiteRatio_swap_mul n d).aemeasurable, lintegral_congr_ae hinner_eq]
  exact lintegral_det_one_sub_mul_le hd hdn hη hp hE_meas hE_ge

/-- **Quantitative High-Dimensional Bipartite Wishart-to-Ginibre Total Variation Bound**:
for any `1 ≤ d`, `d ≤ n`, and truncation radius `0 ≤ η ≤ 1 / 4` such that the operator-norm event
`E = {‖n⁻¹ Xᵀ X - I_d‖ ≤ η}` satisfies `p_bad := 2 * 9 ^ d * exp(-n η² / 32) < 1`,
`probTvDist (bipartiteWishartProdLaw n d) (ginibreReal d d)` is bounded by
`p_bad + (1 / 2) * √((1 - p_bad)⁻¹ * exp((9 / 4) d² η⁴ + (d³ / (2 n)) η²) - 1)`. -/
theorem probTvDist_bipartiteWishartProdLaw_ginibreReal_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hp : 2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * η ^ 2 / 32) < 1) :
    probTvDist (bipartiteWishartProdLaw n d) (ginibreReal d d) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * η ^ 2 / 32) +
        (1 / 2 : ℝ) * Real.sqrt
          ((1 - 2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * η ^ 2 / 32))⁻¹ *
            Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4 +
              (d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2) - 1) := by
  have hn1 : 1 ≤ n := hd.trans hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set μ : Measure (Matrix (Fin n) (Fin d) ℝ) := ginibreReal n d
  set E : Set (Matrix (Fin n) (Fin d) ℝ) := {X | ‖empCovDev n d X‖ ≤ η}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin d) ℝ ↦ ‖empCovDev n d X‖) := by
      have hid : Continuous (fun X : Matrix (Fin n) (Fin d) ℝ ↦ X) := continuous_id
      have h1 : Continuous (empCovDev n d) := by
        unfold empCovDev
        exact ((continuous_const_smul (n : ℝ)⁻¹).comp
          ((hid.matrix_transpose).matrix_mul hid)).sub continuous_const
      exact continuous_norm.comp h1
    exact isClosed_le hcont continuous_const |>.measurableSet
  set pBad : ℝ := 2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * η ^ 2 / 32)
  have hcompl_le : μ.real Eᶜ ≤ pBad := by
    rw [show Eᶜ = {X : Matrix (Fin n) (Fin d) ℝ | η < ‖empCovDev n d X‖} by ext X; simp [E]]
    exact ginibreReal_opNorm_empCovDev_tail hn1 hη0 hη
  have hE_real_ge : 1 - pBad ≤ μ.real E := by
    have h1 := probReal_compl_eq_one_sub (μ := μ) hE_meas; linarith
  have hE_ne : μ E ≠ 0 := by
    intro h0; have : (0 : ℝ) < μ.real E := by linarith
    rw [Measure.real, h0, ENNReal.toReal_zero] at this; exact lt_irrefl _ this
  set μE : Measure (Matrix (Fin n) (Fin d) ℝ) := μ[|E]
  have hprob_μE : IsProbabilityMeasure μE := cond_isProbabilityMeasure hE_ne
  let cross : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ (Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2)
  have hcross_meas : Measurable cross :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [cross, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd))
  let κ : Kernel (Matrix (Fin n) (Fin d) ℝ) (Matrix (Fin d) (Fin d) ℝ) :=
    Kernel.deterministic cross hcross_meas ∘ₖ (Kernel.id ×ₖ Kernel.const _ (ginibreReal n d))
  have hκ_apply : ∀ X, κ X = (ginibreReal n d).map fun Y ↦ (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * Y) := by
    intro X
    have hcrossX : Measurable fun Y : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * Y) :=
      hcross_meas.comp (measurable_const.prodMk measurable_id)
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs]
    have hd : ∀ p, Kernel.deterministic cross hcross_meas p s = (cross ⁻¹' s).indicator 1 p :=
      fun p ↦ by rw [Kernel.deterministic_apply' _ _ hs]; rfl
    simp_rw [hd]
    rw [lintegral_indicator_one (hcross_meas hs), Kernel.prod_apply' _ _ _ (hcross_meas hs)]
    simp only [Kernel.id_apply, Kernel.const_apply]
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hcross_meas hs)),
      Measure.map_apply hcrossX hs]; rfl
  have hbind_eq : bipartiteWishartProdLaw n d = κ ∘ₘ μ := by
    ext s hs
    rw [← (hasLaw_crossProd_ginibreReal n d).map_eq, Measure.map_apply hcross_meas hs,
      Measure.prod_apply (hcross_meas hs), Measure.bind_apply hs κ.aemeasurable]
    refine lintegral_congr fun X ↦ ?_
    have hcrossX : Measurable fun Y : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * Y) :=
      hcross_meas.comp (measurable_const.prodMk measurable_id)
    rw [hκ_apply X, Measure.map_apply hcrossX hs]; rfl
  have htrunc : probTvDist (bipartiteWishartProdLaw n d) (ginibreReal d d) ≤
      pBad + probTvDist (κ ∘ₘ μE) (ginibreReal d d) := by
    rw [hbind_eq]
    have h1 := probTvDist_triangle (κ ∘ₘ μ) (κ ∘ₘ μE) (ginibreReal d d)
    have h2 : probTvDist (κ ∘ₘ μ) (κ ∘ₘ μE) ≤ probTvDist μ μE := probTvDist_bind_bind_le κ μ μE
    have h3 : probTvDist μ μE = 1 - μ.real E := by
      rw [probTvDist_comm, probTvDist_cond_self μ hE_meas hE_ne]
    linarith
  set Qcol : Measure (Fin d → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin d ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1
  have hQ_map : (ginibreReal d d).map (colEquiv d) = Qcol := map_columns_ginibreReal d d
  have hκ_col : ∀ X ∈ E, (κ X).map (colEquiv d) =
      Qcol.withDensity fun z ↦ ENNReal.ofReal (∏ j : Fin d, colRatio n d X (z j)) := by
    intro X hX
    have hpdX : ((n : ℝ)⁻¹ • (Xᵀ * X)).PosDef := by
      rw [show (n : ℝ)⁻¹ • (Xᵀ * X) = 1 + empCovDev n d X by unfold empCovDev; abel]
      exact (inv_sub_one_add_inv_posDef (isHermitian_empCovDev n d X)
        (isHermitian_empCovDev n d X) (hX.trans hη) (hX.trans hη)).1
    let Lmat : Matrix (Fin d) (Fin n) ℝ := (Real.sqrt (n : ℝ))⁻¹ • Xᵀ
    have hcrossX : Measurable fun Y : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * Y) :=
      hcross_meas.comp (measurable_const.prodMk measurable_id)
    have hcol_map : (κ X).map (colEquiv d) =
        Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 ((n : ℝ)⁻¹ • (Xᵀ * X)) := by
      have hcomp : (⇑(colEquiv d) ∘ fun Y : Matrix (Fin n) (Fin d) ℝ ↦
            (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * Y)) =
          (fun (c : Fin d → EuclideanSpace ℝ (Fin n)) (j : Fin d) ↦ Lmat.toEuclideanLin (c j)) ∘
            fun Y : Matrix (Fin n) (Fin d) ℝ ↦
              fun j : Fin d ↦ WithLp.toLp 2 fun r : Fin n ↦ Y r j := by
        funext Y; ext j i
        let y : Fin n → ℝ := fun r ↦ Y r j
        have hrhs : (Lmat.toEuclideanLin (WithLp.toLp 2 y)).ofLp i = (Lmat *ᵥ y) i := rfl
        change ((Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * Y)) i j =
          (Lmat.toEuclideanLin (WithLp.toLp 2 y)).ofLp i
        rw [hrhs]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
          Lmat, y, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      have hmeas_Ycols : Measurable fun Y : Matrix (Fin n) (Fin d) ℝ ↦
          fun j : Fin d ↦ WithLp.toLp 2 fun r : Fin n ↦ Y r j :=
        measurable_pi_iff.mpr fun _ ↦
          (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
      have hL_meas : Measurable fun w : EuclideanSpace ℝ (Fin n) ↦ Lmat.toEuclideanLin w :=
        Lmat.toEuclideanLin.continuous_of_finiteDimensional.measurable
      have hmap_L : Measurable fun (c : Fin d → EuclideanSpace ℝ (Fin n)) (j : Fin d) ↦
          Lmat.toEuclideanLin (c j) :=
        measurable_pi_iff.mpr fun j ↦ hL_meas.comp (measurable_pi_apply j)
      have hfactor : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
          (fun w ↦ Lmat.toEuclideanLin w) =
          multivariateGaussian 0 ((n : ℝ)⁻¹ • (Xᵀ * X)) := by
        have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          Matrix.PosSemidef.one Lmat (0 : EuclideanSpace ℝ (Fin d))
        simp only [map_zero, add_zero, Matrix.mul_one] at h
        have hLLt : Lmat * Lmatᵀ = (n : ℝ)⁻¹ • (Xᵀ * X) := by
          dsimp only [Lmat]
          rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, ← mul_inv, Real.mul_self_sqrt hn_pos.le]
        rwa [hLLt] at h
      have : ∀ _ : Fin d, SigmaFinite
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
            (fun w ↦ Lmat.toEuclideanLin w)) :=
        fun _ ↦ by rw [hfactor]; infer_instance
      rw [hκ_apply X, Measure.map_map (colEquiv d).measurable hcrossX, hcomp,
        ← Measure.map_map hmap_L hmeas_Ycols, map_columns_ginibreReal n d,
        Measure.pi_map_pi fun _ ↦ hL_meas.aemeasurable]
      exact congrArg Measure.pi (funext fun _ ↦ hfactor)
    rw [hcol_map]
    have hwd_each : ∀ _ : Fin d,
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ)⁻¹ • (Xᵀ * X)) =
          (multivariateGaussian 0 1).withDensity fun w ↦ ENNReal.ofReal (colRatio n d X w) :=
      fun _ ↦ multivariateGaussian_eq_withDensity_colRatio hpdX
    have hsf_each : ∀ _ : Fin d, SigmaFinite
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).withDensity
          fun w ↦ ENNReal.ofReal (colRatio n d X w)) := fun j ↦ by
      rw [← hwd_each j]; infer_instance
    rw [show (fun _ : Fin d ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((n : ℝ)⁻¹ • (Xᵀ * X))) =
      fun _ ↦ (multivariateGaussian 0 1).withDensity fun w ↦ ENNReal.ofReal (colRatio n d X w)
      from funext hwd_each]
    rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ multivariateGaussian 0 1)
      (fun _ ↦ (measurable_colRatio_right n d X).ennreal_ofReal)]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ colRatio_nonneg n d X _]
  let L : (Fin d → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun z ↦ ∫⁻ X, bipartiteRatio n d X z ∂μE
  have hL_meas : Measurable L := by
    simpa [L, Function.uncurry] using
      (measurable_bipartiteRatio n d).lintegral_prod_left' (μ := μE)
  have hae_E : ∀ᵐ X ∂μE, X ∈ E := by
    rw [ae_iff]; dsimp only [μE]; rw [cond_apply hE_meas,
      show E ∩ {a | a ∉ E} = ∅ by ext x; simp, measure_empty, mul_zero]
  have hmix_eq : (κ ∘ₘ μE).map (colEquiv d) = Qcol.withDensity L := by
    ext s hs
    rw [Measure.map_apply (colEquiv d).measurable hs,
      Measure.bind_apply ((colEquiv d).measurable hs) κ.aemeasurable, withDensity_apply _ hs]
    have hstep1 : ∫⁻ X, κ X (colEquiv d ⁻¹' s) ∂μE =
        ∫⁻ X, ∫⁻ z in s, bipartiteRatio n d X z ∂Qcol ∂μE := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_E] with X hX
      rw [← Measure.map_apply (colEquiv d).measurable hs, hκ_col X hX, withDensity_apply _ hs]
      rfl
    rw [hstep1]; exact lintegral_lintegral_swap (measurable_bipartiteRatio n d).aemeasurable
  set M : ℝ := (1 - pBad)⁻¹ *
    Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4 + (d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2)
  have hM_ge1 : 1 ≤ M := by
    have hinv_ge1 : 1 ≤ (1 - pBad)⁻¹ := by
      rw [one_le_inv₀ (by linarith : 0 < 1 - pBad)]
      have : 0 ≤ pBad := by positivity
      linarith
    have hexp_ge1 : 1 ≤ Real.exp ((9 / 4 : ℝ) * (d : ℝ) ^ 2 * η ^ 4 +
        (d : ℝ) ^ 3 / (2 * (n : ℝ)) * η ^ 2) := Real.one_le_exp (by positivity)
    dsimp only [M]; nlinarith
  have hL_sq_le : ∫⁻ z, L z ^ 2 ∂Qcol ≤ ENNReal.ofReal M :=
    lintegral_sq_bipartite_likelihood_le hd hdn hη hp hE_meas hE_real_ge
  have hprob_mix : IsProbabilityMeasure (Qcol.withDensity L) := by
    rw [← hmix_eq]
    exact (Measure.isProbabilityMeasure_map_iff (colEquiv d).measurable.aemeasurable).mpr
      inferInstance
  have htv_mix : probTvDist (κ ∘ₘ μE) (ginibreReal d d) ≤ (1 / 2 : ℝ) * Real.sqrt (M - 1) := by
    rw [← probTvDist_map_eq_of_measurableEquiv (colEquiv d), hmix_eq, hQ_map]
    exact probTvDist_withDensity_le_half_sqrt_sub_one Qcol hL_meas hprob_mix hM_ge1 hL_sq_le
  exact htrunc.trans (add_le_add le_rfl htv_mix)

/-- **Bipartite Wishart-to-Ginibre Total Variation Central Limit Theorem** (M. Brennan, G. Bresler,
and B. Huang, *De Finetti-Style Results for Wishart Matrices: Combinatorial Structure and Phase
Transitions*, arXiv:2103.14011, 2021, Theorem 2.6): for any sequences `d, n : ℕ → ℕ` with
`1 ≤ d m`, `1 ≤ n m`, and `(d m) ^ 2 / n m → 0`, the bipartite Wishart cross-product law
`bipartiteWishartProdLaw (n m) (d m)` converges to `ginibreReal (d m) (d m)` in normalized total
variation distance. -/
theorem bbh_bipartite_wishart_to_ginibre_tv_clt
    (d n : ℕ → ℕ) (hd : ∀ m, 1 ≤ d m) (hn : ∀ m, 1 ≤ n m)
    (hratio : Tendsto (fun m ↦ ((d m : ℝ) ^ 2) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun m ↦ probTvDist (bipartiteWishartProdLaw (n m) (d m)) (ginibreReal (d m) (d m)))
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun m ↦ ((d m : ℝ) ^ 2) / (n m : ℝ)
  have hr_pos : ∀ m, 0 < r m := fun m ↦
    div_pos (pow_pos (Nat.cast_pos.mpr (hd m)) 2) (Nat.cast_pos.mpr (hn m))
  let K : ℕ → ℝ := fun m ↦ (r m) ^ (-1 / 8 : ℝ)
  let η : ℕ → ℝ := fun m ↦ K m * Real.sqrt ((d m : ℝ) / (n m : ℝ))
  have hK_top : Tendsto K atTop atTop := by
    have hinv : Tendsto (fun m ↦ (r m)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio
          (Eventually.of_forall hr_pos))
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hinv).congr fun m ↦ ?_
    dsimp only [Function.comp_apply, K]
    rw [Real.inv_rpow (hr_pos m).le, ← Real.rpow_neg (hr_pos m).le]; congr 1; norm_num
  have hp_single : Tendsto (fun m ↦ 9 * Real.exp (-(K m) ^ 2 / 32)) atTop (𝓝 0) := by
    have hK2_top :=
      ((tendsto_pow_atTop two_ne_zero).comp hK_top).atTop_div_const (by norm_num : (0 : ℝ) < 32)
    have hexp : Tendsto (fun m ↦ Real.exp (-(K m) ^ 2 / 32)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hK2_top)
    simpa using hexp.const_mul (9 : ℝ)
  have hrpow_zero : ∀ {p : ℝ}, 0 < p → Tendsto (fun m ↦ (r m) ^ p) atTop (𝓝 0) := fun hp ↦ by
    simpa [Function.comp_def, r, Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hratio
  have hη_le_r38 : ∀ m, η m ≤ (r m) ^ (3 / 8 : ℝ) := fun m ↦ by
    have hd1 : (1 : ℝ) ≤ (d m : ℝ) := by exact_mod_cast hd m
    have hdn_le : (d m : ℝ) / (n m : ℝ) ≤ r m :=
      div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    calc η m ≤ (r m) ^ (-1 / 8 : ℝ) * Real.sqrt (r m) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdn_le) (Real.rpow_nonneg (hr_pos m).le _)
      _ = (r m) ^ (3 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hr_pos m)]; congr 1; norm_num
  let upper : ℕ → ℝ := fun m ↦
    2 * (9 * Real.exp (-(K m) ^ 2 / 32)) +
      (1 / 2 : ℝ) * Real.sqrt
        ((1 - min (1 / 2) (2 * (9 * Real.exp (-(K m) ^ 2 / 32))))⁻¹ *
          Real.exp ((9 / 4 : ℝ) * (r m) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * (r m) ^ (7 / 4 : ℝ)) - 1)
  have hupper_lim : Tendsto upper atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ 2 * (9 * Real.exp (-(K m) ^ 2 / 32))) atTop (𝓝 0) := by
      simpa using hp_single.const_mul 2
    have hmin : Tendsto (fun m ↦ min (1 / 2 : ℝ) (2 * (9 * Real.exp (-(K m) ^ 2 / 32))))
        atTop (𝓝 0) := by
      simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).min h1
    have harg : Tendsto (fun m ↦ (9 / 4 : ℝ) * (r m) ^ (3 / 2 : ℝ) +
        (1 / 2 : ℝ) * (r m) ^ (7 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa using ((hrpow_zero (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (9 / 4 : ℝ)).add
        ((hrpow_zero (by norm_num : (0 : ℝ) < 7 / 4)).const_mul (1 / 2 : ℝ))
    have hsub0 : Tendsto (fun m ↦
        (1 - min (1 / 2 : ℝ) (2 * (9 * Real.exp (-(K m) ^ 2 / 32))))⁻¹ *
          Real.exp ((9 / 4 : ℝ) * (r m) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * (r m) ^ (7 / 4 : ℝ)) - 1)
        atTop (𝓝 0) := by
      have hexp1 : Tendsto (fun m ↦ Real.exp ((9 / 4 : ℝ) * (r m) ^ (3 / 2 : ℝ) +
          (1 / 2 : ℝ) * (r m) ^ (7 / 4 : ℝ))) atTop (𝓝 1) := by
        simpa [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hmin).inv₀ (by norm_num)).mul
        hexp1).sub_const 1
    have hsq0 : Tendsto (fun m ↦ (1 / 2 : ℝ) * Real.sqrt
        ((1 - min (1 / 2 : ℝ) (2 * (9 * Real.exp (-(K m) ^ 2 / 32))))⁻¹ *
          Real.exp ((9 / 4 : ℝ) * (r m) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * (r m) ^ (7 / 4 : ℝ)) - 1))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsub0).const_mul _
    simpa [upper] using h1.add hsq0
  refine squeeze_zero' (Eventually.of_forall fun m ↦ probTvDist_nonneg _ _) ?_ hupper_lim
  filter_upwards [hratio.eventually (gt_mem_nhds zero_lt_one),
    (hrpow_zero (by norm_num : (0 : ℝ) < 3 / 8)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hp_single.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with m hm1 hm2 hm3
  have hd1 : 1 ≤ d m := hd m
  have hn_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn m)
  have hdn : d m ≤ n m := by
    have hnat : (d m) ^ 2 < n m := by exact_mod_cast (div_lt_one hn_pos).mp hm1
    have := Nat.le_self_pow two_ne_zero (d m); omega
  have hη0 : 0 ≤ η m := mul_nonneg (Real.rpow_nonneg (hr_pos m).le _) (Real.sqrt_nonneg _)
  have hη_le : η m ≤ 1 / 4 := (hη_le_r38 m).trans hm2
  have hnη2 : (n m : ℝ) * (η m) ^ 2 = (K m) ^ 2 * (d m : ℝ) := by
    dsimp only [η]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
  have hp_pow : 2 * (9 : ℝ) ^ d m * Real.exp (-(n m : ℝ) * (η m) ^ 2 / 32) ≤
      2 * (9 * Real.exp (-(K m) ^ 2 / 32)) := by
    have hexp_pow : Real.exp (-(n m : ℝ) * (η m) ^ 2 / 32) =
        Real.exp (-(K m) ^ 2 / 32) ^ d m := by
      rw [← Real.exp_nat_mul, show -(n m : ℝ) * (η m) ^ 2 / 32 = -((n m : ℝ) * (η m) ^ 2) / 32 by
        ring, hnη2]; congr 1; ring
    rw [hexp_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) (by linarith) (by omega)) zero_le_two
  have hbound := probTvDist_bipartiteWishartProdLaw_ginibreReal_le hd1 hdn hη0 hη_le (by linarith)
  have hterm1 : (d m : ℝ) ^ 2 * (η m) ^ 4 = (r m) ^ (3 / 2 : ℝ) := by
    have hK4 : (K m) ^ 4 = (r m) ^ (-1 / 2 : ℝ) := by
      dsimp only [K]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (hr_pos m).le]; congr 1; norm_num
    have hη4 : (η m) ^ 4 = (K m) ^ 4 * ((d m : ℝ) / (n m : ℝ)) ^ 2 := by
      dsimp only [η]; rw [mul_pow, show Real.sqrt ((d m : ℝ) / (n m : ℝ)) ^ 4 =
        (Real.sqrt ((d m : ℝ) / (n m : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    have h2 : (d m : ℝ) ^ 2 * ((d m : ℝ) / (n m : ℝ)) ^ 2 = (r m) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; dsimp only [r]; field_simp [hn_pos.ne']
    rw [hη4, hK4, mul_left_comm, h2, ← Real.rpow_add (hr_pos m)]; congr 1; norm_num
  have hterm2 : (d m : ℝ) ^ 3 / (2 * (n m : ℝ)) * (η m) ^ 2 =
      (1 / 2 : ℝ) * (r m) ^ (7 / 4 : ℝ) := by
    have hK2 : (K m) ^ 2 = (r m) ^ (-1 / 4 : ℝ) := by
      dsimp only [K]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hr_pos m).le]; congr 1; norm_num
    have hη2 : (η m) ^ 2 = (K m) ^ 2 * ((d m : ℝ) / (n m : ℝ)) := by
      dsimp only [η]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : (d m : ℝ) ^ 3 / (2 * (n m : ℝ)) * ((d m : ℝ) / (n m : ℝ)) =
        (1 / 2 : ℝ) * (r m) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; dsimp only [r]; field_simp [hn_pos.ne']
    rw [hη2, hK2, mul_left_comm, h2, mul_left_comm, ← Real.rpow_add (hr_pos m)]; congr 2; norm_num
  refine hbound.trans ?_; dsimp only [upper]
  rw [min_eq_right (by linarith : 2 * (9 * Real.exp (-(K m) ^ 2 / 32)) ≤ 1 / 2),
    mul_assoc (9 / 4 : ℝ), hterm1, hterm2]
  refine add_le_add hp_pow (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
    (Real.exp_nonneg _)) 1

end PaperLib.ProbabilityTheory
