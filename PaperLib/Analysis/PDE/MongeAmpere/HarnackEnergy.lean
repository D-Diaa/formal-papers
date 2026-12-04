/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedMollify
public import PaperLib.Analysis.PDE.MongeAmpere.MinkowskiGauge

import PaperLib.Analysis.PDE.MongeAmpere.DirichletBarrier
import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers
import PaperLib.Analysis.PDE.MongeAmpere.LinearizedBarrier
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Logarithmic Energy and Hessian-Trace Bounds for Linearized Monge–Ampère

This module establishes the square-root-free `L¹` gradient bound for `log(w + ε)` on normalized
sections `S ⊆ ℝⁿ` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `n ≥ 1`), used by `LinearizedHarnack`:

* **Section 1 (Spectral and cutoff primitives)**: the spectral inequality
  `H.det * ‖ξ‖² ≤ H.trace * ⟨ξ, H.adjugate ξ⟩` for positive-definite `H`, its square-root-free
  AM–GM corollary `‖ξ‖ ≤ (1 / 2) * H.trace + (1 / (2 * lam)) * ⟨ξ, H.adjugate ξ⟩`, and the `C¹`
  polynomial cutoffs `φ₂(t) = (max t 0)²` and `φ₃(t) = (max t 0)³`.
* **Section 2 (Logarithmic energy and Hessian-trace bounds)**: using Piola integration by parts
  against `η² / (w + ε)` and `Φ = (s₁ - u)₊³`, we bound `∫_S η² ⟨∇g, cof(D²u) ∇g⟩` for
  `g = log ∘ (w + ε)`, and using the divergence theorem plus the `C^{1/n}` boundary modulus
  (`normalizedSection_boundary_modulus`), we bound `∫_S η * tr(D²u)`, yielding the uniform
  `L¹` gradient estimate `setLIntegral_enorm_fderiv_log_le`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_def
  mongeAmpereCofactor_posDef mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Spectral inequalities and `C¹` polynomial cutoffs -/

/-- For a positive-definite real symmetric matrix `H`,
`H.det * ‖ξ‖² ≤ H.trace * ⟨ξ, H.adjugate ξ⟩`. -/
private lemma det_mul_norm_sq_le_trace_mul_adjugate {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (ξ : EuclideanSpace ℝ (Fin n)) :
    H.det * ‖ξ‖ ^ 2 ≤ H.trace * matrixBilinearForm H.adjugate ξ ξ := by
  have hHh : H.IsHermitian := hH.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hHh.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hHh.eigenvectorUnitary
  have hUt : star U = Uᵀ := by ext i j; simp [Matrix.star_apply]
  have hspec : H = U * Matrix.diagonal hHh.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hHh.spectral_theorem
  have heig_pos : ∀ i, 0 < hHh.eigenvalues i := hH.eigenvalues_pos
  have hdet_pos : 0 < H.det := hH.det_pos
  have htr : H.trace = ∑ i : Fin n, hHh.eigenvalues i := by
    calc H.trace = (U * Matrix.diagonal hHh.eigenvalues * star U).trace :=
          congrArg Matrix.trace hspec
      _ = (star U * (U * Matrix.diagonal hHh.eigenvalues)).trace := Matrix.trace_mul_comm _ _
      _ = ((star U * U) * Matrix.diagonal hHh.eigenvalues).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal hHh.eigenvalues).trace := by rw [hU1, Matrix.one_mul]
      _ = ∑ i : Fin n, hHh.eigenvalues i := by simp [Matrix.trace, Matrix.diag]
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (hHh.eigenvalues i)⁻¹)
  have hDinv_mul : Dinv * Matrix.diagonal hHh.eigenvalues = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dinv, inv_mul_cancel₀ (heig_pos i).ne']
    · simp [Dinv, hij]
  have hadj_diag : star U * H.adjugate * U =
      Matrix.diagonal (fun i ↦ H.det / hHh.eigenvalues i) := by
    have hstep1 : star U * (H * H.adjugate) * U = H.det • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hstep2 : star U * H * U = Matrix.diagonal hHh.eigenvalues := by
      calc star U * H * U
          = star U * (U * Matrix.diagonal hHh.eigenvalues * star U) * U := by
            exact congrArg (fun M ↦ star U * M * U) hspec
        _ = (star U * U) * Matrix.diagonal hHh.eigenvalues * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hHh.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have hstep3 : Matrix.diagonal hHh.eigenvalues * (star U * H.adjugate * U) =
        H.det • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc Matrix.diagonal hHh.eigenvalues * (star U * H.adjugate * U)
          = (star U * H * U) * (star U * H.adjugate * U) := by rw [hstep2]
        _ = star U * H * (U * star U) * H.adjugate * U := by simp only [Matrix.mul_assoc]
        _ = star U * (H * H.adjugate) * U := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = H.det • (1 : Matrix (Fin n) (Fin n) ℝ) := hstep1
    calc star U * H.adjugate * U
        = 1 * (star U * H.adjugate * U) := (Matrix.one_mul _).symm
      _ = (Dinv * Matrix.diagonal hHh.eigenvalues) * (star U * H.adjugate * U) := by
          rw [hDinv_mul]
      _ = Dinv * (Matrix.diagonal hHh.eigenvalues * (star U * H.adjugate * U)) := by
          rw [Matrix.mul_assoc]
      _ = Dinv * (H.det • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rw [hstep3]
      _ = H.det • Dinv := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = Matrix.diagonal (fun i ↦ H.det / hHh.eigenvalues i) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Dinv, div_eq_mul_inv]
          · simp [Dinv, hij]
  let v : Fin n → ℝ := star U *ᵥ ξ.ofLp
  have hξ_eq : ξ.ofLp = U *ᵥ v := by
    simp only [v, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    have h1 : ‖ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ ξ.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [dotProduct, sq]
    calc ‖ξ‖ ^ 2 = (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by rw [h1, hξ_eq]
      _ = (v ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ v)) := (Matrix.dotProduct_mulVec v Uᵀ (U *ᵥ v)).symm
      _ = v ⬝ᵥ ((star U * U) *ᵥ v) := by rw [← hUt, Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hU1, Matrix.one_mulVec]
      _ = ∑ i : Fin n, (v i) ^ 2 := by simp [dotProduct, sq]
  have hbilin : matrixBilinearForm H.adjugate ξ ξ =
      ∑ i : Fin n, (H.det / hHh.eigenvalues i) * (v i) ^ 2 := by
    rw [matrixBilinearForm_apply, hξ_eq]
    have hmul : (U *ᵥ v) ⬝ᵥ (H.adjugate *ᵥ (U *ᵥ v)) =
        v ⬝ᵥ ((star U * H.adjugate * U) *ᵥ v) := by
      calc (U *ᵥ v) ⬝ᵥ (H.adjugate *ᵥ (U *ᵥ v))
          = (v ᵥ* Uᵀ) ⬝ᵥ (H.adjugate *ᵥ (U *ᵥ v)) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Uᵀ *ᵥ (H.adjugate *ᵥ (U *ᵥ v))) :=
            (Matrix.dotProduct_mulVec v Uᵀ (H.adjugate *ᵥ (U *ᵥ v))).symm
        _ = v ⬝ᵥ ((star U * H.adjugate * U) *ᵥ v) := by
            rw [← hUt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, hadj_diag]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htr, hnorm, hbilin, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : hHh.eigenvalues i ≤ ∑ j : Fin n, hHh.eigenvalues j :=
    Finset.single_le_sum (fun j _ ↦ (heig_pos j).le) (Finset.mem_univ i)
  have hterm_nn : 0 ≤ (H.det / hHh.eigenvalues i) * (v i) ^ 2 := by
    exact mul_nonneg (div_nonneg hdet_pos.le (heig_pos i).le) (sq_nonneg _)
  calc H.det * (v i) ^ 2
      = hHh.eigenvalues i * ((H.det / hHh.eigenvalues i) * (v i) ^ 2) := by
          field_simp [(heig_pos i).ne']
    _ ≤ (∑ j : Fin n, hHh.eigenvalues j) * ((H.det / hHh.eigenvalues i) * (v i) ^ 2) :=
          mul_le_mul_of_nonneg_right hle hterm_nn

/-- Square-root-free AM–GM corollary of `det_mul_norm_sq_le_trace_mul_adjugate`:
if `0 < lam ≤ H.det` and `H.PosDef`, then
`‖ξ‖ ≤ (1 / 2) * H.trace + (1 / (2 * lam)) * matrixBilinearForm H.adjugate ξ ξ`. -/
private lemma norm_le_half_trace_add_div_adjugate {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) (hdet : lam ≤ H.det)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ≤ (1 / 2) * H.trace + (1 / (2 * lam)) * matrixBilinearForm H.adjugate ξ ξ := by
  have hspec := det_mul_norm_sq_le_trace_mul_adjugate hH ξ
  have hlam_sq : lam * ‖ξ‖ ^ 2 ≤ H.trace * matrixBilinearForm H.adjugate ξ ξ :=
    (mul_le_mul_of_nonneg_right hdet (sq_nonneg ‖ξ‖)).trans hspec
  have htr_nn : 0 ≤ H.trace := by
    have hHh := hH.isHermitian
    have hU1 : star (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self hHh.eigenvectorUnitary
    have htr : H.trace = ∑ i : Fin n, hHh.eigenvalues i := by
      have hsp : H = (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal hHh.eigenvalues *
          star (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
        simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hHh.spectral_theorem
      calc H.trace = ((hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              Matrix.diagonal hHh.eigenvalues *
              star (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).trace :=
            congrArg Matrix.trace hsp
        _ = (star (hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              ((hHh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
                Matrix.diagonal hHh.eigenvalues)).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal hHh.eigenvalues).trace := by
            rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
        _ = ∑ i : Fin n, hHh.eigenvalues i := by simp [Matrix.trace, Matrix.diag]
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ (hH.eigenvalues_pos i).le
  have hQ_nn : 0 ≤ matrixBilinearForm H.adjugate ξ ξ := by
    have hdet_pos : 0 < H.det := hH.det_pos
    by_cases hξ : ξ = 0
    · simp [hξ]
    · have htr_pos : 0 < H.trace := by
        have hpos : 0 < H.det * ‖ξ‖ ^ 2 := mul_pos hdet_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
        rcases eq_or_lt_of_le htr_nn with h0 | hpos'
        · exfalso; rw [← h0, zero_mul] at hspec; linarith
        · exact hpos'
      nlinarith
  have hsq : (2 * lam * ‖ξ‖) ^ 2 ≤ (lam * H.trace + matrixBilinearForm H.adjugate ξ ξ) ^ 2 := by
    nlinarith [sq_nonneg (lam * H.trace - matrixBilinearForm H.adjugate ξ ξ)]
  have hlin : 2 * lam * ‖ξ‖ ≤ lam * H.trace + matrixBilinearForm H.adjugate ξ ξ := by
    have hnn1 : 0 ≤ 2 * lam * ‖ξ‖ := by positivity
    have hnn2 : 0 ≤ lam * H.trace + matrixBilinearForm H.adjugate ξ ξ := by positivity
    nlinarith
  have h2lam : 0 < 2 * lam := by positivity
  calc ‖ξ‖ = (2 * lam * ‖ξ‖) / (2 * lam) := by field_simp [hlam.ne']
    _ ≤ (lam * H.trace + matrixBilinearForm H.adjugate ξ ξ) / (2 * lam) :=
        div_le_div_of_nonneg_right hlin h2lam.le
    _ = (1 / 2) * H.trace + (1 / (2 * lam)) * matrixBilinearForm H.adjugate ξ ξ := by
        field_simp [hlam.ne']

/-- Square-root-free Cauchy inequality for a symmetric positive-semidefinite matrix `A`:
`2 * Q(a, b) ≤ 2 * Q(a, a) + (1 / 2) * Q(b, b)`. -/
private lemma two_mul_matrixBilinearForm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (a b : EuclideanSpace ℝ (Fin n)) :
    2 * matrixBilinearForm A a b ≤
      2 * matrixBilinearForm A a a + (1 / 2) * matrixBilinearForm A b b := by
  have hsymm : Aᵀ = A := by
    have hh := hA.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hswap : matrixBilinearForm A b a = matrixBilinearForm A a b := by
    rw [← matrixBilinearForm_transpose_apply, hsymm]
  have hnn : 0 ≤ matrixBilinearForm A ((2 : ℝ) • a - b) ((2 : ℝ) • a - b) := by
    rw [matrixBilinearForm_apply]
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
      (((2 : ℝ) • a - b).ofLp)
  have hexp : matrixBilinearForm A ((2 : ℝ) • a - b) ((2 : ℝ) • a - b) =
      4 * matrixBilinearForm A a a - 4 * matrixBilinearForm A a b +
        matrixBilinearForm A b b := by
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, hswap]
    ring
  linarith

/-- Derivative of `φ₂(t) = (max t 0) ^ 2` is `2 * max t 0` everywhere on `ℝ`. -/
private lemma hasDerivAt_posPart_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp [max_eq_right (le_of_lt hx)]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    simpa [max_eq_right ht.le] using h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, mul_zero, zero_pow two_ne_zero, zero_add, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    have hmax : |max h 0| ≤ |h| := by
      rcases le_or_gt h 0 with hle | hgt
      · simp [max_eq_right hle]
      · simp [max_eq_left hgt.le]
    have hsq : |max h 0| ^ 2 ≤ |h| ^ 2 := by nlinarith [abs_nonneg (max h 0)]
    have habs_pos : 0 < |h| := abs_pos.mpr hne
    calc |h|⁻¹ * |max h 0| ^ 2 ≤ |h|⁻¹ * |h| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr habs_pos.le)
      _ = |h| := by field_simp [habs_pos.ne']
  · have hev : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 t] fun x ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      simp [max_eq_left (le_of_lt hx)]
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa [max_eq_left ht.le] using h2.congr_of_eventuallyEq hev

/-- `φ₂(t) = (max t 0) ^ 2` is `C¹` on `ℝ`. -/
private lemma contDiff_posPart_sq : ContDiff ℝ 1 (fun x : ℝ ↦ (max x 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_posPart_sq x).differentiableAt, ?_⟩
  have hEq : deriv (fun x : ℝ ↦ (max x 0) ^ 2) = fun t ↦ 2 * max t 0 := by
    ext t; exact (hasDerivAt_posPart_sq t).deriv
  rw [hEq]
  exact continuous_const.mul (continuous_id.max continuous_const)

/-- Derivative of `φ₃(t) = (max t 0) ^ 3` is `3 * (max t 0) ^ 2` everywhere on `ℝ`. -/
private lemma hasDerivAt_posPart_cube (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 3) (3 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x : ℝ ↦ (max x 0) ^ 3) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp [max_eq_right (le_of_lt hx)]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    simpa [max_eq_right ht.le] using h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_pow two_ne_zero,
      mul_zero, zero_add, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h| ^ 2) ?_ (by
      have h0 : Tendsto (fun h : ℝ ↦ |h| ^ 2) (𝓝 0) (𝓝 (|0| ^ 2)) :=
        (continuous_abs.pow 2).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    have hmax : |max h 0| ≤ |h| := by
      rcases le_or_gt h 0 with hle | hgt
      · simp [max_eq_right hle]
      · simp [max_eq_left hgt.le]
    have hcube : |max h 0| ^ 3 ≤ |h| ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hmax 3
    have habs_pos : 0 < |h| := abs_pos.mpr hne
    calc |h|⁻¹ * |max h 0| ^ 3 ≤ |h|⁻¹ * |h| ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (inv_nonneg.mpr habs_pos.le)
      _ = |h| ^ 2 := by field_simp [habs_pos.ne']
  · have hev : (fun x : ℝ ↦ (max x 0) ^ 3) =ᶠ[𝓝 t] fun x ↦ x ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      simp [max_eq_left (le_of_lt hx)]
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    simpa [max_eq_left ht.le] using h3.congr_of_eventuallyEq hev

/-- `φ₃(t) = (max t 0) ^ 3` is `C¹` on `ℝ`. -/
private lemma contDiff_posPart_cube : ContDiff ℝ 1 (fun x : ℝ ↦ (max x 0) ^ 3) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_posPart_cube x).differentiableAt, ?_⟩
  have hEq : deriv (fun x : ℝ ↦ (max x 0) ^ 3) = fun t ↦ 3 * (max t 0) ^ 2 := by
    ext t; exact (hasDerivAt_posPart_cube t).deriv
  rw [hEq]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)

/-- Compact sublevel set `K_s = {x ∈ closure S | u x ≤ s}` lies strictly inside `S` whenever
`u = 1 > s` on `frontier S`. -/
theorem sublevel_compact_subset_open {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure S))
    (hu_fr : ∀ z ∈ frontier S, u z = 1) {s : ℝ} (hs1 : s < 1) :
    IsCompact {x ∈ closure S | u x ≤ s} ∧ {x ∈ closure S | u x ≤ s} ⊆ S := by
  have hcl : IsClosed {x ∈ closure S | u x ≤ s} := by
    have heq : {x ∈ closure S | u x ≤ s} = closure S ∩ u ⁻¹' Set.Iic s := rfl
    rw [heq]
    exact hu_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hcomp : IsCompact {x ∈ closure S | u x ≤ s} :=
    hSb.isCompact_closure.of_isClosed_subset hcl (fun _ hx ↦ hx.1)
  have hsub : {x ∈ closure S | u x ≤ s} ⊆ S := fun x hx ↦ by
    by_contra hxS
    have hx_fr : x ∈ frontier S := hSo.frontier_eq.symm ▸ ⟨hx.1, hxS⟩
    linarith [hu_fr x hx_fr, hx.2]
  exact ⟨hcomp, hsub⟩

/-- On an open set `S`, the cutoff `fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ k else 0`
for `k = 2, 3` is globally `C¹`, compactly supported in `K₁ = {x ∈ closure S | u x ≤ s₁} ⊆ S`,
and has explicit gradient on `S`. -/
private lemma cutoff_props {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u S)
    (hu_cont : ContinuousOn u (closure S)) (hu_fr : ∀ z ∈ frontier S, u z = 1)
    {s₁ : ℝ} (hs₁ : s₁ < 1) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ 2 else 0
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ 3 else 0
    let K₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure S | u x ≤ s₁}
    IsCompact K₁ ∧ K₁ ⊆ S ∧
    ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ K₁ ∧
    ContDiff ℝ 1 Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ K₁ ∧
    (∀ x ∈ S, ∇ η x = (-(2 * max (s₁ - u x) 0)) • ∇ u x) ∧
    (∀ x ∈ S, ∇ Φ x = (-(3 * (max (s₁ - u x) 0) ^ 2)) • ∇ u x) := by
  intro η Φ K₁
  obtain ⟨hK₁_comp, hK₁_sub⟩ := sublevel_compact_subset_open hSo hSb hu_cont hu_fr hs₁
  have hK₁_cl : IsClosed K₁ := hK₁_comp.isClosed
  have hη_zero : ∀ x ∉ K₁, η x = 0 := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · have hgt : s₁ < u x := by
        by_contra hle; exact hx ⟨subset_closure hxS, not_lt.mp hle⟩
      simp [η, hxS, max_eq_right (sub_nonpos.mpr hgt.le)]
    · simp [η, hxS]
  have hΦ_zero : ∀ x ∉ K₁, Φ x = 0 := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · have hgt : s₁ < u x := by
        by_contra hle; exact hx ⟨subset_closure hxS, not_lt.mp hle⟩
      simp [Φ, hxS, max_eq_right (sub_nonpos.mpr hgt.le)]
    · simp [Φ, hxS]
  have hη_tsupp : tsupport η ⊆ K₁ :=
    closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (hη_zero x hxK)) hK₁_cl
  have hΦ_tsupp : tsupport Φ ⊆ K₁ :=
    closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (hΦ_zero x hxK)) hK₁_cl
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hK₁_comp
      (subset_closure.trans hη_tsupp)
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact hK₁_comp
      (subset_closure.trans hΦ_tsupp)
  have hu_cd1 : ContDiffOn ℝ 1 u S := hu_cd.of_le one_le_two
  have hη_cd : ContDiff ℝ 1 η := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxS : x ∈ S
    · have hev : η =ᶠ[𝓝 x] fun y ↦ (max (s₁ - u y) 0) ^ 2 :=
        eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [η, hy]
      have hsub : ContDiffAt ℝ 1 (fun y ↦ s₁ - u y) x :=
        contDiffAt_const.sub (hu_cd1.contDiffAt (hSo.mem_nhds hxS))
      exact (contDiff_posPart_sq.contDiffAt.comp x hsub).congr_of_eventuallyEq hev
    · have hxnot : x ∈ K₁ᶜ := fun hxK ↦ hxS (hK₁_sub hxK)
      have hev : η =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hK₁_cl.isOpen_compl.mem_nhds hxnot) fun y hy ↦ hη_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxS : x ∈ S
    · have hev : Φ =ᶠ[𝓝 x] fun y ↦ (max (s₁ - u y) 0) ^ 3 :=
        eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [Φ, hy]
      have hsub : ContDiffAt ℝ 1 (fun y ↦ s₁ - u y) x :=
        contDiffAt_const.sub (hu_cd1.contDiffAt (hSo.mem_nhds hxS))
      exact (contDiff_posPart_cube.contDiffAt.comp x hsub).congr_of_eventuallyEq hev
    · have hxnot : x ∈ K₁ᶜ := fun hxK ↦ hxS (hK₁_sub hxK)
      have hev : Φ =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hK₁_cl.isOpen_compl.mem_nhds hxnot) fun y hy ↦ hΦ_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgrad_η : ∀ x ∈ S, ∇ η x = (-(2 * max (s₁ - u x) 0)) • ∇ u x := fun x hxS ↦ by
    have hev : η =ᶠ[𝓝 x] fun y ↦ (max (s₁ - u y) 0) ^ 2 :=
      eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [η, hy]
    have hdu : HasFDerivAt u (fderiv ℝ u x) x :=
      ((hu_cd1.contDiffAt (hSo.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hdsub : HasFDerivAt (fun y ↦ s₁ - u y) (-fderiv ℝ u x) x := by
      have hsub := (hasFDerivAt_const s₁ x).sub hdu
      rw [zero_sub] at hsub
      exact hsub
    have hdcomp : HasFDerivAt (fun y ↦ (max (s₁ - u y) 0) ^ 2)
        ((2 * max (s₁ - u x) 0) • (-fderiv ℝ u x)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_posPart_sq (s₁ - u x)).comp_hasFDerivAt x hdsub
    have hfd : fderiv ℝ η x = (-(2 * max (s₁ - u x) 0)) • fderiv ℝ u x := by
      rw [hev.fderiv_eq, hdcomp.fderiv, smul_neg, neg_smul]
    simp only [gradient, hfd, map_smul]
  have hgrad_Φ : ∀ x ∈ S, ∇ Φ x = (-(3 * (max (s₁ - u x) 0) ^ 2)) • ∇ u x := fun x hxS ↦ by
    have hev : Φ =ᶠ[𝓝 x] fun y ↦ (max (s₁ - u y) 0) ^ 3 :=
      eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [Φ, hy]
    have hdu : HasFDerivAt u (fderiv ℝ u x) x :=
      ((hu_cd1.contDiffAt (hSo.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hdsub : HasFDerivAt (fun y ↦ s₁ - u y) (-fderiv ℝ u x) x := by
      have hsub := (hasFDerivAt_const s₁ x).sub hdu
      rw [zero_sub] at hsub
      exact hsub
    have hdcomp : HasFDerivAt (fun y ↦ (max (s₁ - u y) 0) ^ 3)
        ((3 * (max (s₁ - u x) 0) ^ 2) • (-fderiv ℝ u x)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_posPart_cube (s₁ - u x)).comp_hasFDerivAt x hdsub
    have hfd : fderiv ℝ Φ x = (-(3 * (max (s₁ - u x) 0) ^ 2)) • fderiv ℝ u x := by
      rw [hev.fderiv_eq, hdcomp.fderiv, smul_neg, neg_smul]
    simp only [gradient, hfd, map_smul]
  exact ⟨hK₁_comp, hK₁_sub, hη_cd, hη_supp, hη_tsupp, hΦ_cd, hΦ_supp, hΦ_tsupp,
    hgrad_η, hgrad_Φ⟩

/-! ### Section 2: Logarithmic energy and Hessian-trace bounds -/

/-- Helper: integrability on an open set `S` of a function that is continuous on `S` and vanishes
outside a compact subset `K ⊆ S`. -/
private lemma integrableOn_of_continuousOn_support_subset_compact {n : ℕ}
    {S K : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hKc : IsCompact K) (hKS : K ⊆ S)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : ContinuousOn F S)
    (hF_zero : ∀ x ∈ S, x ∉ K → F x = 0) :
    IntegrableOn F S volume := by
  classical
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ S then F x else 0
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxS : x ∈ S
    · exact (hF_cont.continuousAt (hSo.mem_nhds hxS)).congr
        (eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [G, hy])
    · have hxnot : x ∈ Kᶜ := fun hxK ↦ hxS (hKS hxK)
      refine (continuousAt_const :
        ContinuousAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x).congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxnot] with y hy
      by_cases hyS : y ∈ S
      · simp [G, hyS, hF_zero y hyS hy]
      · simp [G, hyS]
  have hG_supp : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
      by_contra hxK
      apply hx
      by_cases hxS : x ∈ S
      · simp [G, hxS, hF_zero x hxS hxK]
      · simp [G, hxS]
  exact (hG_cont.integrable_of_hasCompactSupport hG_supp).integrableOn.congr_fun
    (fun x hx ↦ by simp [G, hx]) hSo.measurableSet

/-- **Logarithmic Caccioppoli energy bound** via Piola integration by parts:
for `u ∈ C³(S)` convex with `0 ≤ u`, `u = 1` on `frontier S`, `det D²u ≤ Lam`, `w ∈ C²(S)`
nonnegative supersolution (`L_{u, 0} w ≤ 0`), `s₁ ∈ (0, 1)`, and `ε > 0`, with
`η(x) = (s₁ - u x)₊²` and `g(x) = log (w x + ε)`:
`∫ x in S, (η x) ^ 2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤`
`(16 / 3) * n * Lam * volume.real S`. -/
private lemma setIntegral_cofactor_log_energy_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} {Lam s₁ ε : ℝ}
    (_hLam : 0 ≤ Lam) (hs₁1 : s₁ < 1) (hε : 0 < ε)
    (hu_cd : ContDiffOn ℝ 3 u S) (hu_conv : ConvexOn ℝ S u)
    (hu_cont : ContinuousOn u (closure S)) (hu_nn : ∀ x ∈ S, 0 ≤ u x)
    (hu_fr : ∀ z ∈ frontier S, u z = 1)
    (hdet_hi : ∀ x ∈ S, mongeAmpereDet u x ≤ Lam)
    (hdet_lo : ∀ x ∈ S, 0 < mongeAmpereDet u x)
    (hw_cd : ContDiffOn ℝ 2 w S) (hw_nn : ∀ x ∈ S, 0 ≤ w x)
    (hw_super : ∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 w x ≤ 0) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ 2 else 0
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (w x + ε)
    ∫ x in S, (η x) ^ 2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤
      (16 / 3) * (n : ℝ) * Lam * volume.real S := by
  intro η g
  have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by norm_num)
  obtain ⟨hK₁_comp, hK₁_sub, hη_cd, _hη_supp, hη_tsupp, hΦ_cd, hΦ_supp, hΦ_tsupp,
    hgrad_η, hgrad_Φ⟩ := cutoff_props hSo hSb hu_cd2 hu_cont hu_fr hs₁1
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure S | u x ≤ s₁}
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ 3 else 0
  let test : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ S then (η x) ^ 2 / (w x + ε) else 0
  have hwε_pos : ∀ x ∈ S, 0 < w x + ε := fun x hx ↦ by linarith [hw_nn x hx]
  have hη_zero_compl : ∀ x ∉ K₁, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_tsupp hm)
  have htest_zero : ∀ x ∉ K₁, test x = 0 := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · simp [test, hxS, hη_zero_compl x hx]
    · simp [test, hxS]
  have htest_tsupp : tsupport test ⊆ K₁ :=
    closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (htest_zero x hxK)) hK₁_comp.isClosed
  have htest_supp : HasCompactSupport test :=
    HasCompactSupport.of_support_subset_isCompact hK₁_comp (subset_closure.trans htest_tsupp)
  have hw_cd1 : ContDiffOn ℝ 1 w S := hw_cd.of_le one_le_two
  have htest_cd : ContDiff ℝ 1 test := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxS : x ∈ S
    · have hev : test =ᶠ[𝓝 x] fun y ↦ (η y) ^ 2 / (w y + ε) :=
        eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [test, hy]
      have hnum : ContDiffAt ℝ 1 (fun y ↦ (η y) ^ 2) x := hη_cd.contDiffAt.pow 2
      have hden : ContDiffAt ℝ 1 (fun y ↦ w y + ε) x :=
        (hw_cd1.contDiffAt (hSo.mem_nhds hxS)).add contDiffAt_const
      exact (hnum.div hden (hwε_pos x hxS).ne').congr_of_eventuallyEq hev
    · have hxnot : x ∈ K₁ᶜ := fun hxK ↦ hxS (hK₁_sub hxK)
      have hev : test =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hK₁_comp.isClosed.isOpen_compl.mem_nhds hxnot) fun y hy ↦
          htest_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Gradient formulas on `S`.
  have hgrad_g : ∀ x ∈ S, ∇ g x = (w x + ε)⁻¹ • ∇ w x := fun x hxS ↦ by
    have hdw : HasFDerivAt w (fderiv ℝ w x) x :=
      ((hw_cd1.contDiffAt (hSo.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hdadd : HasFDerivAt (fun y ↦ w y + ε) (fderiv ℝ w x) x := by
      have hadd := hdw.add (hasFDerivAt_const ε x)
      rw [add_zero] at hadd
      exact hadd
    have hdg : HasFDerivAt g ((w x + ε)⁻¹ • fderiv ℝ w x) x :=
      HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_log (hwε_pos x hxS).ne') hdadd
    simp only [gradient, hdg.fderiv, map_smul]
  have hgrad_w_eq : ∀ x ∈ S, ∇ w x = (w x + ε) • ∇ g x := fun x hxS ↦ by
    rw [hgrad_g x hxS, smul_smul, mul_inv_cancel₀ (hwε_pos x hxS).ne', one_smul]
  have hgrad_test : ∀ x ∈ S,
      ∇ test x = (2 * η x / (w x + ε)) • ∇ η x - ((η x) ^ 2 / (w x + ε) ^ 2) • ∇ w x := by
    intro x hxS
    have hev : test =ᶠ[𝓝 x] fun y ↦ (η y) ^ 2 * (w y + ε)⁻¹ :=
      eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [test, hy, div_eq_mul_inv]
    have hdη : HasFDerivAt η (fderiv ℝ η x) x :=
      (hη_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hdη2 : HasFDerivAt (fun y ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * η x) (η x) := by
        simpa using hasDerivAt_pow 2 (η x)
      exact HasDerivAt.comp_hasFDerivAt x hp hdη
    have hdw : HasFDerivAt w (fderiv ℝ w x) x :=
      ((hw_cd1.contDiffAt (hSo.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hdadd : HasFDerivAt (fun y ↦ w y + ε) (fderiv ℝ w x) x := by
      have hadd := hdw.add (hasFDerivAt_const ε x)
      rw [add_zero] at hadd
      exact hadd
    have hdinv : HasFDerivAt (fun y ↦ (w y + ε)⁻¹)
        ((-((w x + ε) ^ 2)⁻¹) • fderiv ℝ w x) x :=
      HasDerivAt.comp_hasFDerivAt x (hasDerivAt_inv (hwε_pos x hxS).ne') hdadd
    have hddiv := hdη2.mul hdinv
    have hfd : fderiv ℝ test x =
        (2 * η x / (w x + ε)) • fderiv ℝ η x -
          ((η x) ^ 2 / (w x + ε) ^ 2) • fderiv ℝ w x := by
      rw [hev.fderiv_eq, show (fun y ↦ (η y) ^ 2 * (w y + ε)⁻¹) =
        (fun y ↦ (η y) ^ 2) * (fun y ↦ (w y + ε)⁻¹) from rfl, hddiv.fderiv]
      ext v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [(hwε_pos x hxS).ne']
      ring
    simp only [gradient, hfd, map_sub, map_smul]
  -- Pointwise algebraic inequality on `S`.
  have hpt_ineq : ∀ x ∈ S,
      (1 / 2) * ((η x) ^ 2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) ≤
        2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ η x) -
          matrixBilinearForm (mongeAmpereCofactor u x) (∇ test x) (∇ w x) := fun x hxS ↦ by
    have hH_psd := mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd2 hxS
    have hH_pd : (mongeAmpereHessian u x).PosDef :=
      hH_psd.posDef_iff_det_ne_zero.mpr (by rw [det_mongeAmpereHessian]; exact (hdet_lo x hxS).ne')
    have hA_psd : (mongeAmpereCofactor u x).PosSemidef :=
      (mongeAmpereCofactor_posDef hH_pd).posSemidef
    have htest_Q : matrixBilinearForm (mongeAmpereCofactor u x) (∇ test x) (∇ w x) =
        2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (η x • ∇ g x) -
          (η x) ^ 2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) := by
      rw [hgrad_test x hxS, hgrad_w_eq x hxS]
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul]
      field_simp [(hwε_pos x hxS).ne']
    have hcauchy := two_mul_matrixBilinearForm_le hA_psd (∇ η x) (η x • ∇ g x)
    have hbb : matrixBilinearForm (mongeAmpereCofactor u x) (η x • ∇ g x) (η x • ∇ g x) =
        (η x) ^ 2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hbb] at hcauchy
    linarith
  -- Step A: `∫_S Q(∇ test, ∇ w) ≥ 0` via Piola IBP.
  have hpiola_test : 0 ≤
      ∫ x in S, matrixBilinearForm (mongeAmpereCofactor u x) (∇ test x) (∇ w x) := by
    rw [setIntegral_matrixBilinearForm_cofactor_eq_neg hSo hu_cd hw_cd htest_cd htest_supp
      (htest_tsupp.trans hK₁_sub), neg_nonneg]
    refine setIntegral_nonpos hSo.measurableSet fun x hxS ↦ ?_
    have htest_nn : 0 ≤ test x := by
      simp only [test, hxS, ite_true]
      exact div_nonneg (sq_nonneg _) (hwε_pos x hxS).le
    exact mul_nonpos_of_nonneg_of_nonpos htest_nn (hw_super x hxS)
  -- Step B: `∫_S Q(∇ η, ∇ η) ≤ (4 / 3) * n * Lam * volume.real S` via Piola IBP on `Φ`.
  have hη_eq_Φ : ∀ x ∈ S,
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ η x) =
        -(4 / 3 : ℝ) * matrixBilinearForm (mongeAmpereCofactor u x) (∇ Φ x) (∇ u x) := by
    intro x hxS
    rw [hgrad_η x hxS, hgrad_Φ x hxS]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hΦ_bd : ∫ x in S, matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ η x) ≤
      (4 / 3) * (n : ℝ) * Lam * volume.real S := by
    rw [setIntegral_congr_fun hSo.measurableSet hη_eq_Φ, integral_const_mul,
      setIntegral_matrixBilinearForm_cofactor_eq_neg hSo hu_cd hu_cd2 hΦ_cd hΦ_supp
        (hΦ_tsupp.trans hK₁_sub)]
    have hneg : -(4 / 3 : ℝ) * -(∫ x in S, Φ x * linearizedMongeAmpereDriftOp u 0 u x) =
        (4 / 3 : ℝ) * ∫ x in S, Φ x * linearizedMongeAmpereDriftOp u 0 u x := by ring
    rw [hneg]
    have hint_Φ : IntegrableOn (fun x ↦ Φ x * linearizedMongeAmpereDriftOp u 0 u x) S volume := by
      have heq_f : EqOn (fun x ↦ Φ x * linearizedMongeAmpereDriftOp u 0 u x)
          (fun x ↦ Φ x * ((n : ℝ) * mongeAmpereDet u x)) S := fun x hxS ↦ by
        dsimp only
        rw [linearizedMongeAmpereDriftOp_self (hu_cd2.contDiffAt (hSo.mem_nhds hxS))]
      have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u S := by simpa using hu_cd2
      have hH_cont : ContinuousOn (fun x i j ↦ mongeAmpereHessian u x i j) S :=
        continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
          (contDiffOn_mongeAmpereHessian_entry (m := 0) hSo hu0 i j).continuousOn
      have hdet_cont : ContinuousOn (mongeAmpereDet u) S := by
        have heq_det : EqOn (mongeAmpereDet u)
            (fun x ↦ Matrix.det (mongeAmpereHessian u x)) S :=
          fun x _ ↦ (det_mongeAmpereHessian u x).symm
        have hdet_c : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
          continuous_id.matrix_det
        exact (hdet_c.comp_continuousOn hH_cont).congr heq_det
      refine (integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
        (hΦ_cd.continuous.continuousOn.mul (continuousOn_const.mul hdet_cont))
        (fun x _ hxK ↦ by
          have h0 : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hΦ_tsupp hm)
          change Φ x * _ = 0; rw [h0, zero_mul])).congr_fun
        (fun x hx ↦ (heq_f hx).symm) hSo.measurableSet
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) * Lam) S volume :=
      integrableOn_const hSb.measure_lt_top.ne
    have hle_int : ∫ x in S, Φ x * linearizedMongeAmpereDriftOp u 0 u x ≤
        ∫ _ in S, (n : ℝ) * Lam := by
      refine setIntegral_mono_on hint_Φ hconst_int hSo.measurableSet fun x hxS ↦ ?_
      rw [linearizedMongeAmpereDriftOp_self (hu_cd2.contDiffAt (hSo.mem_nhds hxS))]
      have hΦ_nn : 0 ≤ Φ x := by simp only [Φ, hxS, ite_true]; positivity
      have hΦ_le1 : Φ x ≤ 1 := by
        simp only [Φ, hxS, ite_true]
        have hmax_le : max (s₁ - u x) 0 ≤ 1 := max_le (by linarith [hu_nn x hxS]) zero_le_one
        have h1 : (max (s₁ - u x) 0) ^ 3 ≤ 1 ^ 3 :=
          pow_le_pow_left₀ (le_max_right _ _) hmax_le 3
        simpa using h1
      have hdet_nn : 0 ≤ (n : ℝ) * mongeAmpereDet u x :=
        mul_nonneg (Nat.cast_nonneg n) (hdet_lo x hxS).le
      calc Φ x * ((n : ℝ) * mongeAmpereDet u x)
          ≤ 1 * ((n : ℝ) * mongeAmpereDet u x) := mul_le_mul_of_nonneg_right hΦ_le1 hdet_nn
        _ = (n : ℝ) * mongeAmpereDet u x := one_mul _
        _ ≤ (n : ℝ) * Lam := mul_le_mul_of_nonneg_left (hdet_hi x hxS) (Nat.cast_nonneg n)
    rw [setIntegral_const, smul_eq_mul] at hle_int
    nlinarith [show (volume.real S) * ((n : ℝ) * Lam) = (n : ℝ) * Lam * volume.real S by ring]
  -- Continuity and integrability on `S` of the 3 energy terms.
  have hgrad_cont_of : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 f S →
      ContinuousOn (∇ f) S := fun hf ↦ by
    have hfd := hf.continuousOn_fderiv_of_isOpen hSo le_rfl
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfd
  have hbilin_cont : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      ContinuousOn v₁ S → ContinuousOn v₂ S →
      ContinuousOn (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (v₁ x) (v₂ x)) S := by
    intro v₁ v₂ hv₁ hv₂
    have heq : (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (v₁ x) (v₂ x)) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          (v₁ x).ofLp i * (mongeAmpereCofactor u x i j * (v₂ x).ofLp j) := by
      ext x
      simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u S := by simpa using hu_cd2
    have hM_entry : ∀ i j, ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) S := fun i j ↦
      (contDiffOn_mongeAmpereCofactor_entry (m := 0) hSo hu0 i j).continuousOn
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hv1i : ContinuousOn (fun x ↦ (v₁ x).ofLp i) S :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hv₁
    have hv2j : ContinuousOn (fun x ↦ (v₂ x).ofLp j) S :=
      (EuclideanSpace.proj j).continuous.comp_continuousOn hv₂
    exact hv1i.mul ((hM_entry i j).mul hv2j)
  have hgrad_g_cont : ContinuousOn (∇ g) S := by
    refine hgrad_cont_of ?_
    intro x hxS
    have hdw : ContDiffAt ℝ 1 (fun y ↦ w y + ε) x :=
      (hw_cd1.contDiffAt (hSo.mem_nhds hxS)).add contDiffAt_const
    exact ((Real.contDiffAt_log.mpr (hwε_pos x hxS).ne').comp x hdw).contDiffWithinAt
  have hgrad_w_cont : ContinuousOn (∇ w) S := hgrad_cont_of hw_cd1
  have hgrad_η_cont : ContinuousOn (∇ η) S := hgrad_cont_of hη_cd.contDiffOn
  have hgrad_test_cont : ContinuousOn (∇ test) S := hgrad_cont_of htest_cd.contDiffOn
  have hint_g : IntegrableOn (fun x ↦ (η x) ^ 2 *
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      ((hη_cd.continuous.continuousOn.pow 2).mul (hbilin_cont hgrad_g_cont hgrad_g_cont))
      (fun x _ hxK ↦ by simp [hη_zero_compl x hxK])
  have hint_η : IntegrableOn (fun x ↦
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ η x)) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      (hbilin_cont hgrad_η_cont hgrad_η_cont)
      (fun x _ hxK ↦ by
        have h0 : ∇ η x = 0 := by
          have hev : η =ᶠ[𝓝 x] 0 :=
            eventually_of_mem (hK₁_comp.isClosed.isOpen_compl.mem_nhds hxK)
              fun y hy ↦ hη_zero_compl y hy
          simp [gradient, hev.fderiv_eq]
        simp [h0])
  have hint_test : IntegrableOn (fun x ↦
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ test x) (∇ w x)) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      (hbilin_cont hgrad_test_cont hgrad_w_cont)
      (fun x _ hxK ↦ by
        have h0 : ∇ test x = 0 := by
          have hev : test =ᶠ[𝓝 x] 0 :=
            eventually_of_mem (hK₁_comp.isClosed.isOpen_compl.mem_nhds hxK)
              fun y hy ↦ htest_zero y hy
          simp [gradient, hev.fderiv_eq]
        simp [h0])
  have hint_mono : ∫ x in S, (1 / 2 : ℝ) * ((η x) ^ 2 *
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) ≤
      ∫ x in S, (2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ η x) -
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ test x) (∇ w x)) :=
    setIntegral_mono_on (hint_g.const_mul (1 / 2))
      ((hint_η.const_mul 2).sub hint_test) hSo.measurableSet hpt_ineq
  rw [integral_const_mul, integral_sub (hint_η.const_mul 2) hint_test,
    integral_const_mul] at hint_mono
  linarith

/-- Convexity extends from an open set `S` to `closure S` when `u` is continuous on `closure S`. -/
private lemma convexOn_closure_of_continuous_energy {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ S u) (hu_c : ContinuousOn u (closure S)) :
    ConvexOn ℝ (closure S) u := by
  refine ⟨hu_conv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
  have hcomb_mem : ∀ k, a • sx k + b • sy k ∈ S := fun k ↦
    hu_conv.1 (hsx_mem k) (hsy_mem k) ha hb hab
  have hcomb_lim : Tendsto (fun k ↦ a • sx k + b • sy k) atTop (nhds (a • x + b • y)) :=
    (hsx_lim.const_smul a).add (hsy_lim.const_smul b)
  have hzu : Tendsto (fun k ↦ u (a • sx k + b • sy k)) atTop (nhds (u (a • x + b • y))) :=
    (hu_c.continuousWithinAt (hu_conv.1.closure hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcomb_lim
        (Eventually.of_forall fun k ↦ subset_closure (hcomb_mem k)))
  have hxu : Tendsto (fun k ↦ u (sx k)) atTop (nhds (u x)) :=
    (hu_c.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
  have hyu : Tendsto (fun k ↦ u (sy k)) atTop (nhds (u y)) :=
    (hu_c.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
  exact le_of_tendsto_of_tendsto hzu ((hxu.const_mul a).add (hyu.const_mul b))
    (Eventually.of_forall fun k ↦ hu_conv.2 (hsx_mem k) (hsy_mem k) ha hb hab)

/-- A ray from an interior point `w ∈ S` of a bounded open set `S` in a unit direction `d`
first exits `S` at a boundary point `w + t • d ∈ frontier S` with `t > 0`. -/
private lemma exists_ray_exit_frontier {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {w d : EuclideanSpace ℝ (Fin n)} (hwS : w ∈ S) (hd : ‖d‖ = 1) :
    ∃ p ∈ frontier S, ∃ t : ℝ, 0 < t ∧ p = w + t • d := by
  let T := {t : ℝ | 0 ≤ t ∧ w + t • d ∉ S}
  obtain ⟨R, hR⟩ := hSb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hR' : ∀ y ∈ S, ‖y‖ ≤ max R 1 := fun y hy ↦
    (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left _ _)
  have hneT : T.Nonempty := by
    refine ⟨‖w‖ + max R 1 + 1, by positivity, fun hm ↦ ?_⟩
    have hle := hR' _ hm
    have hrev : ‖(‖w‖ + max R 1 + 1) • d‖ - ‖w‖ ≤ ‖w + (‖w‖ + max R 1 + 1) • d‖ := by
      have htri := norm_sub_norm_le ((‖w‖ + max R 1 + 1) • d) (-w)
      simpa [sub_neg_eq_add, add_comm] using htri
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hd, mul_one] at hrev
    linarith
  set t₀ := sInf T
  have ht₀_nn : 0 ≤ t₀ := Real.sInf_nonneg fun t ht ↦ ht.1
  have hbdd : BddBelow T := ⟨0, fun t ht ↦ ht.1⟩
  have hnotS : w + t₀ • d ∉ S := by
    intro hmem
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hSo (w + t₀ • d) hmem
    obtain ⟨t, htT, hlt⟩ := Real.lt_sInf_add_pos hneT (half_pos hδ)
    have ht_ge : t₀ ≤ t := csInf_le hbdd htT
    have hdist : dist (w + t • d) (w + t₀ • d) < δ := by
      rw [dist_eq_norm, show w + t • d - (w + t₀ • d) = (t - t₀) • d by module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_ge), hd, mul_one]
      linarith
    exact htT.2 (hδ_sub hdist)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_nn with h0 | hpos
    · exfalso; rw [← h0, zero_smul, add_zero] at hnotS; exact hnotS hwS
    · exact hpos
  have hcl : w + t₀ • d ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t' := max 0 (t₀ - ε / 2)
    have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith)
    have ht'_S : w + t' • d ∈ S := by
      by_contra hnot
      exact not_le_of_gt ht'_lt (csInf_le hbdd ⟨le_max_left _ _, hnot⟩)
    refine ⟨w + t' • d, ht'_S, ?_⟩
    rw [dist_eq_norm, show w + t₀ • d - (w + t' • d) = (t₀ - t') • d by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht'_lt.le), hd, mul_one]
    have hle' : t₀ - ε / 2 ≤ t' := le_max_right _ _
    linarith
  exact ⟨w + t₀ • d, hSo.frontier_eq.symm ▸ ⟨hcl, hnotS⟩, t₀, ht₀_pos, rfl⟩

/-- Uniform gradient bound on `{x ∈ S | u x ≤ s₁}` for a normalized section `S`, derived from
`normalizedSection_boundary_modulus` and `convexOn_lipschitz_on_closedBall`. -/
private lemma norm_gradient_le_on_sublevel {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ Lam s₁ : ℝ} (hr₁ : 0 < r₁) (hLam : 0 ≤ Lam) (hs₁ : s₁ < 1) :
    ∃ G : ℝ, 0 < G ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_cd : ContDiffOn ℝ 2 u S) (_hu_conv : ConvexOn ℝ S u)
        (_hu_cont : ContinuousOn u (closure S))
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hdet : ∀ x ∈ S, 0 ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam),
        ∀ x ∈ S, u x ≤ s₁ → ‖∇ u x‖ ≤ G := by
  obtain ⟨C_b, hCb_pos, hCb⟩ := normalizedSection_boundary_modulus (n := n) hn (r₂ := r₂) hLam
  set δ₁ : ℝ := min (1 / 2) (((1 - s₁) / C_b) ^ n)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (pow_pos (div_pos (sub_pos.mpr hs₁) hCb_pos) n)
  refine ⟨4 / (δ₁ * r₁), by positivity, ?_⟩
  intro S instS hSo hSc hball₁ hball₂ u hu_cd hu_conv hu_cont hu_nn hu_fr hdet x hxS hux_le
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hMA_hi : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ S then (u y : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict S := by
    have hbd := (ln_maMeas_bds_of_det_bds hSo hu_cd hu_conv le_rfl hLam hdet).2
    rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal Lam hLam] at hbd
  -- First show `1 - minkowskiGauge S x ≥ δ₁`.
  have hμ_le : minkowskiGauge S x ≤ 1 - δ₁ := by
    by_cases hhalf : minkowskiGauge S x < 1 / 2
    · linarith [min_le_left (1 / 2) (((1 - s₁) / C_b) ^ n)]
    · have hge : 1 / 2 ≤ minkowskiGauge S x := not_lt.mp hhalf
      have hmod := hCb hr₁ hSo hSc hball₁ hball₂ hu_conv hu_cont hu_fr hMA_hi x hxS hge
      have h1 : 1 - s₁ ≤ C_b * (1 - minkowskiGauge S x) ^ ((n : ℝ)⁻¹) := by linarith
      have h2 : (1 - s₁) / C_b ≤ (1 - minkowskiGauge S x) ^ ((n : ℝ)⁻¹) :=
        (div_le_iff₀ hCb_pos).mpr (by linarith)
      have hμ_lt1 : minkowskiGauge S x < 1 :=
        (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁).mp hxS
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h3 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hs₁.le) hCb_pos.le) h2 n
      rw [← Real.rpow_natCast ((1 - minkowskiGauge S x) ^ ((n : ℝ)⁻¹)) n,
        ← Real.rpow_mul (sub_nonneg.mpr hμ_lt1.le), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one] at h3
      have hδ_le : δ₁ ≤ ((1 - s₁) / C_b) ^ n := min_le_right _ _
      linarith
  -- Show `closedBall x (2 * r) ⊆ S` with `r = δ₁ * r₁ / 4`.
  set r : ℝ := δ₁ * r₁ / 4
  have hr_pos : 0 < r := by positivity
  have hball_sub : closedBall x (2 * r) ⊆ S := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁]
    have htri : minkowskiGauge S y ≤ minkowskiGauge S x + minkowskiGauge S (y - x) := by
      simpa [add_sub_cancel] using minkowskiGauge_add_le hSc hr₁ hball₁ x (y - x)
    have hdiff : minkowskiGauge S (y - x) ≤ ‖y - x‖ / r₁ :=
      minkowskiGauge_le_div hr₁ hball₁ (y - x)
    have hdiv : ‖y - x‖ / r₁ ≤ δ₁ / 2 := by
      rw [div_le_iff₀ hr₁]
      simp only [r] at hy
      linarith
    linarith
  -- Bound `u ≤ 1` on `S`.
  have hu_le1 : ∀ z ∈ S, u z ≤ 1 := fun z hz ↦ by
    by_contra hgt
    obtain ⟨w, hw_mem, hw_max⟩ := hSb.isCompact_closure.exists_isMaxOn
      ⟨z, subset_closure hz⟩ hu_cont
    have hw_gt1 : 1 < u w := lt_of_lt_of_le (not_le.mp hgt) (hw_max (subset_closure hz))
    have hnot_fr : w ∉ frontier S := fun hfr ↦ by linarith [hu_fr w hfr]
    have hwS : w ∈ S := by
      by_contra hnotS
      exact hnot_fr (hSo.frontier_eq.symm ▸ ⟨hw_mem, hnotS⟩)
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he1 : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hne1 : ‖-e‖ = 1 := by rw [norm_neg, he1]
    obtain ⟨p, hp_fr, tp, htp_pos, hpw⟩ := exists_ray_exit_frontier hSo hSb hwS he1
    obtain ⟨q, hq_fr, tq, htq_pos, hqw⟩ := exists_ray_exit_frontier hSo hSb hwS hne1
    have hconv_cl : ConvexOn ℝ (closure S) u :=
      convexOn_closure_of_continuous_energy hu_conv hu_cont
    have hsum : tp + tq > 0 := by linarith
    have hw_comb : w = (tq / (tp + tq)) • p + (tp / (tp + tq)) • q := by
      have hcoef : (tq / (tp + tq)) * tp = (tp / (tp + tq)) * tq := by ring
      have h1 : tq / (tp + tq) + tp / (tp + tq) = 1 := by field_simp [hsum.ne']; ring
      rw [hpw, hqw, smul_neg tq e, smul_add, smul_add, smul_smul, smul_neg, smul_smul, hcoef]
      calc w = (tq / (tp + tq) + tp / (tp + tq)) • w := by rw [h1, one_smul]
        _ = (tq / (tp + tq)) • w + (tp / (tp + tq)) • w := add_smul _ _ _
        _ = (tq / (tp + tq)) • w + ((tp / (tp + tq)) * tq) • e +
              ((tp / (tp + tq)) • w + -(((tp / (tp + tq)) * tq) • e)) := by abel
    have hcv := hconv_cl.2 (frontier_subset_closure hp_fr) (frontier_subset_closure hq_fr)
      (by positivity : 0 ≤ tq / (tp + tq)) (by positivity : 0 ≤ tp / (tp + tq))
      (by field_simp [hsum.ne']; ring)
    rw [← hw_comb, hu_fr p hp_fr, hu_fr q hq_fr, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hcv
    have h1 : tq / (tp + tq) + tp / (tp + tq) = 1 := by field_simp [hsum.ne']; ring
    linarith
  have hlip := convexOn_lipschitz_on_closedBall hu_conv hr_pos hball_sub
    (fun z hz ↦ ⟨hu_nn z (hball_sub hz), hu_le1 z (hball_sub hz)⟩)
  -- Convert local Lipschitz bound to `‖∇ u x‖ ≤ (1 - 0) / r = 4 / (δ₁ * r₁)`.
  have hnorm_fd : ‖fderiv ℝ u x‖ ≤ (1 - 0) / r := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hdu : HasFDerivAt u (fderiv ℝ u x) x :=
        ((hu_cd.contDiffAt (hSo.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
      have hdir : HasDerivAt (fun t : ℝ ↦ u (x + t • v)) (fderiv ℝ u x v) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
        have hdu0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by simpa using hdu
        exact hdu0.comp_hasDerivAt 0 hlin
      have htend : Tendsto (fun t : ℝ ↦ |t⁻¹ * (u (x + t • v) - u x)|) (𝓝[≠] (0 : ℝ))
          (𝓝 |fderiv ℝ u x v|) := by
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdir
        simpa [smul_eq_mul] using hslope.abs
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
          |t⁻¹ * (u (x + t • v) - u x)| ≤ ((1 - 0) / r) * ‖v‖ := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
          (div_pos hr_pos hv_pos)), self_mem_nhdsWithin] with t ht ht0
        have ht_lt : |t| < r / ‖v‖ := by simpa [Real.dist_eq] using ht
        have hmem : x + t • v ∈ closedBall x r := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact ((lt_div_iff₀ hv_pos).mp ht_lt).le
        have hl := hlip (x + t • v) hmem x (mem_closedBall_self hr_pos.le)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hl
        have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
        rw [abs_mul, abs_inv]
        calc |t|⁻¹ * |u (x + t • v) - u x|
            ≤ |t|⁻¹ * (((1 - 0) / r) * (|t| * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (abs_nonneg t))
          _ = ((1 - 0) / r) * ‖v‖ := by field_simp [abs_ne_zero.mpr ht_ne]
      have hres : |fderiv ℝ u x v| ≤ ((1 - 0) / r) * ‖v‖ := le_of_tendsto htend hev
      simpa [Real.norm_eq_abs] using hres
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  calc ‖fderiv ℝ u x‖ ≤ (1 - 0) / r := hnorm_fd
    _ = 4 / (δ₁ * r₁) := by simp only [r]; field_simp [hδ₁_pos.ne', hr₁.ne']; ring

/-- **Weighted Hessian trace integral bound** via the divergence theorem on `η * ∂_i u`:
`∫ x in S, η x * (mongeAmpereHessian u x).trace ≤ 2 * G ^ 2 * volume.real S`. -/
private lemma setIntegral_cutoff_trace_hessian_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {s₁ G : ℝ}
    (hs₁1 : s₁ < 1) (_hG : 0 ≤ G)
    (hu_cd : ContDiffOn ℝ 2 u S) (hu_cont : ContinuousOn u (closure S))
    (hu_nn : ∀ x ∈ S, 0 ≤ u x) (hu_fr : ∀ z ∈ frontier S, u z = 1)
    (hgrad_bd : ∀ x ∈ S, u x ≤ s₁ → ‖∇ u x‖ ≤ G) :
    let η : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ 2 else 0
    ∫ x in S, η x * (mongeAmpereHessian u x).trace ≤ 2 * G ^ 2 * volume.real S := by
  intro η
  obtain ⟨hK₁_comp, hK₁_sub, hη_cd, _hη_supp, hη_tsupp, -, -, -, hgrad_η, -⟩ :=
    cutoff_props hSo hSb hu_cd hu_cont hu_fr hs₁1
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure S | u x ≤ s₁}
  have hη_zero : ∀ x ∉ K₁, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_tsupp hm)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    if x ∈ S then η x * fderiv ℝ u x (e i) else 0
  have hF_zero : ∀ i, ∀ x ∉ K₁, F i x = 0 := fun i x hx ↦ by
    by_cases hxS : x ∈ S
    · simp [F, hxS, hη_zero x hx]
    · simp [F, hxS]
  have hF_tsupp : ∀ i, tsupport (F i) ⊆ K₁ := fun i ↦
    closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (hF_zero i x hxK)) hK₁_comp.isClosed
  have hF_supp : ∀ i, HasCompactSupport (F i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact hK₁_comp (subset_closure.trans (hF_tsupp i))
  have hF_cd : ∀ i, ContDiff ℝ 1 (F i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxS : x ∈ S
    · have hev : F i =ᶠ[𝓝 x] fun y ↦ η y * fderiv ℝ u y (e i) :=
        eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [F, hy]
      have hdu : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ u y (e i)) x :=
        ((hu_cd.fderiv_of_isOpen hSo (by norm_num)).clm_apply contDiffOn_const).contDiffAt
          (hSo.mem_nhds hxS)
      exact (hη_cd.contDiffAt.mul hdu).congr_of_eventuallyEq hev
    · have hxnot : x ∈ K₁ᶜ := fun hxK ↦ hxS (hK₁_sub hxK)
      have hev : F i =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hK₁_comp.isClosed.isOpen_compl.mem_nhds hxnot) fun y hy ↦
          hF_zero i y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hdiv_zero : ∀ i : Fin n, ∫ x in S, fderiv ℝ (F i) x (e i) = 0 := fun i ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hxnot : x ∉ tsupport (F i) := fun hm ↦ hx (hK₁_sub (hF_tsupp i hm))
      rw [fderiv_of_notMem_tsupport ℝ hxnot, zero_apply]]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF_cd i) (hF_supp i) (e i)
  have hprod : ∀ i : Fin n, ∀ x ∈ S,
      fderiv ℝ (F i) x (e i) =
        -(2 * max (s₁ - u x) 0) * (fderiv ℝ u x (e i)) ^ 2 +
          η x * mongeAmpereHessian u x i i := fun i x hxS ↦ by
    have hev : F i =ᶠ[𝓝 x] fun y ↦ η y * fderiv ℝ u y (e i) :=
      eventually_of_mem (hSo.mem_nhds hxS) fun y hy ↦ by simp [F, hy]
    have hdη : HasFDerivAt η (fderiv ℝ η x) x :=
      (hη_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hdu : HasFDerivAt (fun y ↦ fderiv ℝ u y (e i))
        ((fderiv ℝ (fderiv ℝ u) x).flip (e i)) x := by
      have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ u) S :=
        hu_cd.fderiv_of_isOpen hSo (by norm_num)
      have hd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
        (hfd1.contDiffAt (hSo.mem_nhds hxS)).differentiableAt (by simp)
      have hc := hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x)
      simpa using hc
    have hmul := hdη.mul hdu
    have hfun : (fun y ↦ η y * fderiv ℝ u y (e i)) = η * (fun y ↦ fderiv ℝ u y (e i)) := rfl
    rw [hev.fderiv_eq, hfun, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply]
    rw [show (fderiv ℝ (fderiv ℝ u) x (e i)) (e i) = mongeAmpereHessian u x i i by
      rw [mongeAmpereHessian_apply]]
    have hη_ei : fderiv ℝ η x (e i) = -(2 * max (s₁ - u x) 0) * fderiv ℝ u x (e i) := by
      have h1 : ⟪∇ η x, e i⟫_ℝ = fderiv ℝ η x (e i) := by
        simp only [gradient]; exact InnerProductSpace.toDual_symm_apply
      have h2 : ⟪∇ u x, e i⟫_ℝ = fderiv ℝ u x (e i) := by
        simp only [gradient]; exact InnerProductSpace.toDual_symm_apply
      rw [← h1, hgrad_η x hxS, real_inner_smul_left, h2]
    rw [hη_ei]
    ring
  have hsum_eq : ∀ x ∈ S,
      ∑ i : Fin n, fderiv ℝ (F i) x (e i) =
        -(2 * max (s₁ - u x) 0) * ‖∇ u x‖ ^ 2 + η x * (mongeAmpereHessian u x).trace := by
    intro x hxS
    rw [Finset.sum_congr rfl (fun i _ ↦ hprod i x hxS), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (∇ u x).ofLp i = fderiv ℝ u x (e i) := by
      have h : ⟪∇ u x, e i⟫_ℝ = fderiv ℝ u x (e i) := by
        simp only [gradient]; exact InnerProductSpace.toDual_symm_apply
      rw [EuclideanSpace.inner_single_right] at h
      simpa using h
    rw [Real.norm_eq_abs, sq_abs, hcoord]
  have hint_F : ∀ i : Fin n, IntegrableOn (fun x ↦ fderiv ℝ (F i) x (e i)) S volume := fun i ↦
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF_cd i) (hF_supp i) (e i)).integrableOn
  have hzero_sum : ∫ x in S, ∑ i : Fin n, fderiv ℝ (F i) x (e i) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ hint_F i]
    exact Finset.sum_eq_zero fun i _ ↦ hdiv_zero i
  have hgrad_u_cont : ContinuousOn (∇ u) S :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      ((hu_cd.of_le one_le_two).continuousOn_fderiv_of_isOpen hSo le_rfl)
  have hint_rhs : IntegrableOn (fun x ↦ 2 * max (s₁ - u x) 0 * ‖∇ u x‖ ^ 2) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      ((continuousOn_const.mul
        ((continuousOn_const.sub hu_cd.continuousOn).sup continuousOn_const)).mul
        (hgrad_u_cont.norm.pow 2))
      (fun x hxS hxK ↦ by
        have hgt : s₁ < u x := by
          by_contra hle; exact hxK ⟨subset_closure hxS, not_lt.mp hle⟩
        simp [max_eq_right (sub_nonpos.mpr hgt.le)])
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u S := by simpa using hu_cd
  have htr_cont : ContinuousOn (fun x ↦ (mongeAmpereHessian u x).trace) S := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuousOn_finsetSum _ fun i _ ↦
      (contDiffOn_mongeAmpereHessian_entry (m := 0) hSo hu0 i i).continuousOn
  have hint_lhs : IntegrableOn (fun x ↦ η x * (mongeAmpereHessian u x).trace) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      (hη_cd.continuous.continuousOn.mul htr_cont)
      (fun x _ hxK ↦ by simp [hη_zero x hxK])
  have heq_int : ∫ x in S, η x * (mongeAmpereHessian u x).trace =
      ∫ x in S, 2 * max (s₁ - u x) 0 * ‖∇ u x‖ ^ 2 := by
    have h1 : ∫ x in S, (-(2 * max (s₁ - u x) 0) * ‖∇ u x‖ ^ 2 +
        η x * (mongeAmpereHessian u x).trace) = 0 := by
      rw [← setIntegral_congr_fun hSo.measurableSet hsum_eq, hzero_sum]
    have hneg_int : IntegrableOn (fun x ↦ -(2 * max (s₁ - u x) 0) * ‖∇ u x‖ ^ 2) S volume := by
      have heq : (fun x ↦ -(2 * max (s₁ - u x) 0) * ‖∇ u x‖ ^ 2) =
          fun x ↦ -(2 * max (s₁ - u x) 0 * ‖∇ u x‖ ^ 2) := by ext x; ring
      rw [heq]; exact hint_rhs.neg
    rw [integral_add hneg_int hint_lhs] at h1
    have h2 : ∫ x in S, -(2 * max (s₁ - u x) 0) * ‖∇ u x‖ ^ 2 =
        -∫ x in S, 2 * max (s₁ - u x) 0 * ‖∇ u x‖ ^ 2 := by
      rw [← integral_neg]; refine setIntegral_congr_fun hSo.measurableSet fun x _ ↦ by ring
    linarith
  rw [heq_int]
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ 2 * G ^ 2) S volume :=
    integrableOn_const hSb.measure_lt_top.ne
  calc ∫ x in S, 2 * max (s₁ - u x) 0 * ‖∇ u x‖ ^ 2
      ≤ ∫ _ in S, 2 * G ^ 2 := by
        refine setIntegral_mono_on hint_rhs hconst_int hSo.measurableSet fun x hxS ↦ ?_
        by_cases hle : u x ≤ s₁
        · have hmax_le : max (s₁ - u x) 0 ≤ 1 := max_le (by linarith [hu_nn x hxS]) zero_le_one
          have hgn : ‖∇ u x‖ ^ 2 ≤ G ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd x hxS hle) 2
          calc 2 * max (s₁ - u x) 0 * ‖∇ u x‖ ^ 2
              ≤ 2 * 1 * G ^ 2 := by
                nlinarith [le_max_right (s₁ - u x) 0, sq_nonneg ‖∇ u x‖]
            _ = 2 * G ^ 2 := by ring
        · have hgt : s₁ < u x := not_le.mp hle
          rw [max_eq_right (sub_nonpos.mpr hgt.le), mul_zero, zero_mul]
          positivity
    _ = 2 * G ^ 2 * volume.real S := by
        rw [setIntegral_const, smul_eq_mul]; ring

/-- **Combined `L¹` gradient bound for `g = log ∘ (w + ε)` on `S_{s₀} = {x ∈ S | u x < s₀}`**,
completely independent of `ε > 0` and `w`. -/
theorem setLIntegral_enorm_fderiv_log_le {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam s₀ : ℝ} (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hs₀1 : s₀ < 1) :
    ∃ C_grad : ℝ, 0 < C_grad ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u w : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (_hε : 0 < ε)
        (_hu_cd : ContDiffOn ℝ 3 u S) (_hu_conv : ConvexOn ℝ S u)
        (_hu_cont : ContinuousOn u (closure S))
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
        (_hw_cd : ContDiffOn ℝ 2 w S) (_hw_nn : ∀ x ∈ S, 0 ≤ w x)
        (_hw_super : ∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 w x ≤ 0),
        ∫⁻ x in {x ∈ S | u x < s₀},
            ‖fderiv ℝ (fun y ↦ Real.log (w y + ε)) x‖ₑ ∂volume ≤
          ENNReal.ofReal C_grad := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  set s₁ : ℝ := (1 + s₀) / 2
  have hs₁1 : s₁ < 1 := by simp only [s₁]; linarith
  obtain ⟨G, hG_pos, hG⟩ :=
    norm_gradient_le_on_sublevel (n := n) hn hr₁ (r₂ := r₂) hLam_pos.le hs₁1
  set c₀ : ℝ := ((1 - s₀) / 2) ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  set V_B : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
  set C_grad : ℝ := (G ^ 2 / c₀ + (8 / 3) * (n : ℝ) * Lam / (lam * c₀ ^ 2)) * V_B + 1
  have hV_B_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
  have hC_pos : 0 < C_grad := by positivity
  refine ⟨C_grad, hC_pos, ?_⟩
  intro S instS hSo hSc hball₁ hball₂ u w ε hε hu_cd hu_conv hu_cont hu_nn hu_fr hdet
    hw_cd hw_nn hw_super
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by norm_num)
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ S | u x < s₀}
  have hS₀_open : IsOpen S₀ := by
    have heq : S₀ = S ∩ u ⁻¹' Set.Iio s₀ := rfl
    rw [heq]
    exact hu_cd2.continuousOn.isOpen_inter_preimage hSo isOpen_Iio
  have hS₀_sub : S₀ ⊆ S := fun _ hx ↦ hx.1
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ S then (max (s₁ - u x) 0) ^ 2 else 0
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (w x + ε)
  have hη_ge : ∀ x ∈ S₀, c₀ ≤ η x := fun x hx ↦ by
    simp only [η, hx.1, ite_true, c₀]
    have h1 : (1 - s₀) / 2 ≤ max (s₁ - u x) 0 := by
      have : (1 - s₀) / 2 ≤ s₁ - u x := by simp only [s₁]; linarith [hx.2]
      exact this.trans (le_max_left _ _)
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hvol_le : volume.real S ≤ V_B := by
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hball₂)
  have hlog_bd := setIntegral_cofactor_log_energy_le hSo hSb hLam_pos.le hs₁1 hε
    hu_cd hu_conv hu_cont hu_nn hu_fr (fun x hx ↦ (hdet x hx).2)
    (fun x hx ↦ lt_of_lt_of_le hlam (hdet x hx).1) hw_cd hw_nn hw_super
  have htr_bd := setIntegral_cutoff_trace_hessian_le hSo hSb hs₁1 hG_pos.le hu_cd2 hu_cont
    hu_nn hu_fr (hG hSo hSc hball₁ hball₂ hu_cd2 hu_conv hu_cont hu_nn hu_fr
      (fun x hx ↦ ⟨(hlam.le).trans (hdet x hx).1, (hdet x hx).2⟩))
  -- Compact closure of `S₀` inside `S`.
  obtain ⟨hK₀_comp, hK₀_sub⟩ := sublevel_compact_subset_open hSo hSb hu_cont hu_fr hs₀1
  have hcl_S₀_sub : closure S₀ ⊆ {x ∈ closure S | u x ≤ s₀} :=
    closure_minimal (fun x hx ↦ ⟨subset_closure hx.1, hx.2.le⟩) hK₀_comp.isClosed
  have hcl_S₀_S : closure S₀ ⊆ S := hcl_S₀_sub.trans hK₀_sub
  -- Continuous on `closure S₀` ⇒ `IntegrableOn S₀`.
  have hwε_pos : ∀ x ∈ S, 0 < w x + ε := fun x hx ↦ by linarith [hw_nn x hx]
  have hg_cd1 : ContDiffOn ℝ 1 g S := by
    intro x hx
    exact ((Real.contDiffAt_log.mpr (hwε_pos x hx).ne').comp x
      (((hw_cd.of_le one_le_two).contDiffAt (hSo.mem_nhds hx)).add
        contDiffAt_const)).contDiffWithinAt
  have hfd_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ g x‖) (closure S₀) :=
    ((hg_cd1.continuousOn_fderiv_of_isOpen hSo le_rfl).norm).mono hcl_S₀_S
  have hint_fd : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) S₀ volume :=
    hfd_cont.integrableOn_compact (hSb.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono hS₀_sub)) |>.mono_set subset_closure
  -- Pointwise bound on `S₀`: `‖fderiv g‖ ≤ (1/2) * tr(H) + (1/(2 lam)) * Q(∇g, ∇g)`.
  have hpt : ∀ x ∈ S₀, ‖fderiv ℝ g x‖ ≤
      (1 / 2) * (mongeAmpereHessian u x).trace +
        (1 / (2 * lam)) * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) := by
    intro x hx
    have hxS : x ∈ S := hx.1
    have hH_psd := mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd2 hxS
    have hdet_lo : lam ≤ (mongeAmpereHessian u x).det := by
      rw [det_mongeAmpereHessian]; exact (hdet x hxS).1
    have hH_pd : (mongeAmpereHessian u x).PosDef :=
      hH_psd.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le hlam hdet_lo).ne'
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    simpa [mongeAmpereCofactor_def] using
      norm_le_half_trace_add_div_adjugate hH_pd hlam hdet_lo (∇ g x)
  -- Continuous on `closure S₀` ⇒ `tr(H)` and `Q(∇g, ∇g)` are integrable on `S₀`.
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u S := by simpa using hu_cd2
  have htr_cont_S : ContinuousOn (fun x ↦ (mongeAmpereHessian u x).trace) S := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuousOn_finsetSum _ fun i _ ↦
      (contDiffOn_mongeAmpereHessian_entry (m := 0) hSo hu0 i i).continuousOn
  have hint_tr_S₀ : IntegrableOn (fun x ↦ (mongeAmpereHessian u x).trace) S₀ volume :=
    (htr_cont_S.mono hcl_S₀_S).integrableOn_compact
      (hSb.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hS₀_sub))
      |>.mono_set subset_closure
  have hgrad_g_cont : ContinuousOn (∇ g) S :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hg_cd1.continuousOn_fderiv_of_isOpen hSo le_rfl)
  have hQ_cont_S : ContinuousOn
      (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) S := by
    have heq : (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          (∇ g x).ofLp i * (mongeAmpereCofactor u x i j * (∇ g x).ofLp j) := by
      ext x; simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    exact ((EuclideanSpace.proj i).continuous.comp_continuousOn hgrad_g_cont).mul
      (((contDiffOn_mongeAmpereCofactor_entry (m := 0) hSo hu0 i j).continuousOn).mul
        ((EuclideanSpace.proj j).continuous.comp_continuousOn hgrad_g_cont))
  have hint_Q_S₀ : IntegrableOn
      (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) S₀ volume :=
    (hQ_cont_S.mono hcl_S₀_S).integrableOn_compact
      (hSb.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hS₀_sub))
      |>.mono_set subset_closure
  -- Integrability of the weighted integrands on `S` for monotonicity `S₀ ⊆ S`.
  obtain ⟨hK₁_comp, hK₁_sub, hη_cd, -, hη_tsupp, -, -, -, -, -⟩ :=
    cutoff_props hSo hSb hu_cd2 hu_cont hu_fr hs₁1
  have hη_zero : ∀ x ∉ {x ∈ closure S | u x ≤ s₁}, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_tsupp hm)
  have hint_ηtr_S : IntegrableOn (fun x ↦ η x * (mongeAmpereHessian u x).trace) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      (hη_cd.continuous.continuousOn.mul htr_cont_S)
      (fun x _ hxK ↦ by simp [hη_zero x hxK])
  have hint_ηQ_S : IntegrableOn (fun x ↦ (η x) ^ 2 *
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) S volume :=
    integrableOn_of_continuousOn_support_subset_compact hSo hK₁_comp hK₁_sub
      ((hη_cd.continuous.continuousOn.pow 2).mul hQ_cont_S)
      (fun x _ hxK ↦ by simp [hη_zero x hxK])
  -- Nonnegativity of `tr(H)` and `Q(∇g, ∇g)` on `S`.
  have htr_nn : ∀ x ∈ S, 0 ≤ (mongeAmpereHessian u x).trace := fun x hxS ↦ by
    have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd2 hxS
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  have hQ_nn : ∀ x ∈ S,
      0 ≤ matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) := fun x hxS ↦ by
    have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd2 hxS
    have hpd := hpsd.posDef_iff_det_ne_zero.mpr (by
      rw [det_mongeAmpereHessian]; exact (lt_of_lt_of_le hlam (hdet x hxS).1).ne')
    rw [matrixBilinearForm_apply]
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mongeAmpereCofactor_posDef hpd).posSemidef).2
        (∇ g x).ofLp
  -- Compare `∫_{S₀} tr(H)` and `∫_{S₀} Q(∇g, ∇g)` to the weighted `S`-integrals.
  have htr_S₀_le : ∫ x in S₀, (mongeAmpereHessian u x).trace ≤ 2 * G ^ 2 * V_B / c₀ := by
    have h1 : c₀ * ∫ x in S₀, (mongeAmpereHessian u x).trace ≤
        ∫ x in S₀, η x * (mongeAmpereHessian u x).trace := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_tr_S₀.const_mul c₀) (hint_ηtr_S.mono_set hS₀_sub)
        hS₀_open.measurableSet fun x hx ↦
          mul_le_mul_of_nonneg_right (hη_ge x hx) (htr_nn x hx.1)
    have h2 : ∫ x in S₀, η x * (mongeAmpereHessian u x).trace ≤
        ∫ x in S, η x * (mongeAmpereHessian u x).trace :=
      setIntegral_mono_set hint_ηtr_S
        (ae_of_all _ fun x ↦ by
          by_cases hxS : x ∈ S
          · exact mul_nonneg (by simp only [η, hxS, ite_true]; positivity) (htr_nn x hxS)
          · simp [η, hxS])
        (Eventually.of_forall fun _ hx ↦ hS₀_sub hx)
    have h3 : 2 * G ^ 2 * volume.real S ≤ 2 * G ^ 2 * V_B := by nlinarith [hvol_le]
    rw [le_div_iff₀ hc₀_pos]
    linarith
  have hQ_S₀_le : ∫ x in S₀, matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤
      (16 / 3) * (n : ℝ) * Lam * V_B / c₀ ^ 2 := by
    have h1 : c₀ ^ 2 * ∫ x in S₀, matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤
        ∫ x in S₀, (η x) ^ 2 * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_Q_S₀.const_mul (c₀ ^ 2)) (hint_ηQ_S.mono_set hS₀_sub)
        hS₀_open.measurableSet fun x hx ↦
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hc₀_pos.le (hη_ge x hx) 2) (hQ_nn x hx.1)
    have h2 : ∫ x in S₀, (η x) ^ 2 *
          matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤
        ∫ x in S, (η x) ^ 2 *
          matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) :=
      setIntegral_mono_set hint_ηQ_S
        (ae_of_all _ fun x ↦ by
          by_cases hxS : x ∈ S
          · exact mul_nonneg (sq_nonneg _) (hQ_nn x hxS)
          · simp [η, hxS])
        (Eventually.of_forall fun _ hx ↦ hS₀_sub hx)
    have h3 : (16 / 3) * (n : ℝ) * Lam * volume.real S ≤ (16 / 3) * (n : ℝ) * Lam * V_B :=
      mul_le_mul_of_nonneg_left hvol_le (by positivity)
    rw [le_div_iff₀ (sq_pos_of_pos hc₀_pos)]
    linarith
  have hint_norm_le : ∫ x in S₀, ‖fderiv ℝ g x‖ ≤ C_grad := by
    have hm : ∫ x in S₀, ‖fderiv ℝ g x‖ ≤
        ∫ x in S₀, ((1 / 2 : ℝ) * (mongeAmpereHessian u x).trace +
          (1 / (2 * lam)) * matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) :=
      setIntegral_mono_on hint_fd
        ((hint_tr_S₀.const_mul (1 / 2)).add (hint_Q_S₀.const_mul (1 / (2 * lam))))
        hS₀_open.measurableSet hpt
    rw [integral_add (hint_tr_S₀.const_mul (1 / 2)) (hint_Q_S₀.const_mul (1 / (2 * lam))),
      integral_const_mul, integral_const_mul] at hm
    have htr_m : (1 / 2) * ∫ x in S₀, (mongeAmpereHessian u x).trace ≤ G ^ 2 / c₀ * V_B := by
      have : (1 / 2) * (2 * G ^ 2 * V_B / c₀) = G ^ 2 / c₀ * V_B := by ring
      linarith
    have hQ_m : (1 / (2 * lam)) *
        ∫ x in S₀, matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤
        (8 / 3) * (n : ℝ) * Lam / (lam * c₀ ^ 2) * V_B := by
      have hmul := mul_le_mul_of_nonneg_left hQ_S₀_le (show (0 : ℝ) ≤ 1 / (2 * lam) by positivity)
      have heq : (1 / (2 * lam)) * ((16 / 3) * (n : ℝ) * Lam * V_B / c₀ ^ 2) =
          (8 / 3) * (n : ℝ) * Lam / (lam * c₀ ^ 2) * V_B := by
        field_simp [hlam.ne', hc₀_pos.ne']; ring
      linarith
    calc ∫ x in S₀, ‖fderiv ℝ g x‖
        ≤ G ^ 2 / c₀ * V_B + (8 / 3) * (n : ℝ) * Lam / (lam * c₀ ^ 2) * V_B := by linarith
      _ ≤ C_grad := by simp only [C_grad]; linarith
  have hlhs : ∫⁻ x in S₀, ‖fderiv ℝ g x‖ₑ ∂volume =
      ENNReal.ofReal (∫ x in S₀, ‖fderiv ℝ g x‖) := by
    rw [show (fun x ↦ ‖fderiv ℝ g x‖ₑ) = fun x ↦ ENNReal.ofReal ‖fderiv ℝ g x‖ from by
        ext x; rw [ofReal_norm],
      ofReal_integral_eq_lintegral_ofReal hint_fd (ae_of_all _ fun x ↦ norm_nonneg _)]
  exact hlhs.trans_le (ENNReal.ofReal_le_ofReal hint_norm_le)

end TauCeti.PDE
